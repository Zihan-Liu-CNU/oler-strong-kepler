/-
  Kepler.Text.LP.GeoCore.LpYapexDySlot — `yapex` 的 `0 ≤ delta_y` 槽位对齐
  （lane `hlp-modelsatx-yapex-dy-w1`，2026-12-10；pure addition）。

  ## 内容

  `LpYapexGuardBounds.YapexGuardCore` 的第三条（`0 ≤ delta_y (…六值…)`）的
  本车道收口。本件把它降为无条件：

  * `yapex_d2_slot`：3 面 `{v,w,w'}`（`w' = σ_v w`）的相邻面若也是 3 面
    （HOL `yapex_sup_flat_fan` 的 `CARD (face d2) = 3` guard），则
    `d2 = (u, w')`（`u = σ_{w'} w`）且**3-face 闭合步**
    `σ_u w' = w`（`wk_fan3` 两次，第六合取项逐字）；
  * `yapex_deltaY_identity`：六值槽位对齐
    `(y1,y2,y3,y4,y5,y6) = (d01,d02,d03,d23,d13,d12)` 于四元组
    `(p0,p1,p2,p3) = (w, w', u, v)`；
  * `yapex_deltaY_nonneg`：`0 ≤ delta_y`（`DELTA_Y_POS_4POINTS_B`，
    `LocalAuto38Bridge:521`，无条件）；
  * `YapexGuardCore₂`（只余 2 条 apex-split 假设）+ `YapexFanCore_of_guard2`
    + `mSatRX_yapex_of_guard2`（row 升级接口）。

  不改已落库的 `LpYapexGuardBounds`/`LpYapexBankBridge`（纯新增）。

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpYapexBankBridge
public import Kepler.Text.Local.DihedralBridge


@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.ModelX.YapexIvt

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Graphs
open Kepler.Assembly (LpIneqs lpIneqProp idsLpIneqs)
open Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.ModelX.Debt
open Kepler.Text.LP.GeoCore.ModelX.GapDict

/-! ## §1 Two Fan Primitives: Explicit 3-Face Forms of `f d` and `f⁻¹ d` -/

/-- 3 面 dart 上 `f (v,w) = (w, σ_v w)`（`wk_fan3` 第二合取 +
`faceMapTl_apply`）。 -/
theorem fFanPairExt_card3 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3) :
    fFanPairExt 0 V E (v, w) = (w, sigmaFan 0 V E v w) := by
  have h1 : fFanPairExt 0 V E (v, w) = fFanPair 0 V E (v, w) := by
    simp only [fFanPairExt, if_pos hd]
  rw [h1, ← faceMapTl_apply (hfan := hfan) hd]
  exact (wk_fan3 hfan hd h3).2.1

/-- dart1 上 `f⁻¹ (v,w) = (σ_v w, v)`（`yk_invFunFFanPairExt_apply`）。 -/
theorem invFunFFanPairExt_apply' {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    Function.invFun (fFanPairExt 0 V E) (v, w) = (sigmaFan 0 V E v w, v) := by
  rw [yk_invFunFFanPairExt_apply hfan (v, w), if_pos hd]

/-! ## §2 `d2` Slot and 3-Face Closure Step `σ_u w' = w` -/

/-- **`d2` 槽位与 3-face 闭合步**。`d = (v,w)` 是 3 面 dart
（`w' = σ_v w`）；若相邻面 `face (w', w)` 也是 3 面（HOL 的
`CARD (face d2) = 3`），则

* `d2 = f⁻¹ (e (f d)) = (u, w')`，`u = σ_{w'} w`；
* `σ_u w' = w`（`wk_fan3` 于 `(w',w)` 的第六合取项）；
* 两个 dart 隶属（`(w,w')`、`(u,w')`）。 -/
theorem yapex_d2_slot {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3)
    (h3' : ((hypermapOfFanTl V E hfan).face
      (sigmaFan 0 V E v w, w)).ncard = 3) :
    fFanPairExt 0 V E (v, w) = (w, sigmaFan 0 V E v w) ∧
    Function.invFun (fFanPairExt 0 V E)
        (eFanPairExt V E (fFanPairExt 0 V E (v, w)))
      = (sigmaFan 0 V E (sigmaFan 0 V E v w) w, sigmaFan 0 V E v w) ∧
    sigmaFan 0 V E (sigmaFan 0 V E (sigmaFan 0 V E v w) w) (sigmaFan 0 V E v w)
      = w ∧
    (w, sigmaFan 0 V E v w) ∈ dart1OfFan V E ∧
    (sigmaFan 0 V E (sigmaFan 0 V E v w) w, sigmaFan 0 V E v w)
      ∈ dart1OfFan V E := by
  have hfeq := fFanPairExt_card3 hfan hd h3
  have hdwu : (w, sigmaFan 0 V E v w) ∈ dart1OfFan V E :=
    (wk_fan3 hfan hd h3).2.2.2.2.2.2.1
  have hd' : (sigmaFan 0 V E v w, w) ∈ dart1OfFan V E := dart1OfFan_swap hdwu
  have he : eFanPairExt V E (fFanPairExt 0 V E (v, w))
      = (sigmaFan 0 V E v w, w) := by
    rw [hfeq]
    unfold eFanPairExt eFanPair
    rw [if_pos hdwu]
  have hinv := invFunFFanPairExt_apply' hfan hd'
  have hσ : sigmaFan 0 V E (sigmaFan 0 V E (sigmaFan 0 V E v w) w)
      (sigmaFan 0 V E v w) = w :=
    (wk_fan3 hfan hd' h3').2.2.2.2.2.1
  have hduw' : (sigmaFan 0 V E (sigmaFan 0 V E v w) w, sigmaFan 0 V E v w)
      ∈ dart1OfFan V E :=
    (wk_fan3 hfan hd' h3').2.2.2.2.2.2.2
  exact ⟨hfeq, by rw [he, hinv], hσ, hdwu, hduw'⟩

/-! ## §3 Six-Slot Alignment and `0 ≤ delta_y` -/

/-- **槽位恒等式**：六个 `yapex` y 值正是一个四元组
`(p0,p1,p2,p3) = (w, w', u, v)` 的 `(d01,d02,d03,d23,d13,d12)`。 -/
theorem yapex_deltaY_identity {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3)
    (h3' : ((hypermapOfFanTl V E hfan).face
      (sigmaFan 0 V E v w, w)).ncard = 3) :
    deltaY (y4Fan V E (v, w))
        (y5Fan V E (Function.invFun (fFanPairExt 0 V E)
          (eFanPairExt V E (fFanPairExt 0 V E (v, w)))))
        (y6Fan (v, w))
        (lpyeFan ((v, w).1, (Function.invFun (fFanPairExt 0 V E)
          (eFanPairExt V E (fFanPairExt 0 V E (v, w)))).1))
        (y5Fan V E (v, w))
        (y6Fan (Function.invFun (fFanPairExt 0 V E)
          (eFanPairExt V E (fFanPairExt 0 V E (v, w)))))
      = deltaY (dist w (sigmaFan 0 V E v w))
          (dist w (sigmaFan 0 V E (sigmaFan 0 V E v w) w))
          (dist v w)
          (dist v (sigmaFan 0 V E (sigmaFan 0 V E v w) w))
          (dist (sigmaFan 0 V E v w) v)
          (dist (sigmaFan 0 V E (sigmaFan 0 V E v w) w) (sigmaFan 0 V E v w)) := by
  obtain ⟨hfeq, hinv2, hσ, hdwu, hduw'⟩ := yapex_d2_slot hfan hd h3 h3'
  have hy4f : y4Fan V E (v, w) = dist w (sigmaFan 0 V E v w) := by
    show dist (fFanPairExt 0 V E (v, w)).1 (fFanPairExt 0 V E (v, w)).2
      = dist w (sigmaFan 0 V E v w)
    rw [hfeq]
  have hy5d2 : y5Fan V E (Function.invFun (fFanPairExt 0 V E)
        (eFanPairExt V E (fFanPairExt 0 V E (v, w))))
      = dist w (sigmaFan 0 V E (sigmaFan 0 V E v w) w) := by
    show dist (Function.invFun (fFanPairExt 0 V E) (Function.invFun
        (fFanPairExt 0 V E) (eFanPairExt V E (fFanPairExt 0 V E (v, w))))).1
        (Function.invFun (fFanPairExt 0 V E) (Function.invFun
        (fFanPairExt 0 V E) (eFanPairExt V E (fFanPairExt 0 V E (v, w))))).2
      = dist w (sigmaFan 0 V E (sigmaFan 0 V E v w) w)
    rw [hinv2, yk_invFunFFanPairExt_apply hfan, if_pos hduw', hσ]
  have hy6d2 : y6Fan (Function.invFun (fFanPairExt 0 V E)
        (eFanPairExt V E (fFanPairExt 0 V E (v, w))))
      = dist (sigmaFan 0 V E (sigmaFan 0 V E v w) w) (sigmaFan 0 V E v w) := by
    show dist (Function.invFun (fFanPairExt 0 V E)
        (eFanPairExt V E (fFanPairExt 0 V E (v, w)))).1
        (Function.invFun (fFanPairExt 0 V E)
        (eFanPairExt V E (fFanPairExt 0 V E (v, w)))).2
      = dist (sigmaFan 0 V E (sigmaFan 0 V E v w) w) (sigmaFan 0 V E v w)
    rw [hinv2]
  have hy5d : y5Fan V E (v, w) = dist (sigmaFan 0 V E v w) v := by
    show dist (Function.invFun (fFanPairExt 0 V E) (v, w)).1
        (Function.invFun (fFanPairExt 0 V E) (v, w)).2
      = dist (sigmaFan 0 V E v w) v
    rw [invFunFFanPairExt_apply' hfan hd]
  have hy4ye : lpyeFan ((v, w).1, (Function.invFun (fFanPairExt 0 V E)
        (eFanPairExt V E (fFanPairExt 0 V E (v, w)))).1)
      = dist v (sigmaFan 0 V E (sigmaFan 0 V E v w) w) := by
    show dist (v, w).1 (Function.invFun (fFanPairExt 0 V E)
        (eFanPairExt V E (fFanPairExt 0 V E (v, w)))).1
      = dist v (sigmaFan 0 V E (sigmaFan 0 V E v w) w)
    rw [hinv2]
  rw [hy4f, hy5d2, hy6d2, hy5d, hy4ye]
  rfl

/-- **`0 ≤ delta_y`（`yapex` 六值，无条件）**：槽位对齐 +
`DELTA_Y_POS_4POINTS_B`（`LocalAuto38Bridge:521`）。 -/
theorem yapex_deltaY_nonneg {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3)
    (h3' : ((hypermapOfFanTl V E hfan).face
      (sigmaFan 0 V E v w, w)).ncard = 3) :
    (0 : ℝ) ≤ deltaY (y4Fan V E (v, w))
      (y5Fan V E (Function.invFun (fFanPairExt 0 V E)
        (eFanPairExt V E (fFanPairExt 0 V E (v, w)))))
      (y6Fan (v, w))
      (lpyeFan ((v, w).1, (Function.invFun (fFanPairExt 0 V E)
        (eFanPairExt V E (fFanPairExt 0 V E (v, w)))).1))
      (y5Fan V E (v, w))
      (y6Fan (Function.invFun (fFanPairExt 0 V E)
        (eFanPairExt V E (fFanPairExt 0 V E (v, w))))) := by
  rw [yapex_deltaY_identity hfan hd h3 h3']
  have hpos := DELTA_Y_POS_4POINTS_B w (sigmaFan 0 V E v w)
    (sigmaFan 0 V E (sigmaFan 0 V E v w) w) v
  simpa only [dist_comm] using hpos

/-! ## §4 `YapexGuardCore₂` and Row Upgrade Interface -/

/-- `YapexGuardCore` 的降级形：只余 2 条 apex-split 假设
（`sqrt8 ≤ y4_fan d` 与 `y4_fan d ≤ ye_fan`），`0 ≤ delta_y` 已无条件。 -/
def YapexGuardCore₂ (ctx : LpGeoCtx) (i : Nat) : Prop :=
  sqrt8 ≤ y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) ∧
  y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) ≤
    lpyeFan ((ctx.g (dk ctx.gdata 3 i)).1, (yapexD2 ctx i).1)

/-- **`YapexFanCore` 供给（升级形）**：`LpIneqs` + `hE` + 相邻 3-face
（HOL `CARD (face d2) = 3`，已是 HOL guard）+ 2 条 apex-split 假设。 -/
theorem YapexFanCore_of_guard2 (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (hcard2 : ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face
      (eFanPairExt ctx.V ctx.E
        (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))).ncard = 3)
    (hg : YapexGuardCore₂ ctx i) :
    YapexFanCore ctx i := by
  obtain ⟨hs8, h14⟩ := hg
  have hd1 : ctx.g (dk ctx.gdata 3 i) ∈ dart1OfFan ctx.V ctx.E :=
    ctx.g_mem_dart1 (ctx.dk_mem_darts hi)
  have h3 : ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face
      (ctx.g (dk ctx.gdata 3 i))).ncard = 3 :=
    (ctx.g_dk_mem_dartsK (k := 3) hi).2
  -- 把 dart 写成 `(v,w)`（用等式重写全部相关假设）
  obtain ⟨v, w, hdvw⟩ : ∃ (v w : V3), ctx.g (dk ctx.gdata 3 i) = (v, w) :=
    ⟨_, _, rfl⟩
  rw [hdvw] at hd1 h3 hcard2
  -- `e (f (v,w)) = (σ_v w, w)`
  have hfeq := fFanPairExt_card3 ctx.hfan hd1 h3
  have hdwu : (w, sigmaFan 0 ctx.V ctx.E v w) ∈ dart1OfFan ctx.V ctx.E :=
    (wk_fan3 ctx.hfan hd1 h3).2.2.2.2.2.2.1
  have he : eFanPairExt ctx.V ctx.E
        (fFanPairExt 0 ctx.V ctx.E (v, w)) = (sigmaFan 0 ctx.V ctx.E v w, w) := by
    rw [hfeq]
    unfold eFanPairExt eFanPair
    rw [if_pos hdwu]
  have h3' : ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face
      (sigmaFan 0 ctx.V ctx.E v w, w)).ncard = 3 := by
    rw [← he]; exact hcard2
  -- 无条件的 `0 ≤ delta_y`，回写成 `ctx.g` 字形
  have hdy := yapex_deltaY_nonneg ctx.hfan hd1 h3 h3'
  have hdy' : (0 : ℝ) ≤ deltaY (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
      (y5Fan ctx.V ctx.E (yapexD2 ctx i))
      (y6Fan (ctx.g (dk ctx.gdata 3 i)))
      (lpyeFan ((ctx.g (dk ctx.gdata 3 i)).1, (yapexD2 ctx i).1))
      (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
      (y6Fan (yapexD2 ctx i)) := by
    unfold yapexD2
    rw [hdvw]
    exact hdy
  -- 拼 `YapexGuardCore`
  have hg' : YapexGuardCore ctx i := ⟨hs8, h14, hdy'⟩
  exact YapexFanCore_of_lpIneqs_guard ctx hE hlpineq hi hg'

/-- **行探针（升级形）**：`yapex_sup_flat` 行由 `LpIneqs` + `hE` + 相邻
3-face + 2 条 apex-split 假设供给。 -/
theorem mSatRX_yapex_of_guard2 (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (hcard2 : ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face
      (eFanPairExt ctx.V ctx.E
        (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))).ncard = 3)
    (hg : YapexGuardCore₂ ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .yapex_sup_flat i) :=
  mSatRX_yapex_of_fanCore ctx hi
    (YapexFanCore_of_guard2 ctx hE hlpineq hi hcard2 hg)

end Kepler.Text.LP.GeoCore.ModelX.YapexIvt

