/-
  Kepler.Text.LP.GeoCore.LpCrossdiagGuardBridge — `crossdiag` 的带 guard
  数值核桥（lane `hlp-modelsatx-crossdiag-guard-w1`，2026-12-10；pure addition）。

  ## 背景

  已落 `LpCrossdiagFanSupply.lean`（`c977d22e0`）把 `CrossdiagFanCore` 归约到
  **无条件**形状的 `CrossdiagNumCore`（fan 实际值上钉死）。S0 侦察
  `hlp-modelsatx-crossdiag-numcore-s0-w1` 指出：HOL `crossdiag_fan`
  （`lp_ineqs_proofs2.vhl:1093`）的同一结论携带 5 条 guard
  （`diag_le/diag_lo/diag_hi` + `y5/y6 ≤ 2.52`），且 `CrossdiagNumCore` 的
  「y4' 未截断」形不能由 `LpGeoCtx` 无条件推出（数值见证：
  `dihY(2,2,2,2,2,2) − (3−√8) − 1.903 < 0`）。

  ## 本件内容（补缺口，不改已落库模块）

  1. `CrossdiagGuard ctx i` — HOL 5 条 guard 的 fan 字形（逐字对应
     `crossdiag_fan` 的 `ye_fan d ≤ ye_fan (FST d', SND d2)` /
     `√8 ≤ ye_fan d` / `ye_fan d ≤ 3` / `y5_fan d ≤ 2.52` / `y6_fan d2 ≤ 2.52`）。
  2. `CrossdiagNumCoreG ctx i` — 数值核的 **r 形**（`r = min (y4pFan E2 d2) 3`，
     与 `lpIneqStatement_055`（`LpIneqProps.lean:678`）的 y4 槽同位）；
     `crossdiagNumCoreG_of_lpIneqs` 从 `hlpineq : Kepler.Assembly.LpIneqs`
     的注册表条目 `1085358243`（`IdLists.lean:540`）供给。
  3. `deltaY_pos_sqrt8_3` — 盒 `[2,2.52]^5 × [√8,3]` 上 `deltaY > 0`
     （r 槽单调性所需；landed 只覆盖 `y4≤2.52` 与 `y4=3` 两个面）。
  4. `deltaY_fan_nonneg` — HOL `fan_delta_y_pos` 的 Lean 重放
     （`DELTA_Y_POS_4POINTS_B` + `ys_eq`，用于 y4' 端点）。
  5. `crossdiagNumCore_of_numCoreG` — r 形 + guard ⇒ 已落库
     `CrossdiagNumCore`（`dih_y_mono_p22` 重放 HOL `dih_y_mono_le4`：
     `r ≤ y4'` 由 `min` 给出，`y4′_lin ≤ r` 由 `diag_le + diag_hi` 给出）。
  6. `crossdiagFanCore_of_lpIneqs_guard` / `mSatRX_crossdiag_of_lpIneqs_guard`
     — 消费链（`hlpineq` + 5 guard ⇒ row），内部复用已落库
     `crossdiagFanCore_of_numCore` / `mSatRX_crossdiag_of_fanCore`。

  ## 词典缺口（写清，不凑）

  * `lpIneqStatement_055` 是纯 6 实数盒命题，fan 字形与它之间**无变量重排**：
    六槽顺序与 HOL `crossdiag_fan` 的 `ineq (y1 d2) (y2 d2) (y3 E2 d2) r
    (y5 E2 d2) (y6 d2)` 逐位一致（`CrossdiagNumCore` 已按 `y3/y5` 的 E 字形
    对齐；E2↔E 的槽位恒等式在 `crossdiagFanCore_of_numCore` 已证）。
  * `y5/y6 ≤ 2.52` 与对角三条件**不在** `LpGeoCtx`（`LpGraphIsoBridge.lean:158`），
    只能由 M3 split guard 供给；本件以 `CrossdiagGuard` 显式钉死，不伪称无条件。

  Trust: no axiom / sorry / admit / native_decide；不改已落库文件。
-/
module

public import Kepler.LP.GeoCore.LpCrossdiagFanSupply
public import Kepler.LP.M25.DeltaY3
public import Kepler.Text.Local.DihedralBridge

public import Kepler.LP.StaticBridge.LpIneqProps

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.ModelX.GapDict

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Graphs
open Kepler.Assembly
open Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.ModelX.Debt
open Kepler.Text.LP.GeoCore.FanAzimKit
open Kepler.Text.LP.GeoCore.FanDeleteKit

/-! ## §1 Five Guards of HOL `crossdiag_fan` (Fan Form) -/

/-- **HOL `crossdiag_fan` 的 5 条 guard**（`lp_ineqs_proofs2.vhl:1093`）：
`diag_le`（对角比较）、`diag_lo`/`diag_hi`（`√8 ≤ y4′ ≤ 3`）、
`y5`/`y6` 的 `≤ 2.52` 上界。`d′ = f⁻¹ d`，`E2 = E DELETE {d.1,d.2}`，
`d2 = f (e d)`。

这 5 条不在 `LpGeoCtx` 接口内（S0 §2），必须由 LP split guard（M3 语义）供给。 -/
def CrossdiagGuard (ctx : LpGeoCtx) (i : Nat) : Prop :=
  y4Fan ctx.V ctx.E
      (Function.invFun (fFanPairExt 0 ctx.V ctx.E) (ctx.g (dk ctx.gdata 3 i)))
    ≤ y4pFan ctx.V
        (ctx.E \ {{(ctx.g (dk ctx.gdata 3 i)).1, (ctx.g (dk ctx.gdata 3 i)).2}})
        (fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))) ∧
  sqrt8 ≤ y4Fan ctx.V ctx.E
      (Function.invFun (fFanPairExt 0 ctx.V ctx.E) (ctx.g (dk ctx.gdata 3 i))) ∧
  y4Fan ctx.V ctx.E
      (Function.invFun (fFanPairExt 0 ctx.V ctx.E) (ctx.g (dk ctx.gdata 3 i))) ≤ 3 ∧
  y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) ≤ 2.52 ∧
  y6Fan (fFanPairExt 0 ctx.V ctx.E
    (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))) ≤ 2.52

/-! ## §2 `r`-Form of the Numeric Core (`min (y4', 3)` Instance of `Ineq 1085358243`) -/

/-- **r 形数值核**：`r = min (y4pFan E2 d2) 3` 同时占据 `dihY` 的 y4 槽与
线性项 `(y4 − √8)` —— 这正是 `lpIneqStatement_055` 的六槽实例字形
（HOL `crossdiag_fan` 对 `Ineq.getexact "1085358243"` 的调用）。 -/
def CrossdiagNumCoreG (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (1.903 : ℝ) ≤
    dihY (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (min (y4pFan ctx.V
          (ctx.E \ {{(ctx.g (dk ctx.gdata 3 i)).1, (ctx.g (dk ctx.gdata 3 i)).2}})
          (fFanPairExt 0 ctx.V ctx.E
            (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))) 3)
        (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y6Fan (fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))))
      - 0.4 * (y1Fan (ctx.g (dk ctx.gdata 3 i)) - 2)
      + 0.49688 *
          (y2Fan (fFanPairExt 0 ctx.V ctx.E
              (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))
            + y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
            + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
            + y6Fan (fFanPairExt 0 ctx.V ctx.E
                (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))) - 8)
      - (min (y4pFan ctx.V
          (ctx.E \ {{(ctx.g (dk ctx.gdata 3 i)).1, (ctx.g (dk ctx.gdata 3 i)).2}})
          (fFanPairExt 0 ctx.V ctx.E
            (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))) 3 - sqrt8)

/-! ## §3 Positivity `deltaY > 0` on the Box `[2, 2.52]^5 × [√8, 3]` -/

/-- `deltaX` 对 `x4` 的精确弦恒等式（`x4 ∈ [8,9]` 上的凹二次）：
`Δ(x4) = (9−x4)·Δ(8) + (x4−8)·Δ(9) + x1·(x4−8)·(9−x4)`。 -/
theorem deltaX_chord_x4 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 =
      (9 - x4) * deltaX x1 x2 x3 8 x5 x6
        + (x4 - 8) * deltaX x1 x2 x3 9 x5 x6
        + x1 * (x4 - 8) * (9 - x4) := by
  unfold deltaX
  ring

/-- `deltaX x1 x2 x3 8 x5 x6 > 0`，`xi ∈ [4, 6.3504]`（`y4 = √8` 面）。
数值锚：该盒角点最小 `83.80495872`（`(x1,x2,x3,x5,x6) = (6.3504,4,4,4,4)`）。 -/
theorem deltaX_pos_eight {x1 x2 x3 x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 6.3504) (h2 : 4 ≤ x2 ∧ x2 ≤ 6.3504)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 6.3504) (h5 : 4 ≤ x5 ∧ x5 ≤ 6.3504)
    (h6 : 4 ≤ x6 ∧ x6 ≤ 6.3504) :
    0 < deltaX x1 x2 x3 8 x5 x6 := by
  have ha : 0 ≤ x1 - 4 := by linarith
  have hb : 0 ≤ 6.3504 - x1 := by linarith
  have hc : 0 ≤ x2 - 4 := by linarith
  have hd : 0 ≤ 6.3504 - x2 := by linarith
  have he : 0 ≤ x3 - 4 := by linarith
  have hf : 0 ≤ 6.3504 - x3 := by linarith
  have hg : 0 ≤ x5 - 4 := by linarith
  have hh : 0 ≤ 6.3504 - x5 := by linarith
  have hi : 0 ≤ x6 - 4 := by linarith
  have hj : 0 ≤ 6.3504 - x6 := by linarith
  unfold deltaX
  nlinarith [mul_nonneg ha hc, mul_nonneg ha he, mul_nonneg ha hg, mul_nonneg ha hi,
    mul_nonneg hb hd, mul_nonneg hb hf, mul_nonneg hb hh, mul_nonneg hb hj,
    mul_nonneg hc he, mul_nonneg hc hg, mul_nonneg hc hi,
    mul_nonneg hd hf, mul_nonneg hd hh, mul_nonneg hd hj,
    mul_nonneg he hg, mul_nonneg he hi, mul_nonneg hf hh, mul_nonneg hf hj,
    mul_nonneg hg hi, mul_nonneg hh hj,
    sq_nonneg (x2 - x6), sq_nonneg (x3 - x5), sq_nonneg (x2 - x3), sq_nonneg (x5 - x6)]

/-- **`deltaY > 0` 于 `[2,2.52]^5 × [√8,3]`**（弦恒等式 + 两端面；
`y4=3` 面复用 `Kepler.Text.LP.M25.deltaY_pos_of_Icc_3`）。 -/
theorem deltaY_pos_sqrt8_3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h4 : sqrt8 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  have q1 : 4 ≤ y1 * y1 ∧ y1 * y1 ≤ 6.3504 :=
    ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩
  have q2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ 6.3504 :=
    ⟨by nlinarith [h2.1], by nlinarith [h2.2]⟩
  have q3 : 4 ≤ y3 * y3 ∧ y3 * y3 ≤ 6.3504 :=
    ⟨by nlinarith [h3.1], by nlinarith [h3.2]⟩
  have q5 : 4 ≤ y5 * y5 ∧ y5 * y5 ≤ 6.3504 :=
    ⟨by nlinarith [h5.1], by nlinarith [h5.2]⟩
  have q6 : 4 ≤ y6 * y6 ∧ y6 * y6 ≤ 6.3504 :=
    ⟨by nlinarith [h6.1], by nlinarith [h6.2]⟩
  have hs8 : (sqrt8) ^ 2 = 8 := by
    rw [sqrt8]
    exact Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ sqrt8 := by
    rw [sqrt8]
    exact Real.sqrt_nonneg 8
  have q4lo : 8 ≤ y4 * y4 := by nlinarith [h4.1, hs8, sq_nonneg (y4 - sqrt8)]
  have q4hi : y4 * y4 ≤ 9 := by nlinarith [h4.2]
  have hx1nn : (0 : ℝ) ≤ y1 * y1 := by nlinarith [h1.1]
  have hchord := deltaX_chord_x4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
    (y5 * y5) (y6 * y6)
  have h8 : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) 8 (y5 * y5) (y6 * y6) :=
    deltaX_pos_eight q1 q2 q3 q5 q6
  have h9 : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6) := by
    have h := Kepler.Text.LP.M25.deltaY_pos_of_Icc_3 h1 h2 h3 h5 h6
    simpa only [deltaY, show (3 : ℝ) * 3 = 9 by norm_num] using h
  have hc8 : 0 ≤ (9 - y4 * y4) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) 8
      (y5 * y5) (y6 * y6) :=
    mul_nonneg (sub_nonneg.mpr q4hi) (le_of_lt h8)
  have hc9 : 0 ≤ (y4 * y4 - 8) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9
      (y5 * y5) (y6 * y6) :=
    mul_nonneg (sub_nonneg.mpr q4lo) (le_of_lt h9)
  have hcx : 0 ≤ (y1 * y1) * (y4 * y4 - 8) * (9 - y4 * y4) :=
    mul_nonneg (mul_nonneg hx1nn (sub_nonneg.mpr q4lo)) (sub_nonneg.mpr q4hi)
  nlinarith [hchord, hc8, hc9, hcx]

/-! ## §4 HOL `fan_delta_y_pos` (`0 ≤ delta_y` on a Fan) -/

/-- **HOL `fan_delta_y_pos`**（`lp_ineqs_proofs2.vhl:143`）：dart1 的六个
y 值 `(y1,y2,y3,y4',y5,y6)` 满足 `0 ≤ delta_y`（`DELTA_Y_POS_4POINTS_B`
于四元组 `(0, v, w, σ_v w)` + `ys_eq` 槽位对齐）。 -/
theorem deltaY_fan_nonneg {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    0 ≤ deltaY (y1Fan d) (y2Fan d) (y3Fan V E d) (y4pFan V E d)
      (y5Fan V E d) (y6Fan d) := by
  obtain ⟨v, w⟩ := d
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := ys_eq hfan hd
  have h := DELTA_Y_POS_4POINTS_B (0 : V3) v w (sigmaFan 0 V E v w)
  simpa only [dist_zero_left, hy1, hy2, hy3, hy4, hy5, hy6] using h

/-! ## §5 `hlpineq` Supplies the `r`-Form Numeric Core -/

/-- `1085358243` 在 LP 注册表内（`IdLists.lean:540`）。 -/
theorem crossdiag_id_mem : "1085358243" ∈ Kepler.Assembly.idsLpIneqs := by
  decide

/-- `lpIneqStatement_055` 的十进制字形 `(2.0 : ℝ)` 与 `(2 : ℝ)` 的桥。 -/
private theorem two_le_of_lit {x : ℝ} (h : (2 : ℝ) ≤ x) : (2.0 : ℝ) ≤ x := by
  rw [show (2.0 : ℝ) = (2 : ℝ) by norm_num]
  exact h

/-- `lpIneqStatement_055` 的十进制字形 `(3.0 : ℝ)` 与 `(3 : ℝ)` 的桥。 -/
private theorem le_three_lit {x : ℝ} (h : x ≤ (3 : ℝ)) : x ≤ (3.0 : ℝ) := by
  rw [show (3.0 : ℝ) = (3 : ℝ) by norm_num]
  exact h

/-- 注册表取行（HOL `add_lp_ineqs_hyp` 形；与 `Body96.lpIneq_of_id` 同式）。 -/
private theorem lpIneq_of_id (hlpineq : Kepler.Assembly.LpIneqs) (id : String)
    (hid : id ∈ Kepler.Assembly.idsLpIneqs) :
    Kepler.Assembly.lpIneqProp id :=
  hlpineq id hid

/-- **r 形数值核从 `LpIneqs` 供给**：把注册表条目 `1085358243`
（`lpIneqStatement_055`）实例化到 fan 六值 `(y1 d, y2 d2, y3 E d, r, y5 E d, y6 d2)`，
盒界由 `y*_lo/hi`（`TameLp/Part02`）+ guard + `min` 给出。 -/
theorem crossdiagNumCoreG_of_lpIneqs (ctx : LpGeoCtx)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hG : CrossdiagGuard ctx i) :
    CrossdiagNumCoreG ctx i := by
  unfold CrossdiagNumCoreG
  unfold CrossdiagGuard at hG
  obtain ⟨hle, hlo, hhi, hy5u, hy6u⟩ := hG
  set d : V3 × V3 := ctx.g (dk ctx.gdata 3 i) with hd
  set d2 : V3 × V3 := fFanPairExt 0 ctx.V ctx.E (eFanPairExt ctx.V ctx.E d) with hd2
  set E2 : Set (Set V3) := ctx.E \ {{d.1, d.2}} with hE2
  set r : ℝ := min (y4pFan ctx.V E2 d2) 3 with hr
  have hdL : dk ctx.gdata 3 i ∈ listOfDarts ctx.L := ctx.dk_mem_darts hi
  have hd1 : d ∈ dart1OfFan ctx.V ctx.E := ctx.g_mem_dart1 hdL
  have hed : eFanPairExt ctx.V ctx.E d ∈ dart1OfFan ctx.V ctx.E := by
    rw [eFanPairExt_eq', if_pos hd1]
    show {d.2, d.1} ∈ ctx.E
    rw [Set.pair_comm]
    exact hd1
  have hd2dart : d2 ∈ dart1OfFan ctx.V ctx.E := by
    rw [hd2]
    exact yk_fd_in ctx.hfan hed
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have hpack : Packing ctx.V := ctx.hlpfan.2.2.2.2
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have hy1 : (2 : ℝ) ≤ y1Fan d ∧ y1Fan d ≤ 2.52 :=
    ⟨y1_lo ctx.hfan hsub hd1,
      by linarith [y1_hi ctx.hfan hsub hd1, h2h0]⟩
  have hy2 : (2 : ℝ) ≤ y2Fan d2 ∧ y2Fan d2 ≤ 2.52 :=
    ⟨y2_lo ctx.hfan hsub hd2dart,
      by linarith [y2_hi ctx.hfan hsub hd2dart, h2h0]⟩
  have hy3 : (2 : ℝ) ≤ y3Fan ctx.V ctx.E d ∧ y3Fan ctx.V ctx.E d ≤ 2.52 :=
    ⟨y3_lo ctx.hfan hsub hd1,
      by linarith [y3_hi ctx.hfan hsub hd1, h2h0]⟩
  have hy5lo : (2 : ℝ) ≤ y5Fan ctx.V ctx.E d := y5_lo ctx.hfan hpack hd1
  have hy6lo : (2 : ℝ) ≤ y6Fan d2 := y6_lo ctx.hfan hpack hd2dart
  have h4 : sqrt8 ≤ r ∧ r ≤ 3 := by
    have h83 : sqrt8 ≤ (3 : ℝ) := by
      rw [sqrt8]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact ⟨le_min (le_trans hlo hle) h83, min_le_right _ _⟩
  have hst : Kepler.Assembly.lpIneqStatement_055 :=
    lpIneq_of_id hlpineq "1085358243" crossdiag_id_mem
  have h := hst (y1Fan d) (y2Fan d2) (y3Fan ctx.V ctx.E d) r
    (y5Fan ctx.V ctx.E d) (y6Fan d2)
    ⟨two_le_of_lit hy1.1, hy1.2⟩ ⟨two_le_of_lit hy2.1, hy2.2⟩
    ⟨two_le_of_lit hy3.1, hy3.2⟩ ⟨h4.1, le_three_lit h4.2⟩
    ⟨two_le_of_lit hy5lo, hy5u⟩ ⟨two_le_of_lit hy6lo, hy6u⟩
  linarith

/-! ## §6 `r`-Form + Guards Imply `CrossdiagNumCore` (Monotone Lift `r → y4'`) -/

/-- **r 形 + 5 guard ⇒ 无条件 `CrossdiagNumCore`**：HOL `dih_y_mono_le4`
的 Lean 重放——`dih_y_mono_p22` 把 `dihY(r)` 提升到 `dihY(y4′)`
（`r = min(y4',3) ≤ y4'`），`diag_le + diag_hi` 给 `y4′_lin ≤ r` 使线性项
`−(y4_lin−√8)` 不退化。`Δ>0` 于 `r` 由 §3 盒引理；`Δ≥0` 于 `y4′` 由
§4 fan 引理（槽位对齐 `y1 d2 = y1 d`、`y3 E2 d2 = y3 E d`、`y5 E2 d2 = y5 E d`）。 -/
theorem crossdiagNumCore_of_numCoreG (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hG : CrossdiagGuard ctx i) (hnum : CrossdiagNumCoreG ctx i) :
    CrossdiagNumCore ctx i := by
  unfold CrossdiagNumCore
  unfold CrossdiagNumCoreG at hnum
  unfold CrossdiagGuard at hG
  obtain ⟨hle, hlo, hhi, hy5u, hy6u⟩ := hG
  set d : V3 × V3 := ctx.g (dk ctx.gdata 3 i) with hd
  set d2 : V3 × V3 := fFanPairExt 0 ctx.V ctx.E (eFanPairExt ctx.V ctx.E d) with hd2
  set d' : V3 × V3 := Function.invFun (fFanPairExt 0 ctx.V ctx.E) d with hd'
  set E2 : Set (Set V3) := ctx.E \ {{d.1, d.2}} with hE2
  set r : ℝ := min (y4pFan ctx.V E2 d2) 3 with hr
  obtain ⟨w, w'⟩ := d
  have hdL : dk ctx.gdata 3 i ∈ listOfDarts ctx.L := ctx.dk_mem_darts hi
  have hd1 : (w, w') ∈ dart1OfFan ctx.V ctx.E := by
    rw [hd]
    exact ctx.g_mem_dart1 hdL
  have hwvE : {w, w'} ∈ ctx.E := hd1
  have hw'wE : {w', w} ∈ ctx.E := by rwa [Set.pair_comm] at hwvE
  have hw'wDart : (w', w) ∈ dart1OfFan ctx.V ctx.E := hw'wE
  have hd2eq : d2 = (w, inverseSigmaFan 0 ctx.V ctx.E w w') := by
    rw [hd2]
    show fFanPairExt 0 ctx.V ctx.E (eFanPairExt ctx.V ctx.E (w, w')) = _
    rw [eFanPairExt_eq', if_pos hd1]
    show fFanPairExt 0 ctx.V ctx.E (w', w) = _
    rw [fFanPairExt_eq', if_pos hw'wDart]
  set v : V3 := inverseSigmaFan 0 ctx.V ctx.E w w' with hv
  have hσv : sigmaFan 0 ctx.V ctx.E w v = w' := by
    have h1 := (INVERSE1_SIGMA_FAN (x := 0) (v := w) (E := ctx.E) ctx.hfan).2.1 w' hwvE
    simpa only [inverse_sigma_fan_eq_inverse1 ctx.hfan hwvE] using h1
  have hvE : {w, v} ∈ ctx.E := by
    rw [hv]
    have h1 := (INVERSE1_SIGMA_FAN (x := 0) (v := w) (E := ctx.E) ctx.hfan).1 w' hwvE
    simpa only [inverse_sigma_fan_eq_inverse1 ctx.hfan hwvE] using h1
  have hvS : v ∈ setOfEdge w ctx.V ctx.E :=
    (properties_of_setOfEdge_fan 0 ctx.V ctx.E w v ctx.hfan).mp hvE
  have hw'S : w' ∈ setOfEdge w ctx.V ctx.E :=
    (properties_of_setOfEdge_fan 0 ctx.V ctx.E w w' ctx.hfan).mp hwvE
  have hvwDart : (v, w) ∈ dart1OfFan ctx.V ctx.E := by
    show {v, w} ∈ ctx.E
    rwa [Set.pair_comm]
  have hcard : 1 < (setOfEdge w ctx.V ctx.E).ncard :=
    yk6_fs_ncard_gt1 ctx.hfan ctx.hlpfan.2.1 hd1
  have hneS' : setOfEdge w ctx.V ctx.E ≠ {w'} := by
    intro h
    have h1c : (setOfEdge w ctx.V ctx.E).ncard = 1 := by
      rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt hcard)
  have hvw : v ≠ w' := by
    intro hEq
    have hne : sigmaFan 0 ctx.V ctx.E w w' ≠ w' :=
      (SIGMA_FAN hneS' ctx.hfan hw'S).2.1
    exact hne (hEq ▸ hσv)
  have hE2sig : E2 = ctx.E \ {{w, sigmaFan 0 ctx.V ctx.E w v}} := by
    rw [hE2, ← hσv]
  have hfan2 : FAN 0 ctx.V E2 := by
    rw [hE2sig]
    exact fanDeleteEdge_pair ctx.hfan w (sigmaFan 0 ctx.V ctx.E w v)
  have hd2dart : d2 ∈ dart1OfFan ctx.V E2 := by
    rw [hd2eq, hE2]
    refine ⟨hvE, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro h
    exact hvw (by
      rcases Set.pair_eq_pair_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · exact absurd h1 (edge_ne_of_fan ctx.hfan hwvE))
  have hysE := ys_eq_alt ctx.hfan hd1
  have hys2 := ys_eq_alt hfan2 hd2dart
  have hσE2 : sigmaFan 0 ctx.V E2 w v = sigmaFan 0 ctx.V ctx.E w w' := by
    rw [hE2sig]
    rw [(sigmaFanDelete1 ctx.hfan (v := v) (w := w) hvwDart hcard).1, hσv]
  have hy1E : y1Fan d2 = y1Fan (w, w') := by
    rw [hys2.1, hd2eq, ← hysE.1]
  have hy3E : y3Fan ctx.V E2 d2 = y3Fan ctx.V ctx.E (w, w') := by
    rw [hys2.2.2.1, hd2eq, hσE2, ← hysE.2.2.1]
  have hy5E : y5Fan ctx.V E2 d2 = y5Fan ctx.V ctx.E (w, w') := by
    rw [hys2.2.2.2.2.1, hd2eq, hσE2, ← hysE.2.2.2.2.1]
  have hd' : 0 ≤ deltaY (y1Fan (w, w')) (y2Fan d2) (y3Fan ctx.V ctx.E (w, w'))
      (y4pFan ctx.V E2 d2) (y5Fan ctx.V ctx.E (w, w')) (y6Fan d2) := by
    have hpos := deltaY_fan_nonneg hfan2 hd2dart
    rw [hy1E, hy3E, hy5E] at hpos
    exact hpos
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have hpack : Packing ctx.V := ctx.hlpfan.2.2.2.2
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have hd2Edart : d2 ∈ dart1OfFan ctx.V ctx.E := by
    rw [hd2eq]
    exact hvE
  have hy1 : (2 : ℝ) ≤ y1Fan (w, w') ∧ y1Fan (w, w') ≤ 2.52 :=
    ⟨y1_lo ctx.hfan hsub hd1,
      by linarith [y1_hi ctx.hfan hsub hd1, h2h0]⟩
  have hy2 : (2 : ℝ) ≤ y2Fan d2 ∧ y2Fan d2 ≤ 2.52 :=
    ⟨y2_lo ctx.hfan hsub hd2Edart,
      by linarith [y2_hi ctx.hfan hsub hd2Edart, h2h0]⟩
  have hy3 : (2 : ℝ) ≤ y3Fan ctx.V ctx.E (w, w')
      ∧ y3Fan ctx.V ctx.E (w, w') ≤ 2.52 :=
    ⟨y3_lo ctx.hfan hsub hd1,
      by linarith [y3_hi ctx.hfan hsub hd1, h2h0]⟩
  have hy5 : (2 : ℝ) ≤ y5Fan ctx.V ctx.E (w, w')
      ∧ y5Fan ctx.V ctx.E (w, w') ≤ 2.52 :=
    ⟨y5_lo ctx.hfan hpack hd1, hy5u⟩
  have hy6 : (2 : ℝ) ≤ y6Fan d2 ∧ y6Fan d2 ≤ 2.52 :=
    ⟨y6_lo ctx.hfan hpack hd2Edart, hy6u⟩
  have h83 : sqrt8 ≤ (3 : ℝ) := by
    rw [sqrt8]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h8r : sqrt8 ≤ r := le_min (le_trans hlo hle) h83
  have hr3 : r ≤ 3 := min_le_right _ _
  have hrpos : 0 < r :=
    lt_of_lt_of_le (by rw [sqrt8]; exact Real.sqrt_pos.mpr (by norm_num)) h8r
  have hd : 0 < deltaY (y1Fan (w, w')) (y2Fan d2) (y3Fan ctx.V ctx.E (w, w'))
      r (y5Fan ctx.V ctx.E (w, w')) (y6Fan d2) :=
    deltaY_pos_sqrt8_3 hy1 hy2 hy3 ⟨h8r, hr3⟩ hy5 hy6
  have hle_r : r ≤ y4pFan ctx.V E2 d2 := min_le_left _ _
  have hmono := dih_y_mono_p22 (y1Fan (w, w')) (y2Fan d2)
    (y3Fan ctx.V ctx.E (w, w')) r (y5Fan ctx.V ctx.E (w, w')) (y6Fan d2)
    (y4pFan ctx.V E2 d2) hle_r (by linarith) hrpos hd hd'
  have hy4lin : y4Fan ctx.V ctx.E d' ≤ r := le_min hle hhi
  linarith

/-! ## §7 Consumer Interface -/

/-- **fan core 从 `hlpineq` + 5 guard**：`LpIneqs` 的 `1085358243` 条目
+ `CrossdiagGuard` ⇒ `CrossdiagFanCore`（内部经 §5/§6 + 已落库
`crossdiagFanCore_of_numCore`）。 -/
theorem crossdiagFanCore_of_lpIneqs_guard (ctx : LpGeoCtx)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag) (hG : CrossdiagGuard ctx i) :
    CrossdiagFanCore ctx i :=
  crossdiagFanCore_of_numCore ctx hi
    (crossdiagNumCore_of_numCoreG ctx hi hG
      (crossdiagNumCoreG_of_lpIneqs ctx hlpineq hi hG))

/-- **row 从 `hlpineq` + 5 guard**：最终可消费接口（消费 `GapDict` 的
`mSatRX_crossdiag_of_fanCore`）。 -/
theorem mSatRX_crossdiag_of_lpIneqs_guard (ctx : LpGeoCtx)
    (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag) (hG : CrossdiagGuard ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .crossdiag i) :=
  mSatRX_crossdiag_of_fanCore ctx hi
    (crossdiagFanCore_of_lpIneqs_guard ctx hlpineq hi hG)

end Kepler.Text.LP.GeoCore.ModelX.GapDict

