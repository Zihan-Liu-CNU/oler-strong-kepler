/-
  Kepler.Text.LP.GeoCore.LpCrossdiagFanSupply — HOL `crossdiag_fan`
  (`lp_ineqs_proofs2-compiled.hl:1209`) 的 fan 层供给：把 `CrossdiagFanCore`
  （`LpModelSatXGapDict.lean`，落库 `53e02378e`）归约到**显式 numeric core**
  + 已证删边工具包。lane `hlp-modelsatx-crossdiag-fan-w1`，2026-12-10
  （pure addition）。

  ## 归约内容

  `CrossdiagFanCore`（HOL `crossdiag_fan` 结论在 row 原子上的字形）由以下
  两块合成：

  1. `azimDartSumDelete`（HOL `azim_dart_sum_delete` :354）把
     `azim_dart d + azim_dart d2` 合并成删边扇上的单项
     `azim_dart E2 d2`；
  2. `dihY_le_azimDart`（HOL `dih_y_le_azim_dart` :210）给
     `dih_y(y1 d2, y2 d2, y3 E2 d2, y4' E2 d2, y5 E2 d2, y6 d2) ≤ azim_dart E2 d2`，
     再经 `ys_fan_eq`（HOL :150）+ `sigma_fan_delete1`（HOL :293）把
     `y1 d2 = y1 d`、`y3 E2 d2 = y3 E d`、`y5 E2 d2 = y5 E d` 对齐。

  余下的不可再归约件 = `CrossdiagNumCore`，即 HOL 证明里
  `Ineq.getexact "1085358243"`（`Ineq.apex_sup_flat` + `INEQ_ALT`，区间算术
  证书）在 `dih_y` 上的数值命题（HOL 用 `r = min(y4' E2 d2, 3)`；本件按
  `dih_y_mono_p22`，`LocalAuto22.lean:5136`，把 `r` 换成原 `y4'` 的更强前件
  —— 由 `dih_y_mono_p22` 可从 `r` 形证书推出本形）。**本件不声称闭合该
  数值证书**。

  ## 边界

  * 零 `axiom`/`sorry`/`admit`/`native_decide`；不碰 `Assembly.lean:222`；
  * 新模块不被 `Kepler.Final` 导入，根面不受影响。
-/
module

public import Kepler.LP.GeoCore.LpModelSatXGapDict
public import Kepler.LP.GeoCore.LpFanAzimSumDelete

@[expose] public section

set_option maxHeartbeats 8000000

namespace Kepler.Text.LP.GeoCore.ModelX.GapDict

attribute [local instance] Classical.propDecidable

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Graphs
open Kepler.Assembly
open Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.FanAzimKit
open Kepler.Text.LP.GeoCore.FanDeleteKit

/-! ## §1 Unfolding Equations for `eFanPairExt` / `fFanPairExt` (`rfl`) -/

theorem eFanPairExt_eq' (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    eFanPairExt V E d = if d ∈ dart1OfFan V E then (d.2, d.1) else d := by
  classical
  rfl

theorem fFanPairExt_eq' (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    fFanPairExt x V E d =
      if d ∈ dart1OfFan V E then (d.2, inverseSigmaFan x V E d.2 d.1) else d := by
  classical
  rfl

/-! ## §2 Numeric Core (`dih_y` Inequality of HOL `Ineq 1085358243`) -/

/-- **`crossdiag` numeric core**：HOL `crossdiag_fan` 证明中
`Ineq.getexact "1085358243"` 所证的数值不等式（`s ≥ 0`），写在
`dih_y` 上：`d = g (dk 3 i)`、`d2 = f (e d)`、`d' = f⁻¹ d`、
`E2 = E DELETE {d.1, d.2}`。

HOL 侧把第 4 槽换成 `r = min (y4'_fan E2 d2) 3`（区间算术需要 `y4' ≤ 3` 的
箱）；本 core 保留原 `y4' E2 d2`——由 `dih_y_mono_p22`
（`LocalAuto22.lean:5136`，公开件）与 `min ≤ y4'` 可从 `r` 形证书推出本形
（`delta_y` 两个前提在 fan 上由 `deltaY_pos_apex` 同款件给）。数值证书本体
不在本件内。 -/
def CrossdiagNumCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (1.903 : ℝ) ≤
    dihY (y1Fan (ctx.g (dk ctx.gdata 3 i)))
        (y2Fan (fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))))
        (y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
        (y4pFan ctx.V
          (ctx.E \ {{(ctx.g (dk ctx.gdata 3 i)).1, (ctx.g (dk ctx.gdata 3 i)).2}})
          (fFanPairExt 0 ctx.V ctx.E
            (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))))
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
      - (y4Fan ctx.V ctx.E
          (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
            (ctx.g (dk ctx.gdata 3 i))) - sqrt8)

/-! ## §3 Reduction of `CrossdiagFanCore` to the Numeric Core -/

/-- **`crossdiag` fan core 供给**：`CrossdiagNumCore` ⇒ `CrossdiagFanCore`
（消费落库 `GapDict` 接口与 row 探针；几何链全部已证，零公理）：

1. `d = g (dk 3 i) ∈ dart1`；`FullySurrounded`（`ctx.hlpfan`）给
   `1 < ncard (setOfEdge d.1)`（`yk6_fs_ncard_gt1`，Part02:1493）；
2. `d2 = f (e d) = (d.1, v)`，`v = inverseSigmaFan d.1 d.2`，且
   `σ_{d.1}(v) = d.2`（`INVERSE1_SIGMA_FAN`，Fan.lean:841）；
3. `azimDartSumDelete`（HOL :354）把 `azim_dart d + azim_dart d2` 合并成
   `azim_dart (E DELETE {d.1,d.2}) d2`；
4. `dihY_le_azimDart`（HOL :210，S1 件）在删边扇上给
   `dih_y(y1 d2, y2 d2, y3 E2 d2, y4' E2 d2, y5 E2 d2, y6 d2) ≤ azim_dart E2 d2`；
5. `ys_fan_eq`（HOL :150）+ `sigma_fan_delete1`（HOL :293）对齐
   `y1 d2 = y1 d`、`y3 E2 d2 = y3 E d`、`y5 E2 d2 = y5 E d`；
6. 与 `CrossdiagNumCore` 线性收口。 -/
theorem crossdiagFanCore_of_numCore (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hnum : CrossdiagNumCore ctx i) :
    CrossdiagFanCore ctx i := by
  unfold CrossdiagFanCore
  unfold CrossdiagNumCore at hnum
  set d : V3 × V3 := ctx.g (dk ctx.gdata 3 i) with hd
  set d2 : V3 × V3 := fFanPairExt 0 ctx.V ctx.E (eFanPairExt ctx.V ctx.E d)
    with hd2
  set d' : V3 × V3 := Function.invFun (fFanPairExt 0 ctx.V ctx.E) d with hd'
  obtain ⟨w, w'⟩ := d
  set E2 : Set (Set V3) := ctx.E \ {{w, w'}} with hE2
  -- §A d ∈ dart1、ncard > 1
  have hdL : dk ctx.gdata 3 i ∈ listOfDarts ctx.L := ctx.dk_mem_darts hi
  have hd1 : (w, w') ∈ dart1OfFan ctx.V ctx.E := by
    rw [hd]
    exact ctx.g_mem_dart1 hdL
  have hwvE : {w, w'} ∈ ctx.E := hd1
  have hfs : FullySurrounded ctx.V ctx.E := ctx.hlpfan.2.1
  have hcard : 1 < (setOfEdge w ctx.V ctx.E).ncard :=
    yk6_fs_ncard_gt1 ctx.hfan hfs hd1
  -- §B d2 = (w, v)，σ_w v = w'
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
  -- §C E2 = E DELETE {w, σ_w v}，d2 ∈ dart1 E2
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
  -- §D dih_y ≤ azim_dart（删边扇）
  have hdih := dihY_le_azimDart hfan2 hd2dart
  -- §E azim_dart 合并
  have hsum : azimDart ctx.V E2 d2
      = azimDart ctx.V ctx.E d2 + azimDart ctx.V ctx.E (w, w') := by
    rw [hd2eq]
    rw [hE2sig]
    exact azimDartSumDelete_core ctx.hfan (by rw [hσv]) hvwDart hcard hσv.symm
  -- §F ys_fan_eq 对齐
  have hysE := ys_eq_alt ctx.hfan hd1
  have hys2 := ys_eq_alt hfan2 hd2dart
  have hσE2 : sigmaFan 0 ctx.V E2 w v = sigmaFan 0 ctx.V ctx.E w w' := by
    rw [hE2sig]
    rw [(sigmaFanDelete1 ctx.hfan (v := v) (w := w) hvwDart hcard).1, hσv]
  have hy1 : y1Fan d2 = y1Fan (w, w') := by
    rw [hys2.1, hd2eq, ← hysE.1]
  have hy3 : y3Fan ctx.V E2 d2 = y3Fan ctx.V ctx.E (w, w') := by
    rw [hys2.2.2.1, hd2eq, hσE2, ← hysE.2.2.1]
  have hy5 : y5Fan ctx.V E2 d2 = y5Fan ctx.V ctx.E (w, w') := by
    rw [hys2.2.2.2.2.1, hd2eq, hσE2, ← hysE.2.2.2.2.1]
  rw [hy1, hy3, hy5] at hdih
  rw [hsum] at hdih
  -- §G 线性收口
  linarith


end Kepler.Text.LP.GeoCore.ModelX.GapDict
