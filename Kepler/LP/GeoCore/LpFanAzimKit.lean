/-
  Kepler.Text.LP.GeoCore.LpFanAzimKit — HOL `ys_fan_eq` + `dih_y_le_azim_dart`
  (crossdiag delete-edge fan kit, stage S1), lane
  `hlp-modelsatx-crossdiag-fan-w1`, 2026-12-10 (pure addition).

  HOL anchors (`reference/flyspeck/formal_lp/hypermap/ineqs/
  lp_ineqs_proofs2-compiled.hl`):
  * `ys_fan_eq`            :150  (`v,w IN dart1_of_fan` -> y1..y6 explicit form);
  * `dih_y_le_azim_dart`   :210  (`d IN dart1_of_fan` -> dih_y(ys) <= azim_dart).

  ## Reuse (rule §7.1-7 asset sweep)

  * `ys_fan_eq` is already landed as `Kepler.Text.TameLp.ys_eq`
    (`TameLp/Part02.lean:453`, section 9e, exact HOL `ys_eq` of
    `lp_ineqs_proofs:2187`); this module only re-exposes it under the
    crossdiag-kit name/shape (`ysFan_eq` / `ysFan_eq'`), zero new proof work.
  * `dih_y_le_azim_dart` composes:
    - `DIHV_EQ_DIH_Y_4PT_B`  (`LocalAuto38Bridge.lean:622`, HOL
      `DIHV_EQ_DIH_Y`, tame_general.hl:192);
    - `azim_dihv_same`       (`Geom/LuneVolume.lean:213`, HOL
      `AZIM_DIHV_SAME`, flyspeck.ml:3107);
    - `dihV <= pi`           (`Real.arccos_le_pi`, new local);
    - `dih_y <= 3*pi/2 < 2*pi` (new local; covers the `CARD = 1` 2*pi branch
      of `azim_fan`).

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.Text.Local.TameLp.ConvexLocalAssembly
public import Kepler.Text.Local.DihedralBridge

public import Kepler.Text.Trig.EulerAtn2Kit

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.FanAzimKit

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §1 `ys_fan_eq` (HOL lp_ineqs_proofs2-compiled.hl:150) -/

/-- HOL `ys_fan_eq`（`lp_ineqs_proofs2-compiled.hl:150`）的 `(v,w)` 字形：
`v,w ∈ dart1_of_fan` 上 y1..y6 全部显式化。与落库 `ys_eq`
（`lp_ineqs_proofs:2187`）同陈述，本件仅按 crossdiag kit 命名转出。 -/
theorem ysFan_eq (hfan : FAN 0 V E) {v w : V3} (hvw : (v, w) ∈ dart1OfFan V E) :
    y1Fan (v, w) = ‖v‖ ∧ y2Fan (v, w) = ‖w‖ ∧
      y3Fan V E (v, w) = ‖sigmaFan 0 V E v w‖ ∧
      y4pFan V E (v, w) = dist w (sigmaFan 0 V E v w) ∧
      y5Fan V E (v, w) = dist v (sigmaFan 0 V E v w) ∧
      y6Fan (v, w) = dist v w :=
  ys_eq hfan hvw

/-- HOL `ys_fan_eq` 的投影字形（dart 变量形，供 crossdiag 消费）。 -/
theorem ysFan_eq' (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y1Fan d = ‖d.1‖ ∧ y2Fan d = ‖d.2‖ ∧
      y3Fan V E d = ‖sigmaFan 0 V E d.1 d.2‖ ∧
      y4pFan V E d = dist d.2 (sigmaFan 0 V E d.1 d.2) ∧
      y5Fan V E d = dist d.1 (sigmaFan 0 V E d.1 d.2) ∧
      y6Fan d = dist d.1 d.2 :=
  ys_eq_alt hfan hd

/-! ## §2 `dih_y` / `dih_v` range pieces -/

/-- `atn2 a b ≤ π`（`atn2` 的四个分支逐支上界；`Kepler.Text.atn2`
= sphere.hl:48-52）。 -/
theorem atn2_le_pi (a b : ℝ) : atn2 a b ≤ Real.pi := by
  rw [atn2]
  split_ifs with h1 h2 h3
  · have h := Real.arctan_lt_pi_div_two (b / a)
    linarith [Real.pi_pos]
  · have h := Real.neg_pi_div_two_lt_arctan (a / b)
    linarith
  · have h := Real.neg_pi_div_two_lt_arctan (a / b)
    linarith [Real.pi_pos]
  · exact le_refl _

/-- `dih_x ≤ 3π/2`（`dih_x = π/2 + atn2`，sphere.hl:153）。 -/
theorem dihXf_le_three_halves_pi (x1 x2 x3 x4 x5 x6 : ℝ) :
    dihXf x1 x2 x3 x4 x5 x6 ≤ 3 * Real.pi / 2 := by
  unfold dihXf
  have h := atn2_le_pi (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
    (-(deltaX4 x1 x2 x3 x4 x5 x6))
  linarith

/-- `dih_y ≤ 3π/2 < 2π`（HOL `dih_y` = `dih_x` at squared lengths，sphere.hl:159）。
覆盖 `azim_fan` 的 `CARD ≤ 1` 即 `2π` 分支。 -/
theorem dihY_le_three_halves_pi (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y2 y3 y4 y5 y6 ≤ 3 * Real.pi / 2 :=
  dihXf_le_three_halves_pi (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
    (y6 * y6)

/-- `dih_y ≤ 2π`（上件的弱形，直接喂 `azim_fan` 的 2π 分支）。 -/
theorem dihY_le_two_pi (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y2 y3 y4 y5 y6 ≤ 2 * Real.pi := by
  have h := dihY_le_three_halves_pi y1 y2 y3 y4 y5 y6
  have hp := Real.pi_pos
  linarith

/-- `dih_v ≤ π`（`dih_v = arcV 0 ...`，`arcV` 为 `arccos`；flyspeck.ml:2995）。 -/
theorem dihV_le_pi (a b c d : V3) : dihV a b c d ≤ Real.pi := by
  unfold dihV arcV
  dsimp only
  exact Real.arccos_le_pi _

/-! ## §3 `dih_y_le_azim_dart` (HOL lp_ineqs_proofs2-compiled.hl:210) -/

/-- HOL `dih_y_le_azim_dart`（`lp_ineqs_proofs2-compiled.hl:210`）：
`d ∈ dart1_of_fan` 上 `dih_y(y1..y6) ≤ azim_dart d`。

证明路线（与 HOL 同构，去掉 `azim_dart_eq_azim_fan` 折算）：
1. `ys_fan_eq` 把 y1..y6 化为 `dist 0 ·`/`dist · ·`；
2. `DIHV_EQ_DIH_Y_4PT_B` 给 `dihV 0 v w w' = dih_y(ys)`（`w' = σ_v w`；
   两条 `¬Collinear` 来自 `fan6` 对边 `{v,w}`、`{v,w'}`）；
3. `azim_fan` 分支：
   - `CARD > 1`：`azim = azim 0 v w w'`；`azim < π` 时 `azim_dihv_same`
     给 `azim = dihV`（等式收口）；`π ≤ azim` 时 `dihV ≤ π ≤ azim`；
   - 否则 `azim_dart = 2π`，由 `dih_y ≤ 3π/2 < 2π` 收口。 -/
theorem dihY_le_azimDart (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) :
    dihY (y1Fan d) (y2Fan d) (y3Fan V E d) (y4pFan V E d) (y5Fan V E d)
        (y6Fan d) ≤ azimDart V E d := by
  obtain ⟨v, w⟩ := d
  have hfan6 : fan6 0 V E := hfan.2.2.2.2.1
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := ys_eq hfan hd
  have hvw : v ≠ w := edge_ne_of_fan hfan hd
  have hwS : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan 0 V E v w hfan).mp hd
  set w' : V3 := sigmaFan 0 V E v w with hw'
  have hw'S : w' ∈ setOfEdge v V E := sigma_fan_in_setOfEdge hfan hwS
  have hwpair : {v, w'} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E v w' hfan).mpr hw'S
  have hnc1 : ¬ Collinear3 0 v w := by
    simpa [Collinear3] using hfan6 {v, w} hd
  have hnc2 : ¬ Collinear3 0 v w' := by
    simpa [Collinear3] using hfan6 {v, w'} hwpair
  -- `dih_y(ys) = dihV 0 v w w'`
  have hdist0 : ∀ x : V3, dist 0 x = ‖x‖ := fun x => by
    rw [dist_eq_norm, zero_sub, norm_neg]
  have hdihY : dihY (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w))
      (y4pFan V E (v, w)) (y5Fan V E (v, w)) (y6Fan (v, w))
      = dihV 0 v w w' := by
    rw [DIHV_EQ_DIH_Y_4PT_B 0 v w w' hnc1 hnc2, hy1, hy2, hy3, hy4, hy5, hy6]
    simp only [hdist0]
  -- `azim_dart` 的两个分支
  have hdart : azimDart V E (v, w) =
      if 1 < (setOfEdge v V E).ncard then azim 0 v w w' else 2 * Real.pi := by
    rw [azimDart, if_neg (show ¬ ((v, w).1 = (v, w).2) from hvw)]
    rfl
  rw [hdart]
  by_cases hcard : 1 < (setOfEdge v V E).ncard
  · rw [if_pos hcard]
    by_cases hpi : azim 0 v w w' < Real.pi
    · rw [azim_dihv_same hnc1 hnc2 hpi, hdihY]
    · calc dihY (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w))
            (y4pFan V E (v, w)) (y5Fan V E (v, w)) (y6Fan (v, w))
          = dihV 0 v w w' := hdihY
        _ ≤ Real.pi := dihV_le_pi 0 v w w'
        _ ≤ azim 0 v w w' := (not_lt.mp hpi)
  · rw [if_neg hcard]
    calc dihY (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w))
          (y4pFan V E (v, w)) (y5Fan V E (v, w)) (y6Fan (v, w))
        ≤ 2 * Real.pi := dihY_le_two_pi _ _ _ _ _ _


end Kepler.Text.LP.GeoCore.FanAzimKit
