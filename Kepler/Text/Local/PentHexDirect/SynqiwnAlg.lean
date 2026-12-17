/-
  Kepler.Text.Local.PentHexDirect.SynqiwnAlg

  Pure algebraic (nlinarith-only!) lemmas for the `Fin 5 → V3` variational engine:
  1. `SYNQIWN` (`deltaX4 < 0` when `d ≥ 3.01` and any two of `{y2, y3, e5, e6}` equal `2`),
     implying `π / 2 < dihY` (`> 90°`).
  2. Non-collinearity with origin (`upsX > 0`) for any pair of vertices connected
     by a 1-edge or 2-edge chain of edges `≤ 2.52`.
  3. Strict positivity `0 < dihY` whenever opposite diagonal `≥ 3.01`.

  Zero `sorry`, zero `native_decide`, zero imports from `LocalAuto*`.
-/
module

public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Local.PentHexDirect.PtolemyVpw

@[expose] public section

open Kepler.Geom Kepler.Text

namespace Kepler.Text.Local.PentHexDirect

/-! ## 1. Algebraic `SYNQIWN` (`deltaX4 < 0` ⟹ `π/2 < dihY`) -/

/-- Exact `atn2` positivity: when `0 ≤ x` and `0 < y`, `0 < atn2 x y`. -/
lemma atn2_pos_of_y_pos {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 < y) : 0 < atn2 x y := by
  unfold atn2
  split_ifs with h1
  · have hxpos : 0 < x := lt_of_le_of_lt (abs_nonneg y) h1
    exact Real.arctan_pos.mpr (div_pos hy hxpos)
  · have hlt : Real.arctan (x / y) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    linarith

/-- Exact `atn2` lower bound: whenever `0 < x`, `-π / 2 < atn2 x y`. -/
lemma neg_pi_div_two_lt_atn2 {x y : ℝ} (hx : 0 < x) : -(Real.pi / 2) < atn2 x y := by
  unfold atn2
  split_ifs with h1 h2 h3
  · exact Real.neg_pi_div_two_lt_arctan _
  · have hlt : Real.arctan (x / y) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hpi : 0 < Real.pi := Real.pi_pos
    linarith
  · have hneg : x / y < 0 := div_neg_of_pos_of_neg hx h3
    have hat : Real.arctan (x / y) < 0 := Real.arctan_lt_zero.mpr hneg
    linarith
  · have hpi : 0 < Real.pi := Real.pi_pos
    linarith

/-- Whenever `deltaX4 < 0`, we have `π / 2 < dihY`. -/
theorem dihY_gt_pi_div_two_of_deltaX4_neg {y1 y2 y3 y4 y5 y6 : ℝ}
    (hd4 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0) :
    Real.pi / 2 < dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf
  have hsq : 0 ≤ Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :=
    Real.sqrt_nonneg _
  have hpos := atn2_pos_of_y_pos hsq (neg_pos.mpr hd4)
  linarith

/-- `deltaX4` symmetry under swapping `(x2, x6) ↔ (x3, x5)`. -/
lemma deltaX4_sym (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x3 x2 x4 x6 x5 = deltaX4 x1 x2 x3 x4 x5 x6 := by
  unfold deltaX4; ring

/-- Key polynomial identity: `4 * x1 * deltaX + deltaX4^2 = upsX(x1,x2,x6) * upsX(x1,x3,x5)`. -/
lemma four_x1_deltaX_add_deltaX4_sq (x1 x2 x3 x4 x5 x6 : ℝ) :
    4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 =
      upsX x1 x2 x6 * upsX x1 x3 x5 := by
  unfold deltaX deltaX4 upsX; ring

/-- **SYNQIWN Case A**: `y2 = 2 ∧ y3 = 2`, `y4 ≥ 3.01` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y2_y3_eq2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : y2 = 2) (hy3 : y3 = 2)
    (hy4 : 3.01 ≤ y4)
    (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 2.52)
    (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  subst hy2; subst hy3
  unfold deltaX4
  set x1 := y1 * y1; set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1_lo : (4 : ℝ) ≤ x1 := by nlinarith
  have hx1_hi : x1 ≤ 6.3504 := by nlinarith
  have hx4_lo : (9.0601 : ℝ) ≤ x4 := by nlinarith
  have hx5_lo : (4 : ℝ) ≤ x5 := by nlinarith
  have hx5_hi : x5 ≤ 6.3504 := by nlinarith
  have hx6_lo : (4 : ℝ) ≤ x6 := by nlinarith
  have hx6_hi : x6 ≤ 6.3504 := by nlinarith
  have h1 : -((2 : ℝ) * 2) * (2 * 2) - x1 * x4 + 2 * 2 * x5 + 2 * 2 * x6 - x5 * x6 +
      x1 * (-x1 + 2 * 2 + 2 * 2 - x4 + x5 + x6)
      ≤ -16 - x1 ^ 2 - 10.1202 * x1 + (4 + x1) * (x5 + x6) - x5 * x6 := by
    nlinarith
  have h2 : (4 + x1) * (x5 + x6) - x5 * x6 ≤ (4 + x1) * (6.3504 + 6.3504) - 6.3504 * 6.3504 := by
    have ha : (4 + x1 - x6) * (6.3504 - x5) ≥ 0 := by nlinarith
    have hb : (4 + x1 - 6.3504) * (6.3504 - x6) ≥ 0 := by nlinarith
    nlinarith
  nlinarith

/-- **SYNQIWN Case B**: `y2 = 2 ∧ y5 = 2`, `y4 ≥ 3.01` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y2_y5_eq2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : y2 = 2)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4)
    (hy5 : y5 = 2)
    (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  subst hy2; subst hy5
  unfold deltaX4
  set x1 := y1 * y1; set x3 := y3 * y3; set x4 := y4 * y4; set x6 := y6 * y6
  have hx1_lo : (4 : ℝ) ≤ x1 := by nlinarith
  have hx1_hi : x1 ≤ 6.3504 := by nlinarith
  have hx3_lo : (4 : ℝ) ≤ x3 := by nlinarith
  have hx3_hi : x3 ≤ 6.3504 := by nlinarith
  have hx4_lo : (9.0601 : ℝ) ≤ x4 := by nlinarith
  have hx6_lo : (4 : ℝ) ≤ x6 := by nlinarith
  have hx6_hi : x6 ≤ 6.3504 := by nlinarith
  have h1 : -(2 * 2) * x3 - x1 * x4 + 2 * 2 * (2 * 2) + x3 * x6 - 2 * 2 * x6 +
      x1 * (-x1 + 2 * 2 + x3 - x4 + 2 * 2 + x6)
      ≤ 16 - x1 ^ 2 - 10.1202 * x1 + x1 * (x3 + x6) + x3 * x6 - 4 * x3 - 4 * x6 := by
    nlinarith
  have h2 : x1 * (x3 + x6) + x3 * x6 - 4 * x3 - 4 * x6
      ≤ x1 * (6.3504 + 6.3504) + 6.3504 * 6.3504 - 4 * 6.3504 - 4 * 6.3504 := by
    have ha : (x1 + x6 - 4) * (6.3504 - x3) ≥ 0 := by nlinarith
    have hb : (x1 + 6.3504 - 4) * (6.3504 - x6) ≥ 0 := by nlinarith
    nlinarith
  have h3 : -x1 ^ 2 + 2.5806 * x1 + 5.52438016 < 0 := by
    have : (x1 - 4) * (x1 + 1.4194) ≥ 0 := by nlinarith
    nlinarith
  linarith

/-- **SYNQIWN Case C**: `y3 = 2 ∧ y6 = 2`, `y4 ≥ 3.01` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y3_y6_eq2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : y3 = 2) (hy4 : 3.01 ≤ y4)
    (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 2.52)
    (hy6 : y6 = 2) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  rw [← deltaX4_sym]
  exact deltaX4_neg_of_y2_y5_eq2 hy1 hy1' hy3 hy2 hy2' hy4 hy6 hy5 hy5'

/-- **SYNQIWN Case D**: `y3 = 2 ∧ y5 = 2`, `y4 ≥ 3.01` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y3_y5_eq2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : y3 = 2) (hy4 : 3.01 ≤ y4)
    (hy5 : y5 = 2)
    (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  subst hy3; subst hy5
  unfold deltaX4
  set x1 := y1 * y1; set x2 := y2 * y2; set x4 := y4 * y4; set x6 := y6 * y6
  have hx1_lo : (4 : ℝ) ≤ x1 := by nlinarith
  have hx1_hi : x1 ≤ 6.3504 := by nlinarith
  have hx2_lo : (4 : ℝ) ≤ x2 := by nlinarith
  have hx2_hi : x2 ≤ 6.3504 := by nlinarith
  have hx4_lo : (9.0601 : ℝ) ≤ x4 := by nlinarith
  have hx6_lo : (4 : ℝ) ≤ x6 := by nlinarith
  have hx6_hi : x6 ≤ 6.3504 := by nlinarith
  have h1 : -x2 * (2 * 2) - x1 * x4 + x2 * (2 * 2) + 2 * 2 * x6 - 2 * 2 * x6 +
      x1 * (-x1 + x2 + 2 * 2 - x4 + 2 * 2 + x6)
      ≤ x1 * (-x1 + x2 + 8 - 18.1202 + x6) := by
    nlinarith
  have h2 : -x1 + x2 + 8 - 18.1202 + x6 < 0 := by linarith
  nlinarith

/-- **SYNQIWN Case E**: `y2 = 2 ∧ y6 = 2`, `y4 ≥ 3.01` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y2_y6_eq2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : y2 = 2)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4)
    (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 2.52)
    (hy6 : y6 = 2) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  rw [← deltaX4_sym]
  exact deltaX4_neg_of_y3_y5_eq2 hy1 hy1' hy3 hy3' hy2 hy4 hy6 hy5 hy5'

/-- **SYNQIWN Case F**: `y5 = 2 ∧ y6 = 2`, `y4 ≥ 3.01` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y5_y6_eq2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4)
    (hy5 : y5 = 2) (hy6 : y6 = 2) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  subst hy5; subst hy6
  unfold deltaX4
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x4 := y4 * y4
  have hx1_lo : (4 : ℝ) ≤ x1 := by nlinarith
  have hx1_hi : x1 ≤ 6.3504 := by nlinarith
  have hx2_lo : (4 : ℝ) ≤ x2 := by nlinarith
  have hx2_hi : x2 ≤ 6.3504 := by nlinarith
  have hx3_lo : (4 : ℝ) ≤ x3 := by nlinarith
  have hx3_hi : x3 ≤ 6.3504 := by nlinarith
  have hx4_lo : (9.0601 : ℝ) ≤ x4 := by nlinarith
  have hsq : -(x2 - 4) * (x3 - 4) ≤ 0 := by nlinarith
  have hlin : -x1 + x2 + x3 - 2 * x4 + 8 < 0 := by linarith
  nlinarith

/-! ## 2. Non-Collinearity with Origin (`upsX > 0`) for 1-edge and 2-edge chains -/

/-- Dot product identity in `V3`: `2 * (u ⬝ᵥ v) = ‖u‖^2 + ‖v‖^2 - dist u v ^ 2`. -/
lemma two_dot_eq_norm_sq_sub_dist_sq (u v : V3) :
    2 * ((u : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ)) = ‖u‖ ^ 2 + ‖v‖ ^ 2 - dist u v ^ 2 := by
  rw [norm_sq_v3, norm_sq_v3, dist_sq_v3]
  simp only [dotProduct, Fin.sum_univ_three]
  ring

/-- `upsX (‖u‖^2) (‖v‖^2) (dist u v ^ 2) = 4 * (‖u‖^2 * ‖v‖^2 - (u ⬝ᵥ v)^2)`. -/
lemma upsX_eq_four_gram (u v : V3) :
    upsX (‖u‖ ^ 2) (‖v‖ ^ 2) (dist u v ^ 2) =
      4 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ((u : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ)) ^ 2) := by
  have hd := two_dot_eq_norm_sq_sub_dist_sq u v
  unfold upsX
  nlinarith

/-- Any edge in `[2, 2.52]` with norms `≥ 2` has strictly positive dot product `≥ 0.82`. -/
lemma dot_pos_of_edge {u v : V3}
    (hu : 2 ≤ ‖u‖) (hv : 2 ≤ ‖v‖) (he : dist u v ≤ 2.52) :
    0.82 ≤ (u : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) := by
  have hd := two_dot_eq_norm_sq_sub_dist_sq u v
  have h1 : (4 : ℝ) ≤ ‖u‖ ^ 2 := by nlinarith
  have h2 : (4 : ℝ) ≤ ‖v‖ ^ 2 := by nlinarith
  have h3 : dist u v ^ 2 ≤ 6.3504 := by nlinarith [dist_nonneg (x := u) (y := v)]
  linarith

/-- `u` and `w` connected by a 2-edge chain `(u, v, w)` (edges `≤ 2.52`, norms `∈ [2, 2.52]`,
`2 ≤ dist u w`) are NEVER collinear with `0` (`upsX > 0`)! -/
theorem upsX_pos_of_two_step {u v w : V3}
    (hu : 2 ≤ ‖u‖) (hu' : ‖u‖ ≤ 2.52)
    (hv : 2 ≤ ‖v‖) (_hv' : ‖v‖ ≤ 2.52)
    (hw : 2 ≤ ‖w‖) (hw' : ‖w‖ ≤ 2.52)
    (huv : dist u v ≤ 2.52) (hvw : dist v w ≤ 2.52)
    (huw : 2 ≤ dist u w) :
    0 < upsX (‖u‖ ^ 2) (‖w‖ ^ 2) (dist u w ^ 2) := by
  rw [upsX_eq_four_gram]
  set uw : ℝ := (u : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ)
  have hdot : uw = u.ofLp 0 * w.ofLp 0 + u.ofLp 1 * w.ofLp 1 + u.ofLp 2 * w.ofLp 2 := by
    simp [uw, dotProduct, Fin.sum_univ_three]
  have hsu := norm_sq_v3 u
  have hsw := norm_sq_v3 w
  -- Cauchy-Schwarz in V3 via Lagrange's identity
  have hcs : uw ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
    have hlag : ‖u‖ ^ 2 * ‖w‖ ^ 2 - uw ^ 2 =
        (u.ofLp 0 * w.ofLp 1 - u.ofLp 1 * w.ofLp 0) ^ 2 +
        (u.ofLp 0 * w.ofLp 2 - u.ofLp 2 * w.ofLp 0) ^ 2 +
        (u.ofLp 1 * w.ofLp 2 - u.ofLp 2 * w.ofLp 1) ^ 2 := by
      rw [hsu, hsw, hdot]; ring
    nlinarith [sq_nonneg (u.ofLp 0 * w.ofLp 1 - u.ofLp 1 * w.ofLp 0),
               sq_nonneg (u.ofLp 0 * w.ofLp 2 - u.ofLp 2 * w.ofLp 0),
               sq_nonneg (u.ofLp 1 * w.ofLp 2 - u.ofLp 2 * w.ofLp 1)]
  rcases lt_or_eq_of_le hcs with hlt | heq
  · linarith
  · exfalso
    have hpm : uw = ‖u‖ * ‖w‖ ∨ uw = -(‖u‖ * ‖w‖) := by
      have : (uw - ‖u‖ * ‖w‖) * (uw + ‖u‖ * ‖w‖) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hpm with hpos | hneg
    · have hd := two_dot_eq_norm_sq_sub_dist_sq u w
      change 2 * uw = _ at hd
      nlinarith
    · have hsum0 : ‖‖w‖ • u + ‖u‖ • w‖ ^ 2 = 0 := by
        rw [norm_sq_v3]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hexp :
            (‖w‖ * u.ofLp 0 + ‖u‖ * w.ofLp 0) ^ 2 +
            (‖w‖ * u.ofLp 1 + ‖u‖ * w.ofLp 1) ^ 2 +
            (‖w‖ * u.ofLp 2 + ‖u‖ * w.ofLp 2) ^ 2 =
            ‖w‖ ^ 2 * ‖u‖ ^ 2 + ‖u‖ ^ 2 * ‖w‖ ^ 2 + 2 * ‖u‖ * ‖w‖ * uw := by
          linear_combination -(‖w‖ ^ 2 * hsu) - ‖u‖ ^ 2 * hsw - 2 * ‖u‖ * ‖w‖ * hdot
        rw [hexp, hneg]; ring
      have hvec0 : ‖w‖ • u + ‖u‖ • w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsum0)
      have hdotv : ((‖w‖ • u + ‖u‖ • w : V3) : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) = 0 := by
        rw [hvec0]; simp
      have hdot_exp : ((‖w‖ • u + ‖u‖ • w : V3) : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) =
          ‖w‖ * ((u : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ)) +
          ‖u‖ * ((w : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ)) := by
        simp only [dotProduct, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have huv_pos : 0.82 ≤ (u : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) := dot_pos_of_edge hu hv huv
      have hvw_pos : 0.82 ≤ (w : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) := by
        have := dot_pos_of_edge hv hw hvw
        simpa [dotProduct_comm] using this
      nlinarith

/-- Non-collinearity for a 1-edge pair `(u, w)` with `2 ≤ dist u w ≤ 2.52`. -/
theorem upsX_pos_of_edge {u w : V3}
    (hu : 2 ≤ ‖u‖) (hu' : ‖u‖ ≤ 2.52)
    (hw : 2 ≤ ‖w‖) (hw' : ‖w‖ ≤ 2.52)
    (he_lo : 2 ≤ dist u w) (he_hi : dist u w ≤ 2.52) :
    0 < upsX (‖u‖ ^ 2) (‖w‖ ^ 2) (dist u w ^ 2) := by
  rw [upsX_eq_four_gram]
  have hd := two_dot_eq_norm_sq_sub_dist_sq u w
  have hpos : 0.82 ≤ (u : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ) := dot_pos_of_edge hu hw he_hi
  have hlt : (u : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ) < ‖u‖ * ‖w‖ := by
    have : (‖u‖ - ‖w‖) ^ 2 ≤ (0.52 : ℝ) ^ 2 := by nlinarith
    nlinarith
  nlinarith

/-! ## 3. Strict positivity of `dihY` when `y4 ≥ 3.01` -/

/-- Upper bound `deltaX4 ≤ 14` on `y1,y2,y3,y5,y6 ∈ [2, 2.52]`, `y4 ≥ 3.01`. -/
lemma deltaX4_le_14_of_diag_ge_301 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4)
    (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 2.52)
    (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ≤ 14 := by
  unfold deltaX4
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1_lo : (4 : ℝ) ≤ x1 := by nlinarith
  have hx1_hi : x1 ≤ 6.3504 := by nlinarith
  have hx2_lo : (4 : ℝ) ≤ x2 := by nlinarith
  have hx2_hi : x2 ≤ 6.3504 := by nlinarith
  have hx3_lo : (4 : ℝ) ≤ x3 := by nlinarith
  have hx3_hi : x3 ≤ 6.3504 := by nlinarith
  have hx4_lo : (9.0601 : ℝ) ≤ x4 := by nlinarith
  have hx5_lo : (4 : ℝ) ≤ x5 := by nlinarith
  have hx5_hi : x5 ≤ 6.3504 := by nlinarith
  have hx6_lo : (4 : ℝ) ≤ x6 := by nlinarith
  have hx6_hi : x6 ≤ 6.3504 := by nlinarith
  have h1 : -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 +
      x1 * (-x1 + x2 + x3 - x4 + x5 + x6)
      ≤ -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 +
        x1 * (-x1 + x2 + x3 - 18.1202 + x5 + x6) := by nlinarith
  have h2 : x2 * x5 + x3 * x6 - x5 * x6 + x1 * (x5 + x6)
      ≤ x2 * 6.3504 + x3 * 6.3504 - 6.3504 * 6.3504 + x1 * (6.3504 + 6.3504) := by
    have ha : (x1 + x2 - x6) * (6.3504 - x5) ≥ 0 := by nlinarith
    have hb : (x1 + x3 - 6.3504) * (6.3504 - x6) ≥ 0 := by nlinarith
    nlinarith
  have h3 : -x2 * x3 + (x1 + 6.3504) * (x2 + x3)
      ≤ -6.3504 * 6.3504 + (x1 + 6.3504) * (6.3504 + 6.3504) := by
    have ha : (x1 + 6.3504 - x3) * (6.3504 - x2) ≥ 0 := by nlinarith
    have hb : x1 * (6.3504 - x3) ≥ 0 := by nlinarith
    nlinarith
  nlinarith

/-- Lower bound `48 ≤ upsX` on `y1, y2, y6 ∈ [2, 2.52]` (sharp at regular `[2,2,2]`). -/
lemma upsX_ge_48_of_box {y1 y2 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 2.52) :
    48 ≤ upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
  unfold upsX
  set x1 := y1 * y1; set x2 := y2 * y2; set x6 := y6 * y6
  have hx1_lo : (4 : ℝ) ≤ x1 := by nlinarith
  have hx1_hi : x1 ≤ 6.3504 := by nlinarith
  have hx2_lo : (4 : ℝ) ≤ x2 := by nlinarith
  have hx2_hi : x2 ≤ 6.3504 := by nlinarith
  have hx6_lo : (4 : ℝ) ≤ x6 := by nlinarith
  have hx6_hi : x6 ≤ 6.3504 := by nlinarith
  have hc1 : -(x1 * x1) ≥ -10.3504 * x1 + 25.4016 := by nlinarith
  have hc2 : -(x2 * x2) ≥ -10.3504 * x2 + 25.4016 := by nlinarith
  have hc6 : -(x6 * x6) ≥ -10.3504 * x6 + 25.4016 := by nlinarith
  have ha : (x1 - 4) * (x2 - 4) ≥ 0 := by nlinarith
  have hb : (x1 - 4) * (x6 - 4) ≥ 0 := by nlinarith
  have hc : (x2 - 4) * (x6 - 4) ≥ 0 := by nlinarith
  linarith

/-- **Strict positivity of `dihY`**: whenever `y1,y2,y3,y5,y6 ∈ [2, 2.52]` and `y4 ≥ 3.01`
(with `0 ≤ deltaY`), we strictly have `0 < dihY y1 y2 y3 y4 y5 y6`. -/
theorem dihY_pos_of_diag_ge_301 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4)
    (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 2.52)
    (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 2.52) :
    0 < dihY y1 y2 y3 y4 y5 y6 := by
  by_cases hd4 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0
  · have hpi := dihY_gt_pi_div_two_of_deltaX4_neg hd4
    linarith [Real.pi_pos]
  · have hd4' : 0 ≤ deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
      le_of_not_gt hd4
    have hd4_le : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ≤ 14 :=
      deltaX4_le_14_of_diag_ge_301 hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 hy5' hy6 hy6'
    have hu1 : 48 ≤ upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
      upsX_ge_48_of_box hy1 hy1' hy2 hy2' hy6 hy6'
    have hu2 : 48 ≤ upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
      upsX_ge_48_of_box hy1 hy1' hy3 hy3' hy5 hy5'
    have hid := four_x1_deltaX_add_deltaX4_sq (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    have h4xd_pos : 0 < 4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      nlinarith
    have hsq_pos : 0 < Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :=
      Real.sqrt_pos.mpr h4xd_pos
    unfold dihY dihXf
    linarith [neg_pi_div_two_lt_atn2 (y := -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) hsq_pos]


/-! ## 4. Extensions for `Poly5M2` (prolonged edge `≤ 3.01`) & `5T1` `deltaY ≥ 20` -/

/-- **SYNQIWN Case A (Prolonged edge)**: `y2 = 2 ∧ y3 = 2`, `y4 ≥ 3.01`, `y5 ∈ [2, 3.01]`,
`y6 ∈ [2, 2.52]` ⟹ `deltaX4 < 0`. -/
theorem deltaX4_neg_of_y2_y3_eq2_pro {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : y2 = 2) (hy3 : y3 = 2)
    (hy4 : 3.01 ≤ y4)
    (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 3.01)
    (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  subst hy2; subst hy3
  unfold deltaX4
  set x1 := y1 * y1; set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1_lo : (4 : ℝ) ≤ x1 := by nlinarith
  have hx1_hi : x1 ≤ 6.3504 := by nlinarith
  have hx4_lo : (9.0601 : ℝ) ≤ x4 := by nlinarith
  have hx5_lo : (4 : ℝ) ≤ x5 := by nlinarith
  have hx5_hi : x5 ≤ 9.0601 := by nlinarith
  have hx6_lo : (4 : ℝ) ≤ x6 := by nlinarith
  have hx6_hi : x6 ≤ 6.3504 := by nlinarith
  have h1 : -((2 : ℝ) * 2) * (2 * 2) - x1 * x4 + 2 * 2 * x5 + 2 * 2 * x6 - x5 * x6 +
      x1 * (-x1 + 2 * 2 + 2 * 2 - x4 + x5 + x6)
      ≤ -16 - x1 ^ 2 - 10.1202 * x1 + (4 + x1) * (x5 + x6) - x5 * x6 := by
    nlinarith
  have h2 : (4 + x1) * (x5 + x6) - x5 * x6 ≤ (4 + x1) * (9.0601 + x6) - 9.0601 * x6 := by
    have ha : (4 + x1 - x6) * (9.0601 - x5) ≥ 0 := by nlinarith
    nlinarith
  by_cases hx1c : x1 ≤ 5.0601
  · have h3 : (4 + x1 - 9.0601) * (x6 - 4) ≤ 0 := by nlinarith
    nlinarith
  · have h3 : (4 + x1 - 9.0601) * (6.3504 - x6) ≥ 0 := by nlinarith
    nlinarith

/-- Symmetric prolonged-edge Case A (`y5 ∈ [2, 2.52], y6 ∈ [2, 3.01]`). -/
theorem deltaX4_neg_of_y2_y3_eq2_pro_sym {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : y2 = 2) (hy3 : y3 = 2)
    (hy4 : 3.01 ≤ y4)
    (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 2.52)
    (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 3.01) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0 := by
  rw [← deltaX4_sym]
  exact deltaX4_neg_of_y2_y3_eq2_pro hy1 hy1' hy3 hy2 hy4 hy6 hy6' hy5 hy5'

/-- `upsX > 0` for a triangle with two norms `∈ [2, 2.52]` and one edge `∈ [2, 3.01]`. -/
lemma upsX_pos_of_edge_301 {a b c : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hc1 : 2 ≤ c) (hc2 : c ≤ 3.01) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by unfold upsX; ring
  rw [hfac]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < a + b - c := by linarith
  have h3 : 0 < a - b + c := by linarith
  have h4 : 0 < -a + b + c := by linarith
  positivity

/-- Exact polynomial lower bound `x - x^3/3 + x^5/5 - x^7/7 ≤ arctan x` for `0 ≤ x`. -/
lemma arctan_ge_poly7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ Real.arctan x := by
  let g : ℝ → ℝ := fun t => Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t ^ 8 / (1 + t ^ 2)) t := fun t => by
    have h1 := Real.hasDerivAt_arctan t
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7)
        (1 - t ^ 2 + t ^ 4 - t ^ 6) t := by
      have hp1 := hasDerivAt_id t
      have hp3 := (hasDerivAt_pow 3 t).div_const 3
      have hp5 := (hasDerivAt_pow 5 t).div_const 5
      have hp7 := (hasDerivAt_pow 7 t).div_const 7
      exact (((hp1.sub hp3).add hp5).sub hp7).congr_deriv (by ring)
    refine (h1.sub h2).congr_deriv ?_
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      positivity
  have h0 : g 0 = 0 := by simp [g]
  have hle := hmono Set.self_mem_Ici hx hx
  rw [h0] at hle
  dsimp only [g] at hle
  linarith

/-- Lower bound on `dihY` from a positive lower bound `r` on `-deltaX4 / sqrt(4 * x1 * deltaX)`. -/
lemma dihY_ge_pi_div_two_add_arctan_of_ratio {y1 y2 y3 y4 y5 y6 r : ℝ}
    (hy1 : 0 < y1) (_hr : 0 < r)
    (hΔ : 0 ≤ deltaY y1 y2 y3 y4 y5 y6)
    (hd4 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0)
    (hsq : r ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ≤
      (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) ^ 2) :
    Real.pi / 2 + Real.arctan r ≤ dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf
  set x1 := y1 * y1
  set Δ := deltaX x1 (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  set d4 := deltaX4 x1 (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  have hΔ' : 0 ≤ Δ := hΔ
  rcases eq_or_lt_of_le hΔ' with hΔ0 | hΔpos
  · have hzero : Real.sqrt (4 * x1 * Δ) = 0 := by rw [← hΔ0]; simp
    rw [hzero]
    unfold atn2
    have hneg_pos : 0 < -d4 := neg_pos.mpr hd4
    have hnot : ¬ |-d4| < (0 : ℝ) := not_lt.mpr (abs_nonneg _)
    simp only [hnot, ↓reduceIte, hneg_pos, zero_div, Real.arctan_zero, sub_zero]
    linarith [Real.arctan_lt_pi_div_two r]
  · have hspos : 0 < Real.sqrt (4 * x1 * Δ) := Real.sqrt_pos.mpr (by positivity)
    have hatn : atn2 (Real.sqrt (4 * x1 * Δ)) (-d4) = Real.arctan (-d4 / Real.sqrt (4 * x1 * Δ)) := by
      unfold atn2
      split_ifs with h1 h2 h3
      · rfl
      · have hq : 0 < -d4 / Real.sqrt (4 * x1 * Δ) := div_pos h2 hspos
        have hi := Real.arctan_inv_of_pos hq
        rw [inv_div] at hi; linarith
      · linarith
      · linarith
    rw [hatn]
    have hrat : r ≤ -d4 / Real.sqrt (4 * x1 * Δ) := by
      rw [le_div_iff₀ hspos]
      have hss : (r * Real.sqrt (4 * x1 * Δ)) ^ 2 ≤ (-d4) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), neg_sq]
        exact hsq
      nlinarith
    linarith [Real.arctan_le_arctan_iff.mpr hrat]

/-- Upper bound on `dihY` from a positive lower bound `r` on `deltaX4 / sqrt(4 * x1 * deltaX)`. -/
lemma dihY_le_pi_div_two_sub_arctan_of_ratio {y1 y2 y3 y4 y5 y6 r : ℝ}
    (hy1 : 0 < y1) (_hr : 0 < r)
    (hΔ : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hd4 : 0 < deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hsq : r ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ≤
      (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) ^ 2) :
    dihY y1 y2 y3 y4 y5 y6 ≤ Real.pi / 2 - Real.arctan r := by
  unfold dihY dihXf
  set x1 := y1 * y1
  set Δ := deltaX x1 (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  set d4 := deltaX4 x1 (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  have hx1 : 0 < x1 := by positivity
  have hΔ' : 0 < Δ := hΔ
  have hspos : 0 < Real.sqrt (4 * x1 * Δ) := Real.sqrt_pos.mpr (by positivity)
  have hatn : atn2 (Real.sqrt (4 * x1 * Δ)) (-d4) = Real.arctan (-d4 / Real.sqrt (4 * x1 * Δ)) := by
    unfold atn2
    split_ifs with h1 h2 h3
    · rfl
    · linarith
    · have hq : -d4 / Real.sqrt (4 * x1 * Δ) < 0 := div_neg_of_neg_of_pos h3 hspos
      have hi := Real.arctan_inv_of_neg hq
      rw [inv_div] at hi; linarith
    · linarith
  rw [hatn]
  have hrat : r ≤ d4 / Real.sqrt (4 * x1 * Δ) := by
    rw [le_div_iff₀ hspos]
    have hss : (r * Real.sqrt (4 * x1 * Δ)) ^ 2 ≤ d4 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hsq
    nlinarith
  have hneg : -d4 / Real.sqrt (4 * x1 * Δ) ≤ -r := by rw [neg_div]; linarith
  have ha := Real.arctan_le_arctan_iff.mpr hneg
  rw [Real.arctan_neg] at ha
  linarith

private lemma arctan_03335_lt_0322 : Real.arctan 0.3335 < 0.322 := by
  let g : ℝ → ℝ := fun t => (t - t ^ 3 / 3 + t ^ 5 / 5) - Real.arctan t
  have hdg : ∀ t : ℝ, HasDerivAt g (t ^ 6 / (1 + t ^ 2)) t := fun t => by
    have hp : HasDerivAt (fun s : ℝ => s - s ^ 3 / 3 + s ^ 5 / 5) (1 - t ^ 2 + t ^ 4) t := by
      exact (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5)).congr_deriv (by ring)
    refine (hp.sub (Real.hasDerivAt_arctan t)).congr_deriv ?_
    have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t => (hdg t).continuousAt).continuousOn
      (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hdg t).deriv]; positivity)
  have hle := hmono Set.self_mem_Ici (by norm_num : (0 : ℝ) ≤ 0.3335) (by norm_num)
  have h0 : g 0 = 0 := by simp [g]
  rw [h0] at hle; dsimp only [g] at hle; norm_num at hle; linarith

private lemma upsX_ear_u1 {y0 y1 : ℝ}
    (hy0 : 2.25 ≤ y0) (hy0' : y0 ≤ 2.52) (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.32) :
    55.37 + 30 * (y1 - 2) ≤ upsX (y1 * y1) (y0 * y0) (2 * 2) := by
  have hstep : upsX (y1 * y1) (2.25 * 2.25) (2 * 2) ≤ upsX (y1 * y1) (y0 * y0) (2 * 2) := by
    have hid : upsX (y1 * y1) (y0 * y0) (2 * 2) - upsX (y1 * y1) (2.25 * 2.25) (2 * 2) =
        (y0 * y0 - 2.25 * 2.25) * (2 * (y1 * y1 + 4) - (y0 * y0 + 2.25 * 2.25)) := by
      unfold upsX; ring
    have h1 : 0 ≤ y0 * y0 - 2.25 * 2.25 := by nlinarith only [hy0]
    have h2 : 0 ≤ 2 * (y1 * y1 + 4) - (y0 * y0 + 2.25 * 2.25) := by nlinarith only [hy1, hy0, hy0']
    nlinarith only [hid, h1, h2]
  have hbase : 55.37 + 30 * (y1 - 2) ≤ upsX (y1 * y1) (2.25 * 2.25) (2 * 2) := by
    unfold upsX
    set x := y1 * y1
    have hx1 : (4 : ℝ) ≤ x := by nlinarith only [hy1]
    have hx2 : x ≤ 5.3824 := by nlinarith only [hy1, hy1']
    have hlin : 4 * (y1 - 2) ≤ x - 4 := by nlinarith only [hy1]
    have hq : 0 ≤ (x - 4) * (5.3824 - x) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hx1, hx2, hlin, hq]
  linarith

private lemma upsX_ear_u2 {y1 y2 d : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.32) (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.32)
    (hd1 : 3.01 ≤ d) (hd2 : d ≤ 3.237) :
    57.858 + 70 * (y1 - 2) ≤ upsX (y1 * y1) (y2 * y2) (d * d) := by
  have hstep : upsX (y1 * y1) (2 * 2) (d * d) ≤ upsX (y1 * y1) (y2 * y2) (d * d) := by
    have hid : upsX (y1 * y1) (y2 * y2) (d * d) - upsX (y1 * y1) (2 * 2) (d * d) =
        (y2 * y2 - 4) * (2 * (y1 * y1 + d * d) - (y2 * y2 + 4)) := by
      unfold upsX; ring
    have h1 : 0 ≤ y2 * y2 - 4 := by nlinarith only [hy2]
    have h2 : 0 ≤ 2 * (y1 * y1 + d * d) - (y2 * y2 + 4) := by nlinarith only [hy1, hd1, hy2, hy2']
    nlinarith only [hid, h1, h2]
  have hdd1 : 3.01 ^ 2 ≤ d * d := by nlinarith only [hd1]
  have hdd2 : d * d ≤ 3.237 ^ 2 := by nlinarith only [hd1, hd2]
  have hconc : min (upsX (y1 * y1) (2 * 2) (3.01 * 3.01))
                   (upsX (y1 * y1) (2 * 2) (3.237 * 3.237)) ≤
      upsX (y1 * y1) (2 * 2) (d * d) := by
    have hid : (3.237 ^ 2 - 3.01 ^ 2) * upsX (y1 * y1) (2 * 2) (d * d) =
        (3.237 ^ 2 - d * d) * upsX (y1 * y1) (2 * 2) (3.01 * 3.01) +
        (d * d - 3.01 ^ 2) * upsX (y1 * y1) (2 * 2) (3.237 * 3.237) +
        (3.237 ^ 2 - 3.01 ^ 2) * (3.237 ^ 2 - d * d) * (d * d - 3.01 ^ 2) := by
      unfold upsX; ring
    have hq : 0 ≤ (3.237 ^ 2 - 3.01 ^ 2) * (3.237 ^ 2 - d * d) * (d * d - 3.01 ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have hm1 := min_le_left (upsX (y1 * y1) (2 * 2) (3.01 * 3.01)) (upsX (y1 * y1) (2 * 2) (3.237 * 3.237))
    have hm2 := min_le_right (upsX (y1 * y1) (2 * 2) (3.01 * 3.01)) (upsX (y1 * y1) (2 * 2) (3.237 * 3.237))
    have hc1 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 3.237 ^ 2 - d * d by linarith)
    have hc2 := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ d * d - 3.01 ^ 2 by linarith)
    linarith
  have he1 : 57.858 + 70 * (y1 - 2) ≤ upsX (y1 * y1) (2 * 2) (3.01 * 3.01) := by
    unfold upsX
    set x := y1 * y1
    have hx1 : (4 : ℝ) ≤ x := by nlinarith only [hy1]
    have hx2 : x ≤ 5.3824 := by nlinarith only [hy1, hy1']
    have hlin : 4 * (y1 - 2) ≤ x - 4 := by nlinarith only [hy1]
    have hq : 0 ≤ (x - 4) * (5.3824 - x) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hx1, hx2, hlin, hq]
  have he2 : 57.858 + 70 * (y1 - 2) ≤ upsX (y1 * y1) (2 * 2) (3.237 * 3.237) := by
    unfold upsX
    set x := y1 * y1
    have hx1 : (4 : ℝ) ≤ x := by nlinarith only [hy1]
    have hx2 : x ≤ 5.3824 := by nlinarith only [hy1, hy1']
    have hlin : 4 * (y1 - 2) ≤ x - 4 := by nlinarith only [hy1]
    have hq : 0 ≤ (x - 4) * (5.3824 - x) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hx1, hx2, hlin, hq]
  exact le_trans (le_trans (le_min he1 he2) hconc) hstep

/-- Pure algebraic `5T1` ear volume bound: for an ear `(y0, y1, y2, d, 2, 2)` with
`y0 ∈ [2.25, 2.52]`, `y1, y2 ∈ [2, 2.32]`, `d ∈ [3.01, 3.237]`, `0 ≤ deltaY`,
if `0.322 ≤ dihY y1 y0 y2 2 d 2` (the dihedral angle at vertex `v_0`), then `20 ≤ deltaY`. -/
theorem deltaY_ge_20_of_dih2_ge_0322 {y0 y1 y2 d : ℝ}
    (hy0 : 2.25 ≤ y0) (hy0' : y0 ≤ 2.52)
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.32)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.32)
    (hd1 : 3.01 ≤ d) (hd2 : d ≤ 3.237)
    (hΔ : 0 ≤ deltaY y0 y1 y2 d 2 2)
    (hdih : 0.322 ≤ dihY y1 y0 y2 2 d 2) :
    20 ≤ deltaY y0 y1 y2 d 2 2 := by
  have hΔeq : deltaY y1 y0 y2 2 d 2 = deltaY y0 y1 y2 d 2 2 := by unfold deltaY deltaX; ring
  have hΔ' : 0 ≤ deltaY y1 y0 y2 2 d 2 := by rw [hΔeq]; exact hΔ
  have hu1 := upsX_ear_u1 hy0 hy0' hy1 hy1'
  have hu2 := upsX_ear_u2 hy1 hy1' hy2 hy2' hd1 hd2
  have hd4_pos : 0 < deltaX4 (y1 * y1) (y0 * y0) (y2 * y2) (2 * 2) (d * d) (2 * 2) := by
    unfold deltaX4
    set x1 := y1 * y1; set x0 := y0 * y0; set x2 := y2 * y2; set xd := d * d
    have hx1a : (4 : ℝ) ≤ x1 := by nlinarith only [hy1]
    have hx1b : x1 ≤ 5.3824 := by nlinarith only [hy1, hy1']
    have hx0a : (5.0625 : ℝ) ≤ x0 := by nlinarith only [hy0]
    have hx0b : x0 ≤ 6.3504 := by nlinarith only [hy0, hy0']
    have hx2a : (4 : ℝ) ≤ x2 := by nlinarith only [hy2]
    have hx2b : x2 ≤ 5.3824 := by nlinarith only [hy2, hy2']
    have hxda : (9.0601 : ℝ) ≤ xd := by nlinarith only [hd1]
    have hxdb : xd ≤ 10.478169 := by nlinarith only [hd1, hd2]
    have h1 : 0 ≤ (x1 + x2 - 4) * (xd - 9.0601) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (x1 + 9.0601 - x0) * (x2 - 4) := mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (x1 - 4) * (5.3824 - x1) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hx1a, hx1b, hx0a, hx0b, hx2a, hx2b, hxda, hxdb, h1, h2, h3]
  have hΔpos : 0 < deltaY y1 y0 y2 2 d 2 := by
    by_contra hle
    have h0 : deltaY y1 y0 y2 2 d 2 = 0 := le_antisymm (not_lt.mp hle) hΔ'
    have hdih0 : dihY y1 y0 y2 2 d 2 = 0 := by
      unfold dihY dihXf
      have hΔ0 : deltaX (y1 * y1) (y0 * y0) (y2 * y2) (2 * 2) (d * d) (2 * 2) = 0 := h0
      rw [hΔ0]
      simp only [mul_zero, Real.sqrt_zero]
      unfold atn2
      have h1 : ¬ |-(deltaX4 (y1 * y1) (y0 * y0) (y2 * y2) (2 * 2) (d * d) (2 * 2))| < (0 : ℝ) :=
        not_lt.mpr (abs_nonneg _)
      have h2 : ¬ (0 : ℝ) < -(deltaX4 (y1 * y1) (y0 * y0) (y2 * y2) (2 * 2) (d * d) (2 * 2)) :=
        not_lt.mpr (by linarith)
      have h3 : -(deltaX4 (y1 * y1) (y0 * y0) (y2 * y2) (2 * 2) (d * d) (2 * 2)) < 0 := by linarith
      simp only [h1, h2, h3, ↓reduceIte, zero_div, Real.arctan_zero]
      ring
    linarith
  set S := Real.sqrt (4 * (y1 * y1) * deltaY y1 y0 y2 2 d 2)
  set D4 := deltaX4 (y1 * y1) (y0 * y0) (y2 * y2) (2 * 2) (d * d) (2 * 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hdih_eq : dihY y1 y0 y2 2 d 2 = Real.arctan (S / D4) := by
    unfold dihY dihXf
    have hinv := Real.arctan_inv_of_pos (div_pos hS_pos hd4_pos)
    rw [inv_div] at hinv
    have hatn : atn2 S (-D4) = Real.arctan (-D4 / S) := by
      unfold atn2
      split_ifs with h1 h2 h3
      · rfl
      · linarith
      · have hq : -D4 / S < 0 := div_neg_of_neg_of_pos h3 hS_pos
        have hi := Real.arctan_inv_of_neg hq
        rw [inv_div] at hi; linarith
      · linarith
    change Real.pi / 2 + atn2 S (-D4) = Real.arctan (S / D4)
    rw [hatn, neg_div, Real.arctan_neg]
    linarith
  have hat_ub : Real.arctan 0.3335 < 0.322 := arctan_03335_lt_0322
  have hrat : 0.3335 ≤ S / D4 :=
    Real.arctan_le_arctan_iff.mp (by linarith only [hdih, hdih_eq, hat_ub])
  have hS_sq : S ^ 2 = 4 * (y1 * y1) * deltaY y1 y0 y2 2 d 2 := Real.sq_sqrt (by positivity)
  have hcm := four_x1_deltaX_add_deltaX4_sq (y1 * y1) (y0 * y0) (y2 * y2) (2 * 2) (d * d) (2 * 2)
  have hSD : (0.3335 : ℝ) ^ 2 * D4 ^ 2 ≤ S ^ 2 := by
    have : 0.3335 * D4 ≤ S := (le_div_iff₀ hd4_pos).mp hrat
    nlinarith only [this, hd4_pos]
  have hprod : 199.9 * (4 * (y1 * y1)) ≤
      upsX (y1 * y1) (y0 * y0) (2 * 2) * upsX (y1 * y1) (y2 * y2) (d * d) := by
    have hquad : 199.9 * (4 * (y1 * y1)) ≤ (55.37 + 30 * (y1 - 2)) * (57.858 + 70 * (y1 - 2)) := by
      nlinarith only [hy1, hy1']
    have h1nn : 0 ≤ 55.37 + 30 * (y1 - 2) := by linarith only [hy1]
    have h2nn : 0 ≤ 57.858 + 70 * (y1 - 2) := by linarith only [hy1]
    exact le_trans hquad (mul_le_mul hu1 hu2 h2nn (le_trans h1nn hu1))
  have hΔ_ge : 20 ≤ deltaY y1 y0 y2 2 d 2 := by
    have h4y1 : 0 < 4 * (y1 * y1) := by positivity
    have hS2_ge : (0.3335 : ℝ) ^ 2 * (S ^ 2 + D4 ^ 2) ≤ (1 + 0.3335 ^ 2) * S ^ 2 := by
      linarith only [hSD]
    have hS2_eq : S ^ 2 + D4 ^ 2 = upsX (y1 * y1) (y0 * y0) (2 * 2) * upsX (y1 * y1) (y2 * y2) (d * d) := by
      rw [hS_sq]; exact hcm
    have hlow : (0.3335 : ℝ) ^ 2 * (199.9 * (4 * (y1 * y1))) ≤ (1 + 0.3335 ^ 2) * (4 * (y1 * y1) * deltaY y1 y0 y2 2 d 2) := by
      rw [← hS_sq]
      have hmul : (0.3335 : ℝ) ^ 2 * (199.9 * (4 * (y1 * y1))) ≤ (0.3335 : ℝ) ^ 2 * (S ^ 2 + D4 ^ 2) :=
        mul_le_mul_of_nonneg_left (hS2_eq.symm ▸ hprod) (by positivity)
      linarith only [hmul, hS2_ge]
    have hstep : 20 * ((1 + 0.3335 ^ 2) * (4 * (y1 * y1))) ≤
        (1 + 0.3335 ^ 2) * (4 * (y1 * y1)) * deltaY y1 y0 y2 2 d 2 := by
      have hnum : 20 * (1 + (0.3335 : ℝ) ^ 2) ≤ (0.3335 : ℝ) ^ 2 * 199.9 := by norm_num
      have h1 := mul_le_mul_of_nonneg_right hnum h4y1.le
      linarith only [h1, hlow]
    have hpos_c : 0 < (1 + (0.3335 : ℝ) ^ 2) * (4 * (y1 * y1)) := by positivity
    nlinarith only [hstep, hpos_c]
  rwa [hΔeq] at hΔ_ge

end Kepler.Text.Local.PentHexDirect
