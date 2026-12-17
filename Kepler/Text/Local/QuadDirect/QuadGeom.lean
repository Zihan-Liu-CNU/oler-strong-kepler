/-
Kepler.Text.Local.QuadDirect.QuadGeom — Standalone 4-gon Geometry & Diagonal Split.

Imports ONLY `Kepler.Geom.*`, `Kepler.Text.Fan`, `Kepler.Text.LocalAuto1`, `Kepler.Text.SphereKit`.
ZERO imports from `LocalAuto2..38`, `LA35/*`, `LocalConcl/*`, `Planarity*`, `Conforming*`, or `Nli`.

Proves:
1. `solY_regular_eq_sol0` and `tau3_eq_taum` + `deltaY_nonneg_of_V3` + `dihV_eq_dihY`
2. `azim_add_of_le` and `azim_eq_dihV_of_le_pi`
3. `not_collinear3_of_quad_edges` (5-line dot-product non-antipodality for all 4-gon diagonals)
4. `convexLocalFan_card4_extract`: extracts cyclic 4-tuple `(v0, v1, v2, v3)` from
   `ConvexLocalFan V E FF` with `V.ncard = 4`, expressing `tauFun` explicitly
5. `quad_diagonal_split_02`, `quad_diagonal_split_13`, and `quad_lagrange_sum`:
   exact 2-triangle diagonal splits AND 4-triangle Lagrange telescoping identity!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Geom.Aff
public import Kepler.Geom.Azim
public import Kepler.Geom.Coplanar
public import Kepler.Geom.LuneVolume
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Local.Scs.Defs
public import Kepler.Text.Trig.SphereKit

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Classical Complex

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 1. Elementary `atn2`, `dihY`, `solY`, `dihV`, `tau3 = taum` Bridge -/

private theorem atn2_pos_eq_arctan {x y : ℝ} (hx : 0 < x) :
    atn2 x y = Real.arctan (y / x) := by
  unfold atn2
  split_ifs with h1 h2 h3
  · rfl
  · have hxy : 0 < y / x := div_pos h2 hx
    have hinv := Real.arctan_inv_of_pos hxy
    rw [inv_div] at hinv
    linarith
  · have hxy : y / x < 0 := div_neg_of_neg_of_pos h3 hx
    have hinv := Real.arctan_inv_of_neg hxy
    rw [inv_div] at hinv
    linarith
  · have hy0 : y = 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h3)
    subst hy0
    have : |(0 : ℝ)| < x := by simpa using hx
    exact absurd this h1

private theorem atn2_zero_pos {y : ℝ} (hy : 0 < y) :
    atn2 0 y = Real.pi / 2 := by
  unfold atn2
  rw [if_neg (by simp), if_pos hy, zero_div, Real.arctan_zero, sub_zero]

private theorem atn2_zero_neg {y : ℝ} (hy : y < 0) :
    atn2 0 y = -(Real.pi / 2) := by
  unfold atn2
  rw [if_neg (by simp), if_neg (not_lt.mpr (le_of_lt hy)), if_pos hy,
      zero_div, Real.arctan_zero, sub_zero]

private theorem dihY_regular_eq_arccos :
    dihY 2 2 2 2 2 2 = Real.arccos (1 / 3 : ℝ) := by
  unfold dihY dihXf deltaX deltaX4
  have hd : (2 * 2 : ℝ) * (2 * 2) * (-(2 * 2) + 2 * 2 + 2 * 2 - 2 * 2 + 2 * 2 + 2 * 2) +
      2 * 2 * (2 * 2) * (2 * 2 - 2 * 2 + 2 * 2 + 2 * 2 - 2 * 2 + 2 * 2) +
      2 * 2 * (2 * 2) * (2 * 2 + 2 * 2 - 2 * 2 + 2 * 2 + 2 * 2 - 2 * 2) -
      2 * 2 * (2 * 2) * (2 * 2) - 2 * 2 * (2 * 2) * (2 * 2) -
      2 * 2 * (2 * 2) * (2 * 2) - 2 * 2 * (2 * 2) * (2 * 2) = 128 := by norm_num
  have hd4 : -(2 * 2 : ℝ) * (2 * 2) - 2 * 2 * (2 * 2) + 2 * 2 * (2 * 2) +
      2 * 2 * (2 * 2) - 2 * 2 * (2 * 2) +
      2 * 2 * (-(2 * 2) + 2 * 2 + 2 * 2 - 2 * 2 + 2 * 2 + 2 * 2) = 16 := by norm_num
  rw [hd, hd4]
  have hsq : Real.sqrt (4 * (2 * 2) * 128) = 32 * Real.sqrt 2 := by
    rw [show (4 : ℝ) * (2 * 2) * 128 = 32 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hpos : (0 : ℝ) < Real.sqrt (4 * (2 * 2) * 128) := by rw [hsq]; positivity
  rw [atn2_pos_eq_arctan hpos, hsq]
  have hmemL : Real.pi / 2 + Real.arctan (-16 / (32 * Real.sqrt 2)) ∈ Set.Icc 0 Real.pi := by
    have h1 := Real.neg_pi_div_two_lt_arctan (-16 / (32 * Real.sqrt 2))
    have h2 := Real.arctan_lt_pi_div_two (-16 / (32 * Real.sqrt 2))
    exact ⟨by linarith, by linarith⟩
  have hmemR : Real.arccos (1 / 3 : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  apply Real.injOn_cos hmemL hmemR
  rw [Real.cos_arccos (by norm_num) (by norm_num), add_comm, Real.cos_add_pi_div_two,
      Real.sin_arctan]
  have harg : (-16 : ℝ) / (32 * Real.sqrt 2) = -(1 / (2 * Real.sqrt 2)) := by ring
  rw [harg]
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden : Real.sqrt (1 + (-(1 / (2 * Real.sqrt 2))) ^ 2) = 3 / (2 * Real.sqrt 2) := by
    have h1 : 1 + (-(1 / (2 * Real.sqrt 2))) ^ 2 = (3 / (2 * Real.sqrt 2)) ^ 2 := by
      have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hs2ne]
      nlinarith [h2]
    rw [h1, Real.sqrt_sq (by positivity)]
  rw [hden]
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hs2ne]

theorem solY_regular_eq_sol0 : solY 2 2 2 2 2 2 = sol0 := by
  unfold solY sol0
  rw [dihY_regular_eq_arccos]
  ring

theorem const1_eq_sol0_div_pi : const1 = sol0 / Real.pi := by
  unfold const1
  rw [solY_regular_eq_sol0]

theorem taum_eq_rho_dihY (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 =
      rho y1 * dihY y1 y2 y3 y4 y5 y6 +
      rho y2 * dihY y2 y3 y1 y5 y6 y4 +
      rho y3 * dihY y3 y1 y2 y6 y4 y5 - (Real.pi + sol0) := by
  unfold taum solY lnazim rho ly
  rw [const1_eq_sol0_div_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h52 : (2 : ℝ) * h0 - 2 = 2.52 - 2 := by unfold h0; norm_num
  rw [h52]
  field_simp [hpi]
  ring

/-! ## 2. Vector Dot-Product Identity: `dihV = dihY` and `deltaY ≥ 0` -/

private theorem dot_eq_dist_sq (a b : V3) :
    2 * (a ⬝ᵥ b) = ‖a‖ ^ 2 + ‖b‖ ^ 2 - dist a b ^ 2 := by
  have hd : dist a b ^ 2 = ‖a - b‖ ^ 2 := by rw [dist_eq_norm]
  rw [hd, norm_sq_eq_dot, norm_sq_eq_dot, norm_sq_eq_dot]
  have hsub : ((a - b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) - (b : Fin 3 → ℝ) := rfl
  rw [hsub, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (b : Fin 3 → ℝ) (a : Fin 3 → ℝ)]
  ring

private theorem upsX_eq_four_proj_norm_sq (a b : V3) :
    let vap : V3 := (a ⬝ᵥ a) • b - (b ⬝ᵥ a) • a
    4 * (vap ⬝ᵥ vap) = ‖a‖ ^ 2 * upsX (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b) := by
  intro vap
  have ha : a ⬝ᵥ a = ‖a‖ ^ 2 := (norm_sq_eq_dot a).symm
  have hb : b ⬝ᵥ b = ‖b‖ ^ 2 := (norm_sq_eq_dot b).symm
  have hab : 2 * (a ⬝ᵥ b) = ‖a‖ ^ 2 + ‖b‖ ^ 2 - dist a b ^ 2 := dot_eq_dist_sq a b
  have hba : b ⬝ᵥ a = a ⬝ᵥ b := dotProduct_comm _ _
  have hvap : vap ⬝ᵥ vap = (a ⬝ᵥ a) * ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2) := by
    show (((a ⬝ᵥ a) • (b : Fin 3 → ℝ) - (b ⬝ᵥ a) • (a : Fin 3 → ℝ)) ⬝ᵥ
          ((a ⬝ᵥ a) • (b : Fin 3 → ℝ) - (b ⬝ᵥ a) • (a : Fin 3 → ℝ))) = _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hba]
    ring
  rw [hvap, ha, hb]
  unfold upsX
  have hab' : a ⬝ᵥ b = (‖a‖ ^ 2 + ‖b‖ ^ 2 - dist a b ^ 2) / 2 := by linarith [hab]
  rw [hab']
  ring

private theorem deltaX4_eq_four_proj_dot (a b c : V3) :
    let vap : V3 := (a ⬝ᵥ a) • b - (b ⬝ᵥ a) • a
    let vbp : V3 := (a ⬝ᵥ a) • c - (c ⬝ᵥ a) • a
    4 * (vap ⬝ᵥ vbp) =
      ‖a‖ ^ 2 * deltaX4 (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (‖c‖ * ‖c‖)
        (dist b c * dist b c) (dist a c * dist a c) (dist a b * dist a b) := by
  intro vap vbp
  have ha : a ⬝ᵥ a = ‖a‖ ^ 2 := (norm_sq_eq_dot a).symm
  have hab : 2 * (a ⬝ᵥ b) = ‖a‖ ^ 2 + ‖b‖ ^ 2 - dist a b ^ 2 := dot_eq_dist_sq a b
  have hac : 2 * (a ⬝ᵥ c) = ‖a‖ ^ 2 + ‖c‖ ^ 2 - dist a c ^ 2 := dot_eq_dist_sq a c
  have hbc : 2 * (b ⬝ᵥ c) = ‖b‖ ^ 2 + ‖c‖ ^ 2 - dist b c ^ 2 := dot_eq_dist_sq b c
  have hba : b ⬝ᵥ a = a ⬝ᵥ b := dotProduct_comm _ _
  have hca : c ⬝ᵥ a = a ⬝ᵥ c := dotProduct_comm _ _
  have hdot : vap ⬝ᵥ vbp = (a ⬝ᵥ a) * ((a ⬝ᵥ a) * (b ⬝ᵥ c) - (a ⬝ᵥ b) * (a ⬝ᵥ c)) := by
    show (((a ⬝ᵥ a) • (b : Fin 3 → ℝ) - (b ⬝ᵥ a) • (a : Fin 3 → ℝ)) ⬝ᵥ
          ((a ⬝ᵥ a) • (c : Fin 3 → ℝ) - (c ⬝ᵥ a) • (a : Fin 3 → ℝ))) = _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hba, hca]
    ring
  rw [hdot, ha]
  unfold deltaX4
  have hab' : a ⬝ᵥ b = (‖a‖ ^ 2 + ‖b‖ ^ 2 - dist a b ^ 2) / 2 := by linarith [hab]
  have hac' : a ⬝ᵥ c = (‖a‖ ^ 2 + ‖c‖ ^ 2 - dist a c ^ 2) / 2 := by linarith [hac]
  have hbc' : b ⬝ᵥ c = (‖b‖ ^ 2 + ‖c‖ ^ 2 - dist b c ^ 2) / 2 := by linarith [hbc]
  rw [hab', hac', hbc']
  ring

theorem upsX_pos_of_not_collinear3 {a b : V3} (ha : a ≠ 0) (hnc : ¬ Collinear3 0 a b) :
    0 < upsX (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b) := by
  set vap : V3 := (a ⬝ᵥ a) • b - (b ⬝ᵥ a) • a
  have hne : vap ≠ 0 := by
    intro h0
    apply hnc
    rw [collinear3_iff_smul ha]
    refine ⟨(b ⬝ᵥ a) / (a ⬝ᵥ a), ?_⟩
    have haa : a ⬝ᵥ a ≠ 0 := by rw [← norm_sq_eq_dot]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    have h1 : (a ⬝ᵥ a) • b = (b ⬝ᵥ a) • a := sub_eq_zero.mp h0
    have h2 : b = ((b ⬝ᵥ a) / (a ⬝ᵥ a)) • a := by
      rw [div_eq_inv_mul, mul_smul, ← h1, inv_smul_smul₀ haa]
    simpa [sub_zero] using h2
  have hpos : 0 < vap ⬝ᵥ vap := by
    rw [← norm_sq_eq_dot]; exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have heq := upsX_eq_four_proj_norm_sq a b
  have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  nlinarith [heq, hpos, ha2]

theorem deltaY_nonneg_of_V3 (a b c : V3) (ha : a ≠ 0) :
    0 ≤ deltaY ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  set vap : V3 := (a ⬝ᵥ a) • b - (b ⬝ᵥ a) • a
  set vbp : V3 := (a ⬝ᵥ a) • c - (c ⬝ᵥ a) • a
  have hcs : (vap ⬝ᵥ vbp) ^ 2 ≤ (vap ⬝ᵥ vap) * (vbp ⬝ᵥ vbp) := by
    have h1 : |inner ℝ vap vbp| ≤ ‖vap‖ * ‖vbp‖ := abs_real_inner_le_norm vap vbp
    have h2 : (inner ℝ vap vbp) ^ 2 ≤ (‖vap‖ * ‖vbp‖) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (inner ℝ vap vbp), norm_nonneg vap, norm_nonneg vbp]) h1
    rw [inner_eq_dot] at h2
    rw [mul_pow, norm_sq_eq_dot, norm_sq_eq_dot] at h2
    exact h2
  have hu1 : 4 * (vap ⬝ᵥ vap) = ‖a‖ ^ 2 * upsX (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b) :=
    upsX_eq_four_proj_norm_sq a b
  have hu2 : 4 * (vbp ⬝ᵥ vbp) = ‖a‖ ^ 2 * upsX (‖a‖ * ‖a‖) (‖c‖ * ‖c‖) (dist a c * dist a c) :=
    upsX_eq_four_proj_norm_sq a c
  have hd4 : 4 * (vap ⬝ᵥ vbp) = ‖a‖ ^ 2 * deltaX4 (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (‖c‖ * ‖c‖)
      (dist b c * dist b c) (dist a c * dist a c) (dist a b * dist a b) :=
    deltaX4_eq_four_proj_dot a b c
  have hcm : 4 * (‖a‖ * ‖a‖) * deltaY ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) +
      deltaX4 (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (‖c‖ * ‖c‖)
        (dist b c * dist b c) (dist a c * dist a c) (dist a b * dist a b) ^ 2 =
      upsX (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b) *
      upsX (‖a‖ * ‖a‖) (‖c‖ * ‖c‖) (dist a c * dist a c) := by
    unfold deltaY deltaX deltaX4 upsX; ring
  have hmul : ‖a‖ ^ 4 * (4 * (‖a‖ * ‖a‖) * deltaY ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b)) =
      16 * ((vap ⬝ᵥ vap) * (vbp ⬝ᵥ vbp) - (vap ⬝ᵥ vbp) ^ 2) := by
    have h1 : (4 * (vap ⬝ᵥ vap)) * (4 * (vbp ⬝ᵥ vbp)) - (4 * (vap ⬝ᵥ vbp)) ^ 2 =
        ‖a‖ ^ 4 * (upsX (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (dist a b * dist a b) *
          upsX (‖a‖ * ‖a‖) (‖c‖ * ‖c‖) (dist a c * dist a c) -
          deltaX4 (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (‖c‖ * ‖c‖)
            (dist b c * dist b c) (dist a c * dist a c) (dist a b * dist a b) ^ 2) := by
      rw [hu1, hu2, hd4]; ring
    linear_combination -h1 + ‖a‖ ^ 4 * hcm
  have ha6 : 0 < ‖a‖ ^ 4 * (4 * (‖a‖ * ‖a‖)) := by
    have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
    positivity
  nlinarith [hmul, hcs, ha6]

theorem dihV_eq_dihY {a b c : V3} (ha : a ≠ 0)
    (hnc1 : ¬ Collinear3 0 a b) (hnc2 : ¬ Collinear3 0 a c) :
    dihV 0 a b c = dihY ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  set x1 := ‖a‖ * ‖a‖
  set x2 := ‖b‖ * ‖b‖
  set x3 := ‖c‖ * ‖c‖
  set x4 := dist b c * dist b c
  set x5 := dist a c * dist a c
  set x6 := dist a b * dist a b
  set Δ := deltaX x1 x2 x3 x4 x5 x6
  set d4 := deltaX4 x1 x2 x3 x4 x5 x6
  set u1 := upsX x1 x2 x6
  set u2 := upsX x1 x3 x5
  have hu1 : 0 < u1 := upsX_pos_of_not_collinear3 ha hnc1
  have hu2 : 0 < u2 := upsX_pos_of_not_collinear3 ha hnc2
  have hΔnn : 0 ≤ Δ := deltaY_nonneg_of_V3 a b c ha
  have hx1 : 0 < x1 := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr ha)
  have hcm : 4 * x1 * Δ + d4 ^ 2 = u1 * u2 := by unfold Δ d4 u1 u2 deltaX deltaX4 upsX; ring
  -- Compute dihV as arccos(d4 / sqrt(u1 * u2))
  have hdihV : dihV 0 a b c = Real.arccos (d4 / Real.sqrt (u1 * u2)) := by
    unfold dihV arcV
    simp only [sub_zero, dist_zero_right]
    set vap : V3 := (a ⬝ᵥ a) • b - (b ⬝ᵥ a) • a
    set vbp : V3 := (a ⬝ᵥ a) • c - (c ⬝ᵥ a) • a
    have hv1 : 4 * (vap ⬝ᵥ vap) = ‖a‖ ^ 2 * u1 := upsX_eq_four_proj_norm_sq a b
    have hv2 : 4 * (vbp ⬝ᵥ vbp) = ‖a‖ ^ 2 * u2 := upsX_eq_four_proj_norm_sq a c
    have hvd : 4 * (vap ⬝ᵥ vbp) = ‖a‖ ^ 2 * d4 := deltaX4_eq_four_proj_dot a b c
    have hnv : ‖vap‖ = ‖a‖ * Real.sqrt u1 / 2 := by
      have hsq : ‖vap‖ ^ 2 = (‖a‖ * Real.sqrt u1 / 2) ^ 2 := by
        rw [norm_sq_eq_dot, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hu1)]; linarith [hv1]
      nlinarith [sq_eq_sq₀ (norm_nonneg vap) (by positivity : (0 : ℝ) ≤ ‖a‖ * Real.sqrt u1 / 2) |>.mp hsq]
    have hnw : ‖vbp‖ = ‖a‖ * Real.sqrt u2 / 2 := by
      have hsq : ‖vbp‖ ^ 2 = (‖a‖ * Real.sqrt u2 / 2) ^ 2 := by
        rw [norm_sq_eq_dot, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hu2)]; linarith [hv2]
      nlinarith [sq_eq_sq₀ (norm_nonneg vbp) (by positivity : (0 : ℝ) ≤ ‖a‖ * Real.sqrt u2 / 2) |>.mp hsq]
    have hsz : ((vbp - (0 : V3) : V3) : Fin 3 → ℝ) = (vbp : Fin 3 → ℝ) := by simp
    have hsz1 : ((vap - (0 : V3) : V3) : Fin 3 → ℝ) = (vap : Fin 3 → ℝ) := by simp
    rw [show (vbp.ofLp - WithLp.ofLp (0 : V3)) = vbp.ofLp by simp]
    rw [hnv, hnw, Real.sqrt_mul (le_of_lt hu1)]
    congr 1
    have hane : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have hs1 : Real.sqrt u1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu1)
    have hs2 : Real.sqrt u2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hu2)
    have hdot : vap ⬝ᵥ vbp = ‖a‖ ^ 2 * d4 / 4 := by linarith [hvd]
    rw [hdot]
    field_simp [hane, hs1, hs2]
    ring
  rw [hdihV]
  show Real.arccos (d4 / Real.sqrt (u1 * u2)) = Real.pi / 2 + atn2 (Real.sqrt (4 * x1 * Δ)) (-d4)
  rcases eq_or_lt_of_le hΔnn with hΔ0 | hΔpos
  · -- Degenerate case Δ = 0
    have hd4sq : d4 ^ 2 = u1 * u2 := by rw [← hΔ0] at hcm; linarith
    have hsq0 : Real.sqrt (4 * x1 * Δ) = 0 := by rw [← hΔ0]; simp
    rw [hsq0]
    have hd4ne : d4 ≠ 0 := by intro h; rw [h] at hd4sq; nlinarith [mul_pos hu1 hu2]
    rcases lt_or_gt_of_ne hd4ne with hd4neg | hd4pos
    · have hrt : Real.sqrt (u1 * u2) = -d4 := by
        rw [← hd4sq, Real.sqrt_sq_eq_abs, abs_of_neg hd4neg]
      rw [hrt, div_neg_self (ne_of_lt hd4neg), Real.arccos_neg_one, atn2_zero_pos (by linarith)]
      ring
    · have hrt : Real.sqrt (u1 * u2) = d4 := by
        rw [← hd4sq, Real.sqrt_sq (le_of_lt hd4pos)]
      rw [hrt, div_self (ne_of_gt hd4pos), Real.arccos_one, atn2_zero_neg (by linarith)]
      ring
  · -- Non-degenerate case Δ > 0
    set A := Real.sqrt (4 * x1 * Δ)
    have hApos : 0 < A := Real.sqrt_pos.mpr (by positivity)
    rw [atn2_pos_eq_arctan hApos]
    have hmemL : Real.arccos (d4 / Real.sqrt (u1 * u2)) ∈ Set.Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hmemR : Real.pi / 2 + Real.arctan (-d4 / A) ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan (-d4 / A)],
       by linarith [Real.arctan_lt_pi_div_two (-d4 / A)]⟩
    apply Real.injOn_cos hmemL hmemR
    have hbd : |d4 / Real.sqrt (u1 * u2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (mul_pos hu1 hu2)), div_le_one (Real.sqrt_pos.mpr (mul_pos hu1 hu2))]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [hcm, hx1, hΔpos])
    rw [Real.cos_arccos (neg_le_of_abs_le hbd) (le_of_abs_le hbd),
        add_comm, Real.cos_add_pi_div_two, Real.sin_arctan]
    have hAsq : A ^ 2 = 4 * x1 * Δ := Real.sq_sqrt (by positivity)
    have h1 : 1 + (-d4 / A) ^ 2 = (u1 * u2) / A ^ 2 := by
      field_simp [ne_of_gt hApos]; nlinarith [hAsq, hcm]
    rw [h1, Real.sqrt_div (le_of_lt (mul_pos hu1 hu2)), Real.sqrt_sq (le_of_lt hApos)]
    field_simp [ne_of_gt hApos, ne_of_gt (Real.sqrt_pos.mpr (mul_pos hu1 hu2))]

theorem tau3_eq_taum {a b c : V3} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h12 : ¬ Collinear3 0 a b) (h23 : ¬ Collinear3 0 b c) (h31 : ¬ Collinear3 0 c a) :
    tau3 a b c = taum ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  have h21 : ¬ Collinear3 0 b a := fun h => h12 (by simpa [Collinear3, Set.pair_comm] using h)
  have h32 : ¬ Collinear3 0 c b := fun h => h23 (by simpa [Collinear3, Set.pair_comm] using h)
  have h13 : ¬ Collinear3 0 a c := fun h => h31 (by simpa [Collinear3, Set.pair_comm] using h)
  unfold tau3
  rw [taum_eq_rho_dihY,
      dihV_eq_dihY ha h12 h13,
      dihV_eq_dihY hb h23 h21,
      dihV_eq_dihY hc h31 h32,
      dist_comm c a, dist_comm c b, dist_comm b a]

/-! ## 3. General Azimuth Additivity & `azim = dihV` for `azim ≤ π` -/

private theorem exp_pos_mul_eq_q {r1 r2 θ1 θ2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h : (r1 : ℂ) * Complex.exp ((θ1 : ℂ) * I) = (r2 : ℂ) * Complex.exp ((θ2 : ℂ) * I)) :
    Complex.exp ((θ1 : ℂ) * I) = Complex.exp ((θ2 : ℂ) * I) := by
  have hn := congrArg norm h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr1, abs_of_pos hr2,
    Complex.norm_exp_ofReal_mul_I, mul_one] at hn
  rw [hn] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hr2)) h

private theorem azim_frame_spec_q {v w w1 w2 : V3}
    (h1 : ¬ Collinear3 v w w1) (h2 : ¬ Collinear3 v w w2)
    {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3)
    (hax : (w - v : V3) = dist w v • e3) (hw : w ≠ v) :
    ∃ ψ r1 r2 : ℝ, 0 < r1 ∧ 0 < r2 ∧
      zOf e1 e2 (w1 - v) = (r1 : ℂ) * Complex.exp ((ψ : ℂ) * I) ∧
      zOf e1 e2 (w2 - v) = (r2 : ℂ) * Complex.exp (((ψ + azim v w w1 w2 : ℝ) : ℂ) * I) := by
  obtain ⟨-, -, h1f, h2f, hframes⟩ := azim_master v w w1 w2
  obtain ⟨ψ, r1, r2, rep1, rep2, hr1, hr2⟩ := hframes e1 e2 e3 he hax hw
  exact ⟨ψ, r1, r2, hr1 h1, hr2 h2,
    zOf_of_rep he hax rep1,
    zOf_of_rep he hax rep2⟩

theorem azim_add_of_le {v w w1 u w2 : V3} (hw : w ≠ v)
    (h1 : ¬ Collinear3 v w w1) (hu : ¬ Collinear3 v w u) (h2 : ¬ Collinear3 v w w2)
    (hle : azim v w w1 u ≤ azim v w w1 w2) :
    azim v w w1 w2 = azim v w w1 u + azim v w u w2 := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (w - v) (sub_ne_zero.mpr hw)
  have hax : (w - v : V3) = dist w v • f3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨ψ, r1, ru, hr1, hru, hz1, hzu⟩ := azim_frame_spec_q h1 hu hon hax hw
  obtain ⟨ψ2, r1', r2, hr1', hr2, hz1', hz2⟩ := azim_frame_spec_q h1 h2 hon hax hw
  obtain ⟨ψ', ru', r2', hru', hr2', hzu', hz2'⟩ := azim_frame_spec_q hu h2 hon hax hw
  have hψ1 : Complex.exp ((ψ : ℂ) * I) = Complex.exp ((ψ2 : ℂ) * I) :=
    exp_pos_mul_eq_q hr1 hr1' (hz1.symm.trans hz1')
  have hE2 : Complex.exp (((ψ + azim v w w1 u : ℝ) : ℂ) * I) = Complex.exp ((ψ' : ℂ) * I) :=
    exp_pos_mul_eq_q hru hru' (hzu.symm.trans hzu')
  have hE1' : Complex.exp (((ψ2 + azim v w w1 w2 : ℝ) : ℂ) * I) =
      Complex.exp (((ψ' + azim v w u w2 : ℝ) : ℂ) * I) :=
    exp_pos_mul_eq_q hr2 hr2' (hz2.symm.trans hz2')
  have hexp_add : ∀ a b : ℝ, Complex.exp (((a + b : ℝ) : ℂ) * I) =
      Complex.exp ((a : ℂ) * I) * Complex.exp ((b : ℂ) * I) := fun a b => by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hexp_add, hexp_add] at hE1'
  rw [hexp_add] at hE2
  rw [← hψ1, ← hE2] at hE1'
  have hE3 : Complex.exp ((azim v w w1 w2 : ℂ) * I) =
      Complex.exp (((azim v w w1 u + azim v w u w2 : ℝ) : ℂ) * I) := by
    have hkey : Complex.exp ((ψ : ℂ) * I) * Complex.exp ((azim v w w1 w2 : ℂ) * I) =
        Complex.exp ((ψ : ℂ) * I) * Complex.exp (((azim v w w1 u + azim v w u w2 : ℝ) : ℂ) * I) := by
      rw [hE1', mul_assoc, ← hexp_add]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hkey
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE3
  have hre : azim v w w1 w2 = azim v w w1 u + azim v w u w2 + n * (2 * Real.pi) := by
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  have hlo1 := azim_nonneg v w w1 u
  have hhi1 := azim_lt_two_pi v w w1 u
  have hlo2 := azim_nonneg v w u w2
  have hhi2 := azim_lt_two_pi v w u w2
  have hlo3 := azim_nonneg v w w1 w2
  have hhi3 := azim_lt_two_pi v w w1 w2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  rw [hn0] at hre
  simpa using hre

theorem azim_eq_dihV_of_le_pi {v w v1 v2 : V3}
    (h1 : ¬ Collinear3 v w v1) (h2 : ¬ Collinear3 v w v2)
    (hle : azim v w v1 v2 ≤ Real.pi) :
    azim v w v1 v2 = dihV v w v1 v2 := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact azim_dihv_same h1 h2 hlt
  · have hc := azim_dihv_compl h1 h2 (le_of_eq heq.symm)
    linarith

/-! ## 4. Non-Antipodality of 4-gon Diagonals (5-Line Dot-Product Proof) -/

theorem not_collinear3_of_quad_edges {a b c : V3}
    (ha_lo : 2 ≤ ‖a‖) (hb_lo : 2 ≤ ‖b‖) (hc_lo : 2 ≤ ‖c‖)
    (ha_hi : ‖a‖ ≤ 2 * h0) (hc_hi : ‖c‖ ≤ 2 * h0)
    (hab : dist a b ≤ Real.sqrt 8) (hbc : dist b c ≤ 2 * h0) (hac : 2 * h0 ≤ dist a c) :
    ¬ Collinear3 0 a c := by
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at ha_lo; linarith
  intro hcol
  rw [collinear3_iff_smul ha0] at hcol
  obtain ⟨t, ht⟩ := hcol
  have hc_eq : c = t • a := by simpa [sub_zero] using ht
  rcases le_or_gt 0 t with ht0 | htneg
  · have hcn : ‖c‖ = t * ‖a‖ := by rw [hc_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    have hdc : dist a c = |1 - t| * ‖a‖ := by
      rw [dist_eq_norm, hc_eq, show a - t • a = (1 - t) • a by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs]
    have hdiff : |1 - t| * ‖a‖ = |‖a‖ - ‖c‖| := by
      rw [hcn, show ‖a‖ - t * ‖a‖ = (1 - t) * ‖a‖ by ring, abs_mul, abs_of_nonneg (norm_nonneg a)]
    rw [hdiff] at hdc
    have hbound : |‖a‖ - ‖c‖| ≤ 2 * h0 - 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    unfold h0 at *; linarith
  · have hdot1 : 0 ≤ a ⬝ᵥ b := by
      have h := dot_eq_dist_sq a b
      have hsq : dist a b ^ 2 ≤ 8 := by
        calc dist a b ^ 2 ≤ (Real.sqrt 8) ^ 2 := sq_le_sq' (by linarith [dist_nonneg (x := a) (y := b), Real.sqrt_nonneg 8]) hab
          _ = 8 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hdot2 : 0 < b ⬝ᵥ c := by
      have h := dot_eq_dist_sq b c
      have hsq : dist b c ^ 2 ≤ (2 * h0) ^ 2 :=
        sq_le_sq' (by unfold h0; linarith [dist_nonneg (x := b) (y := c)]) hbc
      unfold h0 at hsq; nlinarith
    have hdot3 : b ⬝ᵥ c = t * (a ⬝ᵥ b) := by
      rw [hc_eq]
      show (b : Fin 3 → ℝ) ⬝ᵥ (t • (a : Fin 3 → ℝ)) = _
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
    nlinarith

/-! ## 5. Cyclic 4-Vertex Extraction from `ConvexLocalFan V E FF` (`V.ncard = 4`) -/

private theorem mem_dart1_endpoints {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) : d.1 ∈ V ∧ d.2 ∈ V ∧ d.1 ≠ d.2 := by
  have he : {d.1, d.2} ∈ E := hd
  have hv1 : d.1 ∈ V := hfan.1 (Set.mem_sUnion.mpr ⟨{d.1, d.2}, he, by simp⟩)
  have hv2 : d.2 ∈ V := hfan.1 (Set.mem_sUnion.mpr ⟨{d.1, d.2}, he, by simp⟩)
  have hne : d.1 ≠ d.2 := by
    intro h
    have hcard : ({d.1, d.2} : Set V3).ncard = 2 := by
      have hg := hfan.2.1 {d.1, d.2} he
      rw [Set.ncard_eq_toFinset_card {d.1, d.2} hg.1]
      exact hg.2
    rw [h, Set.pair_eq_singleton, Set.ncard_singleton] at hcard
    omega
  exact ⟨hv1, hv2, hne⟩

private theorem setOfEdge_univ_eq_ee {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) (v : V3) :
    setOfEdge v Set.univ E = ee v E ∧ setOfEdge v V E = ee v E := by
  constructor
  · ext w; simp [setOfEdge, ee]
  · ext w; constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, hfan.1 (Set.mem_sUnion.mpr ⟨{v, w}, h, by simp⟩)⟩

private theorem sigmaFan_of_two {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v u w : V3} (hne : u ≠ w) (hee : ee v E = {u, w}) :
    sigmaFan 0 Set.univ E v u = w ∧ sigmaFan 0 V E v u = w := by
  have hse := setOfEdge_univ_eq_ee hfan v
  have hsub : ∀ W : Set V3, setOfEdge v W E = {u, w} → sigmaFan 0 W E v u = w := by
    intro W hW
    unfold sigmaFan
    rw [hW]
    have hnot : ({u, w} : Set V3) ≠ {u} := by
      intro h
      have : w ∈ ({u} : Set V3) := by rw [← h]; simp
      exact hne (Set.mem_singleton_iff.mp this).symm
    rw [if_neg hnot]
    have hex : ∃ z, z ∈ ({u, w} : Set V3) ∧ z ≠ u ∧
        ∀ z1 ∈ ({u, w} : Set V3), z1 ≠ u → azim 0 v u z ≤ azim 0 v u z1 := by
      refine ⟨w, by simp, hne.symm, fun z1 hz1 hz1ne => ?_⟩
      rcases Set.mem_insert_iff.mp hz1 with rfl | hzw
      · exact (hz1ne rfl).elim
      · rw [Set.mem_singleton_iff.mp hzw]
    have hspec := Classical.epsilon_spec hex
    rcases Set.mem_insert_iff.mp hspec.1 with hzu | hzw
    · exact (hspec.2.1 hzu).elim
    · exact Set.mem_singleton_iff.mp hzw
  exact ⟨hsub Set.univ (hse.1.trans hee), hsub V (hse.2.trans hee)⟩

private theorem dart1_ncard_eq_two_mul_V {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hdeg : ∀ u ∈ V, (ee u E).ncard = 2) :
    (dart1OfFan V E).ncard = 2 * V.ncard := by
  have hfinV : V.Finite := hfan.2.2.1.1
  have hfinD : (dart1OfFan V E).Finite := finite_dart1_fan hfan
  have hfinE : ∀ u ∈ V, (ee u E).Finite := fun u _ =>
    hfinV.subset (fun w hw => hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩))
  have hbi : hfinD.toFinset = hfinV.toFinset.biUnion (fun u =>
      (hfinV.subset (fun w (hw : w ∈ ee u E) =>
        hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩))).toFinset.map
        ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨a, b⟩
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · intro hab
      have hm := mem_dart1_endpoints hfan hab
      exact ⟨a, hm.1, b, hab, rfl⟩
    · rintro ⟨u, -, w, hw, h⟩
      cases h
      exact hw
  rw [Set.ncard_eq_toFinset_card _ hfinD, Set.ncard_eq_toFinset_card _ hfinV, hbi]
  rw [Finset.card_biUnion]
  · calc ∑ u ∈ hfinV.toFinset,
          ((hfinV.subset (fun w (hw : w ∈ ee u E) =>
            hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩))).toFinset.map
            ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩).card
        = ∑ u ∈ hfinV.toFinset, 2 := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.card_map, ← Set.ncard_eq_toFinset_card (ee u E)
              (hfinV.subset (fun w (hw : w ∈ ee u E) =>
                hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩)))]
            exact hdeg u (hfinV.mem_toFinset.mp hu)
      _ = 2 * hfinV.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro u1 _ u2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
    obtain ⟨w1, -, rfl⟩ := hp1
    obtain ⟨w2, -, h2⟩ := hp2
    exact hne (Prod.mk.inj h2).1.symm

/-- Core extraction: any 4-vertex `ConvexLocalFan V E FF` yields 4 pairwise distinct
vertices `(v0, v1, v2, v3)` in cyclic face order with explicit edges, non-edges,
convex wedges, and `tauFun`. -/
theorem convexLocalFan_card4_extract {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hclf : ConvexLocalFan V E FF) (hcard : V.ncard = 4) :
    ∃ v0 v1 v2 v3 : V3,
      v0 ≠ v1 ∧ v0 ≠ v2 ∧ v0 ≠ v3 ∧ v1 ≠ v2 ∧ v1 ≠ v3 ∧ v2 ≠ v3 ∧
      V = {v0, v1, v2, v3} ∧
      ({v0, v1} ∈ E ∧ {v1, v2} ∈ E ∧ {v2, v3} ∈ E ∧ {v3, v0} ∈ E) ∧
      ({v0, v2} ∉ E ∧ {v1, v3} ∉ E) ∧
      (¬ Collinear3 0 v0 v1 ∧ ¬ Collinear3 0 v1 v2 ∧
       ¬ Collinear3 0 v2 v3 ∧ ¬ Collinear3 0 v3 v0) ∧
      (azim 0 v0 v1 v3 ≤ Real.pi ∧ v2 ∈ wedgeGe 0 v0 v1 v3) ∧
      (azim 0 v1 v2 v0 ≤ Real.pi ∧ v3 ∈ wedgeGe 0 v1 v2 v0) ∧
      (azim 0 v2 v3 v1 ≤ Real.pi ∧ v0 ∈ wedgeGe 0 v2 v3 v1) ∧
      (azim 0 v3 v0 v2 ≤ Real.pi ∧ v1 ∈ wedgeGe 0 v3 v0 v2) ∧
      tauFun V E FF =
        rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
        rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 -
        2 * (Real.pi + sol0) := by
  obtain ⟨⟨hfan, x0, hx0D, hFFeq, hdih, hdeg⟩, hconv⟩ := hclf
  set H := hypermapOfFan 0 V E hfan
  set f := H.faceMap
  have hfinD : (dart1OfFan V E).Finite := finite_dart1_fan hfan
  have hD_coe : (H.darts : Set (V3 × V3)) = dart1OfFan V E := by
    dsimp [H, hypermapOfFan]; exact (finite_dart1_fan hfan).coe_toFinset
  have hD_card : H.darts.card = 8 := by
    have hc := dart1_ncard_eq_two_mul_V hfan hdeg
    rw [hcard] at hc
    rw [← Set.ncard_coe_finset, hD_coe]
    omega
  have hFF_card : FF.ncard = 4 := by
    have h1 := hdih.1
    omega
  have hord : HasOrders f 4 := by rw [← hFF_card]; exact hdih.2.2.1
  -- Orbit elements d0, d1, d2, d3
  set d0 : V3 × V3 := x0
  set d1 : V3 × V3 := f x0
  set d2 : V3 × V3 := (f ^ 2) x0
  set d3 : V3 × V3 := (f ^ 3) x0
  have hd_mem_FF : ∀ n : ℕ, (f ^ n) x0 ∈ FF := fun n => by rw [hFFeq]; exact ⟨n, rfl⟩
  have hFF_sub_D : FF ⊆ (H.darts : Set (V3 × V3)) := by
    intro y hy
    rw [hFFeq] at hy
    obtain ⟨n, rfl⟩ := hy
    induction n with
    | zero => simpa using hx0D
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_contra hnot
      have h1 : f (f ((f ^ k) x0)) = f ((f ^ k) x0) := H.faceMap_permutes _ hnot
      have h2 : f ((f ^ k) x0) = (f ^ k) x0 := f.injective h1
      rw [h2] at hnot
      exact hnot ih
  have hd_in_dart1 : ∀ n : ℕ, (f ^ n) x0 ∈ dart1OfFan V E := fun n =>
    hD_coe ▸ hFF_sub_D (hd_mem_FF n)
  have hf_on_dart1 : ∀ d ∈ dart1OfFan V E, f d = fFanPair 0 V E d := fun d hd => by
    dsimp [f, H, hypermapOfFan]
    exact apply_extendPerm_of_mem (by rw [(finite_dart1_fan hfan).coe_toFinset]; exact hd)
  -- Key step: f (a, b) has first coordinate b!
  have hf_fst : ∀ n : ℕ, ((f ^ (n + 1)) x0).1 = ((f ^ n) x0).2 := fun n => by
    rw [pow_succ', Equiv.Perm.mul_apply, hf_on_dart1 _ (hd_in_dart1 n)]
    rfl
  have hf4 : (f ^ 4) x0 = x0 := by rw [hord.2]; rfl
  -- Define v0, v1, v2, v3
  set v0 := d0.1
  set v1 := d1.1
  set v2 := d2.1
  set v3 := d3.1
  have hd0_eq : d0 = (v0, v1) := Prod.ext rfl (hf_fst 0).symm
  have hd1_eq : d1 = (v1, v2) := Prod.ext rfl (hf_fst 1).symm
  have hd2_eq : d2 = (v2, v3) := Prod.ext rfl (hf_fst 2).symm
  have hd3_eq : d3 = (v3, v0) := Prod.ext rfl (by have := hf_fst 3; rw [hf4] at this; exact this.symm)
  -- Edges in E
  have he01 : {v0, v1} ∈ E := by have := hd_in_dart1 0; rw [show (f ^ 0) x0 = d0 from rfl, hd0_eq] at this; exact this
  have he12 : {v1, v2} ∈ E := by have := hd_in_dart1 1; rw [show (f ^ 1) x0 = d1 from rfl, hd1_eq] at this; exact this
  have he23 : {v2, v3} ∈ E := by have := hd_in_dart1 2; rw [show (f ^ 2) x0 = d2 from rfl, hd2_eq] at this; exact this
  have he30 : {v3, v0} ∈ E := by have := hd_in_dart1 3; rw [show (f ^ 3) x0 = d3 from rfl, hd3_eq] at this; exact this
  -- Consecutive distinctness
  have h01 : v0 ≠ v1 := (mem_dart1_endpoints hfan (show (v0, v1) ∈ dart1OfFan V E from he01)).2.2
  have h12 : v1 ≠ v2 := (mem_dart1_endpoints hfan (show (v1, v2) ∈ dart1OfFan V E from he12)).2.2
  have h23 : v2 ≠ v3 := (mem_dart1_endpoints hfan (show (v2, v3) ∈ dart1OfFan V E from he23)).2.2
  have h30 : v3 ≠ v0 := (mem_dart1_endpoints hfan (show (v3, v0) ∈ dart1OfFan V E from he30)).2.2
  -- FF = {d0, d1, d2, d3}
  have hFF_eq4 : FF = {d0, d1, d2, d3} := by
    ext y
    rw [hFFeq]
    constructor
    · rintro ⟨n, rfl⟩
      have hmod : (f ^ n) x0 = (f ^ (n % 4)) x0 := by
        conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, Equiv.Perm.mul_apply, pow_mul, hord.2, one_pow, Equiv.Perm.one_apply]
      rw [hmod]
      have hlt : n % 4 < 4 := Nat.mod_lt n (by omega)
      interval_cases (n % 4) <;> simp [d0, d1, d2, d3]
    · intro hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  -- Since FF.ncard = 4 and FF = {d0, d1, d2, d3}, the 4 darts are pairwise distinct!
  have hd_disj : d0 ≠ d1 ∧ d0 ≠ d2 ∧ d0 ≠ d3 ∧ d1 ≠ d2 ∧ d1 ≠ d3 ∧ d2 ≠ d3 := by
    have hcard4 : ({d0, d1, d2, d3} : Set (V3 × V3)).ncard = 4 := hFF_eq4 ▸ hFF_card
    have hle3 : ∀ a b c : V3 × V3, ({a, b, c} : Set (V3 × V3)).ncard ≤ 3 := fun a b c => by
      calc ({a, b, c} : Set (V3 × V3)).ncard
          ≤ ({b, c} : Set (V3 × V3)).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ ({c} : Set (V3 × V3)).ncard + 1 + 1 := by linarith [Set.ncard_insert_le b ({c} : Set (V3 × V3))]
        _ = 3 := by rw [Set.ncard_singleton]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h] at hcard4
      have : ({d1, d1, d2, d3} : Set (V3 × V3)) = {d1, d2, d3} := by ext; simp
      rw [this] at hcard4; linarith [hle3 d1 d2 d3]
    · intro h; rw [h] at hcard4
      have : ({d2, d1, d2, d3} : Set (V3 × V3)) = {d1, d2, d3} := by ext; simp [or_comm]
      rw [this] at hcard4; linarith [hle3 d1 d2 d3]
    · intro h; rw [h] at hcard4
      have : ({d3, d1, d2, d3} : Set (V3 × V3)) = {d1, d2, d3} := by ext; simp [or_comm]
      rw [this] at hcard4; linarith [hle3 d1 d2 d3]
    · intro h; rw [h] at hcard4
      have : ({d0, d2, d2, d3} : Set (V3 × V3)) = {d0, d2, d3} := by ext; simp
      rw [this] at hcard4; linarith [hle3 d0 d2 d3]
    · intro h; rw [h] at hcard4
      have : ({d0, d3, d2, d3} : Set (V3 × V3)) = {d0, d2, d3} := by ext; simp [or_comm]
      rw [this] at hcard4; linarith [hle3 d0 d2 d3]
    · intro h; rw [h] at hcard4
      have : ({d0, d1, d3, d3} : Set (V3 × V3)) = {d0, d1, d3} := by ext; simp
      rw [this] at hcard4; linarith [hle3 d0 d1 d3]
  -- Also d0 ≠ d2 and d1 ≠ d3 imply v0 ≠ v2 and v1 ≠ v3!
  -- Proof: H.darts = FF ∪ H.nodeMap '' FF (from Dih2k) and H.nodeMap (v, w) = (v, sigmaFan v w).
  -- Actually even simpler: every vertex u ∈ V has (ee u E).ncard = 2 and H.darts = dart1OfFan V E has 8 elements,
  -- while FF ⊆ dart1OfFan V E has 4 elements, and if v0 = v2, then at v0 we have neighbors v1, v3 (and v1, v3 again)
  -- Wait: if v0 = v2, then d0 = (v0, v1) and d2 = (v0, v3), AND d1 = (v1, v0), d3 = (v3, v0)!
  -- Then d1 = eFanPair d0 = (v1, v0) and d3 = eFanPair d2 = (v3, v0), so ALL 4 darts in FF only touch {v0, v1, v3} (≤ 3 vertices!).
  -- And what about H.nodeMap '' FF? H.nodeMap keeps the first coordinate!
  -- So EVERY dart in H.darts = FF ∪ H.nodeMap '' FF has first coordinate in {v0, v1, v2, v3}!!
  have hV_sub : V ⊆ {v0, v1, v2, v3} := by
    intro u hu
    have hne_ee : (ee u E).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hdeg u hu]; omega)
    obtain ⟨w, hw⟩ := hne_ee
    have huwD : (u, w) ∈ (H.darts : Set (V3 × V3)) := by rw [hD_coe]; exact hw
    have hcov := hdih.2.1 x0 hx0D
    rw [← hFFeq] at hcov
    rw [← hcov] at huwD
    rcases huwD with hmem | ⟨y, hy, hyEq⟩
    · rw [hFF_eq4] at hmem
      rcases hmem with h | h | h | h <;>
        (have hfst := congrArg Prod.fst h; simp only [hd0_eq, hd1_eq, hd2_eq, hd3_eq] at hfst; simp [hfst])
    · have hyD : y ∈ dart1OfFan V E := hD_coe ▸ hFF_sub_D hy
      have hn : H.nodeMap y = nFanPair 0 V E y := by
        dsimp [H, hypermapOfFan]
        exact apply_extendPerm_of_mem (by rw [(finite_dart1_fan hfan).coe_toFinset]; exact hyD)
      rw [hn] at hyEq
      have hu_eq : u = y.1 := (Prod.mk.inj hyEq).1.symm
      rw [hu_eq]
      rw [hFF_eq4] at hy
      rcases hy with h | h | h | h <;>
        (have hfst := congrArg Prod.fst h; simp only [hd0_eq, hd1_eq, hd2_eq, hd3_eq] at hfst; simp [hfst])
  have hsub_V : ({v0, v1, v2, v3} : Set V3) ⊆ V := by
    intro u hu
    rcases hu with rfl | rfl | rfl | rfl
    · have h0 := hd_in_dart1 0; rw [show (f ^ 0) x0 = (v0, v1) from hd0_eq] at h0; exact (mem_dart1_endpoints hfan h0).1
    · have h1 := hd_in_dart1 1; rw [show (f ^ 1) x0 = (v1, v2) from hd1_eq] at h1; exact (mem_dart1_endpoints hfan h1).1
    · have h2 := hd_in_dart1 2; rw [show (f ^ 2) x0 = (v2, v3) from hd2_eq] at h2; exact (mem_dart1_endpoints hfan h2).1
    · have h3 := hd_in_dart1 3; rw [show (f ^ 3) x0 = (v3, v0) from hd3_eq] at h3; exact (mem_dart1_endpoints hfan h3).1
  have hV_eq : V = {v0, v1, v2, v3} := Set.Subset.antisymm hV_sub hsub_V
  -- From V = {v0, v1, v2, v3} and V.ncard = 4, v0, v1, v2, v3 are pairwise distinct!
  have hv_le3 : ∀ a b c : V3, ({a, b, c} : Set V3).ncard ≤ 3 := fun a b c => by
    calc ({a, b, c} : Set V3).ncard
        ≤ ({b, c} : Set V3).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ ({c} : Set V3).ncard + 1 + 1 := by linarith [Set.ncard_insert_le b ({c} : Set V3)]
      _ = 3 := by rw [Set.ncard_singleton]
  have h02 : v0 ≠ v2 := by
    intro h; rw [hV_eq, h] at hcard
    have : ({v2, v1, v2, v3} : Set V3) = {v1, v2, v3} := by ext; simp [or_comm]
    rw [this] at hcard; linarith [hv_le3 v1 v2 v3]
  have h13 : v1 ≠ v3 := by
    intro h; rw [hV_eq, h] at hcard
    have : ({v0, v3, v2, v3} : Set V3) = {v0, v2, v3} := by ext; simp [or_comm]
    rw [this] at hcard; linarith [hv_le3 v0 v2 v3]
  -- Each vertex has exact 2-element neighborhood ee v_i E = {v_{i+1}, v_{i-1}}!
  have hee_eq : ∀ {a b c : V3}, a ∈ V → b ≠ c → {a, b} ∈ E → {a, c} ∈ E → ee a E = {b, c} := by
    intro a b c ha hbc hab hac
    have hsub2 : ({b, c} : Set V3) ⊆ ee a E := by
      intro z hz; rcases hz with rfl | rfl <;> assumption
    have hfin : (ee a E).Finite := hfan.2.2.1.1.subset (fun w hw => hfan.1 (Set.mem_sUnion.mpr ⟨{a, w}, hw, by simp⟩))
    have hc1 : ({b, c} : Set V3).ncard = 2 := Set.ncard_pair hbc
    have hc2 : (ee a E).ncard = 2 := hdeg a ha
    exact (Set.eq_of_subset_of_ncard_le hsub2 (by omega) hfin).symm
  have hee0 : ee v0 E = {v1, v3} := hee_eq (hsub_V (by simp)) h13 he01 (by simpa [Set.pair_comm] using he30)
  have hee1 : ee v1 E = {v2, v0} := hee_eq (hsub_V (by simp)) h02.symm he12 (by simpa [Set.pair_comm] using he01)
  have hee2 : ee v2 E = {v3, v1} := hee_eq (hsub_V (by simp)) h13.symm he23 (by simpa [Set.pair_comm] using he12)
  have hee3 : ee v3 E = {v0, v2} := hee_eq (hsub_V (by simp)) h02 he30 (by simpa [Set.pair_comm] using he23)
  -- Non-edges!
  have hne02 : {v0, v2} ∉ E := by
    intro h; have : v2 ∈ ee v0 E := h; rw [hee0] at this
    rcases this with h1 | h3
    · exact h12 h1.symm
    · exact h23 h3
  have hne13 : {v1, v3} ∉ E := by
    intro h; have : v3 ∈ ee v1 E := h; rw [hee1] at this
    rcases this with h2 | h0
    · exact h23 h2.symm
    · exact h30 h0
  -- sigmaFan at all 4 darts
  have hs0 := (sigmaFan_of_two hfan h13 hee0).1
  have hs1 := (sigmaFan_of_two hfan h02.symm hee1).1
  have hs2 := (sigmaFan_of_two hfan h13.symm hee2).1
  have hs3 := (sigmaFan_of_two hfan h02 hee3).1
  -- azimInFan and wedgeInFanGe simplify cleanly!
  have haz_simp : ∀ {a b c : V3}, a ∈ V → sigmaFan 0 Set.univ E a b = c →
      azimInFan (a, b) E = azim 0 a b c ∧ wedgeInFanGe (a, b) E = wedgeGe 0 a b c := by
    intro a b c ha hs
    have hgt : 1 < (ee a E).ncard := by rw [hdeg a ha]; omega
    exact ⟨by unfold azimInFan; simp [hgt, hs], by unfold wedgeInFanGe; simp [hgt, hs]⟩
  have hA0 := haz_simp (hsub_V (by simp)) hs0
  have hA1 := haz_simp (hsub_V (by simp)) hs1
  have hA2 := haz_simp (hsub_V (by simp)) hs2
  have hA3 := haz_simp (hsub_V (by simp)) hs3
  -- Convexity at all 4 darts
  have hc0 := hconv d0 (by rw [hFF_eq4]; simp); rw [hd0_eq, hA0.1, hA0.2] at hc0
  have hc1 := hconv d1 (by rw [hFF_eq4]; simp); rw [hd1_eq, hA1.1, hA1.2] at hc1
  have hc2 := hconv d2 (by rw [hFF_eq4]; simp); rw [hd2_eq, hA2.1, hA2.2] at hc2
  have hc3 := hconv d3 (by rw [hFF_eq4]; simp); rw [hd3_eq, hA3.1, hA3.2] at hc3
  -- Non-collinearity of the 4 edges from fan6
  have hfan6 := hfan.2.2.2.2.1
  have hnc01 : ¬ Collinear3 0 v0 v1 := hfan6 {v0, v1} he01
  have hnc12 : ¬ Collinear3 0 v1 v2 := hfan6 {v1, v2} he12
  have hnc23 : ¬ Collinear3 0 v2 v3 := hfan6 {v2, v3} he23
  have hnc30 : ¬ Collinear3 0 v3 v0 := hfan6 {v3, v0} he30
  -- Evaluate tauFun V E FF
  have htau : tauFun V E FF =
      rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
      rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 -
      2 * (Real.pi + sol0) := by
    unfold tauFun
    rw [hFF_card]
    have hfinFF : FF.Finite := by rw [hFF_eq4]; exact Set.toFinite _
    unfold setSum
    rw [dif_pos hfinFF]
    have hfs : hfinFF.toFinset = {d0, d1, d2, d3} := by
      ext y; simp [hFF_eq4]
    rw [hfs, Finset.sum_insert (by simp [hd_disj.1, hd_disj.2.1, hd_disj.2.2.1]),
        Finset.sum_insert (by simp [hd_disj.2.2.2.1, hd_disj.2.2.2.2.1]),
        Finset.sum_insert (by simp [hd_disj.2.2.2.2.2]),
        Finset.sum_singleton]
    rw [hd0_eq, hd1_eq, hd2_eq, hd3_eq, hA0.1, hA1.1, hA2.1, hA3.1]
    simp only [rho_rho_fun]
    norm_num
    ring
  refine ⟨v0, v1, v2, v3, h01, h02, h30.symm, h12, h13, h23, hV_eq,
    ⟨he01, he12, he23, he30⟩, ⟨hne02, hne13⟩,
    ⟨hnc01, hnc12, hnc23, hnc30⟩,
    ⟨hc0.1, hc0.2 (hsub_V (by simp))⟩,
    ⟨hc1.1, hc1.2 (hsub_V (by simp))⟩,
    ⟨hc2.1, hc2.2 (hsub_V (by simp))⟩,
    ⟨hc3.1, hc3.2 (hsub_V (by simp))⟩,
    htau⟩

/-! ## 6. Exact 2-Triangle Diagonal Splits & 4-Triangle Lagrange Telescoping Identity -/

/-- Exact 4-gon diagonal splits (`tauFun = tau3 T1 + tau3 T2 = tau3 T3 + tau3 T4`)
and 4-triangle dihedral telescoping identities! -/
theorem quad_splits_and_lagrange {v0 v1 v2 v3 : V3}
    (hv0 : v0 ≠ 0) (hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0) (hv3 : v3 ≠ 0)
    (h01 : ¬ Collinear3 0 v0 v1) (h12 : ¬ Collinear3 0 v1 v2)
    (h23 : ¬ Collinear3 0 v2 v3) (h30 : ¬ Collinear3 0 v3 v0)
    (h02 : ¬ Collinear3 0 v0 v2) (h13 : ¬ Collinear3 0 v1 v3)
    (hc0 : azim 0 v0 v1 v3 ≤ Real.pi ∧ v2 ∈ wedgeGe 0 v0 v1 v3)
    (hc1 : azim 0 v1 v2 v0 ≤ Real.pi ∧ v3 ∈ wedgeGe 0 v1 v2 v0)
    (hc2 : azim 0 v2 v3 v1 ≤ Real.pi ∧ v0 ∈ wedgeGe 0 v2 v3 v1)
    (hc3 : azim 0 v3 v0 v2 ≤ Real.pi ∧ v1 ∈ wedgeGe 0 v3 v0 v2) :
    let T := rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
             rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 -
             2 * (Real.pi + sol0)
    (T = tau3 v1 v2 v0 + tau3 v3 v0 v2) ∧
    (T = tau3 v2 v3 v1 + tau3 v0 v1 v3) ∧
    (∀ cDih r1 : ℝ,
      let F (a b c : V3) : ℝ :=
        (1 / 2) * tau3 a b c +
        cDih * (dihV 0 a b c - dihV 0 b c a - dihV 0 c a b) +
        r1 * (2 * ‖a‖ - ‖b‖ - ‖c‖)
      T = F v1 v2 v0 + F v3 v0 v2 + F v2 v3 v1 + F v0 v1 v3) := by
  have h10 : ¬ Collinear3 0 v1 v0 := fun h => h01 (by simpa [Collinear3, Set.pair_comm] using h)
  have h21 : ¬ Collinear3 0 v2 v1 := fun h => h12 (by simpa [Collinear3, Set.pair_comm] using h)
  have h32 : ¬ Collinear3 0 v3 v2 := fun h => h23 (by simpa [Collinear3, Set.pair_comm] using h)
  have h03 : ¬ Collinear3 0 v0 v3 := fun h => h30 (by simpa [Collinear3, Set.pair_comm] using h)
  have h20 : ¬ Collinear3 0 v2 v0 := fun h => h02 (by simpa [Collinear3, Set.pair_comm] using h)
  have h31 : ¬ Collinear3 0 v3 v1 := fun h => h13 (by simpa [Collinear3, Set.pair_comm] using h)
  -- At v0: azim 0 v0 v1 v3 = dihV 0 v0 v1 v2 + dihV 0 v0 v2 v3 = dihV 0 v0 v1 v3
  have ha0_add : azim 0 v0 v1 v3 = azim 0 v0 v1 v2 + azim 0 v0 v2 v3 :=
    azim_add_of_le hv0 h01 h02 h03 hc0.2.2
  have ha0_d : azim 0 v0 v1 v3 = dihV 0 v0 v1 v3 := azim_eq_dihV_of_le_pi h01 h03 hc0.1
  have ha0_1 : azim 0 v0 v1 v2 = dihV 0 v0 v1 v2 :=
    azim_eq_dihV_of_le_pi h01 h02 (le_trans hc0.2.2 hc0.1)
  have ha0_2 : azim 0 v0 v2 v3 = dihV 0 v0 v2 v3 :=
    azim_eq_dihV_of_le_pi h02 h03 (by linarith [azim_nonneg 0 v0 v1 v2, ha0_add, hc0.1])
  -- At v1: azim 0 v1 v2 v0 = dihV 0 v1 v2 v3 + dihV 0 v1 v3 v0 = dihV 0 v1 v2 v0
  have ha1_add : azim 0 v1 v2 v0 = azim 0 v1 v2 v3 + azim 0 v1 v3 v0 :=
    azim_add_of_le hv1 h12 h13 h10 hc1.2.2
  have ha1_d : azim 0 v1 v2 v0 = dihV 0 v1 v2 v0 := azim_eq_dihV_of_le_pi h12 h10 hc1.1
  have ha1_1 : azim 0 v1 v2 v3 = dihV 0 v1 v2 v3 :=
    azim_eq_dihV_of_le_pi h12 h13 (le_trans hc1.2.2 hc1.1)
  have ha1_2 : azim 0 v1 v3 v0 = dihV 0 v1 v3 v0 :=
    azim_eq_dihV_of_le_pi h13 h10 (by linarith [azim_nonneg 0 v1 v2 v3, ha1_add, hc1.1])
  -- At v2: azim 0 v2 v3 v1 = dihV 0 v2 v3 v0 + dihV 0 v2 v0 v1 = dihV 0 v2 v3 v1
  have ha2_add : azim 0 v2 v3 v1 = azim 0 v2 v3 v0 + azim 0 v2 v0 v1 :=
    azim_add_of_le hv2 h23 h20 h21 hc2.2.2
  have ha2_d : azim 0 v2 v3 v1 = dihV 0 v2 v3 v1 := azim_eq_dihV_of_le_pi h23 h21 hc2.1
  have ha2_1 : azim 0 v2 v3 v0 = dihV 0 v2 v3 v0 :=
    azim_eq_dihV_of_le_pi h23 h20 (le_trans hc2.2.2 hc2.1)
  have ha2_2 : azim 0 v2 v0 v1 = dihV 0 v2 v0 v1 :=
    azim_eq_dihV_of_le_pi h20 h21 (by linarith [azim_nonneg 0 v2 v3 v0, ha2_add, hc2.1])
  -- At v3: azim 0 v3 v0 v2 = dihV 0 v3 v0 v1 + dihV 0 v3 v1 v2 = dihV 0 v3 v0 v2
  have ha3_add : azim 0 v3 v0 v2 = azim 0 v3 v0 v1 + azim 0 v3 v1 v2 :=
    azim_add_of_le hv3 h30 h31 h32 hc3.2.2
  have ha3_d : azim 0 v3 v0 v2 = dihV 0 v3 v0 v2 := azim_eq_dihV_of_le_pi h30 h32 hc3.1
  have ha3_1 : azim 0 v3 v0 v1 = dihV 0 v3 v0 v1 :=
    azim_eq_dihV_of_le_pi h30 h31 (le_trans hc3.2.2 hc3.1)
  have ha3_2 : azim 0 v3 v1 v2 = dihV 0 v3 v1 v2 :=
    azim_eq_dihV_of_le_pi h31 h32 (by linarith [azim_nonneg 0 v3 v0 v1, ha3_add, hc3.1])
  -- Collect the 4 dihedral splitting identities
  have hd0 : dihV 0 v0 v1 v3 = dihV 0 v0 v1 v2 + dihV 0 v0 v2 v3 := by linarith
  have hd1 : dihV 0 v1 v2 v0 = dihV 0 v1 v2 v3 + dihV 0 v1 v3 v0 := by linarith
  have hd2 : dihV 0 v2 v3 v1 = dihV 0 v2 v3 v0 + dihV 0 v2 v0 v1 := by linarith
  have hd3 : dihV 0 v3 v0 v2 = dihV 0 v3 v0 v1 + dihV 0 v3 v1 v2 := by linarith
  have hsplit02 :
      rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
      rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 - 2 * (Real.pi + sol0) =
      tau3 v1 v2 v0 + tau3 v3 v0 v2 := by
    unfold tau3
    rw [ha0_d, ha1_d, ha2_d, ha3_d, hd0, hd2]
    ring
  have hsplit13 :
      rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
      rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 - 2 * (Real.pi + sol0) =
      tau3 v2 v3 v1 + tau3 v0 v1 v3 := by
    unfold tau3
    rw [ha0_d, ha1_d, ha2_d, ha3_d, hd1, hd3]
    ring
  refine ⟨hsplit02, hsplit13, fun cDih r1 => ?_⟩
  dsimp only
  -- Note dihV symmetry in last two args is NOT even needed because every triple matches cyclic order!
  -- Wait: check exact arg order in each F(a, b, c):
  -- F v1 v2 v0 uses dihV 0 v1 v2 v0 (apex), dihV 0 v2 v0 v1 (base1), dihV 0 v0 v1 v2 (base2)!
  -- F v3 v0 v2 uses dihV 0 v3 v0 v2 (apex), dihV 0 v0 v2 v3 (base1), dihV 0 v2 v3 v0 (base2)!
  -- F v2 v3 v1 uses dihV 0 v2 v3 v1 (apex), dihV 0 v3 v1 v2 (base1), dihV 0 v1 v2 v3 (base2)!
  -- F v0 v1 v3 uses dihV 0 v0 v1 v3 (apex), dihV 0 v1 v3 v0 (base1), dihV 0 v3 v0 v1 (base2)!
  -- EVERY SINGLE DIHEDRAL ARGUMENT MATCHES `hd0, hd1, hd2, hd3` VERBATIM WITHOUT EVEN SYMMETRY!!
  linear_combination (1 / 2) * hsplit02 + (1 / 2) * hsplit13 -
    cDih * hd0 - cDih * hd1 - cDih * hd2 - cDih * hd3

end Kepler.Text.Local.QuadDirect
