module

public import Oler.ContactTime

/-! Radial projection at distance at least a is 1/a-Lipschitz. This controls the projected directions using actual exposed area. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric Edge Slicing

open Local
local instance : IsProbabilityMeasure angular := angular_prob

theorem direction_distance {x y : Space} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x-y‖^2 = (‖x‖-‖y‖)^2 + ‖x‖*‖y‖*‖direction x-direction y‖^2 := by
  have hn (v : Space) (h : v ≠ 0) : ‖direction v‖ = 1 :=
    by simpa [unit,mem_sphere] using unit_mem h
  have he : ⟪x,y⟫ = ‖x‖*(‖y‖*⟪direction x,direction y⟫) := by
    rw [← real_inner_smul_right,← real_inner_smul_left,radial_id,radial_id]
  rw [norm_sub_sq_real,norm_sub_sq_real (direction x),he,hn x hx,hn y hy]
  ring

theorem radial_lip {h : Space} {S : Set Space} {a : ℝ}
    (ha : 0 < a) (hs : ∀ x ∈ S, a ≤ ‖x-h‖) :
    LipschitzOnWith ⟨a⁻¹, by positivity⟩ (radial h) S := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  have h₁ := hs x hx
  have h₂ := hs y hy
  have ht := direction_distance (norm_pos_iff.mp (ha.trans_le h₁)) (norm_pos_iff.mp (ha.trans_le h₂))
  rw [sub_sub_sub_cancel_right] at ht
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ ha.le (norm_nonneg _))
    (sq_nonneg ‖direction (x-h)-direction (y-h)‖)
  change dist (radial h x) (radial h y) ≤ a⁻¹ * dist x y
  rw [dist_eq_norm,dist_eq_norm,radial,radial,le_inv_mul_iff₀ ha,
    ← sq_le_sq₀ (by positivity) (norm_nonneg _),mul_pow]
  linarith only [hh,ht,sq_nonneg (‖x-h‖-‖y-h‖)]

theorem radial_area {h : Space} {A S : Set Space} {a : ℝ}
    (ha : 0 < a) (hs : ∀ x ∈ A, a ≤ ‖x-h‖) (hp : S ⊆ radial h '' A)
    (hf : (μH[2] : Measure Space) A ≠ ⊤) :
    16 * a^2 * angular.real S ≤ (μH[2] : Measure Space).real A := by
  have he := (radial_lip ha hs).hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [ENNReal.rpow_two] at he
  have hm := (measure_mono hp).trans he
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hf) hm
  erw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal] at ht
  have hh : 16 * angular.real S ≤ (a⁻¹)^2 * (μH[2] : Measure Space).real A :=
    (solid_area (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hf) hm)).trans ht
  rw [inv_pow,le_inv_mul_iff₀ (by positivity)] at hh
  linarith only [hh]

theorem surface_real (Y : Finset Space) {A : Set Space} (ha : MeasurableSet A) :
    (surface Y).real A = π/4 * (μH[2] : Measure Space).real (A ∩ frontier (covered Y)) := by
  rw [surface,surfaceMeasure,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by positivity),measureReal_restrict_apply ha]

theorem Hfinite {Y : Finset Space} [IsFiniteMeasure (surface Y)] {A : Set Space}
    (ha : MeasurableSet A) : (μH[2] : Measure Space) (A ∩ frontier (covered Y)) ≠ ⊤ := by
  have h := measure_ne_top (surface Y) A
  rw [surface,surfaceMeasure,smul_apply,smul_eq_mul,Measure.restrict_apply ha] at h
  intro he
  rw [he,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at h
  exact h rfl

theorem visible_area {Y : Finset Space} [IsFiniteMeasure (surface Y)]
    {h : Space} {S : Set Space} {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1/2)
    (hm : MeasurableSet S) (hs : S ⊆ blocked Y h b \ blocked Y h a) :
    4*π * (a^2 * angular.real S) ≤ (surface Y).real (patch h S) := by
  rcases ha.eq_or_lt with h₀|h₀
  · rw [← h₀,zero_pow (by norm_num : 2 ≠ 0),zero_mul,mul_zero]
    exact measureReal_nonneg
  have hf := Hfinite (Y := Y) (patch_meas h hm)
  have hsub : band Y h S a ⊆ patch h S ∩ frontier (covered Y) := inter_subset_left
  have he := (radial_area (A := band Y h S a) (h := h) h₀ (fun _ hx => hx.2) (projects ha hb hs)
    (ne_top_of_le_ne_top hf (measure_mono hsub))).trans (measureReal_mono hsub hf)
  rw [surface_real Y (patch_meas h hm)]
  linarith only [mul_le_mul_of_nonneg_left he pi_pos.le]

end Oler.Rays
