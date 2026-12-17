module

public import Oler.Difference

/-! Integrated quadratic error of the symmetric gauge difference.
All constants depend only on the two radii. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler
open MeasureTheory Real Set Metric

def meanCoeff (r s : ℝ) := shellCoeff r s * bulk3.real (closedBall 0 (2*s+37)) * 4/r

namespace Round
variable {K : Set Space} {r s : ℝ} (k : Round K r s)

def defect (u x : Space) := k.second (x-k.center) u
theorem defect_int (u : Space) : Integrable (k.defect u) (surfaceMeasure K) := by
  have := k.finite
  have hc : Continuous (k.defect u) := (k.second_cont u).comp (continuous_id.sub continuous_const)
  apply (integrable_const (2*‖u‖/r)).mono' hc.aestronglyMeasurable
  filter_upwards with x
  let z := x-k.center
  have h₁ := k.lip (z+u) z
  have h₂ := k.lip (z-u) z
  rw [dist_eq_norm,add_sub_cancel_left] at h₁
  rw [dist_eq_norm,sub_sub_cancel_left,norm_neg] at h₂
  change ‖k.second z u‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (k.second_nonneg _ _),second,mul_div_assoc]
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2]

theorem mean_defect {u : Space} (hu : ‖u‖ ≤ 18) :
    (∫ x, k.defect u x ∂surfaceMeasure K) ≤ meanCoeff r s * ‖u‖^2 := by
  have := k.finite
  have hp := shellCoeff_pos k.pos s
  let v := (2:ℝ) • u
  have hv : ‖v‖ = 2*‖u‖ := by simp [v,norm_smul]
  have hi : Integrable (k.weighted v) (ENNReal.ofReal (shellCoeff r s) • bulk3) :=
    (k.weighted_int v).smul_measure ENNReal.ofReal_ne_top
  have h₀ : 0 ≤ᵐ[ENNReal.ofReal (shellCoeff r s) • bulk3] k.weighted v :=
    Filter.Eventually.of_forall fun x => mul_nonneg (le_max_left _ _) (k.second_nonneg _ _)
  have hm := integral_mono_measure k.shell_compare h₀ hi
  have hj := (integrable_map_measure (k.weighted_cont v).aestronglyMeasurable
    k.polar_cont.measurable.aemeasurable).mp (hi.mono_measure k.shell_compare)
  calc
    _ = ∫ p, k.defect u p.1 ∂(surfaceMeasure K).prod interval := by
      rw [integral_fun_fst,interval_one,one_smul]
    _ ≤ ∫ p, k.weighted v (k.polar p) ∂(surfaceMeasure K).prod interval := by
      apply integral_mono_ae ((k.defect_int u).comp_fst _) hj
      filter_upwards [polar_ae (K := K)] with p hp'
      have hh : ‖k.polar p‖ ≤ 2*s := by
        rw [polar,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [hp'.2.1] : 0 ≤ p.2)]
        exact mul_le_mul hp'.2.2 (k.bounded hp'.1) (norm_nonneg _) (by norm_num)
      exact (k.second_scale hp'.2 (p.1-k.center) u).trans
        (le_mul_of_one_le_left (k.second_nonneg _ _) ((show 1 ≤ 2*s+1-‖k.polar p‖ by linarith).trans
          (le_max_right _ _)))
    _ = ∫ x, k.weighted v x ∂k.shell :=
      (integral_map k.polar_cont.measurable.aemeasurable (k.weighted_cont v).aestronglyMeasurable).symm
    _ ≤ _ := hm
    _ ≤ _ := by
      rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal hp.le]
      apply (mul_le_mul_of_nonneg_left (k.weighted_bound (by linarith : ‖v‖ ≤ 36)) hp.le).trans_eq
      rw [hv,meanCoeff]
      ring

end Round
end Oler
