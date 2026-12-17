module

public import Oler.Shell

/-! Discrete integration by parts with a Lipschitz cutoff. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler
open MeasureTheory Real Set Metric

def bulk3 : Measure Space := μH[3]

instance bulk3_haar : Measure.IsAddHaarMeasure bulk3 := by
  have h : (Module.finrank ℝ Space : ℝ) = 3 := by simp [Space]
  rw [bulk3,← h]
  infer_instance

def tent (s : ℝ) (x : Space) := max 0 (2*s+1-‖x‖)

theorem tent_cont (s : ℝ) : Continuous (tent s) := by unfold tent; fun_prop
theorem tent_cut {s : ℝ} {x : Space} (hx : 2*s+1 ≤ ‖x‖) : tent s x = 0 :=
  max_eq_left (by linarith)
theorem tent_compact (s : ℝ) : HasCompactSupport (tent s) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*s+1))
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (tent_cut h.le)

theorem tent_lip (s : ℝ) (x y : Space) : |tent s x - tent s y| ≤ dist x y := by
  have h := abs_le.mp (abs_norm_sub_norm_le x y)
  rw [dist_eq_norm]
  unfold tent
  rcases le_total 0 (2*s+1-‖x‖) with h₁|h₁ <;>
    rcases le_total 0 (2*s+1-‖y‖) with h₂|h₂ <;>
    simp [max_def] <;> split_ifs <;> apply abs_le.mpr <;>
    constructor <;> linarith [norm_nonneg (x-y)]

namespace Round
variable {K : Set Space} {r s : ℝ} (k : Round K r s)

theorem second_cont (u : Space) : Continuous (fun x => k.second x u) := by
  have hj := k.continuous
  unfold second
  fun_prop

def weighted (u x : Space) := tent s x * k.second x u

theorem weighted_cont (u : Space) : Continuous (k.weighted u) :=
  (tent_cont s).mul (k.second_cont u)

theorem weighted_int (u : Space) : Integrable (k.weighted u) bulk3 :=
  (k.weighted_cont u).integrable_of_hasCompactSupport
    ((tent_compact s).mul_right (f' := fun x => k.second x u))

theorem by_parts (u : Space) :
    (∫ x, k.weighted u x ∂bulk3) =
      ∫ x, (tent s x - tent s (x+u)) * (k.j (x+u)-k.j x) ∂bulk3 := by
  let f (x : Space) := k.j (x+u)-k.j x
  have hf : Continuous f := (k.continuous.comp (continuous_id.add continuous_const)).sub k.continuous
  have hi : Integrable (fun x => tent s x * f x) bulk3 :=
    ((tent_cont s).mul hf).integrable_of_hasCompactSupport ((tent_compact s).mul_right (f' := f))
  have hm : Integrable (fun x => tent s x * f (x-u)) bulk3 :=
    ((tent_cont s).mul (hf.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      ((tent_compact s).mul_right (f' := fun x => f (x-u)))
  have hp : Integrable (fun x => tent s (x+u) * f x) bulk3 :=
    (((tent_cont s).comp (continuous_id.add continuous_const)).mul hf).integrable_of_hasCompactSupport
      (((tent_compact s).comp_homeomorph (Homeomorph.addRight u)).mul_right (f' := f))
  have he : (∫ x, tent s (x+u) * f x ∂bulk3) = ∫ x, tent s x * f (x-u) ∂bulk3 := by
    simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (μ := bulk3) (fun x => tent s x * f (x-u)) u)
  calc
    _ = ∫ x, tent s x * f x - tent s x * f (x-u) ∂bulk3 := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [weighted,second,f,sub_add_cancel]
      ring
    _ = ∫ x, tent s x * f x - tent s (x+u) * f x ∂bulk3 := by
      rw [integral_sub hi hm,integral_sub hi hp,he]
    _ = _ := by simp only [sub_mul,f]

theorem weighted_bound {u : Space} (hu : ‖u‖ ≤ 36) :
    (∫ x, k.weighted u x ∂bulk3) ≤ bulk3.real (closedBall 0 (2*s+37)) * (‖u‖^2/r) := by
  let B : Set Space := closedBall 0 (2*s+37)
  let f (x : Space) := (tent s x - tent s (x+u)) * (k.j (x+u)-k.j x)
  have hc : Continuous f := by
    have hj := k.continuous
    have ht := tent_cont s
    unfold f
    fun_prop
  have hz (x) (hx : x ∉ B) : f x = 0 := by
    simp only [B,mem_closedBall,dist_zero_right,not_le] at hx
    have ha : ‖x‖ ≤ ‖x+u‖+‖u‖ := by simpa using norm_sub_le (x+u) u
    have h : 2*s+1 ≤ ‖x+u‖ := by linarith
    unfold f; rw [tent_cut h,tent_cut (by linarith : 2*s+1 ≤ ‖x‖),sub_zero,zero_mul]
  have hi : Integrable f bulk3 := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*s+37))
      (fun x hx => Classical.byContradiction fun h => hx (hz x h)))
  have hb : MeasurableSet B := measurableSet_closedBall
  have h₁ : Integrable (B.indicator (fun _ => ‖u‖^2/r)) bulk3 :=
    (integrableOn_const (isCompact_closedBall _ _ |>.measure_lt_top.ne)).integrable_indicator hb
  rw [k.by_parts]
  apply le_trans (integral_mono hi h₁ ?_)
  · rw [integral_indicator_const _ hb,smul_eq_mul]
  intro x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    apply (le_abs_self _).trans
    unfold f; rw [abs_mul]
    apply (mul_le_mul (tent_lip s x (x+u)) (k.lip (x+u) x) (abs_nonneg _) dist_nonneg).trans_eq
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    ring
  · rw [hz x hx,indicator_of_notMem hx]

end Round
end Oler
