module

public import Oler.CapMass

/-! A self-contained weighted bound of 15. Directions at radius 433/500 lying in open half-balls cannot be shared by separated centers. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric Edge Slicing

local instance : IsProbabilityMeasure angular := angular_prob

def assigned (d : Space) :=
  if ‖d‖ ≤ 63/50 then polarCap d (1 - 2/15 * kiss ‖d‖) else ∅

theorem assigned_meas (d : Space) : MeasurableSet (assigned d) := by
  unfold assigned
  split
  · exact cap_meas _ _
  · exact MeasurableSet.empty

theorem assigned_mass {d : Space} (hd : 1 ≤ ‖d‖) :
    angular.real (assigned d) = kiss ‖d‖ / 15 := by
  unfold assigned
  split
  · rw [cap_mass (by linarith) (by linarith [kiss_le_one hd]) (by linarith [kiss_nonneg ‖d‖])]
    ring
  · rename_i he
    have hz : kiss ‖d‖ = 0 := max_eq_left (by linarith)
    rw [hz,zero_div,measureReal_empty]

theorem in_half_ball {d n : Space} (hd : 1 ≤ ‖d‖) (hn : n ∈ assigned d) :
    dist ((433/500:ℝ) • n) d < 1/2 := by
  unfold assigned at hn
  split at hn
  · rename_i hu
    obtain ⟨hn,hh⟩ := hn
    have hk : kiss ‖d‖ = (63/50-‖d‖)/(13/50) := max_eq_right (by linarith)
    rw [hk] at hh
    rw [← sq_lt_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      dist_eq_norm,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num :
        (0:ℝ) < 433/500),hn,real_inner_smul_left]
    linarith only [hh,hd,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu)]
  · contradiction

theorem fifteen {Y : Finset Space} (hy : UnitSet Y) {h : Space}
    (sep : ∀ q ∈ Y, 1 ≤ ‖q-h‖) : (∑ q ∈ Y, kiss ‖q-h‖) ≤ 15 := by
  let A (q : Space) := assigned (q-h)
  have hd : (Y : Set Space).PairwiseDisjoint A := by
    intro q hq r hr hne
    apply Set.disjoint_left.mpr
    intro n hn hm
    have h₁ := in_half_ball (sep q hq) hn
    have h₂ := in_half_ball (sep r hr) hm
    have ht := dist_triangle (q-h) ((433/500:ℝ) • n) (r-h)
    rw [dist_comm (q-h) ((433/500:ℝ) • n),dist_eq_norm (q-h) (r-h),sub_sub_sub_cancel_right] at ht
    have hl := hy hq hr hne
    nlinarith [norm_nonneg (q-r)]
  have he := measureReal_biUnion_finset (μ := angular) hd (fun _ _ => assigned_meas _)
  have hv : angular.real (⋃ q ∈ Y, A q) ≤ 1 := by
    have h₀ := measureReal_mono (μ := angular) (subset_univ (⋃ q ∈ Y, A q))
    rwa [measureReal_def angular univ,measure_univ,ENNReal.toReal_one] at h₀
  rw [he,Finset.sum_congr rfl (fun q hq => assigned_mass (sep q hq)),← Finset.sum_div] at hv
  linarith only [hv]

theorem distant_total (a : HalfPacking) {p} (hp : p ∈ a.S) :
    (∑ q ∈ a.Y.erase (loc p), single angular (q-loc (mirror p))) ≤
      15*(slope*(u-start)^2/2) := by
  let B := a.Y.erase (loc p)
  have sep (q) (hq : q ∈ B) : 1 ≤ ‖q-loc (mirror p)‖ := by
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hq
    rw [norm_sub_rev,← dist_eq_norm]
    exact Slicing.clearance a hp hm hn
  have hu : UnitSet B := fun _ h₁ _ h₂ =>
    a.packingY (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂)
  have hx := Finset.sum_le_sum (fun q hq => distant angular_cap (sep q hq))
  rw [← Finset.mul_sum] at hx
  apply hx.trans
  rw [mul_comm (15:ℝ)]
  apply mul_le_mul_of_nonneg_left (fifteen hu sep)
  have hr := scales.2.2.2
  have hρ : 0 < rho := by linarith [rho_bounds.1]
  unfold slope u
  positivity

end Oler.Rays
