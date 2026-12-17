module

public import Oler.PatchDisk

/-! The area of any patch is bounded by that of its enclosing sphere.
Apply metric projection to the intersection with the ball, which may
have empty interior. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler
open MeasureTheory Real Set Metric

theorem patch_cover {K : Set Space} (hk : Body K) (c : Space) {a : ℝ} (ha : 0 < a) :
    μH[2] (closedBall c a ∩ frontier K) ≤ ENNReal.ofReal a ^ (2:ℕ) * μH[2] Rays.unit := by
  let A := closedBall c a ∩ K
  have hc : IsClosed A := isClosed_closedBall.inter hk.1.isClosed
  have hd : Convex ℝ A := (convex_closedBall _ _).inter hk.2.1
  have hs : closedBall c a ∩ frontier K ⊆ frontier A := by
    intro z hz
    exact ⟨subset_closure ⟨hz.1,hk.1.isClosed.frontier_subset hz.2⟩,
      fun hh => hz.2.2 (interior_mono inter_subset_right hh)⟩
  rcases A.eq_empty_or_nonempty with he|he
  · rw [he,frontier_empty] at hs
    rw [subset_empty_iff.mp hs,measure_empty]
    exact zero_le
  choose f h₁ h₂ using exists_norm_eq_iInf_of_complete_convex he hc.isComplete hd
  let p : Nearest A := ⟨f,h₁,fun x => (norm_eq_iInf_iff_real_inner_le_zero hd (h₁ x)).mp (h₂ x)⟩
  have h := p.lip.hausdorffMeasure_image_le (d := 2) (by norm_num) (sphere c a)
  rw [ENNReal.rpow_two,ENNReal.coe_one,one_pow,one_mul] at h
  exact (measure_mono (hs.trans (p.covers hc ha inter_subset_left))).trans
    (h.trans (Rays.sphere_hausdorff c ha))

theorem patch_ball {t : ℝ} (ht : 0 < t) (L : ℝ) (y : Space) :
    patch t L y = closedBall (t⁻¹ • y) (L/t) := by
  ext z
  change dist y (t • z) ≤ L ↔ _
  have dist_comm_aux : ‖y-t • z‖ = ‖z-t⁻¹ • y‖ * t := by
      have hh := norm_smul t (z-t⁻¹ • y)
      rw [Real.norm_eq_abs,abs_of_pos ht,smul_sub,smul_inv_smul₀ ht.ne',norm_sub_rev] at hh
      exact hh.trans (mul_comm _ _)
  rw [mem_closedBall,le_div_iff₀ ht,dist_eq_norm,dist_eq_norm,dist_comm_aux]

theorem patch_upper {K : Set Space} (hk : Body K) {t L : ℝ} (ht : 0 < t) (hl : 0 < L)
    (y : Space) : patchArea (surfaceMeasure K) t L y ≤ surfaceBudget (L/t) := by
  have ha := div_pos hl ht
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    Rays.unit_finite) (patch_cover hk (t⁻¹ • y) ha)
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal ha.le] at he
  rw [patchArea,surfaceMeasure,measureReal_ennreal_smul_apply,
    measureReal_restrict_apply (patch_measurable _ _ _),ENNReal.toReal_ofReal (by positivity),
    patch_ball ht,surfaceBudget]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Oler
