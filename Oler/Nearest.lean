module

public import Oler.SphereArea

/-! Projection to a compact convex set is nonexpansive. Its image of
an enclosing sphere covers the whole frontier, including corners. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler
open MeasureTheory Real Set Metric

structure Nearest (K : Set Space) where
  f : Space → Space
  mem : ∀ x, f x ∈ K
  supports : ∀ x, ∀ y ∈ K, ⟪x-f x,y-f x⟫ ≤ 0

theorem nearest_exists {K : Set Space} (hk : Body K) : Nonempty (Nearest K) := by
  have he : K.Nonempty := hk.2.2.mono interior_subset
  choose f h₁ h₂ using exists_norm_eq_iInf_of_complete_convex he hk.1.isComplete hk.2.1
  exact ⟨f,h₁,fun x => (norm_eq_iInf_iff_real_inner_le_zero hk.2.1 (h₁ x)).mp (h₂ x)⟩

namespace Nearest
variable {K : Set Space} (p : Nearest K)

theorem fix_of_normal {x y : Space} (hy : y ∈ K) (hn : ∀ z ∈ K, ⟪x-y,z-y⟫ ≤ 0) :
    p.f x = y := by
  have h₁ := p.supports x y hy
  have h₂ := hn _ (p.mem x)
  rw [← neg_sub (p.f x) y,inner_neg_right] at h₁
  have he : ‖p.f x-y‖^2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    have h : ⟪p.f x-y,p.f x-y⟫ =
        ⟪x-y,p.f x-y⟫ - ⟪x-p.f x,p.f x-y⟫ := by
      rw [← inner_sub_left,sub_sub_sub_cancel_left]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem fix {x} (hx : x ∈ K) : p.f x = x := p.fix_of_normal hx (by simp)

theorem lip : LipschitzWith 1 p.f := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have h₁ := p.supports x _ (p.mem y)
  have h₂ := p.supports y _ (p.mem x)
  rw [← neg_sub (p.f x) (p.f y),inner_neg_right] at h₁
  have he : ⟪x-y,p.f x-p.f y⟫ = ⟪x-p.f x,p.f x-p.f y⟫ + ‖p.f x-p.f y‖^2 -
      ⟪y-p.f y,p.f x-p.f y⟫ := by
    rw [← real_inner_self_eq_norm_sq,← inner_add_left,← inner_sub_left,
      show x - p.f x + (p.f x-p.f y) - (y-p.f y) = x-y by abel]
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  nlinarith [real_inner_le_norm (x-y) (p.f x-p.f y),norm_nonneg (x-y)]

theorem ray (x : Space) {t : ℝ} (ht : 0 ≤ t) :
    p.f (t • (x-p.f x)+p.f x) = p.f x := by
  apply p.fix_of_normal (p.mem x)
  intro z hz
  rw [add_sub_cancel_right,real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos ht (p.supports x z hz)

theorem extend {c : Space} {r : ℝ} (hr : 0 < r) (hs : K ⊆ closedBall c r)
    {x} (hx : x ∉ K) : p.f x ∈ p.f '' sphere c r := by
  have hd : 0 < ‖x-p.f x‖ := norm_sub_pos_iff.mpr (fun h => hx (h.symm ▸ p.mem x))
  let t := 2*r/‖x-p.f x‖
  have ht : 0 ≤ t := by unfold t; positivity
  let g (a : ℝ) := a • (x-p.f x) + p.f x
  have hp : dist (p.f x) c ≤ r := hs (p.mem x)
  have h₁ : dist (g 0) c ≤ r := by simpa [g] using hp
  have hh : dist (g t) (p.f x) = 2*r := by
    rw [dist_eq_norm,show g t - p.f x = t • (x-p.f x) by simp [g],
      norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact div_mul_cancel₀ _ hd.ne'
  have h₂ : r ≤ dist (g t) c := by
    linarith [dist_triangle_right (g t) (p.f x) c]
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc ht
    (show ContinuousOn (fun a => dist (g a) c) _ by unfold g; fun_prop)
    (show r ∈ Icc (dist (g 0) c) (dist (g t) c) from ⟨h₁,h₂⟩)
  exact ⟨g a,mem_sphere.mpr he,p.ray x ha.1⟩

theorem covers (hc : IsClosed K) {c : Space} {r : ℝ} (hr : 0 < r)
    (hs : K ⊆ closedBall c r) : frontier K ⊆ p.f '' sphere c r := by
  have hi : IsClosed (p.f '' sphere c r) := ((isCompact_sphere _ _).image p.lip.continuous).isClosed
  have ht : closure Kᶜ ⊆ p.f ⁻¹' (p.f '' sphere c r) :=
    closure_minimal (fun _ hx => p.extend hr hs hx) (hi.preimage p.lip.continuous)
  intro x hx
  have h := p.fix (hc.frontier_subset hx)
  rw [frontier_eq_closure_inter_closure] at hx
  exact h ▸ (show p.f x ∈ p.f '' sphere c r from ht hx.2)

end Nearest

def surfaceBudget (s : ℝ) := π/4 * (s^2 * (μH[2] : Measure Space).real Rays.unit)

theorem surfaceBudget_nonneg (s) : 0 ≤ surfaceBudget s := by unfold surfaceBudget; positivity

theorem frontier_bound {K : Set Space} (hk : Body K) {c : Space} {s : ℝ}
    (hs : 0 < s) (h : K ⊆ closedBall c s) :
    μH[2] (frontier K) ≤ ENNReal.ofReal s ^ (2:ℕ) * μH[2] Rays.unit := by
  obtain ⟨p⟩ := nearest_exists hk
  have ht := p.lip.hausdorffMeasure_image_le (d := 2) (by norm_num) (sphere c s)
  rw [ENNReal.rpow_two,ENNReal.coe_one,one_pow,one_mul] at ht
  exact ((measure_mono (p.covers hk.1.isClosed hs h)).trans ht).trans (Rays.sphere_hausdorff c hs)

theorem area_of_body {K : Set Space} (hk : Body K) {c : Space} {s : ℝ}
    (hs : 0 < s) (h : K ⊆ closedBall c s) :
    IsFiniteMeasure (surfaceMeasure K) ∧ S K ≤ surfaceBudget s := by
  have ht := frontier_bound hk hs h
  have hf : ENNReal.ofReal s ^ (2:ℕ) * μH[2] Rays.unit ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) Rays.unit_finite
  constructor
  · refine ⟨lt_top_iff_ne_top.mpr ?_⟩
    rw [surfaceMeasure,smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hf ht)
  · have he := ENNReal.toReal_mono hf ht
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hs.le] at he
    rw [S,surfaceMeasure,measureReal_ennreal_smul_apply,measureReal_restrict_apply MeasurableSet.univ,
      univ_inter,ENNReal.toReal_ofReal (by positivity),surfaceBudget]
    exact mul_le_mul_of_nonneg_left he (by positivity)

end Oler
