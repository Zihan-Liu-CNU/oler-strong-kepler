module

public import Oler.PowerWeight

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable {Y : Finset Space} {x z w : Space} {a : Space → ℝ}

theorem squared (x z w : Space) :
    ‖x-w‖^2 = ‖x-z‖^2 - 2*⟪x-z,w-z⟫ + ‖w-z‖^2 := by
  rw [← norm_sub_sq_real,sub_sub_sub_cancel_right]

namespace Weights

theorem gap_term (h : Weights Y x z a) (w : Space) {p : Space} (hp : p ∈ Y) :
    a p * (‖p-w‖^2 - radiusSq Y x w) =
    a p * (radiusSq Y x z - radiusSq Y x w + ‖w-z‖^2) -
      2*⟪a p • (p-z),w-z⟫ := by
  by_cases ha : a p = 0
  · simp [ha]
  rw [squared p z w,h.tight p hp ha,real_inner_smul_left]
  ring

/-- Exact slack identity, including the strictly convex residual term. -/
theorem gap (h : Weights Y x z a) (w : Space) :
    cost Y x w - cost Y x z =
    (∑ p ∈ Y, a p * (‖p-w‖^2 - radiusSq Y x w)) +
    (1-∑ p ∈ Y, a p)*(R^2 - radiusSq Y x w + ‖w-z‖^2) := by
  rw [sum_congr rfl (fun p hp => h.gap_term w hp),
      sum_sub_distrib,← sum_mul,← mul_sum,← sum_inner,h.repr]
  have he : (1-∑ p ∈ Y, a p)*(R^2 - radiusSq Y x z) = 0 := by
    by_cases ha : (∑ p ∈ Y, a p) = 1
    · simp [ha]
    rw [h.boundary ha,sub_self,mul_zero]
  unfold radiusSq at he ⊢
  rw [squared x z w]
  linarith only [he]

theorem terms (h : Weights Y x z a) (w : Space) :
    0 ≤ ∑ p ∈ Y, a p * (‖p-w‖^2 - radiusSq Y x w) :=
  sum_nonneg fun p hp => mul_nonneg (h.pos p hp) (sub_nonneg.mpr (empty_ball x w hp))

theorem residual (h : Weights Y x z a) (w : Space) :
    0 ≤ (1-∑ p ∈ Y, a p)*(R^2 - radiusSq Y x w + ‖w-z‖^2) :=
  mul_nonneg (sub_nonneg.mpr h.mass) (add_nonneg (sub_nonneg.mpr (small Y x w)) (sq_nonneg _))

theorem minimal (h : Weights Y x z a) (w : Space) : cost Y x z ≤ cost Y x w := by
  rw [← sub_nonneg,h.gap]
  exact add_nonneg (h.terms _) (h.residual _)

theorem full (h : Weights Y x z a) (he : cost Y x w = cost Y x z) (hw : w ≠ z) :
    ∑ p ∈ Y, a p = 1 := by
  by_contra hn
  have hh := mul_pos (sub_pos.mpr (h.mass.lt_of_ne hn)) (add_pos_of_nonneg_of_pos
    (sub_nonneg.mpr (small Y x w)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))))
  linarith only [hh,h.gap w,he,h.terms w]

/-- Any minimizer may be substituted without changing the site weights. -/
theorem move (h : Weights Y x z a) (he : cost Y x w = cost Y x z) : Weights Y x w a := by
  by_cases hw : w = z
  · rwa [hw]
  have hm := h.full he hw
  refine ⟨h.pos,h.mass,fun hn => (hn hm).elim,?_,?_⟩
  · intro p hp ha
    have ht : ∑ p ∈ Y, a p * (‖p-w‖^2 - radiusSq Y x w) = 0 := by
      linarith only [h.gap w,he,h.terms w,h.residual w]
    have h0 := (sum_eq_zero_iff_of_nonneg (fun p hp =>
      mul_nonneg (h.pos p hp) (sub_nonneg.mpr (empty_ball x w hp)))).mp ht p hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left ha)
  · have hr := h.repr
    simp only [smul_sub,sum_sub_distrib,← sum_smul,hm,one_smul] at hr ⊢
    exact congrArg (· - w) (sub_left_inj.mp hr)

end Weights

theorem minimum_iff : (∀ w, cost Y x z ≤ cost Y x w) ↔ ∃ a, Weights Y x z a :=
  ⟨has_weights,fun ⟨_,h⟩ => h.minimal⟩

end Oler.Power
