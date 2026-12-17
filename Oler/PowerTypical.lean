module

public import Oler.PowerRank

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable {Y s : Finset Space} {x z p : Space} {a : Space → ℝ}

theorem small_hull (hs : s.card ≤ 3) : volume (convexHull ℝ (s : Set Space)) = 0 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  refine measure_mono_null (convexHull_subset_affineSpan _) (Measure.addHaar_affineSubspace _ _ ?_)
  have hp := card_pos.mpr h
  have hle := finrank_vectorSpan_range_le ℝ (fun u : ↥s => (u:Space))
    (n := s.card - 1) (by rw [Fintype.card_coe]; omega)
  have he : Set.range (fun u : ↥s => (u:Space)) = (s : Set Space) := by
    ext x
    exact ⟨by rintro ⟨u,rfl⟩; exact u.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  intro ht
  rw [he,← direction_affineSpan,ht,AffineSubspace.direction_top,finrank_top,
    finrank_euclideanSpace_fin] at hle
  omega

def Typical (Y : Finset Space) (x : Space) : Prop :=
  (∀ p ∈ Y, x ∉ sphere p R) ∧ ∀ s ⊆ Y, s.card ≤ 3 → x ∉ convexHull ℝ (s : Set Space)

theorem typical_ae (Y : Finset Space) : ∀ᵐ x ∂volume, Typical Y x := by
  have h₁ : ∀ᵐ x ∂volume, ∀ p ∈ Y, x ∉ sphere p R := by
    apply (eventually_all_finset _).mpr
    intro p _
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere volume p R
  have h₂ : ∀ᵐ x ∂volume, ∀ s ∈ Y.powerset, s.card ≤ 3 →
      x ∉ convexHull ℝ (s : Set Space) := by
    apply (eventually_all_finset _).mpr
    intro s _
    by_cases hs : s.card ≤ 3
    · rw [ae_iff]
      simpa [hs] using small_hull hs
    exact Eventually.of_forall (fun _ h => (hs h).elim)
  filter_upwards [h₁,h₂] with x hx hy
  exact ⟨hx,fun s hs => hy s (mem_powerset.mpr hs)⟩

theorem Weights.convex (h : Weights Y x z a) (hm : (∑ p ∈ Y, a p) = 1) :
    x ∈ convexHull ℝ (supp Y a : Set Space) := by
  have hr := h.repr
  simp only [smul_sub,sum_sub_distrib,← sum_smul,hm,one_smul] at hr
  exact Finset.mem_convexHull'.mpr ⟨a,fun _ hp => h.pos _ (supp_sub _ _ hp),
    (h.restrict_sum a (fun _ h => h)).trans hm,
    (h.restrict_sum (fun p => a p • p) (fun p he => by simp [he])).trans (sub_left_inj.mp hr)⟩

theorem Weights.with_center (h : Weights Y x z a) (hr : radiusSq Y x z = R^2) :
    x ∈ convexHull ℝ (insert z (supp Y a : Set Space)) := by
  have hz : z ∉ supp Y a := by
    intro hh
    have hh' := (Finset.mem_filter.mp (h.supp_ties hh)).2
    simp [hr,R_sq] at hh'
  let b := fun p => if p = z then 1-∑ u ∈ Y,a u else a p
  have hb : ∀ p ∈ supp Y a, b p = a p := by
    intro p hp
    exact ite_eq_right (fun he : p = z => hz (he ▸ hp))
  have hm : ∑ p ∈ insert z (supp Y a), b p = 1 := by
    rw [sum_insert hz,sum_congr rfl hb,h.restrict_sum a (fun _ e => e)]
    simp [b]
  rw [← Finset.coe_insert]
  refine Finset.mem_convexHull'.mpr ⟨b,?_,hm,?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · simpa [b] using sub_nonneg.mpr h.mass
    · rw [hb p hp]; exact h.pos _ (supp_sub _ _ hp)
  · have he : ∑ p ∈ insert z (supp Y a), b p • (p-z) = x-z := by
      rw [sum_insert hz,sub_self,smul_zero,zero_add,
        sum_congr rfl (fun p hp => congrArg (· • (p-z)) (hb p hp)),
        h.restrict_sum _ (fun _ e => by simp [e]),h.repr]
    simp only [smul_sub,sum_sub_distrib,← sum_smul,hm,one_smul] at he
    exact sub_left_inj.mp he

theorem Typical.nonempty (hx : Typical Y x) (hc : x ∈ Local.covered Y) (h : Weights Y x z a) :
    (supp Y a).Nonempty := by
  by_contra hn
  obtain ⟨rfl,hr⟩ := h.zero_case (not_nonempty_iff_eq_empty.mp hn)
  obtain ⟨p,hp⟩ := h.covered_iff.mp hc
  obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hp
  apply hx.1 p hp
  rw [mem_sphere,dist_comm,dist_eq_norm]
  nlinarith [ht.trans hr,norm_nonneg (p-x),Rpos]

theorem Typical.truncated (hx : Typical Y x) (h : Weights Y x z a) (hs : (supp Y a).card ≤ 3) :
    (∑ p ∈ Y, a p) < 1 ∧ radiusSq Y x z = R^2 := by
  have hn : (∑ p ∈ Y, a p) ≠ 1 := fun he => hx.2 _ (supp_sub ..) hs (h.convex he)
  exact ⟨h.mass.lt_of_ne hn,h.boundary hn⟩

theorem Least.four (h : Least Y x z a) (hy : UnitSet Y) (hs : (supp Y a).card = 4) :
    radiusSq Y x z < R^2 ∧ x ∈ convexHull ℝ (supp Y a : Set Space) := by
  have hn : radiusSq Y x z ≠ R^2 := fun he => by have := h.limit_three hy he; omega
  exact ⟨(small ..).lt_of_ne hn,h.1.convex (by_contra fun he => hn (h.1.boundary he))⟩

end Oler.Power
