module

public import Verified.Site

/-! Equality of the actual sets of unordered edges and of critical edges, including degenerate threshold equalities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text
theorem image_inj : Function.Injective imageSites :=
  (Set.image_injective.mpr site_inj).comp Finset.coe_injective

theorem pair_sites (p q : Point) : imageSites {p,q} = {site p,site q} := by
  simp [imageSites]

theorem half_length {E : Finset Point} (hc : E.card = 2)
    {u v : Space} (he : imageSites E = {u,v}) :
    hl [u,v] = lengthOf E := by
  obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp hc
  rw [HL_2,length_pair hpq]
  rw [pair_sites,Set.pair_eq_pair_iff] at he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [site_dist,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  · rw [dist_comm,site_dist,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem set_image_sum (P : Finset (Finset Point)) (f : Set Space → ℝ) :
    setSum (imageSites '' ↑P) f = ∑ E ∈ P, f (imageSites E) := by
  rw [← Finset.coe_image,setSum,dite_eq_left (P.image imageSites).finite_toSet,
    Finset.finite_toSet_toFinset,Finset.sum_image image_inj.injOn]

variable {V W : Set Space} {e : Edge} {r : Record}

theorem edges_eq (hv : VX V W = imageSites (e.vertices r)) :
    edgeX V W = imageSites '' ↑(e.pairs r) := by
  ext E
  constructor
  · rintro ⟨u,v,rfl,hu,hv',hn⟩
    rw [hv] at hu hv'
    obtain ⟨p,hp,rfl⟩ := hu
    obtain ⟨q,hq,rfl⟩ := hv'
    refine ⟨{p,q},Finset.mem_powersetCard.mpr ⟨?_,Finset.card_pair (mt (congrArg site) hn)⟩,
      pair_sites p q⟩
    exact Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
  · rintro ⟨F,hF,rfl⟩
    obtain ⟨hf,hc⟩ := Finset.mem_powersetCard.mp hF
    obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp hc
    refine ⟨site p,site q,pair_sites p q,?_,?_,fun hu => hpq (site_inj hu)⟩
    · rw [hv]; exact ⟨p,hf (by simp),rfl⟩
    · rw [hv]; exact ⟨q,hf (by simp),rfl⟩

theorem critical_set_eq (hv : VX V W = imageSites (e.vertices r)) :
    criticalEdgeX V W = imageSites '' ↑(e.criticalSet Marchal.hminus r) := by
  have hi : hplus = Bump.hi := by norm_num [hplus,Bump.hi]
  ext E
  constructor
  · rintro ⟨u,v,he,hE,h₁,h₂⟩
    rw [edges_eq hv] at hE
    obtain ⟨F,hF,rfl⟩ := hE
    rw [half_length (Finset.mem_powersetCard.mp hF).2 he,critical_eq] at h₁
    rw [half_length (Finset.mem_powersetCard.mp hF).2 he,hi] at h₂
    exact ⟨F,Finset.mem_filter.mpr ⟨hF,h₁,h₂⟩,rfl⟩
  · rintro ⟨F,hF,rfl⟩
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hF
    have ht : imageSites F ∈ edgeX V W := (edges_eq hv).symm ▸ (show imageSites F ∈
      imageSites '' ↑(e.pairs r) from ⟨F,hp,rfl⟩)
    obtain ⟨u,v,he,_⟩ := ht
    refine ⟨u,v,he,?_,?_⟩
    · rw [edges_eq hv]; exact ⟨F,hp,rfl⟩
    · rw [half_length (Finset.mem_powersetCard.mp hp).2 he,critical_eq,hi]
      exact hc

end Oler.KeplerLink
