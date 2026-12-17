module

public import Verified.Gamma
public import Oler.Opposites

/-! The correction gate and its sign: transport the complement edge and all subcritical cross edges. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text

theorem radius_pair {E : Finset Point} (hc : E.card = 2) :
    radV (imageSites E) = lengthOf E := by
  obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp hc
  have he := half_length (Finset.card_pair hpq) (pair_sites p q)
  rw [hl,show setOfList [site p,site q] = imageSites {p,q} by ext; simp [setOfList,pair_sites]] at he
  exact he

theorem bump_pair {E : Finset Point} (hc : E.card = 2) :
    bump (radV (imageSites E)) = Bump.bump (lengthOf E) := by
  rw [radius_pair hc,bump,Bump.bump,cutoff,hplus,Bump.hi]
  norm_num

variable {e : Edge} {r : Record} {V W : Set Space} {E : Finset Point}

theorem is_critical (hv : VX V W = imageSites (e.vertices r)) :
    imageSites E ∈ criticalEdgeX V W ↔ E ∈ e.criticalSet Marchal.hminus r := by
  rw [critical_set_eq hv]
  refine ⟨?_,fun h => ⟨E,h,rfl⟩⟩
  rintro ⟨F,hf,he⟩
  exact image_inj he ▸ (show F ∈ e.criticalSet Marchal.hminus r from hf)

theorem is_short (hv : VX V W = imageSites (e.vertices r)) (he : E ∈ e.pairs r) :
    imageSites E ∈ subcriticalEdgeX V W ↔ lengthOf E < Marchal.hminus := by
  have h : imageSites E ∈ edgeX V W := by rw [edges_eq hv]; exact ⟨E,he,rfl⟩
  have hc := (Finset.mem_powersetCard.mp he).2
  constructor
  · rintro ⟨u,v,hu,_,hl⟩
    rwa [half_length hc hu,critical_eq] at hl
  · intro ht
    obtain ⟨u,v,hu,_⟩ := (show imageSites E ∈ edgeX V W from h)
    exact ⟨u,v,hu,h,by rw [half_length hc hu,critical_eq]; exact ht⟩

theorem minus_ends (hv : VX V W = imageSites (e.vertices r)) :
    VX V W \ imageSites e.ends = imageSites (e.mate r) := by
  rw [hv,imageSites,imageSites,imageSites,mate,Finset.coe_sdiff,Set.image_sdiff site_inj]

def gate (V W : Set Space) (E : Set Space) :=
  W ∈ mcellSet V ∧ ¬ nullSet W ∧ E ∈ criticalEdgeX V W ∧
    (VX V W \ E) ∈ criticalEdgeX V W ∧ ∀ F ∈ edgeX V W,
    F = E ∨ F = VX V W \ E ∨ F ∈ subcriticalEdgeX V W

variable {X : Set Point}
theorem gate_iff (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (hm : Match X e r) (he : e.ends ∈ e.criticalSet Marchal.hminus r) :
    gate (site '' X) (region e r) (imageSites e.ends) ↔
      e.criticalSet Marchal.hminus r = {e.ends,e.mate r} := by
  have hv := vertices_eq e hx hl hr h hm.cell (nonnull_region e hx.1 hl hr h)
  rw [gate,minus_ends hv,is_critical hv,is_critical hv,edges_eq hv]
  constructor
  · rintro ⟨_,_,_,hf,ha⟩
    refine Finset.Subset.antisymm ?_ (Finset.insert_subset he (Finset.singleton_subset_iff.mpr hf))
    intro F hF
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hF
    rcases ha (imageSites F) ⟨F,hp,rfl⟩ with h'|h'|h'
    · rw [image_inj h']; simp
    · rw [image_inj h']; simp
    · exact (not_lt.mpr hc.1 ((is_short hv hp).mp h')).elim
  · intro ht
    refine ⟨hm.cell,(nonnull_region e hx.1 hl hr h),he,by rw [ht]; simp,?_⟩
    rintro _ ⟨F,hF,rfl⟩
    by_cases hh : F = e.ends
    · exact Or.inl (congrArg _ hh)
    by_cases hh' : F = e.mate r
    · exact Or.inr (Or.inl (congrArg _ hh'))
    exact Or.inr (Or.inr ((is_short hv hF).mpr (e.cross_short hx.1 hl hr h ht hF hh hh')))


theorem correction_eq (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (hm : Match X e r) (he : e.ends ∈ e.criticalSet Marchal.hminus r) :
    rho/8 * betaBumpV1 (site '' X) (imageSites e.ends) (region e r) =
      e.correction Marchal.hminus r e.ends := by
  have hv := vertices_eq e hx hl hr h hm.cell (nonnull_region e hx.1 hl hr h)
  have hg := gate_iff hx hl hr h hm he
  unfold gate at hg
  rw [betaBumpV1,correction]
  dsimp only
  by_cases hh : e.criticalSet Marchal.hminus r = {e.ends,e.mate r}
  · have hf : e.mate r ∈ e.criticalSet Marchal.hminus r := by rw [hh]; simp
    rw [ite_eq_left (hg.mpr hh),minus_ends hv,bump_pair (e.critical_pair he).2.1,
      bump_pair (e.critical_pair hf).2.1,hh,Bump.beta_pair _ (e.mate_ne r)
        ((e.opposite_gate he).mpr hh).1]
  · rw [ite_eq_right (mt hg.mp hh),mul_zero,Bump.beta,
      ite_eq_right (mt (e.opposite_gate he).mp hh)]

theorem weight_count (hv : VX V W = imageSites (e.vertices r)) :
    criticalWeight V W = 1 / ((e.criticalSet Marchal.hminus r).card : ℝ) := by
  rw [criticalWeight,Nat.card_coe_set_eq,critical_set_eq hv,← Finset.coe_image,
    Set.ncard_coe_finset,Finset.card_image_of_injective _ image_inj]

theorem portion_eq (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (hm : Match X e r) (he : Bump.critical Marchal.hminus (2*e.a)) :
    rho/8 * (gammaX (site '' X) (region e r) lmfun * criticalWeight (site '' X) (region e r)
        + betaBumpV1 (site '' X) (imageSites e.ends) (region e r)) =
      e.portion Marchal.hminus r := by
  rw [mul_add,← mul_assoc,gamma_eq hx hl hr h hm,
    weight_count (vertices_eq e hx hl hr h hm.cell (nonnull_region e hx.1 hl hr h)),
    correction_eq hx hl hr h hm ((e.critical_iff _ r).mpr he),portion]
  ring

end Oler.KeplerLink
