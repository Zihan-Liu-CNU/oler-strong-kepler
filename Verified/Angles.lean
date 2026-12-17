module

public import Verified.ReadAngle

/-! Every pair of sites of a record has the same dihedral angle in the two conventions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text
variable {X : Set Point} {e : Edge} {r : Record}

theorem at_least_three (h : r ∈ e.core X) : 3 ≤ (e.vertices r).card := by
  have hs : r.1.Nonempty := by
    rcases h.2 with ⟨_,p,_,he,_⟩|⟨_,p,_,q,_,_,_,_,_,_,he,_⟩
    · exact ⟨p,by simp [he]⟩
    · exact ⟨p,by simp [he]⟩
  obtain ⟨p,hp⟩ := hs
  have he := (e.labelled h hp).1
  have hm : p ∈ listOf r.1 := by rw [← listOf_coe (e.core_info h).1] at hp;exact hp
  have hn : p ∉ e.ends := by simp [ends,he.2.1,he.2.2]
  have hu : insert p e.ends ⊆ e.vertices r :=
    Finset.insert_subset (Finset.mem_union_right _ hm) Finset.subset_union_left
  have hc := Finset.card_le_card hu
  rw [Finset.card_insert_of_notMem hn,ends,Finset.card_pair e.distinct] at hc
  exact hc

theorem midpoint_eq {E : Finset Point} (hc : E.card = 2) {u v : Space} (he : imageSites E = {u,v}) :
    twice (middle E) = (1/2:ℝ) • (u+v) := by
  obtain ⟨p,q,hpq,rfl⟩ := Finset.card_eq_two.mp hc
  rw [middle_pair hpq]
  rw [pair_sites,Set.pair_eq_pair_iff] at he
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold site twice <;> module

theorem angle_identity : AngleIdentity := by
  intro X e hx hl hr r h E hE u v he
  have hm := record_cell hx hl hr h
  have hn := nonnull_region e hx.1 hl hr h
  have hv := vertices_eq e hx hl hr h hm hn
  have hc : 3 ≤ (VX (site '' X) (region e r)).ncard := by
    rw [hv,imageSites,Set.ncard_image_of_injective _ site_inj,Set.ncard_coe_finset]
    exact at_least_three h
  have he' : {u,v} ∈ edgeX (site '' X) (region e r) := by
    rw [edges_eq hv]
    exact ⟨E,hE,he⟩
  rw [← angle_of_edge (pack hx.1) (sat hx) hm hn he' hc,
    ← midpoint_eq (Finset.mem_powersetCard.mp hE).2 he,region,cone_twice,dihedral]

end Oler.KeplerLink
