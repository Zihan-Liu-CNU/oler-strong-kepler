module

public import Verified.Backwards

/-! Full reverse coverage. Every incident cell of any admissible edge, critical or otherwise, is either a record or a two-centre sector. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text Kepler.Geom

variable {e : Edge} {X : Set Point} {W : Set Space}

theorem incident_nonempty {V : Set Space} (h : imageSites e.ends ∈ edgeX V W) :
    W ≠ ∅ := by
  intro he
  obtain ⟨u,v,_,hu,_⟩ := h
  have hn : nullSet W := by rw [he,nullSet,measure_empty]
  simp [VX,hn] at hu

theorem cover_four (hx : Saturated X) {l : List Space} (hb : barV (site '' X) 3 l)
    (hw : imageSites e.ends ∈ edgeX (site '' X) (mcell4 (site '' X) l)) :
    mcell4 (site '' X) l ∈ region e '' e.core X := by
  have hn := incident_nonempty hw
  rw [axis_sites] at hw
  obtain ⟨L,hL,h₁,h₂,h₃⟩ := MCELL4_EDGE_FIRST (sat hx) (pack hx.1) hb hw
  obtain ⟨p,q,rfl⟩ := explicit_list hL h₁ h₂
  rw [h₃] at hn ⊢
  apply recover_four hx.1 hL
  by_contra hh
  exact hn (by rw [mcell4,ite_eq_right hh])

theorem cover_three (hx : Saturated X) {l : List Space} (hb : barV (site '' X) 3 l)
    (hw : imageSites e.ends ∈ edgeX (site '' X) (mcell3 (site '' X) l)) :
    mcell3 (site '' X) l ∈ region e '' e.core X := by
  have hn := incident_nonempty hw
  rw [axis_sites] at hw
  obtain ⟨L,hL,h₁,h₂,h₃⟩ := MCELL3_EDGE_FIRST (sat hx) (pack hx.1) hb hw
  rw [h₃] at hn ⊢
  have h : hl (truncateSimplex 2 L) < √2 ∧ √2 ≤ hl L := by
    by_contra hh
    exact hn (by rw [mcell3,ite_eq_right hh])
  obtain ⟨hm,hd⟩ := MXI_IN_VORONOI_LIST (pack hx.1) (sat hx) hL h.2 h.1
  obtain ⟨p,q,rfl⟩ := explicit_list hL h₁ h₂
  exact recover_three hx.1 hL h hm hd

theorem exhaustive (hx : Saturated X) (hw : W ∈ around e (site '' X))
    (hn : W ∉ region e '' e.core X) :
    ∃ l, barV (site '' X) 3 l ∧ W = mcell2 (site '' X) l := by
  obtain ⟨⟨k,l,rfl,hb⟩,he⟩ := hw
  by_cases h : k ≤ 1
  · rw [BumpP4.EDGE_IMP_K2 _ _ _ (sat hx) (pack hx.1) hb h] at he
    exact he.elim
  rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl|rfl|hk
  · exact ⟨l,hb,rfl⟩
  · exact (hn (cover_three hx hb he)).elim
  · have hh : mcell k (site '' X) l = mcell4 (site '' X) l := by
      simp [mcell,show k ≠ 0 by omega,show k ≠ 1 by omega,show k ≠ 2 by omega,show k ≠ 3 by omega]
    rw [hh] at he hn
    exact (hn (cover_four hx hb he)).elim

end Oler.KeplerLink
