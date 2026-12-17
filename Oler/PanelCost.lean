module

public import Oler.Panel

/-! The prism charges no area outside its base. All errors are confined to the border. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

open Finset

theorem Covered.count {U : Set Space} {C : ℝ} (h : Covered U C)
    {X : Finset Space} (hx : UnitSet X) (hu : (X : Set Space) ⊆ U) :
    (X.card:ℝ) ≤ C*siteCap 1 := by
  obtain ⟨P,hp,h⟩ := h
  let F := fun z => X.filter (fun x => dist x z ≤ 2*1)
  have hs : X ⊆ P.biUnion F := by
    intro x h'
    obtain ⟨z,hz,hd⟩ := h x (hu h')
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨h',by linarith⟩⟩
  have hv : X.card ≤ P.card * siteCap 1 :=
    (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
      ((sum_le_sum fun z _ => site_bound hx zero_le_one z).trans_eq (by simp)))
  exact (Nat.cast_le.mpr hv).trans (by rw [Nat.cast_mul];gcongr)

theorem Covered.rim {U Z F : Set Space} {C B : ℝ} (hc : Covered U C) (hb : 1 ≤ B)
    (hs : Z ∩ crossing B F ⊆ U) : RimCover B C Z F := by
  obtain ⟨P,hp,h⟩ := hc.mono hs
  refine ⟨P,hp,?_⟩
  intro z hz
  obtain ⟨x,hx,hh⟩ := h _ hz
  exact ⟨x,hx,hh.trans hb⟩

namespace Panel
variable {D : Family} (g : Panel D) {C : ℝ}

theorem extra (hc : Covered (border g.U D.B) C) :
    g.matched.extras ≤ C*siteCap 1 := by
  let T := (g.a.S \ g.P).filter fun p => loc p ∈ g.matched.D
  have he : g.matched.extras = ((T.image loc).card:ℝ) := by
    rw [card_image_of_injective _ loc_inj]
    change (∑ p ∈ g.a.S \ g.P, atom (loc p) g.matched.D) = _
    simp only [T,atom_eval _ g.matched.D_meas,sum_boole]
  rw [he]
  have hs : T.image loc ⊆ g.a.X := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem loc (mem_union_left _ (mem_sdiff.mp (mem_filter.mp hp).1).1)
  apply hc.count (fun _ h _ h' => original_pack g.a (hs h) (hs h'))
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨h,hD⟩ := mem_filter.mp hp
  obtain ⟨hS,hn⟩ := mem_sdiff.mp h
  have hz : loc p ∈ prism g.U D.B := hD.1
  refine of_border (hz.2.trans (by linarith [D.large]))
    ⟨_,hz.1,by rw [dist_self];linarith [D.large]⟩ fun h' => hn (mem_filter.mpr ⟨hS,?_⟩)
  rw [foot_loc] at h'
  exact (closedBall_subset_closedBall (by linarith [D.large])).trans h'

theorem gap : g.matched.gap = 0 := by
  have h (x) (hx : x ∈ middle g.U D.B) (hp : 0 ≤ level x) : x ∈ g.matched.D := by
    have hh : x ∈ prism g.U D.B := ⟨hx.1,hx.2.le.trans (by linarith [D.large])⟩
    exact ⟨hh,g.inside _ hh hp,fun h' => (abs_lt.mp hx.2).2.not_ge
      ((g.flat.law _ hx.1 (hx.2.le.trans (by linarith [D.large]))).mp h')⟩
  have hs : g.mesh.F ⊆ g.matched.D ∪ turn ⁻¹' g.matched.D := by
    intro x hx
    rcases le_total 0 (level x) with h₁|h₁
    · exact Or.inl (h x hx h₁)
    · exact Or.inr (h _ ((middle_turn _ _ _).mpr hx) (by rw [level_turn]; linarith))
  rw [Matched.gap,Set.sdiff_eq_empty.mpr hs,measureReal_empty]

theorem pad : g.window.paddedArea = 0 := by
  have hs : Diagram.spread g.P ⊆ g.U := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
    exact (mem_filter.mp hp).2 (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 2) hx)
  exact max_eq_left (sub_nonpos.mpr (measureReal_mono hs g.bounded))

theorem costX (hc : Covered (border g.U D.B) C) :
    |g.matched.sideX| ≤ C*markCap D.B :=
  g.regular.residual (zero_le_one.trans D.large) g.c.fits.1 g.c.certificate
    g.c.inner_meas (deck_sub D.large) (hc.rim D.large (g.flat.rim_X D.large))

theorem costY (hc : Covered (border g.U D.B) C) :
    |g.matched.sideY| ≤ C*markCap D.B := by
  have hu := (D.regular g.a.Y g.a.packingY).residual (zero_le_one.trans D.large) g.a.packingY
    (D.cert _ _) (middle_meas g.closed D.B) (Set.subset_univ _)
    (hc.rim D.large (rim_Y D.large))
  rw [marked_univ,deck_marks,← g.eq] at hu
  rw [Matched.sideY,sub_apply]
  exact hu

def cost (B : ℝ) := (3*markCap B+siteCap 1)/2
theorem error (hc : Covered (border g.U D.B) C) :
    g.window.error ≤ C*cost D.B := by
  rw [Window.error,g.pad,zero_div,add_zero]
  change g.matched.seam ≤ _
  rw [Matched.seam,g.gap,cost]
  linarith only [g.extra hc,g.costX hc,g.costY hc]
end Panel
end Oler.Facets
