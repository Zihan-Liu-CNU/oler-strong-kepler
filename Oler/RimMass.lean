module

public import Oler.FaceArea

/-! All of the signed cut left after removing the trimmed prisms has a linear upper bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

variable {K : Set Space} {X : Finset Space} {t C B R : ℝ}

theorem cutCover (c : CoreCut K t X) (d : c.mesh.Regular B) (hb : 1 ≤ B)
    {F : Set Space} (hf : MeasurableSet F) (P : Finset Space)
    (hs : ∀ x ∈ F, ∃ z ∈ P, dist x z ≤ 1) :
    |c.xi F| ≤ P.card * (CoreCut.cutCap B/2) := by
  induction P using Finset.induction_on generalizing F with
  | empty =>
    have he : F = ∅ := Set.eq_empty_of_forall_notMem (fun x hx => by simpa using hs x hx)
    simp [he]
  | @insert z P hz ih =>
    let A := F ∩ closedBall z 1
    have ha : MeasurableSet A := hf.inter measurableSet_closedBall
    have he := c.cut_bound d (zero_le_one.trans hb) z ha
      (Set.inter_subset_right.trans (closedBall_subset_closedBall hb))
    have h : ∀ x ∈ F \ A, ∃ y ∈ P, dist x y ≤ 1 := by
      intro x hx
      obtain ⟨y,hy,h'⟩ := hs x hx.1
      rcases Finset.mem_insert.mp hy with rfl|h₁
      · exact (hx.2 ⟨hx.1,h'⟩).elim
      exact ⟨_,h₁,h'⟩
    have hi := ih (hf.diff ha) h
    rw [VectorMeasure.of_sdiff ha hf Set.inter_subset_left] at hi
    rw [Finset.card_insert_of_notMem hz,Nat.cast_add,Nat.cast_one]
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp he,abs_le.mp hi])

namespace System
variable (D : System K) (m : Family)

theorem rim_mass (hr : K ⊆ closedBall 0 R) (ht : 1 ≤ t) (hx : Fits K t X)
    (hc : Covered (D.bad m.B R t) C) :
    (m.core D.body ht hx).xi (⋃ i ∈ D.walls, D.piece m.B t i)ᶜ ≤
      C * (CoreCut.cutCap m.B/2) := by
  let c := m.core D.body ht hx
  let F := (⋃ i ∈ D.walls, D.piece m.B t i)ᶜ
  have hf : MeasurableSet F := (MeasurableSet.biUnion D.walls.countable_toSet
    (fun i _ => D.measurable _ _ i)).compl
  let A := F ∩ {x | infDist x (frontier (dilate K t)) < 16*m.B/2}
  have ha : MeasurableSet A := hf.inter (isOpen_lt (continuous_infDist_pt _) continuous_const).measurableSet
  have hs : A ⊆ D.bad m.B R t := by
    rintro x ⟨h,h'⟩
    exact D.remainder hr ht m.large (fun i hi h₁ => h (mem_iUnion₂.mpr ⟨i,hi,h₁⟩)) h'
  have hb := m.large
  have hd : c.mesh.Regular m.B := m.regular _ _
  have hh : c.Localized (16*m.B) :=
    c.regular_support (regular_mono hd (by linarith)) (show 3*m.B ≤ 16*m.B/4 by linarith)
  have he := c.far_zero hh (hf.diff ha) (fun _ hy =>
    le_of_not_gt fun ht' => hy.2 ⟨hy.1,ht'⟩)
  rw [VectorMeasure.of_sdiff ha hf Set.inter_subset_left] at he
  obtain ⟨P,hp,h⟩ := hc.mono hs
  change c.xi F ≤ _
  rw [sub_eq_zero.mp he]
  have h₀ : 0 ≤ CoreCut.cutCap m.B/2 := (abs_nonneg _).trans
    (c.cut_bound hd (zero_le_one.trans hb) 0 MeasurableSet.empty (Set.empty_subset _))
  exact ((le_abs_self _).trans (cutCover c hd hb ha P h)).trans
    (mul_le_mul_of_nonneg_right hp h₀)
end System
end Oler.Facets
