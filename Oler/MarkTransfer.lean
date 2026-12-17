module

public import Oler.Facets

/-! A finite set of marks suffices to transport a marked measure on an arbitrary set. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Local.Mesh
open MeasureTheory Real Metric Set


open Finset
variable {Y X : Finset Space} {n k : ℕ} (m : Mesh Y n)

def supportMarks := Finset.univ.image m.mark ∪ m.edges.image edgeMark

theorem marked_off {Z : Set Space} (h : ∀ z ∈ Z, z ∉ m.supportMarks) :
    m.marked Z = 0 := by
  have hc (c : Fin n) : m.mark c ∉ Z :=
    fun hz => h _ hz (mem_union_left _ (mem_image_of_mem _ (Finset.mem_univ c)))
  have he (E) (hE : E ∈ m.edges) : edgeMark E ∉ Z :=
    fun hz => h _ hz (mem_union_right _ (mem_image_of_mem _ hE))
  rw [marked,Finset.sum_eq_zero (fun c _ => ite_eq_right (hc c)),
    Finset.sum_eq_zero (fun E hE => ite_eq_right (he E hE)),zero_add]

theorem by_marks (d : Mesh X k) (f : Space ≃ᵢ Space) (Z : Set Space)
    (h : ∀ z ∈ Z, d.marked {z} = (m.marked (f ⁻¹' {z})).map f) :
    d.marked Z = (m.marked (f ⁻¹' Z)).map f := by
  suffices H : ∀ (P : Finset Space) (W : Set Space), W ⊆ Z →
      (∀ x ∈ W, x ∈ d.supportMarks ∪ m.supportMarks.image f → x ∈ P) →
      d.marked W = (m.marked (f ⁻¹' W)).map f by
    exact H _ Z Set.Subset.rfl (fun _ _ h' => h')
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro W _ hw
    have he : d.marked W = 0 := d.marked_off (fun z hz ha =>
      notMem_empty z (hw z hz (mem_union_left _ ha)))
    have hu : m.marked (f ⁻¹' W) = 0 := m.marked_off (fun z hz ha =>
      notMem_empty (f z) (hw _ hz (mem_union_right _ (mem_image_of_mem _ ha))))
    rw [he,hu,VectorMeasure.map_zero]
  | @insert z P _ ih =>
    intro W hw hp
    by_cases hz : z ∈ W
    · have hh := ih (W \ {z}) (Set.sdiff_subset.trans hw) (by
        intro x hx h'
        exact (Finset.mem_insert.mp (hp x hx.1 h')).resolve_left hx.2)
      rw [split_marked d W {z},split_marked m (f ⁻¹' W) (f ⁻¹' {z}),
        ← Set.preimage_inter,← Set.preimage_sdiff,Set.inter_eq_self_of_subset_right
          (Set.singleton_subset_iff.mpr hz),VectorMeasure.map_add,h z (hw hz),hh]
    · exact ih W hw (fun x hx h' => (Finset.mem_insert.mp (hp x hx h')).resolve_left
        (fun he => hz (he ▸ hx)))

end Oler.Local.Mesh
