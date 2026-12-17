module

public import Oler.MarkTransfer
public import Oler.Cutoff

/-! Three local geometric requirements on the finite meshes, in addition to their cell and edge incidence data. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Circular
open MeasureTheory Real Metric Set


open Local Edge Finset

theorem unit_subset {X Y : Finset Space} (hy : UnitSet Y) (hs : X ⊆ Y) : UnitSet X :=
  fun _ h _ k => hy (hs h) (hs k)

/-- Geometric data still required. Only individual marks have to be compared,
and the locality test only removes one site. No estimates on scores are fields. -/
structure GeometricMeshes where
  B : ℝ
  large : 1 ≤ B
  n : Finset Space → ℕ
  m : ∀ Y, UnitSet Y → Mesh Y (n Y)
  cells : ∀ Y hy c, (m Y hy).CellIdentification Marchal.hminus c
  edges : ∀ Y hy E, E ∈ (m Y hy).edges → Nonempty ((m Y hy).EdgeIdentification Marchal.hminus E)
  regular : ∀ Y hy, (m Y hy).Regular B
  remove : ∀ Y (hy : UnitSet Y) (z p : Space), p ∈ Y → B/4 < dist p z →
    (m Y hy).marked {z} =
      (m (Y.erase p) (unit_subset hy (Finset.erase_subset _ _))).marked {z}
  move : ∀ Y (hy : UnitSet Y) (f : Space ≃ᵢ Space) (z : Space),
    (m (Y.image f) (unit_image hy f)).marked {z} = ((m Y hy).marked (f ⁻¹' {z})).map f

namespace GeometricMeshes
variable (g : GeometricMeshes) {Y X : Finset Space}

theorem shrink (hy : UnitSet Y) (hx : UnitSet X) (z : Space) (hs : X ⊆ Y)
    (ha : ∀ p ∈ Y, dist p z ≤ g.B/4 → p ∈ X) :
    (g.m Y hy).marked {z} = (g.m X hx).marked {z} := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases hm : Y ⊆ X
    · have he := Finset.Subset.antisymm hm hs
      subst Y
      rfl
    obtain ⟨p,hp,hp'⟩ := Finset.not_subset.mp hm
    refine (g.remove _ hy z p hp (lt_of_not_ge (fun h => hp' (ha p hp h)))).trans ?_
    apply ih _ (Finset.erase_ssubset hp)
    · intro x h
      exact Finset.mem_erase.mpr ⟨fun he => hp' (he ▸ h),hs h⟩
    · intro x h
      exact ha x (Finset.mem_of_mem_erase h)

theorem locality (hy : UnitSet Y) (hx : UnitSet X) (Z : Set Space)
    (ha : ∀ z ∈ Z, ∀ p, dist p z ≤ g.B/4 → (p ∈ Y ↔ p ∈ X)) :
    (g.m Y hy).marked Z = (g.m X hx).marked Z := by
  have ht : UnitSet (Y ∩ X) := unit_subset hy Finset.inter_subset_left
  have hh := Mesh.by_marks (g.m X hx) (g.m Y hy) (IsometryEquiv.refl Space) Z
  change (∀ z ∈ Z, (g.m Y hy).marked {z} = ((g.m X hx).marked {z}).map id) →
    (g.m Y hy).marked Z = ((g.m X hx).marked Z).map id at hh
  simp only [VectorMeasure.map_id] at hh
  apply hh
  intro z hz
  refine (g.shrink hy ht z Finset.inter_subset_left ?_).trans
    (g.shrink hx ht z Finset.inter_subset_right ?_).symm
  · exact fun p hp hd => Finset.mem_inter.mpr ⟨hp,(ha z hz p hd).mp hp⟩
  · exact fun p hp hd => Finset.mem_inter.mpr ⟨(ha z hz p hd).mpr hp,hp⟩

theorem natural (hy : UnitSet Y) (hx : UnitSet X) (f : Space ≃ᵢ Space)
    (he : Y.image f = X) (Z : Set Space) :
    (g.m X hx).marked Z = ((g.m Y hy).marked (f ⁻¹' Z)).map f := by
  subst X
  exact Mesh.by_marks _ _ f Z (fun z _ => g.move Y hy f z)
end GeometricMeshes

end Oler.Circular
