module

public import Oler.Contact
public import Oler.Score
public import Oler.Delta

/-! Section 3. A finite unit packing in a half-space. The three types of
contact deficit are evaluated at the actual centers of its reflection. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler
open Real Finset Local Edge

theorem loc_inj : Function.Injective loc := Euclid.splitSpace.symm.injective
theorem mirror_inj : Function.Injective mirror :=
  Function.LeftInverse.injective (g := mirror) (fun p => by simp [mirror])

theorem loc_dist (p q : Point) : ‖loc p - loc q‖ = √(d2 p q) := by
  rw [← loc_sq,Real.sqrt_sq (norm_nonneg _)]

structure HalfPacking where
  S : Finset Point
  G : Finset Point
  low : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < 1/2
  far : ∀ p ∈ G, 1/2 ≤ p.1
  sep : Packing ↑(S ∪ G : Finset Point)

namespace HalfPacking
variable (a : HalfPacking)

def X := (a.S ∪ a.G).image loc
def Y := ((a.S ∪ a.G) ∪ a.G.image mirror).image loc

theorem slab (p) (hp : p ∈ a.S) : 0 ≤ p.1 ∧ p.1 ≤ 1/2 :=
  ⟨(a.low p hp).1,(a.low p hp).2.le⟩

theorem pack : Packing a.S := fun _ hp _ hq =>
  a.sep (mem_union_left _ hp) (mem_union_left _ hq)

theorem distinct : Disjoint a.S a.G :=
  disjoint_left.mpr fun {p} hp hq => (a.low p hp).2.not_ge (a.far p hq)

theorem heights (p) (hp : p ∈ a.S ∪ a.G) : 0 ≤ p.1 := by
  rcases mem_union.mp hp with h|h
  · exact (a.low p h).1
  · linarith [a.far p h]

theorem distinct_copy : Disjoint (a.S ∪ a.G) (a.G.image mirror) := by
  apply disjoint_left.mpr
  intro p hp h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  have h₁ := a.heights _ hp
  change 0 ≤ -q.1 at h₁
  linarith [a.far q hq]

theorem packingY : UnitSet a.Y := by
  have h : Packing (doubled ↑(a.S ∪ a.G : Finset Point)) := reflected_packing a.sep a.heights
  have sub : (↑((a.S ∪ a.G) ∪ a.G.image mirror : Finset Point) : Set Point) ⊆
      doubled ↑(a.S ∪ a.G : Finset Point) := by
    intro p hp
    rcases mem_union.mp hp with hh|hh
    · exact Or.inl hh
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hh
    exact Or.inr ⟨q,⟨mem_union_right _ hq,a.far q hq⟩,rfl⟩
  intro p hp q hq hne
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
  rw [loc_sq]
  exact h (sub hv) (sub hw) (fun e => hne (congrArg loc e))

theorem shallow_in {p} (hp : p ∈ a.S) : loc p ∈ a.Y :=
  mem_image_of_mem _ (mem_union_left _ (mem_union_left _ hp))
theorem deep_in {q} (hq : q ∈ a.G) : loc q ∈ a.Y :=
  mem_image_of_mem _ (mem_union_left _ (mem_union_right _ hq))
theorem copy_in {q} (hq : q ∈ a.G) : loc (mirror q) ∈ a.Y :=
  mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ hq))

theorem expand (f : Space → ℝ) :
    ∑ p ∈ a.Y, f p = (∑ p ∈ a.S, f (loc p)) + (∑ q ∈ a.G, f (loc q)) +
      ∑ q ∈ a.G, f (loc (mirror q)) := by
  rw [Y,sum_image loc_inj.injOn,sum_union a.distinct_copy,sum_union a.distinct,
    sum_image mirror_inj.injOn]

theorem all_contacts {p : Point} (hp : loc p ∈ a.Y) :
    kappa a.Y (loc p) = 12 + kiss 0 -
      (originals a.S p + originals a.G p + reflected a.G p) := by
  have he := sum_erase_add a.Y (value (loc p)) hp
  rw [a.expand] at he
  simp only [value,loc_dist,d2_self,sqrt_zero] at he
  unfold kappa value originals reflected
  linarith only [he]

theorem erase {A : Finset Point} {p} (hp : p ∈ A) :
    originals A p = originals (A.erase p) p + kiss 0 := by
  unfold originals
  rw [← sum_erase_add A (fun q => kiss (√(d2 p q))) hp,d2_self,sqrt_zero]

theorem shallow_eq {p} (hp : p ∈ a.S) :
    kappa a.Y (loc p) = 12-shallowSum a.S p-originals a.G p-reflected a.G p := by
  rw [a.all_contacts (a.shallow_in hp),erase hp,shallowSum]
  ring

theorem deep_eq {q} (hq : q ∈ a.G) :
    kappa a.Y (loc q) = 12-common a.G q-originals a.S q := by
  rw [a.all_contacts (a.deep_in hq),erase hq,common]
  ring

theorem copy_eq {q} (hq : q ∈ a.G) :
    kappa a.Y (loc (mirror q)) = 12-common a.G q-originals a.S (mirror q) := by
  have he : originals a.G (mirror q) = reflected a.G q := by
    refine sum_congr rfl fun p _ => ?_
    rw [d2_comm,mirror_formula,d2_comm p,mirror_formula]
    ring_nf
  have hf : reflected a.G (mirror q) = originals a.G q := by
    simp only [reflected,originals,mirror_iso]
  rw [a.all_contacts (a.copy_in hq),he,hf,erase hq,common]
  ring

end HalfPacking
end Oler
