module

public import Oler.Pairing

/-! A common system of meshes. The unproved geometric hypothesis concerns only finite packings, not bodies or windows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Circular
open MeasureTheory Real Metric Set


open Local Edge Finset

/-- The required mesh theorem, stated for all unit-separated finite sets.
Locality concerns signed measures indexed by marks. Naturality transports
both their marks and their values. -/
structure Family where
  B : ℝ
  large : 1 ≤ B
  n : Finset Space → ℕ
  m : ∀ Y, UnitSet Y → Mesh Y (n Y)
  cert : ∀ Y h, (m Y h).Certificate
  regular : ∀ Y h, (m Y h).Regular B
  locality : ∀ {Y X} (hy : UnitSet Y) (hx : UnitSet X) (Z : Set Space),
    (∀ z ∈ Z, ∀ p, dist p z ≤ B/4 → (p ∈ Y ↔ p ∈ X)) →
      (m Y hy).marked Z = (m X hx).marked Z
  natural : ∀ {Y X} (hy : UnitSet Y) (hx : UnitSet X) (f : Space ≃ᵢ Space),
    Y.image f = X → ∀ Z, (m X hx).marked Z = ((m Y hy).marked (f ⁻¹' Z)).map f

theorem unit_image {X : Finset Space} (hx : UnitSet X) (f : Space ≃ᵢ Space) :
    UnitSet (X.image f) := by
  intro p hp q hq hn
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hq
  rw [← dist_eq_norm,f.dist_eq,dist_eq_norm]
  exact hx hx' hy' (mt (congrArg f) hn)

theorem original_sub (a : HalfPacking) : a.X ⊆ a.Y := by
  unfold HalfPacking.X HalfPacking.Y
  exact Finset.image_mono loc Finset.subset_union_left

theorem original_pack (a : HalfPacking) : UnitSet a.X :=
  fun _ h _ h' => a.packingY (original_sub a h) (original_sub a h')

theorem above_plane (a : HalfPacking) {p} (hp : p ∈ a.X) : 0 ≤ level p := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  rw [level_loc]
  exact a.heights _ hq

theorem deep_upper (a : HalfPacking) (p) (hp : 0 < level p) : p ∈ a.Y ↔ p ∈ a.X := by
  refine ⟨?_,fun h => original_sub a h⟩
  intro h
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  rcases Finset.mem_union.mp hq with h|h
  · exact mem_image_of_mem loc h
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  rw [← turn_loc,level_turn,level_loc] at hp
  linarith [a.far r hr]

def flipped (a : HalfPacking) := a.X.image turn

theorem deep_lower (a : HalfPacking) (p) (hp : level p ≤ -(1/2)) : p ∈ a.Y ↔ p ∈ flipped a := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    rcases Finset.mem_union.mp hq with h|h
    · rw [level_loc] at hp
      linarith [a.heights _ h]
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨loc r,mem_image_of_mem loc (mem_union_right _ hr),turn_loc r⟩
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    obtain ⟨q,hmem,rfl⟩ := mem_image.mp hq
    rw [level_turn,level_loc] at hp
    have hh : q ∈ a.G := (Finset.mem_union.mp hmem).resolve_left (fun h => by linarith [a.low q h])
    rw [turn_loc]
    exact mem_image_of_mem loc (mem_union_right _ (mem_image_of_mem mirror hh))

namespace Family
variable (D : Family)

theorem mirror_marks (a : HalfPacking) (L : ℝ) :
    (D.m a.Y a.packingY).marked (pairing D.B L ∪ turn ⁻¹' pairing D.B L) =
      (D.m a.X (original_pack a)).marked (pairing D.B L) +
      ((D.m a.X (original_pack a)).marked (pairing D.B L)).map turn := by
  have hb := D.large
  let U := pairing D.B L
  let V := turn ⁻¹' U
  have hs : (U ∪ V) \ U = V := by
    ext z
    have hn (hz : z ∈ V) : z ∉ U := by
      intro hu
      have hh : D.B ≤ level (turn z) := hz.2
      rw [level_turn] at hh
      linarith [hu.2]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,hn h⟩⟩
  have hu := D.locality a.packingY (original_pack a) U (by
    intro z hz p hp
    exact deep_upper a p (by linarith [hz.2,abs_le.mp ((level_lip p z).trans hp)]))
  have hf : UnitSet (flipped a) := unit_image (original_pack a) turnLinear.toIsometryEquiv
  have hv := D.locality a.packingY hf V (by
    intro z hz p hp
    have hh : D.B ≤ level (turn z) := hz.2
    rw [level_turn] at hh
    exact deep_lower a p (by linarith [abs_le.mp ((level_lip p z).trans hp)]))
  have he := D.natural (original_pack a) hf turnLinear.toIsometryEquiv rfl V
  change _ = ((D.m a.X (original_pack a)).marked (turn ⁻¹' V)).map turn at he
  rw [show turn ⁻¹' V = U by ext; simp [V,turn_turn]] at he
  rw [Mesh.split_marked _ (U ∪ V) U,Set.inter_eq_self_of_subset_right Set.subset_union_left,
    hs,hu,hv,he]
end Family
end Oler.Circular
