module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Zorn
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.GCongr

/-! Axial coordinates for Euclidean 3-space. We always use the explicit
squared Euclidean distance below, never the product supremum metric. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Oler

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Point := ℝ × Plane

def d2 (p q : Point) : ℝ := (p.1 - q.1)^2 + ‖p.2 - q.2‖^2

theorem d2_comm (p q : Point) : d2 p q = d2 q p := by
  unfold d2
  rw [norm_sub_rev, sub_sq_comm]

@[simp] theorem d2_self (p : Point) : d2 p p = 0 := by simp [d2]

def Packing (X : Set Point) : Prop := X.Pairwise fun p q => 1 ≤ d2 p q
def CanAdd (X : Set Point) (p : Point) : Prop := ∀ q ∈ X, 1 ≤ d2 p q
def Saturated (X : Set Point) : Prop := Packing X ∧ ∀ p, ¬CanAdd X p

theorem canAdd_not_mem {X : Set Point} {p : Point} (h : CanAdd X p) : p ∉ X := by
  intro hp
  have := h p hp
  norm_num at this

theorem insert_packing {X : Set Point} {p : Point} (hX : Packing X)
    (h : CanAdd X p) : Packing (insert p X) := by
  intro q hq r hr hne
  rcases hq with rfl | hq <;> rcases hr with rfl | hr
  · exact (hne rfl).elim
  · exact h _ hr
  · rw [d2_comm]; exact h _ hq
  · exact hX hq hr hne

/-- Extend inside a prescribed allowed region. No boundedness needed. -/
theorem maximal_extension (X D : Set Point) (hX : Packing X) (hXD : X ⊆ D) :
    ∃ Y, X ⊆ Y ∧ Y ⊆ D ∧ Packing Y ∧ ∀ p ∈ D, ¬CanAdd Y p := by
  let S : Set (Set Point) := {Y | Y ⊆ D ∧ Packing Y}
  have hc : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ u ∈ S, ∀ s ∈ c, s ⊆ u := by
    intro c hc hchain _
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hc hs).1, ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro p hp q hq hpq
    obtain ⟨u, hu, hpu⟩ := Set.mem_sUnion.mp hp
    obtain ⟨v, hv, hqv⟩ := Set.mem_sUnion.mp hq
    rcases hchain.total hu hv with h | h
    · exact (hc hv).2 (h hpu) hqv hpq
    · exact (hc hu).2 hpu (h hqv) hpq
  obtain ⟨Y, hXY, hY, hmax⟩ := zorn_subset_nonempty S hc X ⟨hXD, hX⟩
  refine ⟨Y, hXY, hY.1, hY.2, ?_⟩
  intro p hp h
  have hi : insert p Y ∈ S := ⟨Set.insert_subset hp hY.1, insert_packing hY.2 h⟩
  exact canAdd_not_mem h (hmax hi (Set.subset_insert p Y) (Set.mem_insert p Y))

theorem saturate {X : Set Point} (hX : Packing X) :
    ∃ Y, X ⊆ Y ∧ Saturated Y := by
  obtain ⟨Y, h, _, hY, hmax⟩ := maximal_extension X Set.univ hX (Set.subset_univ X)
  exact ⟨Y, h, hY, fun p => hmax p (Set.mem_univ _)⟩

end Oler
