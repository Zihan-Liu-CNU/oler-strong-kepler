module

public import Oler.Rim

/-! Only marks with a neighborhood meeting both sides of a cut contribute. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Local.Mesh
open MeasureTheory Real Metric Set


open Finset
variable {Y : Finset Space} {n : ℕ} {m : Mesh Y n} {B : ℝ}

def crossing (B : ℝ) (F : Set Space) :=
  {z | (∃ x ∈ closedBall z (B/4), x ∈ F) ∧ (∃ x ∈ closedBall z (B/4), x ∉ F)}

theorem off_crossing {F : Set Space} (hf : MeasurableSet F) {z : Space}
    (hz : z ∉ crossing B F) {ν : SM} (hu : ν.restrict (closedBall z (B/4)) = ν)
    (hn : ν Set.univ = 0) : ν F = 0 := by
  have ha : MeasurableSet (closedBall z (B/4)) := measurableSet_closedBall
  rw [← hu,VectorMeasure.restrict_apply _ ha hf]
  rcases (F ∩ closedBall z (B/4)).eq_empty_or_nonempty with he|⟨x,hx,hx'⟩
  · rw [he,VectorMeasure.empty]
  have hs : closedBall z (B/4) ⊆ F :=
    fun y hy => by_contradiction fun h => hz ⟨⟨x,hx',hx⟩,y,hy,h⟩
  rw [Set.inter_eq_self_of_subset_right hs,← Set.univ_inter (closedBall z (B/4)),
    ← VectorMeasure.restrict_apply _ ha MeasurableSet.univ,hu,hn]

theorem Regular.cross (d : m.Regular B) (hb : 0 ≤ B) (hc : m.Certificate)
    (Z : Set Space) {F : Set Space} (hf : MeasurableSet F) :
    m.marked Z F = m.marked (Z ∩ crossing B F) F := by
  have h (z : Space) (ν : SM) (hu : ν.restrict (closedBall z (B/4)) = ν)
      (hn : ν Set.univ = 0) :
      (if z ∈ Z then ν else 0 : SM) F = (@ite SM (z ∈ Z ∩ crossing B F) (Classical.propDecidable _) ν 0) F := by
    by_cases hz : z ∈ crossing B F
    · simp [hz]
    · simp [hz]
      split <;> simp [off_crossing hf hz hu hn]
  rw [marked,marked,add_apply,add_apply,sums,sums,sums,sums]
  exact congrArg₂ (· + ·)
    (sum_congr rfl (fun c _ => h _ _ (d.cell_local hb c) (m.cell_zero c)))
    (sum_congr rfl (fun E _ => h _ _ (d.edge_local hb hc E) (m.edge_zero E)))

theorem split_marked (m : Mesh Y n) (Z A : Set Space) :
    m.marked Z = m.marked (Z ∩ A) + m.marked (Z \ A) := by
  rw [marked,marked,marked,add_add_add_comm _ (∑ E ∈ m.edges, _),← sum_add_distrib,← sum_add_distrib]
  congr 1 <;> apply sum_congr rfl <;> intro p _ <;>
    simp only [Set.mem_inter_iff,Set.mem_sdiff] <;> split_ifs <;> simp_all

def markCap (B : ℝ) := 6*massCap B + 2*gateBudget B

theorem markCap_nonneg (B : ℝ) : 0 ≤ markCap B := by
  have hρ : 0 ≤ rho := by linarith [rho_bounds.1]
  unfold markCap massCap gateBudget
  positivity

theorem Regular.cover (d : m.Regular B) (hb : 0 ≤ B) (hy : UnitSet Y) (hc : m.Certificate)
    {F : Set Space} (hf : MeasurableSet F) (A : Finset Space)
    {Z : Set Space} (h : ∀ z ∈ Z, ∃ x ∈ A, dist z x ≤ B) :
    |m.marked Z F| ≤ A.card*markCap B := by
  induction A using Finset.induction_on generalizing Z with
  | empty =>
    have he : Z = ∅ := Set.eq_empty_of_forall_notMem (fun z hz => by simpa using h z hz)
    simp [he,marked]
  | @insert x A hx ih =>
    have hi : ∀ z ∈ Z \ closedBall x B, ∃ y ∈ A, dist z y ≤ B := by
      intro z hz
      obtain ⟨y,hy,h'⟩ := h z hz.1
      rcases Finset.mem_insert.mp hy with rfl|h₁
      · exact (hz.2 h').elim
      exact ⟨_,h₁,h'⟩
    rw [split_marked m Z (closedBall x B),add_apply,card_insert_of_notMem hx,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm (_*markCap B)]
    exact (abs_add_le _ _).trans (add_le_add
      (d.marked_bound hb hy hc x Set.inter_subset_right hf) (ih hi))


theorem marked_univ (m : Mesh Y n) : m.marked Set.univ = m.total := by
  simp [marked,total]

/-- A cover of only the marks that can contribute to the residual cut. -/
def RimCover (B R : ℝ) (Z F : Set Space) : Prop :=
  ∃ A : Finset Space, A.card ≤ R ∧ ∀ z ∈ Z ∩ crossing B F, ∃ x ∈ A, dist z x ≤ B

theorem Regular.residual (d : m.Regular B) (hb : 0 ≤ B) (hy : UnitSet Y) (hc : m.Certificate)
    {F Z A : Set Space} (hf : MeasurableSet F) (hs : A ⊆ Z)
    {R : ℝ} (hr : RimCover B R (Z \ A) F) :
    |m.marked Z F - m.marked A F| ≤ R*markCap B := by
  obtain ⟨T,ht,hT⟩ := hr
  rw [split_marked m Z A,Set.inter_eq_self_of_subset_right hs,add_apply,add_sub_cancel_left,
    d.cross hb hc _ hf]
  exact (d.cover hb hy hc hf T hT).trans (mul_le_mul_of_nonneg_right ht (markCap_nonneg _))

end Oler.Local.Mesh
