module

public import Oler.TwoWalls

/-! A flat window and its two crossing sets in inward normal coordinates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

def foot (y : Space) := (Euclid.splitSpace y).2
theorem foot_loc (p) : foot (loc p) = p.2 := by simp [foot,loc]
theorem foot_turn (x) : foot (turn x) = foot x := by rw [turn,foot_loc];rfl
theorem foot_dist (x y) : dist (foot x) (foot y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,dist_eq_norm,dist_eq_norm,← Euclid.split_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)
theorem foot_cont : Continuous foot :=
  (show LipschitzWith 1 foot from lipschitzWith_iff_dist_le_mul.mpr
    (fun x y => by simpa using foot_dist x y)).continuous

def prism (U : Set Plane) (B : ℝ) := {z : Space | foot z ∈ U ∧ |level z| ≤ 8*B}
def middle (U : Set Plane) (B : ℝ) := {z : Space | foot z ∈ U ∧ |level z| < 3*B}
def deck (U : Set Plane) (B : ℝ) :=
  {z : Space | closedBall (foot z) B ⊆ U ∧ B ≤ level z ∧ level z ≤ 6*B}
def border (U : Set Plane) (B : ℝ) := {z : Space | |level z| ≤ 10*B ∧
  (∃ u ∈ U, dist (foot z) u ≤ 3*B) ∧ ∃ v ∉ U, dist (foot z) v ≤ 3*B}

variable {B : ℝ} {U : Set Plane}

theorem prism_closed (hu : IsClosed U) (B : ℝ) : IsClosed (prism U B) :=
  (hu.preimage foot_cont).inter (isClosed_le level_continuous.abs continuous_const)
theorem middle_meas (hu : IsClosed U) (B : ℝ) : MeasurableSet (middle U B) :=
  (hu.preimage foot_cont).measurableSet.inter (isOpen_lt level_continuous.abs continuous_const).measurableSet
theorem middle_turn (U B x) : turn x ∈ middle U B ↔ x ∈ middle U B := by
  simp [middle,foot_turn,level_turn]
theorem prism_turn (U B x) : turn x ∈ prism U B ↔ x ∈ prism U B := by
  simp [prism,foot_turn,level_turn]

theorem of_border {z : Space} (hz : |level z| ≤ 10*B)
    (hx : ∃ u ∈ U, dist (foot z) u ≤ 3*B) (hd : ¬closedBall (foot z) (3*B) ⊆ U) :
    z ∈ border U B := by
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp hd
  exact ⟨hz,hx,v,hv',by rw [dist_comm];exact hv⟩

theorem deck_sub (hb : 1 ≤ B) : deck U B ⊆ prism U B := by
  rintro z ⟨h,h₁,h₂⟩
  exact ⟨h (mem_closedBall_self (by linarith)),abs_le.mpr (by constructor <;> linarith)⟩

theorem rim_Y (hb : 1 ≤ B) :
    (Set.univ \ (deck U B ∪ turn ⁻¹' deck U B)) ∩ crossing B (middle U B) ⊆ border U B := by
  rintro z ⟨⟨_,hn⟩,⟨x,hx,h₁,h₂⟩,y,hy,h₃⟩
  have hc := abs_le.mp ((level_lip x z).trans hx)
  have hd := abs_le.mp ((level_lip y z).trans hy)
  have hh := (foot_dist x z).trans hx
  rw [dist_comm] at hh
  have ht := abs_lt.mp h₂
  refine of_border (abs_le.mpr (by constructor <;> linarith))
    ⟨_,h₁,by linarith⟩ ?_
  intro h
  have hu : closedBall (foot z) B ⊆ U := (closedBall_subset_closedBall (by linarith)).trans h
  have ha : level z < B := lt_of_not_ge fun h' => hn (Or.inl ⟨hu,h',by linarith⟩)
  have he : -level z < B := by
    apply lt_of_not_ge
    intro h'
    apply hn
    right
    change turn z ∈ deck U B
    simp only [deck,Set.mem_ofPred_eq,level_turn,foot_turn]
    exact ⟨hu,h',by linarith⟩
  exact h₃ ⟨h (((foot_dist y z).trans hy).trans (by linarith)),
    abs_lt.mpr (by constructor <;> linarith)⟩

structure Flat (A : Set Space) (U : Set Plane) (B : ℝ) : Prop where
  high : ∀ x ∈ A, 0 < level x
  law : ∀ x, foot x ∈ U → |level x| ≤ 10*B → (x ∈ A ↔ 3*B ≤ level x)

variable {A : Set Space}
theorem Flat.rim_X (d : Flat A U B) (hb : 1 ≤ B) :
    (prism U B \ deck U B) ∩ crossing B A ⊆ border U B := by
  rintro z ⟨⟨⟨hu,hz⟩,hn⟩,⟨x,hx,h₁⟩,y,hy,h₂⟩
  refine of_border (hz.trans (by linarith)) ⟨_,hu,by rw [dist_self];linarith⟩ ?_
  intro h
  have hh := abs_le.mp hz
  have h₃ := abs_le.mp ((level_lip x z).trans hx)
  have h₄ := abs_le.mp ((level_lip y z).trans hy)
  have h₅ := (d.law x (h (((foot_dist x z).trans hx).trans (by linarith)))
    (abs_le.mpr (by constructor <;> linarith))).mp h₁
  have h₆ : level y < 3*B := lt_of_not_ge fun hy' => h₂ ((d.law y
    (h (((foot_dist y z).trans hy).trans (by linarith)))
    (abs_le.mpr (by constructor <;> linarith))).mpr hy')
  exact hn ⟨(closedBall_subset_closedBall (by linarith)).trans h,by linarith,by linarith⟩


theorem Flat.cut_eq (d : Flat A U B) (hb : 1 ≤ B) :
    middle U B = prism U B \ (A ∪ turn ⁻¹' A) := by
  ext z
  have aux (h : z ∈ prism U B) :
      (z ∈ A ↔ 3*B ≤ level z) ∧ (turn z ∈ A ↔ 3*B ≤ -level z) := by
    have hv := (prism_turn U B z).mpr h
    exact ⟨d.law _ h.1 (h.2.trans (by linarith)),
      (d.law _ hv.1 (hv.2.trans (by linarith))).trans (by rw [level_turn])⟩
  constructor
  · rintro ⟨h,h'⟩
    have hh : z ∈ prism U B := ⟨h,h'.le.trans (by linarith)⟩
    obtain ⟨h₁,h₂⟩ := aux hh
    exact ⟨hh,by rw [mem_union,Set.mem_preimage,h₁,h₂];rcases abs_lt.mp h' with ⟨_,_⟩;grind⟩
  · rintro ⟨hz,hn⟩
    obtain ⟨h₁,h₂⟩ := aux hz
    rw [mem_union,Set.mem_preimage,h₁,h₂] at hn
    exact ⟨hz.1,abs_lt.mpr (by push Not at hn; constructor <;> linarith)⟩

def topSet (U : Set Plane) (B : ℝ) := prism U B ∩ {z | 0 ≤ level z}
theorem top_meas (hu : IsClosed U) (B : ℝ) : MeasurableSet (topSet U B) :=
  (prism_closed hu B).measurableSet.inter (isClosed_le continuous_const level_continuous).measurableSet

theorem deck_supported {Y n} {m : Mesh Y n} (hb : 1 ≤ B) (hu : IsClosed U)
    (d : m.Regular B) (hc : m.Certificate) :
    (m.marked (deck U B)).restrict (topSet U B) = m.marked (deck U B) := by
  have hB := zero_le_one.trans hb
  apply VectorMeasure.ext
  intro F hf
  have hm := top_meas hu B
  have h (x : Space) (ν : SM) (hν : ν.restrict (closedBall x (B/4)) = ν) :
      (@ite SM (x ∈ deck U B) (Classical.propDecidable _) ν 0) (F ∩ topSet U B) =
      (@ite SM (x ∈ deck U B) (Classical.propDecidable _) ν 0) F := by
    split
    · rename_i hx
      have hs : closedBall x (B/4) ⊆ topSet U B := by
        intro y hy
        have ht := abs_le.mp ((level_lip y x).trans hy)
        obtain ⟨h₁,h₂,h₃⟩ := hx
        exact ⟨⟨h₁ (((foot_dist y x).trans hy).trans (by linarith)),
          abs_le.mpr (by constructor <;> linarith)⟩,show 0 ≤ level y by linarith⟩
      have ha : MeasurableSet (closedBall x (B/4)) := measurableSet_closedBall
      rw [← hν,VectorMeasure.restrict_apply _ ha (hf.inter hm),VectorMeasure.restrict_apply _ ha hf,
        Set.inter_assoc,Set.inter_eq_self_of_subset_right hs]
    · simp
  rw [VectorMeasure.restrict_apply _ hm hf,marked,add_apply,add_apply,sums,sums,sums,sums]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl (fun c _ => h _ _ (d.cell_local hB c)))
    (Finset.sum_congr rfl (fun E _ => h _ _ (d.edge_local hB hc E)))

def Flat.twin (d : Flat A U B) {Y n} {m : Mesh Y n} (hb : 1 ≤ B) (hu : IsClosed U)
    (h : m.Regular B) (hc : m.Certificate) :
    Twin (m.marked (deck U B)) A (middle U B) := by
  have aux (x) (hx : x ∈ topSet U B) : x ∈ middle U B ↔ x ∉ A := by
    have hn : turn x ∉ A := by
      intro ht
      have hh := d.high _ ht
      rw [level_turn] at hh
      linarith [show 0 ≤ level x from hx.2]
    rw [d.cut_eq hb]
    simp [hx.1,hn]
  exact ⟨topSet U B,top_meas hu B,deck_supported hb hu h hc,aux,
    fun x hx => (middle_turn U B x).trans (aux x hx)⟩
end Oler.Facets
