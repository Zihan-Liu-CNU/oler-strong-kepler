module

public import Oler.Walls

/-! Uniform linear covers by unit balls via one scalar coordinate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

def Covered (U : Set Space) (C : ℝ) : Prop :=
  ∃ P : Finset Space, P.card ≤ C ∧ ∀ x ∈ U, ∃ p ∈ P, dist x p ≤ 1
def Thin (U : ℝ → Set Space) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → Covered (U t) (C*t)

theorem Covered.mono {U V : Set Space} {C : ℝ} (h : Covered U C) (hs : V ⊆ U) :
    Covered V C := by
  obtain ⟨P,hp,h⟩ := h
  exact ⟨P,hp,fun _ hx => h _ (hs hx)⟩

theorem Covered.pre {U : Set Space} {C : ℝ} (h : Covered U C) (f : Space ≃ᵢ Space) :
    Covered (f ⁻¹' U) C := by
  obtain ⟨P,hp,h⟩ := h
  refine ⟨P.image f.symm,(Nat.cast_le.mpr Finset.card_image_le).trans hp,?_⟩
  intro x hx
  obtain ⟨y,hy,hh⟩ := h _ hx
  exact ⟨_,Finset.mem_image_of_mem f.symm hy,by rwa [← f.dist_eq x, f.apply_symm_apply]⟩

theorem Thin.mono {U V} (h : Thin U) (hs : ∀ t, 1 ≤ t → V t ⊆ U t) : Thin V := by
  obtain ⟨C,hc,hu⟩ := h
  exact ⟨C,hc,fun t ht => (hu t ht).mono (hs t ht)⟩

theorem thin_union {ι : Type} (I : Finset ι) (U : ι → ℝ → Set Space)
    (h : ∀ i ∈ I, Thin (U i)) : Thin (fun t => ⋃ i ∈ I, U i t) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,fun _ _ => ⟨∅,by simp,by simp⟩⟩
  | @insert i I hi ih =>
    obtain ⟨C,hc,hC⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨D,hd,hD⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨C+D,by positivity,?_⟩
    intro t ht
    obtain ⟨P,hp,hP⟩ := hC t ht
    obtain ⟨Q,hq,hQ⟩ := hD t ht
    refine ⟨P ∪ Q,?_,?_⟩
    · rw [add_mul]
      exact (Nat.cast_le.mpr (Finset.card_union_le P Q)).trans (by rw [Nat.cast_add];gcongr)
    intro x hx
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_insert.mp hj with rfl|h'
    · obtain ⟨p,hp',hh⟩ := hP x hj'
      exact ⟨p,Finset.mem_union_left _ hp',hh⟩
    obtain ⟨q,hq',hh⟩ := hQ x (mem_iUnion₂.mpr ⟨j,h',hj'⟩)
    exact ⟨q,Finset.mem_union_right _ hq',hh⟩

theorem thin_parameter {U : ℝ → Set Space} (g : ℝ → Space → ℝ) {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ t, 1 ≤ t → ∀ x ∈ U t, |g t x| ≤ L*t)
    (R : ℝ) (hr : ∀ t, 1 ≤ t → ∀ x ∈ U t, ∀ y ∈ U t, |g t x-g t y| ≤ 1 → dist x y ≤ R) :
    Thin U := by
  obtain ⟨Q,_,hq⟩ := (isCompact_closedBall (0 : Space) R).elim_nhds_subcover
    (fun x => ball x 1) (fun _ _ => ball_mem_nhds _ one_pos)
  refine ⟨(2*L+1)*Q.card,by positivity,?_⟩
  intro t ht
  have ht' : 0 < t := by linarith
  let I := Finset.range (⌊2*L*t⌋₊ + 1)
  let index := fun x => ⌊g t x + L*t⌋₊
  have ha (x) (hx : x ∈ U t) : 0 ≤ g t x + L*t := by linarith [abs_le.mp (h t ht x hx)]
  have hex (i : ℕ) (hi : ∃ x ∈ U t, index x = i) : ∃ y, y ∈ U t ∧ index y = i := hi
  choose! f hf using hex
  refine ⟨(I ×ˢ Q).image (fun p => f p.1 + p.2),?_,?_⟩
  · have hi : (I.card:ℝ) ≤ (2*L+1)*t := by
      rw [show I = _ from rfl,Finset.card_range,Nat.cast_add,Nat.cast_one]
      linarith [Nat.floor_le (show 0 ≤ 2*L*t by positivity)]
    apply (Nat.cast_le.mpr Finset.card_image_le).trans
    rw [Finset.card_product,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg Q.card)).trans_eq (by ring)
  intro x hx
  have hi : index x ∈ I := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
    (Nat.floor_mono (by linarith [abs_le.mp (h t ht x hx)] : g t x+L*t ≤ 2*L*t)))
  obtain ⟨hy,he⟩ := hf (index x) ⟨x,hx,rfl⟩
  have h' (z) (hz : z ∈ U t) :
      (index z:ℝ) ≤ g t z + L*t ∧ g t z + L*t < index z + (1:ℝ) :=
    ⟨Nat.floor_le (ha z hz),Nat.lt_floor_add_one _⟩
  have hh := h' _ hy
  rw [he] at hh
  have hd := hr t ht x hx _ hy (abs_le.mpr (by constructor <;> linarith [h' x hx]))
  rw [dist_eq_norm] at hd
  obtain ⟨q,hq',h₁⟩ := mem_iUnion₂.mp (hq (show x-f (index x) ∈ closedBall 0 R by
    rwa [mem_closedBall,dist_zero_right]))
  refine ⟨_,Finset.mem_image.mpr ⟨(index x,q),Finset.mem_product.mpr ⟨hi,hq'⟩,rfl⟩,?_⟩
  change dist x (f (index x) + q) ≤ 1
  rw [← dist_sub_right _ _ (f (index x)),add_sub_cancel_left]
  exact (mem_ball.mp h₁).le
end Oler.Facets
