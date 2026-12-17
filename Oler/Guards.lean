module

public import Oler.Sweep

/-! Four distant auxiliary sites bound every original power cell.
There is no assumption that the input is in general position. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Diagram
open MeasureTheory Real Metric Set

open Isodiametric

def guards (T : ℝ) : Finset Point :=
  {(0,xy (T,T)),(0,xy (T,-T)),(0,xy (-T,T)),(0,xy (-T,-T))}

theorem corner_sq (x y : ℝ) : ‖xy (x,y)‖^2 = x^2+y^2 := by
  simp [xy,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]

theorem guard_mem {T} {q : Point} (hq : q ∈ guards T) :
    q.1 = 0 ∧ ‖q.2‖^2 = 2*T^2 := by
  simp only [guards,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> simp only [corner_sq,true_and] <;> ring

theorem guard_sep {T} (ht : 1 ≤ T) : Packing ↑(guards T) := by
  intro p hp q hq hn
  simp only [Finset.mem_coe,guards,Finset.mem_insert,Finset.mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;> try contradiction
  all_goals rw [d2,← dist_eq_norm,pair_sq]; norm_num; nlinarith [le_abs_self (T+T),neg_le_abs (-T-T)]

theorem guard_max (T : ℝ) (ht : 1 ≤ T) (v : Plane) :
    ∃ q ∈ guards T, T*‖v‖ ≤ ⟪v,q.2⟫ := by
  have he : ‖v‖ ≤ |v 0|+|v 1| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ |v 0|+|v 1|)]
    simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs]
    nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ T by linarith)
  rcases le_total 0 (v 0) with h₁|h₁ <;> rcases le_total 0 (v 1) with h₂|h₂
  · refine ⟨(0,xy (T,T)),by simp [guards],?_⟩
    rw [abs_of_nonneg h₁,abs_of_nonneg h₂] at hh
    simp [xy,PiLp.inner_apply,Fin.sum_univ_two]; linarith
  · refine ⟨(0,xy (T,-T)),by simp [guards],?_⟩
    rw [abs_of_nonneg h₁,abs_of_nonpos h₂] at hh
    simp [xy,PiLp.inner_apply,Fin.sum_univ_two]; linarith
  · refine ⟨(0,xy (-T,T)),by simp [guards],?_⟩
    rw [abs_of_nonpos h₁,abs_of_nonneg h₂] at hh
    simp [xy,PiLp.inner_apply,Fin.sum_univ_two]; linarith
  · refine ⟨(0,xy (-T,-T)),by simp [guards],?_⟩
    rw [abs_of_nonpos h₁,abs_of_nonpos h₂] at hh
    simp [xy,PiLp.inner_apply,Fin.sum_univ_two]; linarith

theorem enclose {P : Finset Point} (hy : Packing P) (hs : Slab P) :
    ∃ Y : Finset Point, P ⊆ Y ∧ Packing Y ∧ Slab Y ∧ Y.card ≤ P.card + 4 ∧
      ∀ p ∈ P, Bornology.IsBounded (powerCell Y p) := by
  let B := ∑ p ∈ P, ‖p.2‖
  have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB (p) (hp : p ∈ P) : ‖p.2‖ ≤ B :=
    Finset.single_le_sum (f := fun p : Point => ‖p.2‖) (fun _ _ => norm_nonneg _) hp
  let T := B+1
  have ht : 1 ≤ T := by unfold T; linarith
  have hq (p) (hp : p ∈ P) (q) (hq : q ∈ guards T) : 1 ≤ d2 p q := by
    have h₁ : T ≤ ‖q.2‖ := by nlinarith [(guard_mem hq).2,norm_nonneg q.2]
    have h₂ : 1 ≤ ‖p.2-q.2‖ := by
      have h := norm_sub_norm_le q.2 p.2
      rw [norm_sub_rev] at h
      unfold T at h₁
      linarith [hB p hp]
    unfold d2
    nlinarith [sq_nonneg (p.1-q.1)]
  refine ⟨P ∪ guards T,Finset.subset_union_left,?_,?_,?_,?_⟩
  · intro p hp q hq' hn
    rcases Finset.mem_union.mp hp with h|h <;> rcases Finset.mem_union.mp hq' with g|g
    · exact hy h g hn
    · exact hq p h q g
    · rw [d2_comm]; exact hq q g p h
    · exact guard_sep ht h g hn
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact hs p h
    · rw [(guard_mem h).1]; norm_num
  · apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add_left
    unfold guards
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
  intro p hp
  apply (isBounded_closedBall (x := (0:Plane)) (r := T^2)).subset
  intro v hv
  obtain ⟨q,hg,hmax⟩ := guard_max T ht v
  obtain ⟨hz,hh⟩ := guard_mem hg
  have hw : weight q.1 = 0 := by simp [hz,weight,d]
  have ha := hv q (Finset.mem_union_right _ hg)
  rw [power,power,hw,norm_sub_sq_real,norm_sub_sq_real,hh] at ha
  have h₁ := (real_inner_le_norm v p.2).trans (mul_le_mul_of_nonneg_left (hB p hp) (norm_nonneg _))
  rw [mem_closedBall,dist_zero_right]
  unfold T at *
  linarith only [ha,h₁,hmax,(weights hs hp).1,sq_nonneg ‖p.2‖]

end Oler.Diagram
