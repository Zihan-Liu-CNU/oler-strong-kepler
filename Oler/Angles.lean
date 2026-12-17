module

public import Oler.Constants
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! Sum an affine bound over *cyclic* argument gaps. The two secants of
cosine replace the numerical derivative tests in the proof of Lemma 3.2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler.Angles
open Finset Real

theorem cyclic {α : Type*} (s : Finset α) (θ ε : α → ℝ) (A B : ℝ)
    (hc : 2 ≤ s.card) (hb : ∀ x, -π ≤ θ x ∧ θ x ≤ π)
    (pair : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ g : ℝ, 0 ≤ g →
      cos g = cos (θ x - θ y) → A - B*(ε x + ε y) ≤ g) :
    s.card*A - B*(2*∑ x ∈ s, ε x) ≤ 2*π := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show s.card ≠ 0 by omega)
  let e := (s.equivFinOfCardEq hn).symm
  let f := fun i => θ (e i)
  let ix := (Tuple.sort f).trans e
  let r := finRotate (n+1)
  let a := fun i => θ (ix i)
  let t := fun i => ε (ix i)
  have hs : Monotone a := Tuple.monotone_sort f
  have hm (i : Fin (n+1)) : A - B*(t (r i) + t i) ≤
      a (r i) - a i + if i = Fin.last n then 2*π else 0 := by
    have hne : r i ≠ i := by
      by_cases hi : i = Fin.last n
      · subst i
        simp only [r,finRotate_last]
        intro hh
        have := congrArg Fin.val hh
        simp at this
        omega
      · exact ((lt_finRotate_iff_ne_last i).mpr hi).ne'
    apply pair (ix (r i)) (ix (r i)).property (ix i) (ix i).property
      (fun h => hne (ix.injective (Subtype.ext h)))
    · split
      · have H₁ : -π ≤ a (r i) := (hb _).1
        have H₂ : a i ≤ π := (hb _).2
        linarith
      · next hi => simpa only [add_zero] using sub_nonneg.mpr (hs ((lt_finRotate_iff_ne_last i).mpr hi).le)
    · change cos (a (r i) - a i + _) = cos (a (r i) - a i)
      split <;> simp [cos_add_two_pi]
  have H := sum_le_sum (s := univ) (fun i _ => hm i)
  have ht : ∑ i, t i = ∑ x ∈ s, ε x :=
    (ix.sum_comp (fun x => ε x.val)).trans (sum_coe_sort s ε)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    sum_add_distrib, Equiv.sum_comp r t, ht, sum_add_distrib, sum_sub_distrib, Equiv.sum_comp r a] at H
  simp only [sub_self,zero_add,sum_ite_eq',mem_univ,ite_true] at H
  rw [hn,two_mul (∑ x ∈ s, ε x)]
  exact H

theorem secant {g E M A B : ℝ} (hg : 0 ≤ g) (he : 0 ≤ E) (hm : E ≤ M) (hm' : 0 < M)
    (ha : 0 ≤ A - B*M) (hb : 0 ≤ B) (hc : A ≤ π/2)
    (h₀ : 3/5 ≤ cos A) (h₁ : 3/5 + 2/3*M ≤ cos (A-B*M))
    (h : cos g ≤ 3/5 + 2/3*E) : A-B*E ≤ g := by
  have ht := mul_le_mul_of_nonneg_left hm hb
  have hx : A ∈ Set.Icc (-(π/2)) (π/2) := ⟨by linarith [mul_nonneg hb hm'.le,pi_pos],hc⟩
  have hy : A-B*M ∈ Set.Icc (-(π/2)) (π/2) :=
    ⟨by linarith [pi_pos], by linarith [mul_nonneg hb hm'.le]⟩
  have hv : 0 ≤ E/M := div_nonneg he hm'.le
  have hu : 0 ≤ 1-E/M := sub_nonneg.mpr ((div_le_one hm').mpr hm)
  have hs := strictConcaveOn_cos_Icc.concaveOn.2 hx hy hu hv (by ring)
  simp only [smul_eq_mul] at hs
  rw [show (1-E/M)*A + E/M*(A-B*M) = A-B*E by field_simp; ring] at hs
  by_contra! hn
  have hn' := cos_lt_cos_of_nonneg_of_le_pi hg
    (show A-B*E ≤ π by linarith [pi_pos,mul_nonneg hb he]) hn
  have hh := (add_le_add (mul_le_mul_of_nonneg_left h₀ hu)
    (mul_le_mul_of_nonneg_left h₁ hv)).trans hs
  rw [show (1-E/M)*(3/5) + E/M*(3/5 + 2/3*M) = 3/5+2/3*E by field_simp; ring] at hh
  exact hn'.not_ge (h.trans hh)

set_option maxHeartbeats 800000 in
theorem wide {g E : ℝ} (hg : 0 ≤ g) (he : 0 ≤ E) (hm : E ≤ 52/100)
    (hc : cos g ≤ 3/5 + 2/3*E) : 92/100-12/10*E ≤ g := by
  refine secant hg he hm (by norm_num) (by norm_num) (by norm_num)
    (by linarith [pi_gt_three]) ?_ ?_ hc
  · have h := Real.sum_lt_cos (x := 92/100) (by norm_num) (n := 4) (by decide) (by decide)
    norm_num [sum_range_succ] at h ⊢
    linarith
  · have h := Real.sum_lt_cos (x := 92/100-12/10*(52/100)) (by norm_num) (n := 4)
      (by decide) (by decide)
    norm_num [sum_range_succ] at h ⊢
    linarith

set_option maxHeartbeats 800000 in
theorem narrow {g E : ℝ} (hg : 0 ≤ g) (he : 0 ≤ E) (hm : E ≤ 104/1000)
    (hc : cos g ≤ 3/5 + 2/3*E) : 927/1000-94/100*E ≤ g := by
  refine secant hg he hm (by norm_num) (by norm_num) (by norm_num)
    (by linarith [pi_gt_three]) ?_ ?_ hc
  · have h := Real.sum_lt_cos (x := 927/1000) (by norm_num) (n := 4) (by decide) (by decide)
    norm_num [sum_range_succ] at h ⊢
    linarith
  · have h := Real.sum_lt_cos (x := 927/1000-94/100*(104/1000)) (by norm_num)
      (n := 4) (by decide) (by decide)
    norm_num [sum_range_succ] at h ⊢
    linarith
end Oler.Angles
