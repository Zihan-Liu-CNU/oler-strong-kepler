/-
Kepler 2.0 `B7` Aggregate Linear Bounds on `StarData k` (`Kepler.Text.Tame.Tight.StarAgg`).

Extracts the 6 scalar face-class aggregates `(T3, T4, T5, A3, A4, A5 : ℝ)` + counts
`(p, q, r : ℕ)` from any `S : StarData k` and proves ALL permutation-invariant `Kcblrqc`
+ `L1Bounds` + `Tame11b` + `Tame12o` bounds cleanly over plain `ℝ` variables:
- `star_deg_le_7` (`Tame11b`)
- `star_tame12o_deg_le_6` & `star_tame12o_deg6_501` (`Tame12o`, all 49 `r > 0` deg 6/7 types)
- `star_adm2_r0` (all 29 `r = 0` types except `(5, 0)`)
- `star_tri_5_0_1` (`(5, 0, 1)` tri sum ≥ `0.6366`)
- `star_l1_tri_2_0_1`, `star_l1_tq_3_1_1`, `star_l1_tq_2_2_1`, `star_l1_tq_2_1_2`, `star_l1_false_1_3_1`

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
module

public import Kepler.Graphs.StaticPeel.Tight.NodeStar

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Kepler.Text.Tame.Tight

open Classical

/-- Exact `b_tame` table (matches `StaticTamePlanarHypermap.staticBTame` verbatim). -/
def starBTame (p q : ℕ) : ℝ :=
  if p = 0 ∧ q = 3 then 0.618 else if p = 0 ∧ q = 4 then 0.97 else
    if p = 1 ∧ q = 2 then 0.656 else if p = 1 ∧ q = 3 then 0.618 else
      if p = 2 ∧ q = 1 then 0.797 else if p = 2 ∧ q = 2 then 0.412 else
        if p = 2 ∧ q = 3 then 1.2851 else if p = 3 ∧ q = 1 then 0.311 else
          if p = 3 ∧ q = 2 then 0.817 else if p = 4 ∧ q = 0 then 0.347 else
            if p = 4 ∧ q = 1 then 0.366 else if p = 5 ∧ q = 0 then 0.04 else
              if p = 5 ∧ q = 1 then 1.136 else if p = 6 ∧ q = 0 then 0.686 else
                if p = 7 ∧ q = 0 then 1.450 else 1.541

/-- Plain non-dependent scalar summary of a `StarData k`. -/
structure StarAggData where
  p : ℕ
  q : ℕ
  r : ℕ
  T3 : ℝ
  T4 : ℝ
  T5 : ℝ
  A3 : ℝ
  A4 : ℝ
  A5 : ℝ
  hT3nn : 0 ≤ T3
  hT4nn : 0 ≤ T4
  hT5nn : 0 ≤ T5
  hAlo : (6.283185 : ℝ) ≤ A3 + A4 + A5
  hAhi : A3 + A4 + A5 ≤ (6.283186 : ℝ)
  hThi : T3 + T4 + T5 ≤ (1.541 : ℝ)
  hP1 : (0.77 : ℝ) * (p : ℝ) ≤ T3 + 0.626 * A3
  hP2 : (-0.32 : ℝ) * (p : ℝ) ≤ T3 - 0.259 * A3
  hP3 : (-0.724 : ℝ) * (p : ℝ) ≤ T3 - 0.507 * A3
  hA3lo : (0.852 : ℝ) * (p : ℝ) ≤ A3
  hA3hi : A3 ≤ (1.893 : ℝ) * (p : ℝ)
  hQ3 : (1.433 : ℝ) * (q : ℝ) ≤ T4 + 0.7573 * A4
  hQ4 : (-0.777 : ℝ) * (q : ℝ) ≤ T4 - 0.453 * A4
  hT4lo : (0.206 : ℝ) * (q : ℝ) ≤ T4
  hA4lo : (1.15 : ℝ) * (q : ℝ) ≤ A4
  hA4hi : A4 ≤ (3.141593 : ℝ) * (q : ℝ)
  hT5lo : (0.4819 : ℝ) * (r : ℝ) ≤ T5
  hA5lo : (1.15 : ℝ) * (r : ℝ) ≤ A5
  hA5hi : A5 ≤ (3.141593 : ℝ) * (r : ℝ)

private theorem sum_filter_linear_le {k : ℕ} (F : Finset (Fin k)) (g h : Fin k → ℝ) (c : ℝ)
    (hpt : ∀ i ∈ F, c ≤ g i + h i) :
    (F.card : ℝ) * c ≤ ∑ i ∈ F, g i + ∑ i ∈ F, h i := by
  have h1 := Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at h1
  exact h1

/-- Extract the scalar `StarAggData` from any `S : StarData k`. -/
def starAggOf {k : ℕ} (S : StarData k) :
    { A : StarAggData //
      A.p = (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card ∧
      A.q = (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card ∧
      A.r = (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card ∧
      A.p + A.q + A.r = k ∧
      A.T3 = ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i = 3), S.t i ∧
      A.T3 + A.T4 = ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i ≤ 4), S.t i ∧
      A.T3 + A.T4 + A.T5 = ∑ i : Fin k, S.t i } := by
  set F3 := Finset.univ.filter (fun i : Fin k => S.flen i = 3)
  set F4 := Finset.univ.filter (fun i : Fin k => S.flen i = 4)
  set F5 := Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)
  set FTQ := Finset.univ.filter (fun i : Fin k => S.flen i ≤ 4)
  have hd34 : Disjoint F3 F4 := by
    rw [Finset.disjoint_left]; intro i h3 h4
    simp only [F3, F4, Finset.mem_filter, Finset.mem_univ, true_and] at h3 h4; omega
  have hFTQ : F3 ∪ F4 = FTQ := by
    ext i; simp only [F3, F4, FTQ, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have := S.hflen i; omega
  have hdTQ5 : Disjoint FTQ F5 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [FTQ, F5, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hAll : FTQ ∪ F5 = Finset.univ := by
    ext i; simp only [FTQ, F5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hcard : F3.card + F4.card + F5.card = k := by
    have h1 := Finset.card_union_of_disjoint hd34
    have h2 := Finset.card_union_of_disjoint hdTQ5
    rw [hFTQ] at h1; rw [hAll, Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hsum_split : ∀ g : Fin k → ℝ,
      (∑ i ∈ F3, g i) + (∑ i ∈ F4, g i) = ∑ i ∈ FTQ, g i ∧
      (∑ i ∈ F3, g i) + (∑ i ∈ F4, g i) + (∑ i ∈ F5, g i) = ∑ i : Fin k, g i := by
    intro g
    have h1 : (∑ i ∈ F3, g i) + (∑ i ∈ F4, g i) = ∑ i ∈ FTQ, g i := by
      rw [← Finset.sum_union hd34, hFTQ]
    have h2 : (∑ i ∈ FTQ, g i) + (∑ i ∈ F5, g i) = ∑ i : Fin k, g i := by
      rw [← Finset.sum_union hdTQ5, hAll]
    exact ⟨h1, by rw [h1]; exact h2⟩
  have hT_sp := hsum_split S.t
  have hA_sp := hsum_split S.a
  refine ⟨{
    p := F3.card
    q := F4.card
    r := F5.card
    T3 := ∑ i ∈ F3, S.t i
    T4 := ∑ i ∈ F4, S.t i
    T5 := ∑ i ∈ F5, S.t i
    A3 := ∑ i ∈ F3, S.a i
    A4 := ∑ i ∈ F4, S.a i
    A5 := ∑ i ∈ F5, S.a i
    hT3nn := Finset.sum_nonneg fun i _ => S.ht_nn i
    hT4nn := Finset.sum_nonneg fun i _ => S.ht_nn i
    hT5nn := Finset.sum_nonneg fun i _ => S.ht_nn i
    hAlo := by rw [hA_sp.2]; exact S.hsum_a_lo
    hAhi := by rw [hA_sp.2]; exact S.hsum_a_hi
    hThi := by rw [hT_sp.2]; exact S.hsum_t_hi
    hP1 := by
      have h := sum_filter_linear_le F3 S.t (fun i => 0.626 * S.a i) 0.77 fun i hi =>
        S.htri_p1 i (Finset.mem_filter.mp hi).2
      rw [← Finset.mul_sum] at h; linarith
    hP2 := by
      have h := sum_filter_linear_le F3 S.t (fun i => -0.259 * S.a i) (-0.32) fun i hi => by
        linarith [S.htri_p2 i (Finset.mem_filter.mp hi).2]
      rw [← Finset.mul_sum] at h; linarith
    hP3 := by
      have h := sum_filter_linear_le F3 S.t (fun i => -0.507 * S.a i) (-0.724) fun i hi => by
        linarith [S.htri_p3 i (Finset.mem_filter.mp hi).2]
      rw [← Finset.mul_sum] at h; linarith
    hA3lo := by
      have h := Finset.sum_le_sum fun i (hi : i ∈ F3) => S.htri_az_lo i (Finset.mem_filter.mp hi).2
      rw [Finset.sum_const, nsmul_eq_mul] at h; linarith
    hA3hi := by
      have h := Finset.sum_le_sum fun i (hi : i ∈ F3) => S.htri_az_hi i (Finset.mem_filter.mp hi).2
      rw [Finset.sum_const, nsmul_eq_mul] at h; linarith
    hQ3 := by
      have h := sum_filter_linear_le F4 S.t (fun i => 0.7573 * S.a i) 1.433 fun i hi =>
        S.hquad_q3 i (Finset.mem_filter.mp hi).2
      rw [← Finset.mul_sum] at h; linarith
    hQ4 := by
      have h := sum_filter_linear_le F4 S.t (fun i => -0.453 * S.a i) (-0.777) fun i hi => by
        linarith [S.hquad_q4 i (Finset.mem_filter.mp hi).2]
      rw [← Finset.mul_sum] at h; linarith
    hT4lo := by
      have h := Finset.sum_le_sum fun i (hi : i ∈ F4) => S.hquad_tau i (Finset.mem_filter.mp hi).2
      rw [Finset.sum_const, nsmul_eq_mul] at h; linarith
    hA4lo := by
      have h := Finset.sum_le_sum fun i (hi : i ∈ F4) =>
        S.hnontri_az_lo i (by have := (Finset.mem_filter.mp hi).2; omega)
      rw [Finset.sum_const, nsmul_eq_mul] at h; linarith
    hA4hi := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ F4) => S.ha_hi i
      rw [Finset.sum_const, nsmul_eq_mul] at h; linarith
    hT5lo := by
      have h := Finset.sum_le_sum fun i (hi : i ∈ F5) => by
        have h5 : 5 ≤ S.flen i := (Finset.mem_filter.mp hi).2
        have h6 : S.flen i ≤ 6 := (S.hflen i).2
        have hcases : S.flen i = 5 ∨ S.flen i = 6 := by omega
        rcases hcases with h5' | h6'
        · exact S.hpent_tau i h5'
        · linarith [S.hhex_tau i h6']
      rw [Finset.sum_const, nsmul_eq_mul] at h; linarith
    hA5lo := by
      have h := Finset.sum_le_sum fun i (hi : i ∈ F5) =>
        S.hnontri_az_lo i (by have := (Finset.mem_filter.mp hi).2; omega)
      rw [Finset.sum_const, nsmul_eq_mul] at h; linarith
    hA5hi := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ F5) => S.ha_hi i
      rw [Finset.sum_const, nsmul_eq_mul] at h; linarith
  }, rfl, rfl, rfl, hcard, rfl, hT_sp.1, hT_sp.2⟩

/-! ## Pure Scalar Arithmetic Theorems on `StarAggData` -/

private theorem agg_deg_le_7 (A : StarAggData) : A.p + A.q + A.r ≤ 7 := by
  by_contra hgt
  have h8 : (8 : ℝ) ≤ (A.p : ℝ) + (A.q : ℝ) + (A.r : ℝ) := by
    exact_mod_cast (show 8 ≤ A.p + A.q + A.r by omega)
  have hqnn : (0 : ℝ) ≤ (A.q : ℝ) := Nat.cast_nonneg _
  have hrnn : (0 : ℝ) ≤ (A.r : ℝ) := Nat.cast_nonneg _
  linarith [A.hAhi, A.hA3lo, A.hA4lo, A.hA5lo]

private theorem agg_tame12o_deg_le_6 (A : StarAggData) (hr : 1 ≤ A.r) :
    A.p + A.q + A.r ≤ 6 := by
  have h7 := agg_deg_le_7 A
  by_contra hgt
  by_cases hp5 : A.p ≤ 5
  · have hpR : (A.p : ℝ) ≤ 5 := by exact_mod_cast hp5
    have h7R : (A.p : ℝ) + (A.q : ℝ) + (A.r : ℝ) = 7 := by
      exact_mod_cast (show A.p + A.q + A.r = 7 by omega)
    linarith [A.hAhi, A.hA3lo, A.hA4lo, A.hA5lo]
  · have hp6 : A.p = 6 := by omega
    have hq0 : A.q = 0 := by omega
    have hr1 : A.r = 1 := by omega
    have h1 := A.hP1; rw [hp6] at h1
    have h2 := A.hA4lo; rw [hq0] at h2
    have h3 := A.hT5lo; have h4 := A.hA5lo; rw [hr1] at h3 h4
    norm_num at h1 h2 h3 h4
    linarith [A.hAhi, A.hThi, A.hT4nn]

private theorem agg_tame12o_deg6_501 (A : StarAggData)
    (hr : 1 ≤ A.r) (h6 : A.p + A.q + A.r = 6) : A.p = 5 ∧ A.q = 0 ∧ A.r = 1 := by
  by_cases hp2 : A.p ≤ 2
  · exfalso
    have hpR : (A.p : ℝ) ≤ 2 := by exact_mod_cast hp2
    have h6R : (A.p : ℝ) + (A.q : ℝ) + (A.r : ℝ) = 6 := by exact_mod_cast h6
    linarith [A.hAhi, A.hA3lo, A.hA4lo, A.hA5lo]
  · by_cases hp5 : A.p = 5
    · exact ⟨hp5, by omega, by omega⟩
    · exfalso
      have hp34 : A.p = 3 ∨ A.p = 4 := by omega
      rcases hp34 with hp | hp
      · have hq012 : A.q = 0 ∨ A.q = 1 ∨ A.q = 2 := by omega
        rcases hq012 with hq | hq | hq
        · have hr' : A.r = 3 := by omega
          have h1 := A.hP1; rw [hp] at h1
          have h2 := A.hA4lo; rw [hq] at h2
          have h3 := A.hT5lo; have h4 := A.hA5lo; rw [hr'] at h3 h4
          norm_num at h1 h2 h3 h4; linarith [A.hAhi, A.hThi, A.hT4nn]
        · have hr' : A.r = 2 := by omega
          have h1 := A.hP1; rw [hp] at h1
          have h2 := A.hQ3; have h2' := A.hT4lo; rw [hq] at h2 h2'
          have h3 := A.hT5lo; have h4 := A.hA5lo; rw [hr'] at h3 h4
          norm_num at h1 h2 h2' h3 h4; linarith [A.hAhi, A.hThi]
        · have hr' : A.r = 1 := by omega
          have h1 := A.hP1; rw [hp] at h1
          have h2 := A.hQ3; have h2' := A.hT4lo; rw [hq] at h2 h2'
          have h3 := A.hT5lo; have h4 := A.hA5lo; rw [hr'] at h3 h4
          norm_num at h1 h2 h2' h3 h4; linarith [A.hAhi, A.hThi]
      · have hq01 : A.q = 0 ∨ A.q = 1 := by omega
        rcases hq01 with hq | hq
        · have hr' : A.r = 2 := by omega
          have h1 := A.hP1; rw [hp] at h1
          have h2 := A.hA4lo; rw [hq] at h2
          have h3 := A.hT5lo; have h4 := A.hA5lo; rw [hr'] at h3 h4
          norm_num at h1 h2 h3 h4; linarith [A.hAhi, A.hThi, A.hT4nn]
        · have hr' : A.r = 1 := by omega
          have h1 := A.hP1; rw [hp] at h1
          have h2 := A.hQ3; have h2' := A.hT4lo; rw [hq] at h2 h2'
          have h3 := A.hT5lo; have h4 := A.hA5lo; rw [hr'] at h3 h4
          norm_num at h1 h2 h2' h3 h4; linarith [A.hAhi, A.hThi]

private theorem agg_r0_deg3 (A : StarAggData) (hr0 : A.r = 0) (hd : A.p + A.q = 3) :
    starBTame A.p A.q ≤ A.T3 + A.T4 + A.T5 := by
  have hA5 : A.A5 = 0 := by
    have h1 := A.hA5lo; have h2 := A.hA5hi; rw [hr0] at h1 h2; norm_num at h1 h2; linarith
  have hT5nn := A.hT5nn
  have hp_le : A.p ≤ 3 := by omega
  interval_cases hp : A.p
  · have hq : A.q = 3 := by omega
    rw [hq]; have : starBTame 0 3 = 0.618 := by norm_num [starBTame]
    have h1 := A.hT4lo; rw [hq] at h1; norm_num at h1; linarith [A.hT3nn]
  · have hq : A.q = 2 := by omega
    rw [hq]; have : starBTame 1 2 = 0.656 := by norm_num [starBTame]
    have h1 := A.hP2; have h2 := A.hP3; have h3 := A.hA3hi; rw [hp] at h1 h2 h3
    have h4 := A.hQ4; rw [hq] at h4; norm_num at h1 h2 h3 h4; linarith [A.hAlo]
  · have hq : A.q = 1 := by omega
    rw [hq]; have : starBTame 2 1 = 0.797 := by norm_num [starBTame]
    have h1 := A.hP2; have h2 := A.hP3; have h3 := A.hA3lo; rw [hp] at h1 h2 h3
    have h4 := A.hQ4; rw [hq] at h4; norm_num at h1 h2 h3 h4; linarith [A.hAlo]
  · have hq : A.q = 0 := by omega
    exfalso
    have h1 := A.hA3hi; rw [hp] at h1
    have h2 := A.hA4hi; rw [hq] at h2; norm_num at h1 h2; linarith [A.hAlo]

private theorem agg_r0_deg4 (A : StarAggData) (hr0 : A.r = 0) (hd : A.p + A.q = 4) :
    starBTame A.p A.q ≤ A.T3 + A.T4 + A.T5 := by
  have hA5 : A.A5 = 0 := by
    have h1 := A.hA5lo; have h2 := A.hA5hi; rw [hr0] at h1 h2; norm_num at h1 h2; linarith
  have hT5nn := A.hT5nn
  have hp_le : A.p ≤ 4 := by omega
  interval_cases hp : A.p
  · have hq : A.q = 4 := by omega
    rw [hq]; have : starBTame 0 4 = 0.97 := by norm_num [starBTame]
    have h1 := A.hA3lo; rw [hp] at h1
    have h2 := A.hQ3; rw [hq] at h2; norm_num at h1 h2; linarith [A.hAhi, A.hT3nn]
  · have hq : A.q = 3 := by omega
    rw [hq]; have : starBTame 1 3 = 0.618 := by norm_num [starBTame]
    have h1 := A.hT4lo; rw [hq] at h1; norm_num at h1; linarith [A.hT3nn]
  · have hq : A.q = 2 := by omega
    rw [hq]; have : starBTame 2 2 = 0.412 := by norm_num [starBTame]
    have h1 := A.hT4lo; rw [hq] at h1; norm_num at h1; linarith [A.hT3nn]
  · have hq : A.q = 1 := by omega
    rw [hq]; have : starBTame 3 1 = 0.311 := by norm_num [starBTame]
    have h1 := A.hP2; rw [hp] at h1
    have h2 := A.hQ4; have h3 := A.hT4lo; have h4 := A.hA4lo; rw [hq] at h2 h3 h4
    norm_num at h1 h2 h3 h4; linarith [A.hAlo]
  · have hq : A.q = 0 := by omega
    rw [hq]; have : starBTame 4 0 = 0.347 := by norm_num [starBTame]
    have h1 := A.hP2; rw [hp] at h1
    have h2 := A.hA4hi; rw [hq] at h2; norm_num at h1 h2; linarith [A.hAlo, A.hT4nn]

private theorem agg_r0_deg5 (A : StarAggData) (hr0 : A.r = 0) (hd : A.p + A.q = 5)
    (hne50 : ¬(A.p = 5 ∧ A.q = 0)) :
    starBTame A.p A.q ≤ A.T3 + A.T4 + A.T5 := by
  have hA5 : A.A5 = 0 := by
    have h1 := A.hA5lo; have h2 := A.hA5hi; rw [hr0] at h1 h2; norm_num at h1 h2; linarith
  have hT5nn := A.hT5nn
  have hp_le : A.p ≤ 4 := by omega
  interval_cases hp : A.p
  · have hq : A.q = 5 := by omega
    exfalso
    have h1 := A.hA3lo; rw [hp] at h1; have h2 := A.hQ3; rw [hq] at h2
    norm_num at h1 h2; linarith [A.hAhi, A.hThi, A.hT3nn]
  · have hq : A.q = 4 := by omega
    exfalso
    have h1 := A.hP1; have h1' := A.hA3lo; rw [hp] at h1 h1'
    have h2 := A.hQ3; rw [hq] at h2; norm_num at h1 h1' h2; linarith [A.hAhi, A.hThi]
  · have hq : A.q = 3 := by omega
    rw [hq]; have : starBTame 2 3 = 1.2851 := by norm_num [starBTame]
    have h1 := A.hP1; have h1' := A.hA3lo; rw [hp] at h1 h1'
    have h2 := A.hQ3; rw [hq] at h2; norm_num at h1 h1' h2; linarith [A.hAhi]
  · have hq : A.q = 2 := by omega
    rw [hq]; have : starBTame 3 2 = 0.817 := by norm_num [starBTame]
    have h1 := A.hP1; rw [hp] at h1
    have h2 := A.hQ3; have h3 := A.hT4lo; rw [hq] at h2 h3; norm_num at h1 h2 h3; linarith [A.hAhi]
  · have hq : A.q = 1 := by omega
    rw [hq]; have : starBTame 4 1 = 0.366 := by norm_num [starBTame]
    have h1 := A.hP1; rw [hp] at h1
    have h2 := A.hQ3; have h3 := A.hT4lo; rw [hq] at h2 h3; norm_num at h1 h2 h3; linarith [A.hAhi]

private theorem agg_r0_deg6 (A : StarAggData) (hr0 : A.r = 0) (hd : A.p + A.q = 6) :
    starBTame A.p A.q ≤ A.T3 + A.T4 + A.T5 := by
  have hA5 : A.A5 = 0 := by
    have h1 := A.hA5lo; have h2 := A.hA5hi; rw [hr0] at h1 h2; norm_num at h1 h2; linarith
  have hT5nn := A.hT5nn
  by_cases hp2 : A.p ≤ 2
  · exfalso
    have hpR : (A.p : ℝ) ≤ 2 := by exact_mod_cast hp2
    have h6R : (A.p : ℝ) + (A.q : ℝ) = 6 := by exact_mod_cast hd
    linarith [A.hAhi, A.hA3lo, A.hA4lo]
  · have hp_lo : 3 ≤ A.p := by omega
    have hp_hi : A.p ≤ 6 := by omega
    interval_cases hp : A.p
    · have hq : A.q = 3 := by omega
      exfalso
      have h1 := A.hP1; have h1' := A.hA3lo; rw [hp] at h1 h1'
      have h2 := A.hQ3; rw [hq] at h2; norm_num at h1 h1' h2; linarith [A.hAhi, A.hThi]
    · have hq : A.q = 2 := by omega
      exfalso
      have h1 := A.hP1; have h1' := A.hA3lo; rw [hp] at h1 h1'
      have h2 := A.hQ3; rw [hq] at h2; norm_num at h1 h1' h2; linarith [A.hAhi, A.hThi]
    · have hq : A.q = 1 := by omega
      rw [hq]; have : starBTame 5 1 = 1.136 := by norm_num [starBTame]
      have h1 := A.hP1; rw [hp] at h1
      have h2 := A.hQ3; have h3 := A.hT4lo; rw [hq] at h2 h3; norm_num at h1 h2 h3; linarith [A.hAhi]
    · have hq : A.q = 0 := by omega
      rw [hq]; have : starBTame 6 0 = 0.686 := by norm_num [starBTame]
      have h1 := A.hP1; rw [hp] at h1
      have h2 := A.hA4lo; rw [hq] at h2; norm_num at h1 h2; linarith [A.hAhi, A.hT4nn]

private theorem agg_r0_deg7 (A : StarAggData) (hr0 : A.r = 0) (hd : A.p + A.q = 7) :
    starBTame A.p A.q ≤ A.T3 + A.T4 + A.T5 := by
  have hA5 : A.A5 = 0 := by
    have h1 := A.hA5lo; have h2 := A.hA5hi; rw [hr0] at h1 h2; norm_num at h1 h2; linarith
  have hT5nn := A.hT5nn
  by_cases hp5 : A.p ≤ 5
  · exfalso
    have hpR : (A.p : ℝ) ≤ 5 := by exact_mod_cast hp5
    have h7R : (A.p : ℝ) + (A.q : ℝ) = 7 := by exact_mod_cast hd
    linarith [A.hAhi, A.hA3lo, A.hA4lo]
  · have hp67 : A.p = 6 ∨ A.p = 7 := by omega
    rcases hp67 with hp | hp
    · have hq : A.q = 1 := by omega
      exfalso
      have h1 := A.hP1; have h1' := A.hA3lo; rw [hp] at h1 h1'
      have h2 := A.hQ3; rw [hq] at h2; norm_num at h1 h1' h2; linarith [A.hAhi, A.hThi]
    · have hq : A.q = 0 := by omega
      rw [hp, hq]; have : starBTame 7 0 = 1.450 := by norm_num [starBTame]
      have h1 := A.hP1; rw [hp] at h1
      have h2 := A.hA4lo; rw [hq] at h2; norm_num at h1 h2; linarith [A.hAhi, A.hT4nn]

/-! ## Public `StarData k` Wrappers -/

theorem star_deg_le_7 {k : ℕ} (S : StarData k) : k ≤ 7 := by
  obtain ⟨A, _, _, _, hcard, _⟩ := starAggOf S
  have := agg_deg_le_7 A; omega

theorem star_tame12o_deg_le_6 {k : ℕ} (S : StarData k)
    (hr : 1 ≤ (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card) : k ≤ 6 := by
  obtain ⟨A, _, _, hre, hcard, _⟩ := starAggOf S
  have := agg_tame12o_deg_le_6 A (by omega); omega

theorem star_tame12o_deg6_501 {k : ℕ} (S : StarData k)
    (hr : 1 ≤ (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card) (hk : k = 6) :
    (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 5 ∧
    (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 0 ∧
    (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 1 := by
  obtain ⟨A, hpe, hqe, hre, hcard, _⟩ := starAggOf S
  obtain ⟨h1, h2, h3⟩ := agg_tame12o_deg6_501 A (by omega) (hcard.trans hk)
  omega

theorem star_adm2_r0 {k : ℕ} (S : StarData k) (hk3 : 3 ≤ k)
    (hr0 : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 0)
    (hne50 : ¬((Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 5 ∧
      (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 0)) :
    starBTame (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card
      (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card ≤ ∑ i : Fin k, S.t i := by
  obtain ⟨A, hpe, hqe, hre, hcard, _, _, hTsum⟩ := starAggOf S
  rw [← hpe, ← hqe, ← hTsum]
  have h7 := agg_deg_le_7 A
  have hrA : A.r = 0 := by omega
  have hdeg_lo : 3 ≤ A.p + A.q := by omega
  have hdeg_hi : A.p + A.q ≤ 7 := by omega
  interval_cases hd : A.p + A.q
  · exact agg_r0_deg3 A hrA hd
  · exact agg_r0_deg4 A hrA hd
  · exact agg_r0_deg5 A hrA hd (by omega)
  · exact agg_r0_deg6 A hrA hd
  · exact agg_r0_deg7 A hrA hd

theorem star_tri_5_0_1 {k : ℕ} (S : StarData k)
    (hp : (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 5)
    (hq : (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 0)
    (hr : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 1) :
    (0.6366 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i = 3), S.t i := by
  obtain ⟨A, hpe, hqe, hre, _, hT3, _, _⟩ := starAggOf S
  rw [← hT3]
  have h1 := A.hP1; have h2 := A.hA4lo; have h3 := A.hA4hi; have h4 := A.hA5lo
  rw [hpe, hp] at h1; rw [hqe, hq] at h2 h3; rw [hre, hr] at h4
  norm_num at h1 h2 h3 h4; linarith [A.hAhi]

theorem star_l1_tri_2_0_1 {k : ℕ} (S : StarData k)
    (hp : (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 2)
    (hq : (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 0)
    (hr : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 1) :
    (0.1736 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i = 3), S.t i := by
  obtain ⟨A, hpe, hqe, hre, _, hT3, _, _⟩ := starAggOf S
  rw [← hT3]
  have h1 := A.hP2; have h2 := A.hA4lo; have h3 := A.hA4hi; have h4 := A.hA5hi
  rw [hpe, hp] at h1; rw [hqe, hq] at h2 h3; rw [hre, hr] at h4
  norm_num at h1 h2 h3 h4; linarith [A.hAlo]

theorem star_l1_tq_3_1_1 {k : ℕ} (S : StarData k)
    (hp : (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 3)
    (hq : (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 1)
    (hr : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 1) :
    (0.3168 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i ≤ 4), S.t i := by
  obtain ⟨A, hpe, hqe, hre, _, _, hTQ, _⟩ := starAggOf S
  rw [← hTQ]
  have h1 := A.hP1; have h2 := A.hQ3; have h3 := A.hT4lo; have h4 := A.hA5lo
  rw [hpe, hp] at h1; rw [hqe, hq] at h2 h3; rw [hre, hr] at h4
  norm_num at h1 h2 h3 h4; linarith [A.hAhi]

theorem star_l1_tq_2_2_1 {k : ℕ} (S : StarData k)
    (hp : (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 2)
    (hq : (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 2)
    (hr : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 1) :
    (0.7671 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i ≤ 4), S.t i := by
  obtain ⟨A, hpe, hqe, hre, _, _, hTQ, _⟩ := starAggOf S
  rw [← hTQ]
  have h1 := A.hP1; have h2 := A.hQ3; have h3 := A.hT4lo; have h4 := A.hA5lo
  rw [hpe, hp] at h1; rw [hqe, hq] at h2 h3; rw [hre, hr] at h4
  norm_num at h1 h2 h3 h4; linarith [A.hAhi]

theorem star_l1_tq_2_1_2 {k : ℕ} (S : StarData k)
    (hp : (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 2)
    (hq : (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 1)
    (hr : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 2) :
    (0.2667 : ℝ) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => S.flen i ≤ 4), S.t i := by
  obtain ⟨A, hpe, hqe, hre, _, _, hTQ, _⟩ := starAggOf S
  rw [← hTQ]
  have h1 := A.hP1; have h2 := A.hQ3; have h3 := A.hT4lo; have h4 := A.hA5lo
  rw [hpe, hp] at h1; rw [hqe, hq] at h2 h3; rw [hre, hr] at h4
  norm_num at h1 h2 h3 h4; linarith [A.hAhi]

theorem star_l1_false_1_3_1 {k : ℕ} (S : StarData k)
    (hp : (Finset.univ.filter (fun i : Fin k => S.flen i = 3)).card = 1)
    (hq : (Finset.univ.filter (fun i : Fin k => S.flen i = 4)).card = 3)
    (hr : (Finset.univ.filter (fun i : Fin k => 5 ≤ S.flen i)).card = 1) : False := by
  obtain ⟨A, hpe, hqe, hre, _, _, _, _⟩ := starAggOf S
  have h1 := A.hP1; have h2 := A.hA3lo; have h3 := A.hQ3; have h4 := A.hT5lo; have h5 := A.hA5lo
  rw [hpe, hp] at h1 h2; rw [hqe, hq] at h3; rw [hre, hr] at h4 h5
  norm_num at h1 h2 h3 h4 h5; linarith [A.hAhi, A.hThi]

end Kepler.Text.Tame.Tight
