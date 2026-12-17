/-
Kepler.Text.Local.QuadDirect — Standalone Zero-Variational 3-gon & 4-gon `JEJTVGB` Pilot (B4b).

Proves ALL FOUR 3-gon and 4-gon contracts of `JEJTVGB_concl` (`LocalAuto1.lean:464-522`) directly
in True Standard Three (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`)
with ZERO variational calculus and ZERO direct imports from `LocalAuto5..38`, `LA35/*`, `LocalConcl/*`,
`Planarity*`, or `Conforming*`:
  1. `JEJTVGB_std3_concl_proved`       (`JEJTVGB_std3_concl`, `0 ≤ tau3`)
  2. `JEJTVGB_std4_concl_proved`       (`JEJTVGB_std_concl` specialized to `V.ncard = 4`, `0.206 ≤ tauFun`)
  3. `JEJTVGB_quad_pro_concl_proved`   (`JEJTVGB_quad_pro_concl`, `0.477 ≤ tauFun`)
  4. `JEJTVGB_quad_diag_concl_proved`  (`JEJTVGB_quad_diag_concl`, `0.467 ≤ tauFun`)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Text.Local.QuadDirect.QuadGeom
public import Kepler.Text.Local.QuadDirect.CertSound

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open Kepler.Geom
open Kepler.Text
open Kepler.Text.Fan

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 800000

/-! ## 1. Elementary Geometric Helpers -/

private theorem two_mul_h0_eq : (2 * h0 : ℝ) = 63 / 25 := by
  unfold h0; norm_num

private theorem sqrt8_bounds : (7071 / 2500 : ℝ) ≤ Real.sqrt 8 ∧ Real.sqrt 8 ≤ 5657 / 2000 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by norm_num⟩

private theorem norm_bounds_of_ballAnnulus {V : Set V3} (hV : V ⊆ ballAnnulus) {v : V3} (hv : v ∈ V) :
    (2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 63 / 25 := by
  have hba := hV hv
  simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt] at hba
  rw [two_mul_h0_eq] at hba
  exact ⟨hba.2, hba.1⟩

private theorem ne_zero_of_norm_ge_two {v : V3} (h : (2 : ℝ) ≤ ‖v‖) : v ≠ 0 := by
  intro hv; rw [hv, norm_zero] at h; linarith

private theorem not_collinear3_of_std_edge {a b : V3}
    (ha : 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 63 / 25) (hb : 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 63 / 25)
    (hab : 2 ≤ dist a b ∧ dist a b ≤ 63 / 25) : ¬ Collinear3 0 a b := by
  have ha0 : a ≠ 0 := ne_zero_of_norm_ge_two ha.1
  intro hcol
  rw [collinear3_iff_smul ha0] at hcol
  obtain ⟨t, ht⟩ := hcol
  have hb_eq : b = t • a := by simpa [sub_zero] using ht
  have hbn : ‖b‖ = |t| * ‖a‖ := by rw [hb_eq, norm_smul, Real.norm_eq_abs]
  have hd : dist a b = |1 - t| * ‖a‖ := by
    rw [dist_eq_norm, hb_eq, show a - t • a = (1 - t) • a by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs]
  rcases le_or_gt 0 t with ht0 | htneg
  · rw [abs_of_nonneg ht0] at hbn
    have hdiff : |1 - t| * ‖a‖ = |‖a‖ - ‖b‖| := by
      rw [hbn, show ‖a‖ - t * ‖a‖ = (1 - t) * ‖a‖ by ring, abs_mul, abs_of_nonneg (norm_nonneg a)]
    rw [hdiff] at hd
    have hle : |‖a‖ - ‖b‖| ≤ 63 / 25 - 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [abs_of_neg htneg] at hbn
    have h1t : |1 - t| = 1 - t := abs_of_pos (by linarith)
    rw [h1t] at hd
    have hsum : (1 - t) * ‖a‖ = ‖a‖ + ‖b‖ := by linarith
    linarith

private theorem lagrangeF_V3_eq {a b c : V3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : ¬ Collinear3 0 a b) (hbc : ¬ Collinear3 0 b c) (hca : ¬ Collinear3 0 c a) :
    (1 / 2 : ℝ) * tau3 a b c +
      (7 / 40 : ℝ) * (dihV 0 a b c - dihV 0 b c a - dihV 0 c a b) +
      (-3 / 20 : ℝ) * (2 * ‖a‖ - ‖b‖ - ‖c‖) =
    lagrangeF ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  have hba : ¬ Collinear3 0 b a := fun h => hab (by simpa [Collinear3, Set.pair_comm] using h)
  have hcb : ¬ Collinear3 0 c b := fun h => hbc (by simpa [Collinear3, Set.pair_comm] using h)
  have hac : ¬ Collinear3 0 a c := fun h => hca (by simpa [Collinear3, Set.pair_comm] using h)
  unfold lagrangeF lagrangeFGen
  rw [tau3_eq_taum ha hb hc hab hbc hca,
      dihV_eq_dihY ha hab hac, dihV_eq_dihY hb hbc hba, dihV_eq_dihY hc hca hcb,
      dist_comm c a, dist_comm c b, dist_comm b a]

/-! ## 2. Theorem 1: `JEJTVGB_std3_concl` (3-gon) -/

/-- Direct proof of `JEJTVGB_std3_concl` (`LocalAuto1.lean:473`). -/
theorem JEJTVGB_std3_concl_proved : JEJTVGB_std3_concl := by
  intro v1 v2 v3 h1l h2l h3l h1h h2h h3h h12l h13l h23l h12h h13h h23h
  rw [two_mul_h0_eq] at h1h h2h h3h h12h h13h h23h
  have hv1 : v1 ≠ 0 := ne_zero_of_norm_ge_two h1l
  have hv2 : v2 ≠ 0 := ne_zero_of_norm_ge_two h2l
  have hv3 : v3 ≠ 0 := ne_zero_of_norm_ge_two h3l
  have h12 : ¬ Collinear3 0 v1 v2 := not_collinear3_of_std_edge ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h12l, h12h⟩
  have h23 : ¬ Collinear3 0 v2 v3 := not_collinear3_of_std_edge ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h23l, h23h⟩
  have h31 : ¬ Collinear3 0 v3 v1 := by
    have h13 := not_collinear3_of_std_edge ⟨h1l, h1h⟩ ⟨h3l, h3h⟩ ⟨h13l, h13h⟩
    exact fun h => h13 (by simpa [Collinear3, Set.pair_comm] using h)
  rw [tau3_eq_taum hv1 hv2 hv3 h12 h23 h31]
  exact taum_nonneg_std3 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h23l, h23h⟩ ⟨h13l, h13h⟩ ⟨h12l, h12h⟩

/-! ## 3. Core 4-gon Theorem for `quad_diag` (`d02, d13 ≥ 3`) -/

private theorem quad_diag_core {v0 v1 v2 v3 : V3}
    (hn0 : 2 ≤ ‖v0‖ ∧ ‖v0‖ ≤ 63 / 25) (hn1 : 2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 63 / 25)
    (hn2 : 2 ≤ ‖v2‖ ∧ ‖v2‖ ≤ 63 / 25) (hn3 : 2 ≤ ‖v3‖ ∧ ‖v3‖ ≤ 63 / 25)
    (he01 : 2 ≤ dist v0 v1 ∧ dist v0 v1 ≤ 63 / 25)
    (he12 : 2 ≤ dist v1 v2 ∧ dist v1 v2 ≤ 63 / 25)
    (he23 : 2 ≤ dist v2 v3 ∧ dist v2 v3 ≤ 63 / 25)
    (he30 : 2 ≤ dist v3 v0 ∧ dist v3 v0 ≤ 63 / 25)
    (hd02 : 3 ≤ dist v0 v2) (hd13 : 3 ≤ dist v1 v3)
    (h01 : ¬ Collinear3 0 v0 v1) (h12 : ¬ Collinear3 0 v1 v2)
    (h23 : ¬ Collinear3 0 v2 v3) (h30 : ¬ Collinear3 0 v3 v0)
    (hc0 : azim 0 v0 v1 v3 ≤ Real.pi ∧ v2 ∈ wedgeGe 0 v0 v1 v3)
    (hc1 : azim 0 v1 v2 v0 ≤ Real.pi ∧ v3 ∈ wedgeGe 0 v1 v2 v0)
    (hc2 : azim 0 v2 v3 v1 ≤ Real.pi ∧ v0 ∈ wedgeGe 0 v2 v3 v1)
    (hc3 : azim 0 v3 v0 v2 ≤ Real.pi ∧ v1 ∈ wedgeGe 0 v3 v0 v2) :
    (0.467 : ℝ) ≤
      rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
      rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 -
      2 * (Real.pi + sol0) := by
  have hv0 : v0 ≠ 0 := ne_zero_of_norm_ge_two hn0.1
  have hv1 : v1 ≠ 0 := ne_zero_of_norm_ge_two hn1.1
  have hv2 : v2 ≠ 0 := ne_zero_of_norm_ge_two hn2.1
  have hv3 : v3 ≠ 0 := ne_zero_of_norm_ge_two hn3.1
  have hsqrt8 := sqrt8_bounds
  have h02 : ¬ Collinear3 0 v0 v2 := not_collinear3_of_quad_edges hn0.1 hn1.1 hn2.1
    (by rw [two_mul_h0_eq]; exact hn0.2) (by rw [two_mul_h0_eq]; exact hn2.2)
    (by linarith [he01.2, hsqrt8.1]) (by rw [two_mul_h0_eq]; exact he12.2) (by rw [two_mul_h0_eq]; linarith)
  have h13 : ¬ Collinear3 0 v1 v3 := not_collinear3_of_quad_edges hn1.1 hn2.1 hn3.1
    (by rw [two_mul_h0_eq]; exact hn1.2) (by rw [two_mul_h0_eq]; exact hn3.2)
    (by linarith [he12.2, hsqrt8.1]) (by rw [two_mul_h0_eq]; exact he23.2) (by rw [two_mul_h0_eq]; linarith)
  have h20 : ¬ Collinear3 0 v2 v0 := fun h => h02 (by simpa [Collinear3, Set.pair_comm] using h)
  have h31 : ¬ Collinear3 0 v3 v1 := fun h => h13 (by simpa [Collinear3, Set.pair_comm] using h)
  have hsplit := (quad_splits_and_lagrange hv0 hv1 hv2 hv3 h01 h12 h23 h30 h02 h13 hc0 hc1 hc2 hc3).2.2 (7 / 40) (-3 / 20)
  dsimp only at hsplit
  rw [hsplit,
      lagrangeF_V3_eq hv1 hv2 hv0 h12 h20 h01,
      lagrangeF_V3_eq hv3 hv0 hv2 h30 h02 h23,
      lagrangeF_V3_eq hv2 hv3 hv1 h23 h31 h12,
      lagrangeF_V3_eq hv0 hv1 hv3 h01 h13 h30]
  have hf1 : (467 / 4000 : ℝ) ≤ lagrangeF ‖v1‖ ‖v2‖ ‖v0‖ (dist v2 v0) (dist v1 v0) (dist v1 v2) :=
    lagrangeF_ge_qdiag hn1 hn2 hn0 (by rw [dist_comm]; exact hd02)
      (by rw [dist_comm]; exact he01) he12 (deltaY_nonneg_of_V3 v1 v2 v0 hv1)
  have hf2 : (467 / 4000 : ℝ) ≤ lagrangeF ‖v3‖ ‖v0‖ ‖v2‖ (dist v0 v2) (dist v3 v2) (dist v3 v0) :=
    lagrangeF_ge_qdiag hn3 hn0 hn2 hd02
      (by rw [dist_comm]; exact he23) he30 (deltaY_nonneg_of_V3 v3 v0 v2 hv3)
  have hf3 : (467 / 4000 : ℝ) ≤ lagrangeF ‖v2‖ ‖v3‖ ‖v1‖ (dist v3 v1) (dist v2 v1) (dist v2 v3) :=
    lagrangeF_ge_qdiag hn2 hn3 hn1 (by rw [dist_comm]; exact hd13)
      (by rw [dist_comm]; exact he12) he23 (deltaY_nonneg_of_V3 v2 v3 v1 hv2)
  have hf4 : (467 / 4000 : ℝ) ≤ lagrangeF ‖v0‖ ‖v1‖ ‖v3‖ (dist v1 v3) (dist v0 v3) (dist v0 v1) :=
    lagrangeF_ge_qdiag hn0 hn1 hn3 hd13
      (by rw [dist_comm]; exact he30) he01 (deltaY_nonneg_of_V3 v0 v1 v3 hv0)
  norm_num at *
  linarith

/-! ## 4. Theorem 2: `JEJTVGB_quad_diag_concl` (`0.467`) -/

/-- Direct proof of `JEJTVGB_quad_diag_concl` (`LocalAuto1.lean:515`). -/
theorem JEJTVGB_quad_diag_concl_proved : JEJTVGB_quad_diag_concl := by
  intro V E FF hclf _hpack hV hcard hnonedge hedge
  obtain ⟨v0, v1, v2, v3, hne01, hne02, hne03, hne12, hne13, hne23, hVeq,
    ⟨he01, he12, he23, he30⟩, ⟨hne_e02, hne_e13⟩, ⟨h01, h12, h23, h30⟩,
    hc0, hc1, hc2, hc3, htau⟩ := convexLocalFan_card4_extract hclf hcard
  have hv0V : v0 ∈ V := by rw [hVeq]; simp
  have hv1V : v1 ∈ V := by rw [hVeq]; simp
  have hv2V : v2 ∈ V := by rw [hVeq]; simp
  have hv3V : v3 ∈ V := by rw [hVeq]; simp
  have hn0 := norm_bounds_of_ballAnnulus hV hv0V
  have hn1 := norm_bounds_of_ballAnnulus hV hv1V
  have hn2 := norm_bounds_of_ballAnnulus hV hv2V
  have hn3 := norm_bounds_of_ballAnnulus hV hv3V
  have hde01 := hedge v0 v1 he01; rw [two_mul_h0_eq] at hde01
  have hde12 := hedge v1 v2 he12; rw [two_mul_h0_eq] at hde12
  have hde23 := hedge v2 v3 he23; rw [two_mul_h0_eq] at hde23
  have hde30 := hedge v3 v0 he30; rw [two_mul_h0_eq] at hde30
  have hd02 := hnonedge v0 v2 hne02 hv0V hv2V hne_e02
  have hd13 := hnonedge v1 v3 hne13 hv1V hv3V hne_e13
  rw [htau]
  exact quad_diag_core hn0 hn1 hn2 hn3 hde01 hde12 hde23 hde30 hd02 hd13 h01 h12 h23 h30 hc0 hc1 hc2 hc3

/-! ## 5. Theorem 3: `JEJTVGB_std_concl` for `V.ncard = 4` (`dTame 4 = 0.206`) -/

/-- Direct proof of the 4-gon specialization of `JEJTVGB_std_concl` (`LocalAuto1.lean:464`). -/
theorem JEJTVGB_std4_concl_proved :
    ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
      ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
      V.ncard = 4 →
      (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w) →
      (∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) →
      dTame V.ncard ≤ tauFun V E FF := by
  intro V E FF hclf _hpack hV hcard hnonedge hedge
  rw [hcard]
  have hd4 : dTame 4 = 0.206 := by norm_num [dTame]
  rw [hd4]
  obtain ⟨v0, v1, v2, v3, hne01, hne02, hne03, hne12, hne13, hne23, hVeq,
    ⟨he01, he12, he23, he30⟩, ⟨hne_e02, hne_e13⟩, ⟨h01, h12, h23, h30⟩,
    hc0, hc1, hc2, hc3, htau⟩ := convexLocalFan_card4_extract hclf hcard
  have hv0V : v0 ∈ V := by rw [hVeq]; simp
  have hv1V : v1 ∈ V := by rw [hVeq]; simp
  have hv2V : v2 ∈ V := by rw [hVeq]; simp
  have hv3V : v3 ∈ V := by rw [hVeq]; simp
  have hn0 := norm_bounds_of_ballAnnulus hV hv0V
  have hn1 := norm_bounds_of_ballAnnulus hV hv1V
  have hn2 := norm_bounds_of_ballAnnulus hV hv2V
  have hn3 := norm_bounds_of_ballAnnulus hV hv3V
  have hde01 := hedge v0 v1 he01; rw [two_mul_h0_eq] at hde01
  have hde12 := hedge v1 v2 he12; rw [two_mul_h0_eq] at hde12
  have hde23 := hedge v2 v3 he23; rw [two_mul_h0_eq] at hde23
  have hde30 := hedge v3 v0 he30; rw [two_mul_h0_eq] at hde30
  have hd02 := hnonedge v0 v2 hne02 hv0V hv2V hne_e02; rw [two_mul_h0_eq] at hd02
  have hd13 := hnonedge v1 v3 hne13 hv1V hv3V hne_e13; rw [two_mul_h0_eq] at hd13
  rw [htau]
  by_cases hboth : 3 ≤ dist v0 v2 ∧ 3 ≤ dist v1 v3
  · have h := quad_diag_core hn0 hn1 hn2 hn3 hde01 hde12 hde23 hde30 hboth.1 hboth.2 h01 h12 h23 h30 hc0 hc1 hc2 hc3
    linarith
  · have hv0 : v0 ≠ 0 := ne_zero_of_norm_ge_two hn0.1
    have hv1 : v1 ≠ 0 := ne_zero_of_norm_ge_two hn1.1
    have hv2 : v2 ≠ 0 := ne_zero_of_norm_ge_two hn2.1
    have hv3 : v3 ≠ 0 := ne_zero_of_norm_ge_two hn3.1
    have hsqrt8 := sqrt8_bounds
    have h02 : ¬ Collinear3 0 v0 v2 := not_collinear3_of_quad_edges hn0.1 hn1.1 hn2.1
      (by rw [two_mul_h0_eq]; exact hn0.2) (by rw [two_mul_h0_eq]; exact hn2.2)
      (by linarith [hde01.2, hsqrt8.1]) (by rw [two_mul_h0_eq]; exact hde12.2) (by rw [two_mul_h0_eq]; exact hd02)
    have h13 : ¬ Collinear3 0 v1 v3 := not_collinear3_of_quad_edges hn1.1 hn2.1 hn3.1
      (by rw [two_mul_h0_eq]; exact hn1.2) (by rw [two_mul_h0_eq]; exact hn3.2)
      (by linarith [hde12.2, hsqrt8.1]) (by rw [two_mul_h0_eq]; exact hde23.2) (by rw [two_mul_h0_eq]; exact hd13)
    have h20 : ¬ Collinear3 0 v2 v0 := fun h => h02 (by simpa [Collinear3, Set.pair_comm] using h)
    have h31 : ¬ Collinear3 0 v3 v1 := fun h => h13 (by simpa [Collinear3, Set.pair_comm] using h)
    have hsp := quad_splits_and_lagrange hv0 hv1 hv2 hv3 h01 h12 h23 h30 h02 h13 hc0 hc1 hc2 hc3
    rcases le_or_gt (dist v0 v2) 3 with h02_le | h02_gt
    · rw [hsp.1, tau3_eq_taum hv1 hv2 hv0 h12 h20 h01, tau3_eq_taum hv3 hv0 hv2 h30 h02 h23]
      have hd20 : 63 / 25 ≤ dist v2 v0 ∧ dist v2 v0 ≤ 3 := by rw [dist_comm]; exact ⟨hd02, h02_le⟩
      have he10 : 2 ≤ dist v1 v0 ∧ dist v1 v0 ≤ 63 / 25 := by rw [dist_comm]; exact hde01
      have he32 : 2 ≤ dist v3 v2 ∧ dist v3 v2 ≤ 63 / 25 := by rw [dist_comm]; exact hde23
      have ht1 := taum_ge_std4_lo hn1 hn2 hn0 hd20 he10 hde12
      have ht2 := taum_ge_std4_lo hn3 hn0 hn2 ⟨hd02, h02_le⟩ he32 hde30
      norm_num at *; linarith
    · have h13_le : dist v1 v3 ≤ 3 := by
        by_contra hgt; push Not at hgt; exact hboth ⟨h02_gt.le, hgt.le⟩
      rw [hsp.2.1, tau3_eq_taum hv2 hv3 hv1 h23 h31 h12, tau3_eq_taum hv0 hv1 hv3 h01 h13 h30]
      have hd31 : 63 / 25 ≤ dist v3 v1 ∧ dist v3 v1 ≤ 3 := by rw [dist_comm]; exact ⟨hd13, h13_le⟩
      have he21 : 2 ≤ dist v2 v1 ∧ dist v2 v1 ≤ 63 / 25 := by rw [dist_comm]; exact hde12
      have he03 : 2 ≤ dist v0 v3 ∧ dist v0 v3 ≤ 63 / 25 := by rw [dist_comm]; exact hde30
      have ht1 := taum_ge_std4_lo hn2 hn3 hn1 hd31 he21 hde23
      have ht2 := taum_ge_std4_lo hn0 hn1 hn3 ⟨hd13, h13_le⟩ he03 hde01
      norm_num at *; linarith

/-! ## 6. Theorem 4: `JEJTVGB_quad_pro_concl` (`0.477`) -/

/-- Core `quad_pro` bound with the prolonged edge normalized to `{v0, v1}`. -/
private theorem quad_pro_core {v0 v1 v2 v3 : V3}
    (hn0 : 2 ≤ ‖v0‖ ∧ ‖v0‖ ≤ 63 / 25) (hn1 : 2 ≤ ‖v1‖ ∧ ‖v1‖ ≤ 63 / 25)
    (hn2 : 2 ≤ ‖v2‖ ∧ ‖v2‖ ≤ 63 / 25) (hn3 : 2 ≤ ‖v3‖ ∧ ‖v3‖ ≤ 63 / 25)
    (he01 : 63 / 25 ≤ dist v0 v1 ∧ dist v0 v1 ≤ Real.sqrt 8)
    (he12 : 2 ≤ dist v1 v2 ∧ dist v1 v2 ≤ 63 / 25)
    (he23 : 2 ≤ dist v2 v3 ∧ dist v2 v3 ≤ 63 / 25)
    (he30 : 2 ≤ dist v3 v0 ∧ dist v3 v0 ≤ 63 / 25)
    (hd02 : Real.sqrt 8 ≤ dist v0 v2) (hd13 : Real.sqrt 8 ≤ dist v1 v3)
    (h01 : ¬ Collinear3 0 v0 v1) (h12 : ¬ Collinear3 0 v1 v2)
    (h23 : ¬ Collinear3 0 v2 v3) (h30 : ¬ Collinear3 0 v3 v0)
    (hc0 : azim 0 v0 v1 v3 ≤ Real.pi ∧ v2 ∈ wedgeGe 0 v0 v1 v3)
    (hc1 : azim 0 v1 v2 v0 ≤ Real.pi ∧ v3 ∈ wedgeGe 0 v1 v2 v0)
    (hc2 : azim 0 v2 v3 v1 ≤ Real.pi ∧ v0 ∈ wedgeGe 0 v2 v3 v1)
    (hc3 : azim 0 v3 v0 v2 ≤ Real.pi ∧ v1 ∈ wedgeGe 0 v3 v0 v2) :
    (0.477 : ℝ) ≤
      rho ‖v0‖ * azim 0 v0 v1 v3 + rho ‖v1‖ * azim 0 v1 v2 v0 +
      rho ‖v2‖ * azim 0 v2 v3 v1 + rho ‖v3‖ * azim 0 v3 v0 v2 -
      2 * (Real.pi + sol0) := by
  have hv0 : v0 ≠ 0 := ne_zero_of_norm_ge_two hn0.1
  have hv1 : v1 ≠ 0 := ne_zero_of_norm_ge_two hn1.1
  have hv2 : v2 ≠ 0 := ne_zero_of_norm_ge_two hn2.1
  have hv3 : v3 ≠ 0 := ne_zero_of_norm_ge_two hn3.1
  have hsq8 := sqrt8_bounds
  have he01_hi : dist v0 v1 ≤ 5657 / 2000 := le_trans he01.2 hsq8.2
  have hd02_lo : 7071 / 2500 ≤ dist v0 v2 := le_trans hsq8.1 hd02
  have hd13_lo : 7071 / 2500 ≤ dist v1 v3 := le_trans hsq8.1 hd13
  have h02 : ¬ Collinear3 0 v0 v2 := not_collinear3_of_quad_edges hn0.1 hn1.1 hn2.1
    (by rw [two_mul_h0_eq]; exact hn0.2) (by rw [two_mul_h0_eq]; exact hn2.2)
    he01.2 (by rw [two_mul_h0_eq]; exact he12.2) (by rw [two_mul_h0_eq]; linarith)
  have h13 : ¬ Collinear3 0 v1 v3 := not_collinear3_of_quad_edges hn1.1 hn0.1 hn3.1
    (by rw [two_mul_h0_eq]; exact hn1.2) (by rw [two_mul_h0_eq]; exact hn3.2)
    (by rw [dist_comm]; exact he01.2) (by rw [dist_comm, two_mul_h0_eq]; exact he30.2)
    (by rw [two_mul_h0_eq]; linarith)
  have h20 : ¬ Collinear3 0 v2 v0 := fun h => h02 (by simpa [Collinear3, Set.pair_comm] using h)
  have h31 : ¬ Collinear3 0 v3 v1 := fun h => h13 (by simpa [Collinear3, Set.pair_comm] using h)
  have hsp := quad_splits_and_lagrange hv0 hv1 hv2 hv3 h01 h12 h23 h30 h02 h13 hc0 hc1 hc2 hc3
  by_cases hboth : 61 / 20 ≤ dist v0 v2 ∧ 61 / 20 ≤ dist v1 v3
  · -- High-diagonal case: 4-triangle Lagrange sum = 2*F_std + 2*F_pro ≥ 2*(467+487)/4000 = 0.477
    have hlag := hsp.2.2 (7 / 40) (-3 / 20)
    dsimp only at hlag
    rw [hlag,
        lagrangeF_V3_eq hv1 hv2 hv0 h12 h20 h01,
        lagrangeF_V3_eq hv3 hv0 hv2 h30 h02 h23,
        lagrangeF_V3_eq hv2 hv3 hv1 h23 h31 h12,
        lagrangeF_V3_eq hv0 hv1 hv3 h01 h13 h30]
    have hf1 : (487 / 4000 : ℝ) ≤ lagrangeF ‖v1‖ ‖v2‖ ‖v0‖ (dist v2 v0) (dist v1 v0) (dist v1 v2) := by
      rw [← lagrangeF_swap23 ‖v1‖ ‖v2‖ ‖v0‖ (dist v2 v0) (dist v1 v0) (dist v1 v2)]
      have hD : 0 ≤ deltaY ‖v1‖ ‖v0‖ ‖v2‖ (dist v2 v0) (dist v1 v2) (dist v1 v0) := by
        simpa [dist_comm] using deltaY_nonneg_of_V3 v1 v0 v2 hv1
      exact lagrangeF_ge_qpro_hi hn1 hn0 hn2 (by rw [dist_comm]; exact hboth.1)
        he12 (by rw [dist_comm]; exact ⟨he01.1, he01_hi⟩) hD
    have hf2 : (467 / 4000 : ℝ) ≤ lagrangeF ‖v3‖ ‖v0‖ ‖v2‖ (dist v0 v2) (dist v3 v2) (dist v3 v0) :=
      lagrangeF_ge_qdiag hn3 hn0 hn2 (by linarith [hboth.1])
        (by rw [dist_comm]; exact he23) he30 (deltaY_nonneg_of_V3 v3 v0 v2 hv3)
    have hf3 : (467 / 4000 : ℝ) ≤ lagrangeF ‖v2‖ ‖v3‖ ‖v1‖ (dist v3 v1) (dist v2 v1) (dist v2 v3) :=
      lagrangeF_ge_qdiag hn2 hn3 hn1 (by rw [dist_comm]; linarith [hboth.2])
        (by rw [dist_comm]; exact he12) he23 (deltaY_nonneg_of_V3 v2 v3 v1 hv2)
    have hf4 : (487 / 4000 : ℝ) ≤ lagrangeF ‖v0‖ ‖v1‖ ‖v3‖ (dist v1 v3) (dist v0 v3) (dist v0 v1) :=
      lagrangeF_ge_qpro_hi hn0 hn1 hn3 hboth.2
        (by rw [dist_comm]; exact he30) ⟨he01.1, he01_hi⟩ (deltaY_nonneg_of_V3 v0 v1 v3 hv0)
    norm_num at *; linarith
  · -- Low-diagonal case: cut along shorter diag d ≤ 3.05 + linear separator S!
    rcases le_or_gt (dist v0 v2) (61 / 20) with h02_le | h02_gt
    · rw [hsp.1, tau3_eq_taum hv1 hv2 hv0 h12 h20 h01, tau3_eq_taum hv3 hv0 hv2 h30 h02 h23]
      have hd20 : 7071 / 2500 ≤ dist v2 v0 ∧ dist v2 v0 ≤ 61 / 20 := by rw [dist_comm]; exact ⟨hd02_lo, h02_le⟩
      have he10 : 63 / 25 ≤ dist v1 v0 ∧ dist v1 v0 ≤ 5657 / 2000 := by rw [dist_comm]; exact ⟨he01.1, he01_hi⟩
      have he32 : 2 ≤ dist v3 v2 ∧ dist v3 v2 ≤ 63 / 25 := by rw [dist_comm]; exact he23
      have hp := taum_ge_qpro_pro_lo hn1 hn0 hn2 hd20 he12 he10
      rw [taum_swap23 ‖v1‖ ‖v2‖ ‖v0‖ (dist v2 v0) (dist v1 v0) (dist v1 v2)] at hp
      have hs := taum_ge_qpro_std_lo hn3 hn0 hn2 ⟨hd02_lo, h02_le⟩ he32 he30
      rw [dist_comm v2 v0] at hp ⊢
      norm_num at *; linarith
    · have h13_le : dist v1 v3 ≤ 61 / 20 := by
        by_contra hgt; push Not at hgt; exact hboth ⟨h02_gt.le, hgt.le⟩
      rw [hsp.2.1, tau3_eq_taum hv2 hv3 hv1 h23 h31 h12, tau3_eq_taum hv0 hv1 hv3 h01 h13 h30]
      have hd31 : 7071 / 2500 ≤ dist v3 v1 ∧ dist v3 v1 ≤ 61 / 20 := by rw [dist_comm]; exact ⟨hd13_lo, h13_le⟩
      have he03 : 2 ≤ dist v0 v3 ∧ dist v0 v3 ≤ 63 / 25 := by rw [dist_comm]; exact he30
      have he21 : 2 ≤ dist v2 v1 ∧ dist v2 v1 ≤ 63 / 25 := by rw [dist_comm]; exact he12
      have hp := taum_ge_qpro_pro_lo hn0 hn1 hn3 ⟨hd13_lo, h13_le⟩ he03 ⟨he01.1, he01_hi⟩
      have hs := taum_ge_qpro_std_lo hn2 hn3 hn1 hd31 he21 he23
      rw [dist_comm v3 v1] at hs ⊢
      norm_num at *; linarith

/-- Direct proof of `JEJTVGB_quad_pro_concl` (`LocalAuto1.lean:502`). -/
theorem JEJTVGB_quad_pro_concl_proved : JEJTVGB_quad_pro_concl := by
  intro V E FF hclf _hpack hV hcard hnonedge ⟨vp, wp, hother, hpe, hplo, hphi⟩
  obtain ⟨v0, v1, v2, v3, hne01, hne02, hne03, hne12, hne13, hne23, hVeq,
    ⟨he01, he12, he23, he30⟩, ⟨hne_e02, hne_e13⟩, ⟨h01, h12, h23, h30⟩,
    hc0, hc1, hc2, hc3, htau⟩ := convexLocalFan_card4_extract hclf hcard
  have hv0V : v0 ∈ V := by rw [hVeq]; simp
  have hv1V : v1 ∈ V := by rw [hVeq]; simp
  have hv2V : v2 ∈ V := by rw [hVeq]; simp
  have hv3V : v3 ∈ V := by rw [hVeq]; simp
  have hn0 := norm_bounds_of_ballAnnulus hV hv0V
  have hn1 := norm_bounds_of_ballAnnulus hV hv1V
  have hn2 := norm_bounds_of_ballAnnulus hV hv2V
  have hn3 := norm_bounds_of_ballAnnulus hV hv3V
  have hd02 := hnonedge v0 v2 hne02 hv0V hv2V hne_e02
  have hd13 := hnonedge v1 v3 hne13 hv1V hv3V hne_e13
  rw [two_mul_h0_eq] at hplo
  have hvpV : vp ∈ V := hclf.1.1.1 (Set.mem_sUnion.mpr ⟨{vp, wp}, hpe, by simp⟩)
  have hwpV : wp ∈ V := hclf.1.1.1 (Set.mem_sUnion.mpr ⟨{vp, wp}, hpe, by simp⟩)
  have hne_pw : vp ≠ wp := by
    intro h
    obtain ⟨hfin, hcard_e⟩ := hclf.1.1.2.1 {vp, wp} hpe
    have hsub : hfin.toFinset = {vp} := by
      ext x; simp [h]
    rw [hsub, Finset.card_singleton] at hcard_e
    omega
  have hcases : ({vp, wp} : Set V3) = {v0, v1} ∨ ({vp, wp} : Set V3) = {v1, v2} ∨
      ({vp, wp} : Set V3) = {v2, v3} ∨ ({vp, wp} : Set V3) = {v3, v0} := by
    rw [hVeq] at hvpV hwpV
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvpV hwpV
    rcases hvpV with rfl | rfl | rfl | rfl <;> rcases hwpV with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne_pw
      | exact absurd hpe hne_e02
      | exact absurd (by simpa [Set.pair_comm] using hpe) hne_e02
      | exact absurd hpe hne_e13
      | exact absurd (by simpa [Set.pair_comm] using hpe) hne_e13
      | exact Or.inl rfl
      | exact Or.inl (Set.pair_comm _ _)
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inl (Set.pair_comm _ _))
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inl (Set.pair_comm _ _)))
      | exact Or.inr (Or.inr (Or.inr rfl))
      | exact Or.inr (Or.inr (Or.inr (Set.pair_comm _ _)))
  have hpair_dist : ∀ a b : V3, ({vp, wp} : Set V3) = {a, b} → dist a b = dist vp wp := by
    intro a b heq
    have ha : a ∈ ({vp, wp} : Set V3) := by rw [heq]; simp
    have hb : b ∈ ({vp, wp} : Set V3) := by rw [heq]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · have hwp_eq : wp ∈ ({a, b} : Set V3) := by rw [← heq]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ha, hb, or_self] at hwp_eq
      exact absurd hwp_eq.symm hne_pw
    · rw [ha, hb]
    · rw [ha, hb, dist_comm]
    · have hvp_eq : vp ∈ ({a, b} : Set V3) := by rw [← heq]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ha, hb, or_self] at hvp_eq
      exact absurd hvp_eq hne_pw
  have pair_ne_l : ∀ {a b c d : V3}, a ≠ c → a ≠ d → ({a, b} : Set V3) ≠ {c, d} := by
    intro a b c d hac had h
    have ha : a ∈ ({c, d} : Set V3) := by rw [← h]; exact Set.mem_insert a {b}
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    exact ha.elim hac had
  have pair_ne_r : ∀ {a b c d : V3}, b ≠ c → b ≠ d → ({a, b} : Set V3) ≠ {c, d} := by
    intro a b c d hbc hbd h
    have hb : b ∈ ({c, d} : Set V3) := by rw [← h]; exact Set.mem_insert_of_mem a (Set.mem_singleton b)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    exact hb.elim hbc hbd
  rw [htau]
  rcases hcases with h01p | h12p | h23p | h30p
  · have hdp := hpair_dist v0 v1 h01p
    have h12e := hother v1 v2 he12 (by rw [h01p]; exact pair_ne_r hne02.symm hne12.symm)
    have h23e := hother v2 v3 he23 (by rw [h01p]; exact pair_ne_l hne02.symm hne12.symm)
    have h30e := hother v3 v0 he30 (by rw [h01p]; exact pair_ne_l hne03.symm hne13.symm)
    rw [two_mul_h0_eq] at h12e h23e h30e
    exact quad_pro_core hn0 hn1 hn2 hn3 ⟨by linarith, by linarith⟩ h12e h23e h30e hd02 hd13
      h01 h12 h23 h30 hc0 hc1 hc2 hc3
  · have hdp := hpair_dist v1 v2 h12p
    have h23e := hother v2 v3 he23 (by rw [h12p]; exact pair_ne_r hne13.symm hne23.symm)
    have h30e := hother v3 v0 he30 (by rw [h12p]; exact pair_ne_r hne01 hne02)
    have h01e := hother v0 v1 he01 (by rw [h12p]; exact pair_ne_l hne01 hne02)
    rw [two_mul_h0_eq] at h23e h30e h01e
    have h := quad_pro_core hn1 hn2 hn3 hn0 ⟨by linarith, by linarith⟩ h23e h30e h01e hd13
      (by rw [dist_comm]; exact hd02) h12 h23 h30 h01 hc1 hc2 hc3 hc0
    linarith
  · have hdp := hpair_dist v2 v3 h23p
    have h30e := hother v3 v0 he30 (by rw [h23p]; exact pair_ne_r hne02 hne03)
    have h01e := hother v0 v1 he01 (by rw [h23p]; exact pair_ne_l hne02 hne03)
    have h12e := hother v1 v2 he12 (by rw [h23p]; exact pair_ne_l hne12 hne13)
    rw [two_mul_h0_eq] at h30e h01e h12e
    have h := quad_pro_core hn2 hn3 hn0 hn1 ⟨by linarith, by linarith⟩ h30e h01e h12e
      (by rw [dist_comm]; exact hd02) (by rw [dist_comm]; exact hd13) h23 h30 h01 h12 hc2 hc3 hc0 hc1
    linarith
  · have hdp := hpair_dist v3 v0 h30p
    have h01e := hother v0 v1 he01 (by rw [h30p]; exact pair_ne_r hne13 hne01.symm)
    have h12e := hother v1 v2 he12 (by rw [h30p]; exact pair_ne_l hne13 hne01.symm)
    have h23e := hother v2 v3 he23 (by rw [h30p]; exact pair_ne_l hne23 hne02.symm)
    rw [two_mul_h0_eq] at h01e h12e h23e
    have h := quad_pro_core hn3 hn0 hn1 hn2 ⟨by linarith, by linarith⟩ h01e h12e h23e
      (by rw [dist_comm]; exact hd13) hd02 h30 h01 h12 h23 hc3 hc0 hc1 hc2
    linarith

end Kepler.Text.Local.QuadDirect
