/-
  Kepler.Text.Local.PentHexDirect.VarPoly6

  Complete Variational Reduction on `Poly6 d_min` (`Fin 6 → V3`):
  1. Move 1 (`norm_eq_two_of_both_edges_gt_two6`): radial scaling `v k ↦ (1 - t) • v k`.
  2. Move 2 (`flat_vertex_edges_eq_or_gt6`): great-circle slide of a flat vertex (`poly6Angle v k = π`).
  3. Move 3 (`rodrigues_shrink_edge_eq_two6`): 1-vertex Rodrigues rotation `rodrigues (v (k+5)) θ (v k)`.
  4. Master Dichotomy (`poly6_lexMin_dichotomy`):
     At a lex-minimizer `v` of `(tau6, bbIndex6)` on `Poly6 d_min` with `tau6 v < 0.72`,
     EITHER some short diagonal `dist (v i) (v (i+2)) ≤ 3.01`,
     OR some main diagonal `dist (v i) (v (i+3)) ≤ 3.01`,
     OR ALL 6 perimeter edges equal `2` AND all 9 diagonals are `> 3.01` (`6T1`)!

  Zero `sorry`, zero `native_decide`, zero `LocalAuto*` imports.
-/
module

public import Kepler.Text.Local.PentHexDirect.Poly6Base
public import Kepler.Text.Local.PentHexDirect.VarPoly5

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open scoped BigOperators
open Kepler.Geom Kepler.Text

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## 1. Finite Arithmetic & Helper Lemmas on `Fin 6` -/

private lemma fin6_ne_add (i : Fin 6) {d : Fin 6} (hd : d ≠ 0) : i ≠ i + d := by
  intro h; have := add_left_cancel (h.symm.trans (add_zero i).symm); exact hd this

private lemma f6_succ_ne (i k : Fin 6) (h5 : i ≠ k + 5) : i + 1 ≠ k := by
  intro h; apply h5; rw [← h, f6_15]

private lemma f6_cyc_adj1 (k p q : Fin 6) (h : IsCyclic6 k p q) :
    (k + 1 = p ∨ k + 1 = q) ∨ IsCyclic6 (k + 1) p q := by
  revert h; unfold IsCyclic6; fin_cases k <;> fin_cases p <;> fin_cases q <;> decide

private lemma f6_cyc_adj5 (k p q : Fin 6) (h : IsCyclic6 k p q) :
    (k + 5 = p ∨ k + 5 = q) ∨ IsCyclic6 (k + 5) p q := by
  revert h; unfold IsCyclic6; fin_cases k <;> fin_cases p <;> fin_cases q <;> decide

private lemma f6_cyc_k_split (k p q : Fin 6) (h : IsCyclic6 k p q) :
    (p = k + 1 ∧ q = k + 5) ∨
    (q = k + 5 ∧ (p = k + 2 ∨ p = k + 3 ∨ p = k + 4)) ∨
    (p = k + 1 ∧ (q = k + 2 ∨ q = k + 3 ∨ q = k + 4)) ∨
    ((p = k + 2 ∧ q = k + 3) ∨ (p = k + 2 ∧ q = k + 4) ∨ (p = k + 3 ∧ q = k + 4)) := by
  revert h; unfold IsCyclic6; fin_cases k <;> fin_cases p <;> fin_cases q <;> decide

private lemma f6_exhaustive (i j : Fin 6) :
    i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 3 ∨ i = j + 4 ∨ i = j + 5 := by
  fin_cases i <;> fin_cases j <;> decide

/-- If `v ∈ Poly6 d_min` and `tau6 v < 0.72`, at least one vertex has `poly6Angle v k < π`. -/
lemma exists_angle_lt_pi6 {d_min : ℝ} (_hd : 2 ≤ d_min) {v : Fin 6 → V3}
    (hv : v ∈ Poly6 d_min) (htau : tau6 v < 0.72) :
    ∃ k : Fin 6, poly6Angle v k < Real.pi := by
  by_contra hall
  push Not at hall
  have hpi_all : ∀ i : Fin 6, poly6Angle v i = Real.pi :=
    fun i => le_antisymm (hv.2.2.2.2.2 i) (hall i)
  have hsum : 6 * Real.pi ≤ ∑ i : Fin 6, rhoV ‖v i‖ * poly6Angle v i := by
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin 6)), Real.pi ≤ rhoV ‖v i‖ * poly6Angle v i := by
      intro i _; rw [hpi_all i]
      nlinarith [rhoV_ge_one (hv.1 i).1, Real.pi_pos]
    calc (6 : ℝ) * Real.pi = ∑ _i : Fin 6, Real.pi := by simp
      _ ≤ ∑ i : Fin 6, rhoV ‖v i‖ * poly6Angle v i := Finset.sum_le_sum hle
  unfold tau6 at htau
  have hpi := Real.pi_gt_three
  have hsol := sol0V_bounds.2
  linarith

/-! ## 2. Move 1 — Radial Scaling (`v k ↦ (1 - t) • v k`) -/

/-- **Move 1 (`Fin 6`)**: If `v` minimizes `tau6` on `Poly6 d_min`, all 9 diagonals are `> 3.01`,
and BOTH edges incident to `v k` are strictly `> 2`, then `‖v k‖ = 2`! -/
theorem norm_eq_two_of_both_edges_gt_two6 {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min)
    (hmin : ∀ w ∈ Poly6 d_min, tau6 v ≤ tau6 w)
    (hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)))
    (hdiag3 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 3)))
    (k : Fin 6)
    (he_next : 2 < dist (v k) (v (k + 1)))
    (he_prev : 2 < dist (v (k + 5)) (v k)) :
    ‖v k‖ = 2 := by
  by_contra hne
  have hgt : 2 < ‖v k‖ := lt_of_le_of_ne (hv.1 k).1 (Ne.symm hne)
  let v' : ℝ → Fin 6 → V3 := fun t => Function.update v k ((1 - t) • v k)
  have hv'_cont : Continuous v' := by
    rw [continuous_pi_iff]; intro i
    by_cases hik : i = k
    · rw [hik]; simp only [v', Function.update_self]; fun_prop
    · simp only [v', Function.update_of_ne hik]; exact continuous_const
  have hv'0 : v' 0 = v := by
    ext i; by_cases hik : i = k
    · rw [hik]; simp [v']
    · simp [v', Function.update_of_ne hik]
  have hdist_dec : ∀ w : V3, 2 ≤ ‖w‖ → ‖w‖ ≤ 2.52 → 2 ≤ dist (v k) w →
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist ((1 - t) • v k) w < dist (v k) w := by
    intro w hw1 hw2 hdw
    have hfun : (fun t : ℝ => dist ((1 - t) • v k) w ^ 2) =
        fun t => (1 - t) ^ 2 * ‖v k‖ ^ 2 + ‖w‖ ^ 2 - 2 * (1 - t) * dot3 (v k) w := by
      ext t
      have h := two_dot_eq_norm_sq_sub_dist_sq ((1 - t) • v k) w
      rw [← dot3_eq_dotProduct, dot3_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
      linarith
    have hderiv : HasDerivAt (fun t : ℝ => dist ((1 - t) • v k) w ^ 2)
        (-(2 * ‖v k‖ ^ 2 - 2 * dot3 (v k) w)) 0 := by
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_sub 1).congr_deriv (by norm_num)
      have h2 := ((h1.pow 2).mul_const (‖v k‖ ^ 2)).add (hasDerivAt_const (0 : ℝ) (‖w‖ ^ 2))
      have h3 := (h1.const_mul 2).mul_const (dot3 (v k) w)
      exact (h2.sub h3).congr_deriv (by norm_num; ring)
    have hd_neg : -(2 * ‖v k‖ ^ 2 - 2 * dot3 (v k) w) < 0 := by
      have h2dot := two_dot_eq_norm_sq_sub_dist_sq (v k) w
      rw [← dot3_eq_dotProduct] at h2dot
      nlinarith [(hv.1 k).1, (hv.1 k).2, hw1, hw2, hdw]
    have hev := eventually_lt_of_hasDerivAt_neg hderiv hd_neg
    filter_upwards [hev] with t ht
    simp only [sub_zero, one_smul] at ht
    nlinarith [dist_nonneg (x := (1 - t) • v k) (y := w), dist_nonneg (x := v k) (y := w)]
  have hev_t1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < 1 - t :=
    ((continuous_const.sub continuous_id).continuousAt.eventually
      (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 - 0))).filter_mono nhdsWithin_le_nhds
  have hev_norm : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < ‖(1 - t) • v k‖ := by
    have hc : Continuous (fun t : ℝ => ‖(1 - t) • v k‖) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hgt))).filter_mono nhdsWithin_le_nhds
  have hev_e1_lo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < dist ((1 - t) • v k) (v (k + 1)) := by
    have hc : Continuous (fun t : ℝ => dist ((1 - t) • v k) (v (k + 1))) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using he_next))).filter_mono nhdsWithin_le_nhds
  have hev_e1_hi := hdist_dec (v (k + 1)) (hv.1 (k + 1)).1 (hv.1 (k + 1)).2 (hv.2.1 k).1
  have hev_e5_lo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < dist (v (k + 5)) ((1 - t) • v k) := by
    have hc : Continuous (fun t : ℝ => dist (v (k + 5)) ((1 - t) • v k)) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using he_prev))).filter_mono nhdsWithin_le_nhds
  have hev_e5_hi := hdist_dec (v (k + 5)) (hv.1 (k + 5)).1 (hv.1 (k + 5)).2 (by rw [dist_comm]; exact he_prev.le)
  have hev_diag2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 6, 3.01 < dist (v' t i) (v' t (i + 2)) := by
    rw [Filter.eventually_all]; intro i
    have hc : Continuous (fun t : ℝ => dist (v' t i) (v' t (i + 2))) :=
      ((continuous_apply i).comp hv'_cont).dist ((continuous_apply (i + 2)).comp hv'_cont)
    exact (hc.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [hv'0]; exact hdiag2 i))).filter_mono nhdsWithin_le_nhds
  have hev_diag3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 6, 3.01 < dist (v' t i) (v' t (i + 3)) := by
    rw [Filter.eventually_all]; intro i
    have hc : Continuous (fun t : ℝ => dist (v' t i) (v' t (i + 3))) :=
      ((continuous_apply i).comp hv'_cont).dist ((continuous_apply (i + 3)).comp hv'_cont)
    exact (hc.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [hv'0]; exact hdiag3 i))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht_pos, ht1, htnorm, he1_lo, he1_hi, he5_lo, he5_hi, htdiag2, htdiag3⟩ :=
    exists_pos_of_eventually_nhdsWithin (hev_t1.and (hev_norm.and (hev_e1_lo.and (hev_e1_hi.and
      (hev_e5_lo.and (hev_e5_hi.and (hev_diag2.and hev_diag3)))))))
  have hstep : ∀ x : Fin 6, v' t x = (if x = k then (1 - t) else 1) • v x := by
    intro x; by_cases hxk : x = k
    · rw [hxk]; simp [v']
    · simp [v', hxk]
  have hdih_eq : ∀ a b c : Fin 6, dihTri (v' t a) (v' t b) (v' t c) = dihTri (v a) (v b) (v c) := by
    intro a b c; rw [hstep a, hstep b, hstep c]
    have ha : 0 < (if a = k then (1 - t) else 1) := by split_ifs <;> linarith
    have hb : 0 < (if b = k then (1 - t) else 1) := by split_ifs <;> linarith
    have hc : 0 < (if c = k then (1 - t) else 1) := by split_ifs <;> linarith
    rw [dihTri_smul_a ha, dihTri_smul_b hb, dihTri_smul_c hc]
  have hang_eq : ∀ i : Fin 6, poly6Angle (v' t) i = poly6Angle v i := by
    intro i; unfold poly6Angle; rw [hdih_eq, hdih_eq, hdih_eq]
  have hmem : v' t ∈ Poly6 d_min := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun i => by rw [hang_eq]; exact hv.2.2.2.2.2 i⟩
    · intro i; by_cases hik : i = k
      · rw [hik]; simp only [v', Function.update_self]
        refine ⟨htnorm.le, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht1]
        nlinarith [(hv.1 k).1, (hv.1 k).2]
      · simp only [v', Function.update_of_ne hik]; exact hv.1 i
    · intro i
      by_cases hi1 : i = k
      · rw [hi1]
        have hne1 : k + 1 ≠ k := (fin6_ne_add k (by decide : (1 : Fin 6) ≠ 0)).symm
        simp only [v', Function.update_self, Function.update_of_ne hne1]
        exact ⟨he1_lo.le, le_trans he1_hi.le (hv.2.1 k).2⟩
      · by_cases hi5 : i = k + 5
        · rw [hi5, f6_51]
          have hne5 : k + 5 ≠ k := (fin6_ne_add k (by decide : (5 : Fin 6) ≠ 0)).symm
          simp only [v', Function.update_self, Function.update_of_ne hne5]
          rw [dist_comm (v (k + 5)) ((1 - t) • v k)] at he5_lo ⊢
          have he5_ub : dist (v k) (v (k + 5)) ≤ 2.52 := by
            have h := (hv.2.1 (k + 5)).2; rw [f6_51, dist_comm] at h; exact h
          exact ⟨he5_lo.le, le_trans he5_hi.le he5_ub⟩
        · have hi1' : i + 1 ≠ k := f6_succ_ne i k hi5
          simp only [v', Function.update_of_ne hi1, Function.update_of_ne hi1']
          exact hv.2.1 i
    · intro i; exact le_trans hd_hi (htdiag2 i).le
    · intro i; exact le_trans hd_hi (htdiag3 i).le
    · intro a b c hcyc
      rw [hstep a, hstep b, hstep c, det3_smul_left, det3_smul_mid, det3_smul_right]
      have ha : 0 ≤ (if a = k then (1 - t) else 1) := by split_ifs <;> linarith
      have hb : 0 ≤ (if b = k then (1 - t) else 1) := by split_ifs <;> linarith
      have hc : 0 ≤ (if c = k then (1 - t) else 1) := by split_ifs <;> linarith
      have hdet := hv.2.2.2.2.1 a b c hcyc
      positivity
  have hang_pos : 0 < poly6Angle v k := by
    rw [poly6Angle_eq_dihTri_adj hd_lo hv k]; unfold dihTri
    have h301 : 3.01 ≤ dist (v (k + 1)) (v (k + 5)) := by
      have h := (hdiag2 (k + 5)).le; rw [f6_52, dist_comm] at h; exact h
    have he5 : 2 ≤ dist (v k) (v (k + 5)) ∧ dist (v k) (v (k + 5)) ≤ 2.52 := by
      have h := hv.2.1 (k + 5); rw [f6_51, dist_comm] at h; exact h
    exact dihY_pos_of_diag_ge_301 (hv.1 k).1 (hv.1 k).2 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2
      (hv.1 (k + 5)).1 (hv.1 (k + 5)).2 h301 he5.1 he5.2 (hv.2.1 k).1 (hv.2.1 k).2
  have hnorm_lt : ‖v' t k‖ < ‖v k‖ := by
    simp only [v', Function.update_self, norm_smul, Real.norm_eq_abs, abs_of_pos ht1]
    nlinarith [(hv.1 k).1]
  have htau_lt : tau6 (v' t) < tau6 v := by
    unfold tau6
    have hdiff : (∑ i : Fin 6, rhoV ‖v' t i‖ * poly6Angle (v' t) i) <
        ∑ i : Fin 6, rhoV ‖v i‖ * poly6Angle v i := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
      · rw [hang_eq i]
        by_cases hik : i = k
        · rw [hik]; exact le_of_lt (mul_lt_mul_of_pos_right (rhoV_strictMono hnorm_lt) hang_pos)
        · simp [v', Function.update_of_ne hik]
      · rw [hang_eq k]
        exact mul_lt_mul_of_pos_right (rhoV_strictMono hnorm_lt) hang_pos
    linarith
  linarith [hmin (v' t) hmem]

/-! ## 3. Move 2 — Great-Circle Slide of a Flat Vertex (`poly6Angle v k = π`) -/

private lemma flat_slide_core6 {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min)
    (hlex : ∀ w ∈ Poly6 d_min, tau6 w = tau6 v → bbIndex6 v ≤ bbIndex6 w)
    (hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)))
    (hdiag3 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 3)))
    (k : Fin 6) (hflat : poly6Angle v k = Real.pi)
    (a_idx b_idx : Fin 6)
    (hab_pair : (a_idx = k + 1 ∧ b_idx = k + 5) ∨ (a_idx = k + 5 ∧ b_idx = k + 1))
    (hgt_a : 2 < dist (v k) (v a_idx))
    (heq_b : dist (v k) (v b_idx) = 2) : False := by
  have hvk_pos : 0 < ‖v k‖ := by linarith [(hv.1 k).1]
  obtain ⟨hc1, _, _, hc5⟩ := poly6_cross3_step12 hd_lo hv k
  have hca : 0 < ‖cross3 (v k) (v a_idx)‖ := by
    rcases hab_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hcb : 0 < ‖cross3 (v k) (v b_idx)‖ := by
    rcases hab_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hdih_pi : dihTri (v k) (v a_idx) (v b_idx) = Real.pi := by
    have h0 := poly6Angle_eq_dihTri_adj hd_lo hv k
    rw [hflat] at h0
    rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0.symm
    · rw [dihTri_sym]; exact h0.symm
  have hdot_eq : dot3 (cross3 (v k) (v a_idx)) (cross3 (v k) (v b_idx)) =
      -(‖cross3 (v k) (v a_idx)‖ * ‖cross3 (v k) (v b_idx)‖) := by
    have hcs : Real.cos (dihTri (v k) (v a_idx) (v b_idx)) = -1 := by rw [hdih_pi, Real.cos_pi]
    have hpos := mul_pos hca hcb
    rw [dihTri_eq_arccos hca hcb, Real.cos_arccos] at hcs
    · have := (div_eq_iff hpos.ne').mp hcs; linarith
    · have hid := four_x1_deltaX_add_deltaX4_sq (‖v k‖^2) (‖v a_idx‖^2) (‖v b_idx‖^2)
        (dist (v a_idx) (v b_idx) ^ 2) (dist (v k) (v b_idx) ^ 2) (dist (v k) (v a_idx) ^ 2)
      rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4,
          ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
      rw [le_div_iff₀ hpos]; nlinarith
    · have hid := four_x1_deltaX_add_deltaX4_sq (‖v k‖^2) (‖v a_idx‖^2) (‖v b_idx‖^2)
        (dist (v a_idx) (v b_idx) ^ 2) (dist (v k) (v b_idx) ^ 2) (dist (v k) (v a_idx) ^ 2)
      rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4,
          ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
      rw [div_le_iff₀ hpos]; nlinarith
  have hdet0 : det3 (v k) (v a_idx) (v b_idx) = 0 := by
    have hid := four_x1_deltaX_add_deltaX4_sq (‖v k‖^2) (‖v a_idx‖^2) (‖v b_idx‖^2)
      (dist (v a_idx) (v b_idx) ^ 2) (dist (v k) (v b_idx) ^ 2) (dist (v k) (v a_idx) ^ 2)
    rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4,
        ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX, hdot_eq] at hid
    have hprod0 : 16 * ‖v k‖ ^ 2 * det3 (v k) (v a_idx) (v b_idx) ^ 2 = 0 := by linarith
    have hsq0 : det3 (v k) (v a_idx) (v b_idx) ^ 2 = 0 := by nlinarith [sq_pos_of_pos hvk_pos]
    exact sq_eq_zero_iff.mp hsq0
  have hneg_dot : dot3 (cross3 (v k) (v a_idx)) (cross3 (v k) (v b_idx)) < 0 := by
    rw [hdot_eq]; linarith [mul_pos hca hcb]
  have hda : 0 < dot3 (v k) (v a_idx) := by
    rw [dot3_eq_dotProduct]
    have he : dist (v k) (v a_idx) ≤ 2.52 := by
      rcases hab_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (hv.2.1 k).2
      · have h := (hv.2.1 (k + 5)).2; rw [f6_51, dist_comm] at h; exact h
    linarith [dot_pos_of_edge (hv.1 k).1 (hv.1 a_idx).1 he]
  have hdb : 0 < dot3 (v k) (v b_idx) := by
    rw [dot3_eq_dotProduct]
    linarith [dot_pos_of_edge (hv.1 k).1 (hv.1 b_idx).1 (by linarith [heq_b])]
  obtain ⟨c1, c2, u, hc1', hc2', hvk_eq, hu1, huv, hua, hub, α, β, hu_eq⟩ :=
    flat_vertex_cone_decomp hvk_pos hca hcb hdet0 hneg_dot (by positivity)
  let vk_slide : ℝ → V3 := fun t => Real.cos t • v k + (‖v k‖ * Real.sin t) • u
  let v' : ℝ → Fin 6 → V3 := fun t => Function.update v k (vk_slide t)
  have hnorm_slide : ∀ t : ℝ, ‖vk_slide t‖ = ‖v k‖ := by
    intro t
    have hsq : ‖vk_slide t‖ ^ 2 = ‖v k‖ ^ 2 := by
      rw [← dot3_self, ← dot3_self]; unfold vk_slide
      rw [dot3_add_left, dot3_add_right, dot3_add_right,
          dot3_smul_left, dot3_smul_left, dot3_smul_left, dot3_smul_left,
          dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
          dot3_comm (v k) u, huv, hu1, dot3_self]
      nlinarith [Real.sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg (vk_slide t), norm_nonneg (v k)]
  have hslide_comb : ∀ t : ℝ, vk_slide t =
      (Real.cos t * c1 + ‖v k‖ * Real.sin t * α) • v a_idx +
      (Real.cos t * c2 + ‖v k‖ * Real.sin t * β) • v b_idx := by
    intro t; ext i
    have h1 := congrArg (fun x : V3 => x.ofLp i) hvk_eq
    have h2 := congrArg (fun x : V3 => x.ofLp i) hu_eq
    simp only [vk_slide, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]; ring
  have hv'_cont : Continuous v' := by
    rw [continuous_pi_iff]; intro i
    by_cases hik : i = k
    · rw [hik]; simp only [v', Function.update_self, vk_slide]; fun_prop
    · simp only [v', Function.update_of_ne hik]; exact continuous_const
  have hv'0 : v' 0 = v := by
    ext i; by_cases hik : i = k
    · rw [hik]; simp [v', vk_slide]
    · simp [v', Function.update_of_ne hik]
  have hderiv_dist : ∀ w : V3,
      HasDerivAt (fun t => dist (vk_slide t) w ^ 2) (-2 * ‖v k‖ * dot3 u w) 0 := by
    intro w
    have hfun : (fun t => dist (vk_slide t) w ^ 2) =
        fun t => ‖v k‖ ^ 2 + ‖w‖ ^ 2 - 2 * (Real.cos t * dot3 (v k) w + ‖v k‖ * Real.sin t * dot3 u w) := by
      ext t
      have h := two_dot_eq_norm_sq_sub_dist_sq (vk_slide t) w
      rw [← dot3_eq_dotProduct, hnorm_slide t] at h
      have hdot : dot3 (vk_slide t) w = Real.cos t * dot3 (v k) w + ‖v k‖ * Real.sin t * dot3 u w := by
        unfold vk_slide; rw [dot3_add_left, dot3_smul_left, dot3_smul_left]
      linarith
    rw [hfun]
    have h1 := (Real.hasDerivAt_cos 0).mul_const (dot3 (v k) w)
    have h2 := ((Real.hasDerivAt_sin 0).const_mul ‖v k‖).mul_const (dot3 u w)
    have hall := (hasDerivAt_const 0 (‖v k‖ ^ 2 + ‖w‖ ^ 2)).sub ((h1.add h2).const_mul 2)
    have hval : (0 : ℝ) - 2 * (-(Real.sin 0) * dot3 (v k) w + ‖v k‖ * Real.cos 0 * dot3 u w) =
        -2 * ‖v k‖ * dot3 u w := by rw [Real.sin_zero, Real.cos_zero]; ring
    rwa [hval] at hall
  have hev_a_lt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist (vk_slide t) (v a_idx) < dist (v k) (v a_idx) := by
    have h := eventually_lt_of_hasDerivAt_neg (hderiv_dist (v a_idx)) (by nlinarith)
    filter_upwards [h] with t ht
    have h0 : vk_slide 0 = v k := by simp [vk_slide]
    rw [h0] at ht
    nlinarith [dist_nonneg (x := vk_slide t) (y := v a_idx), dist_nonneg (x := v k) (y := v a_idx)]
  have hev_a_gt2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < dist (vk_slide t) (v a_idx) := by
    have hc : Continuous (fun t => dist (vk_slide t) (v a_idx)) := by unfold vk_slide; fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa [vk_slide] using hgt_a))).filter_mono nhdsWithin_le_nhds
  have hev_b_gt2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < dist (vk_slide t) (v b_idx) := by
    have h := eventually_gt_of_hasDerivAt_pos (hderiv_dist (v b_idx)) (by nlinarith)
    filter_upwards [h] with t ht
    have h0 : vk_slide 0 = v k := by simp [vk_slide]
    rw [h0, heq_b] at ht
    nlinarith [dist_nonneg (x := vk_slide t) (y := v b_idx)]
  have hev_b_le : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), dist (vk_slide t) (v b_idx) < 2.52 := by
    have hc : Continuous (fun t => dist (vk_slide t) (v b_idx)) := by unfold vk_slide; fun_prop
    exact (hc.continuousAt.eventually (gt_mem_nhds (by simp [vk_slide, heq_b]; norm_num))).filter_mono nhdsWithin_le_nhds
  have hev_c1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < Real.cos t * c1 + ‖v k‖ * Real.sin t * α := by
    have hc : Continuous (fun t => Real.cos t * c1 + ‖v k‖ * Real.sin t * α) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hc1'))).filter_mono nhdsWithin_le_nhds
  have hev_c2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < Real.cos t * c2 + ‖v k‖ * Real.sin t * β := by
    have hc : Continuous (fun t => Real.cos t * c2 + ‖v k‖ * Real.sin t * β) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hc2'))).filter_mono nhdsWithin_le_nhds
  have hev_diag2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 6, 3.01 < dist (v' t i) (v' t (i + 2)) := by
    rw [Filter.eventually_all]; intro i
    have hc : Continuous (fun t => dist (v' t i) (v' t (i + 2))) :=
      ((continuous_apply i).comp hv'_cont).dist ((continuous_apply (i + 2)).comp hv'_cont)
    exact (hc.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [hv'0]; exact hdiag2 i))).filter_mono nhdsWithin_le_nhds
  have hev_diag3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 6, 3.01 < dist (v' t i) (v' t (i + 3)) := by
    rw [Filter.eventually_all]; intro i
    have hc : Continuous (fun t => dist (v' t i) (v' t (i + 3))) :=
      ((continuous_apply i).comp hv'_cont).dist ((continuous_apply (i + 3)).comp hv'_cont)
    exact (hc.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [hv'0]; exact hdiag3 i))).filter_mono nhdsWithin_le_nhds
  have hev_ang : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 6, poly6Angle (v' t) i < 2 * Real.pi := by
    rw [Filter.eventually_all]; intro i
    have hc : ContinuousAt (fun t => poly6Angle (v' t) i) 0 :=
      (hv'0 ▸ continuousAt_poly6Angle hd_lo hv i).comp (hv'_cont.continuousAt (x := (0 : ℝ)))
    exact (hc.eventually (gt_mem_nhds (by dsimp only; rw [hv'0]; linarith [hv.2.2.2.2.2 i, Real.pi_pos]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, _ht_pos, ha_lt, ha_gt2, hb_gt2, hb_le, htc1, htc2, htdiag2, htdiag3, htang⟩ :=
    exists_pos_of_eventually_nhdsWithin (hev_a_lt.and (hev_a_gt2.and (hev_b_gt2.and
      (hev_b_le.and (hev_c1.and (hev_c2.and (hev_diag2.and (hev_diag3.and hev_ang))))))))
  set γ1 := Real.cos t * c1 + ‖v k‖ * Real.sin t * α
  set γ2 := Real.cos t * c2 + ‖v k‖ * Real.sin t * β
  have hcomb : vk_slide t = γ1 • v a_idx + γ2 • v b_idx := hslide_comb t
  have hnorm' : ∀ i : Fin 6, 2 ≤ ‖v' t i‖ ∧ ‖v' t i‖ ≤ 2.52 := by
    intro i; by_cases hik : i = k
    · rw [hik]; simp only [v', Function.update_self, hnorm_slide]; exact hv.1 k
    · simp only [v', Function.update_of_ne hik]; exact hv.1 i
  have hedge' : ∀ i : Fin 6, 2 ≤ dist (v' t i) (v' t (i + 1)) ∧ dist (v' t i) (v' t (i + 1)) ≤ 2.52 := by
    intro i
    by_cases hi1 : i = k
    · rw [hi1]
      have hne1 : k + 1 ≠ k := (fin6_ne_add k (by decide : (1 : Fin 6) ≠ 0)).symm
      simp only [v', Function.update_self, Function.update_of_ne hne1]
      rcases hab_pair with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact ⟨ha_gt2.le, le_trans ha_lt.le (hv.2.1 k).2⟩
      · exact ⟨hb_gt2.le, hb_le.le⟩
    · by_cases hi5 : i = k + 5
      · rw [hi5, f6_51]
        have hne5 : k + 5 ≠ k := (fin6_ne_add k (by decide : (5 : Fin 6) ≠ 0)).symm
        simp only [v', Function.update_self, Function.update_of_ne hne5, dist_comm (v (k + 5))]
        rcases hab_pair with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact ⟨hb_gt2.le, hb_le.le⟩
        · have he5_ub : dist (v k) (v (k + 5)) ≤ 2.52 := by
            have h := (hv.2.1 (k + 5)).2; rw [f6_51, dist_comm] at h; exact h
          exact ⟨ha_gt2.le, le_trans ha_lt.le he5_ub⟩
      · have hi1' : i + 1 ≠ k := f6_succ_ne i k hi5
        simp only [v', Function.update_of_ne hi1, Function.update_of_ne hi1']; exact hv.2.1 i
  have hdiag2' : ∀ i : Fin 6, d_min ≤ dist (v' t i) (v' t (i + 2)) :=
    fun i => le_trans hd_hi (htdiag2 i).le
  have hdiag3' : ∀ i : Fin 6, d_min ≤ dist (v' t i) (v' t (i + 3)) :=
    fun i => le_trans hd_hi (htdiag3 i).le
  have hdet' : ∀ a b c : Fin 6, IsCyclic6 a b c → 0 ≤ det3 (v' t a) (v' t b) (v' t c) := by
    intro a b c hcyc
    have hshift_nonneg : ∀ p q : Fin 6, IsCyclic6 k p q → 0 ≤ det3 (vk_slide t) (v p) (v q) := by
      intro p q hkpq
      rw [hcomb, det3_add_left, det3_smul_left, det3_smul_left]
      have h1 : 0 ≤ det3 (v a_idx) (v p) (v q) := by
        have hcases : (a_idx = p ∨ a_idx = q) ∨ IsCyclic6 a_idx p q := by
          rcases hab_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact f6_cyc_adj1 k p q hkpq
          · exact f6_cyc_adj5 k p q hkpq
        rcases hcases with (rfl | rfl) | hc
        · rw [det3_self_left]
        · rw [det3_cyclic, det3_self_right]
        · exact hv.2.2.2.2.1 _ _ _ hc
      have h2 : 0 ≤ det3 (v b_idx) (v p) (v q) := by
        have hcases : (b_idx = p ∨ b_idx = q) ∨ IsCyclic6 b_idx p q := by
          rcases hab_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact f6_cyc_adj5 k p q hkpq
          · exact f6_cyc_adj1 k p q hkpq
        rcases hcases with (rfl | rfl) | hc
        · rw [det3_self_left]
        · rw [det3_cyclic, det3_self_right]
        · exact hv.2.2.2.2.1 _ _ _ hc
      positivity
    have hdist_abc := f6_cyc_ne a b c hcyc
    by_cases ha : a = k
    · rw [ha]
      simp only [v', Function.update_self, Function.update_of_ne (ha ▸ hdist_abc.1.symm),
                 Function.update_of_ne (ha ▸ hdist_abc.2.2)]
      exact hshift_nonneg b c (ha ▸ hcyc)
    · by_cases hb : b = k
      · rw [hb]
        simp only [v', Function.update_self, Function.update_of_ne ha,
                   Function.update_of_ne (hb ▸ hdist_abc.2.1.symm)]
        rw [det3_cyclic]; exact hshift_nonneg c a (f6_cyc_rot _ _ _ (hb ▸ hcyc))
      · by_cases hc : c = k
        · rw [hc]
          simp only [v', Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]
          rw [det3_cyclic, det3_cyclic]; exact hshift_nonneg a b (f6_cyc_rot _ _ _ (f6_cyc_rot _ _ _ (hc ▸ hcyc)))
        · simp only [v', Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc]
          exact hv.2.2.2.2.1 a b c hcyc
  have hmem : v' t ∈ Poly6 d_min := by
    refine ⟨hnorm', hedge', hdiag2', hdiag3', hdet', fun i => ?_⟩
    obtain ⟨h1, h2, h4, h5⟩ := cross3_pos_step12_6 hd_lo hnorm' hedge' hdiag2' i
    exact angle_sum3_le_pi_of_lt_two_pi (by linarith [(hnorm' i).1]) h1 h2 h4 h5
      (hdet' _ _ _ (isCyclic6_shift i 1 2 (by decide)))
      (hdet' _ _ _ (isCyclic6_shift i 2 4 (by decide)))
      (hdet' _ _ _ (isCyclic6_shift i 4 5 (by decide)))
      (hdet' _ _ _ (isCyclic6_shift i 1 5 (by decide)))
      (htang i)
  have htau_eq : tau6 (v' t) = tau6 v := by
    rw [tau6_eq_ear_add_rest hd_lo hmem k, tau6_eq_ear_add_rest hd_lo hv k]
    have hne1 : k + 1 ≠ k := (fin6_ne_add k (by decide : (1 : Fin 6) ≠ 0)).symm
    have hne2 : k + 2 ≠ k := (fin6_ne_add k (by decide : (2 : Fin 6) ≠ 0)).symm
    have hne3 : k + 3 ≠ k := (fin6_ne_add k (by decide : (3 : Fin 6) ≠ 0)).symm
    have hne4 : k + 4 ≠ k := (fin6_ne_add k (by decide : (4 : Fin 6) ≠ 0)).symm
    have hne5 : k + 5 ≠ k := (fin6_ne_add k (by decide : (5 : Fin 6) ≠ 0)).symm
    simp only [v', Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2,
               Function.update_of_ne hne3, Function.update_of_ne hne4, Function.update_of_ne hne5]
    have hflat_tau : ∀ x : V3, ∀ p1 p5 : ℝ, 0 < p1 → 0 < p5 →
        x = p1 • v a_idx + p5 • v b_idx → ‖x‖ = ‖v k‖ →
        0 < ‖cross3 x (v (k + 1))‖ → 0 < ‖cross3 x (v (k + 5))‖ →
        tauTri x (v (k + 1)) (v (k + 5)) = rhoV ‖v k‖ * Real.pi - (Real.pi + sol0V) := by
      intro x p1 p5 hp1 hp5 hx hnx hcx1 hcx5
      rw [tauTri_eq_rho_sum, hnx]
      have hc15 : 0 < ‖cross3 (v (k + 1)) (v (k + 5))‖ := by
        have h := (poly6_cross3_step12 hd_lo hv (k + 1)).2.2.1; rwa [f6_14] at h
      have hx_ab : ∀ r1 r5 : ℝ, 0 < r1 → 0 < r5 → x = r1 • v (k + 1) + r5 • v (k + 5) →
          dihTri x (v (k + 1)) (v (k + 5)) = Real.pi ∧
          dihTri (v (k + 1)) (v (k + 5)) x = 0 ∧
          dihTri (v (k + 5)) x (v (k + 1)) = 0 := by
        intro r1 r5 hr1 hr5 hxr
        have hcross_1x : cross3 (v (k + 1)) x = r5 • cross3 (v (k + 1)) (v (k + 5)) := by
          ext i; fin_cases i <;> simp [cross3, hxr, PiLp.add_apply, PiLp.smul_apply] <;> ring
        have hcross_5x : cross3 (v (k + 5)) x = r1 • cross3 (v (k + 5)) (v (k + 1)) := by
          ext i; fin_cases i <;> simp [cross3, hxr, PiLp.add_apply, PiLp.smul_apply] <;> ring
        have hcross_x1 : cross3 x (v (k + 1)) = (-r5) • cross3 (v (k + 1)) (v (k + 5)) := by
          rw [cross3_anticomm, hcross_1x]; ext i; simp [PiLp.smul_apply]
        have hcross_x5 : cross3 x (v (k + 5)) = r1 • cross3 (v (k + 1)) (v (k + 5)) := by
          rw [cross3_anticomm, hcross_5x, cross3_anticomm (v (k + 5)) (v (k + 1))]
          ext i; simp [PiLp.smul_apply]
        refine ⟨?_, ?_, ?_⟩
        · rw [dihTri_eq_arccos hcx1 hcx5, hcross_x1, hcross_x5,
              dot3_smul_left, dot3_smul_right, dot3_self,
              norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_neg, abs_of_pos hr5, abs_of_pos hr1]
          have hval : (-r5 * (r1 * ‖cross3 (v (k + 1)) (v (k + 5))‖ ^ 2)) /
              (r5 * ‖cross3 (v (k + 1)) (v (k + 5))‖ * (r1 * ‖cross3 (v (k + 1)) (v (k + 5))‖)) = -1 := by
            field_simp [hr1.ne', hr5.ne', hc15.ne']
          rw [hval, Real.arccos_neg_one]
        · have hc1x : 0 < ‖cross3 (v (k + 1)) x‖ := by rw [cross3_anticomm, norm_neg]; exact hcx1
          rw [dihTri_eq_arccos hc15 hc1x, hcross_1x, dot3_smul_right, dot3_self,
              norm_smul, Real.norm_eq_abs, abs_of_pos hr5]
          have hval : (r5 * ‖cross3 (v (k + 1)) (v (k + 5))‖ ^ 2) /
              (‖cross3 (v (k + 1)) (v (k + 5))‖ * (r5 * ‖cross3 (v (k + 1)) (v (k + 5))‖)) = 1 := by
            field_simp [hr5.ne', hc15.ne']
          rw [hval, Real.arccos_one]
        · have hc5x : 0 < ‖cross3 (v (k + 5)) x‖ := by rw [cross3_anticomm, norm_neg]; exact hcx5
          have hc51 : 0 < ‖cross3 (v (k + 5)) (v (k + 1))‖ := by rw [cross3_anticomm, norm_neg]; exact hc15
          rw [dihTri_eq_arccos hc5x hc51, hcross_5x, dot3_smul_left, dot3_self,
              norm_smul, Real.norm_eq_abs, abs_of_pos hr1]
          have hval : (r1 * ‖cross3 (v (k + 5)) (v (k + 1))‖ ^ 2) /
              (r1 * ‖cross3 (v (k + 5)) (v (k + 1))‖ * ‖cross3 (v (k + 5)) (v (k + 1))‖) = 1 := by
            field_simp [hr1.ne', hc51.ne']
          rw [hval, Real.arccos_one]
      have h3 : dihTri x (v (k + 1)) (v (k + 5)) = Real.pi ∧
          dihTri (v (k + 1)) (v (k + 5)) x = 0 ∧ dihTri (v (k + 5)) x (v (k + 1)) = 0 := by
        rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx_ab p1 p5 hp1 hp5 hx
        · exact hx_ab p5 p1 hp5 hp1 (by rw [add_comm]; exact hx)
      rw [h3.1, h3.2.1, h3.2.2]; ring
    obtain ⟨hc_s1, _, _, hc_s5⟩ := poly6_cross3_step12 hd_lo hmem k
    simp only [v', Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne5] at hc_s1 hc_s5
    rw [hflat_tau (vk_slide t) γ1 γ2 htc1 htc2 hcomb (hnorm_slide t) hc_s1 hc_s5,
        hflat_tau (v k) c1 c2 hc1' hc2' hvk_eq rfl hc1 hc5]
  have hbb_lt : bbIndex6 (v' t) < bbIndex6 v := by
    unfold bbIndex6
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases hi1 : i = k
      · rw [hi1] at hi ⊢
        have hne1 : k + 1 ≠ k := (fin6_ne_add k (by decide : (1 : Fin 6) ≠ 0)).symm
        simp only [v', Function.update_self, Function.update_of_ne hne1] at hi
        rcases hab_pair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> linarith
      · by_cases hi5 : i = k + 5
        · rw [hi5, f6_51] at hi ⊢
          have hne5 : k + 5 ≠ k := (fin6_ne_add k (by decide : (5 : Fin 6) ≠ 0)).symm
          simp only [v', Function.update_self, Function.update_of_ne hne5, dist_comm (v (k + 5))] at hi
          rcases hab_pair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> linarith
        · have hi1' : i + 1 ≠ k := f6_succ_ne i k hi5
          simp only [v', Function.update_of_ne hi1, Function.update_of_ne hi1'] at hi
          exact hi
    · intro heq_set
      rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hmem_v : k + 5 ∈ Finset.univ.filter (fun i : Fin 6 => dist (v i) (v (i + 1)) = 2) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f6_51, dist_comm]; exact heq_b
        rw [← heq_set] at hmem_v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f6_51] at hmem_v
        have hne5 : k + 5 ≠ k := (fin6_ne_add k (by decide : (5 : Fin 6) ≠ 0)).symm
        simp only [v', Function.update_self, Function.update_of_ne hne5, dist_comm (v (k + 5))] at hmem_v
        linarith
      · have hmem_v : k ∈ Finset.univ.filter (fun i : Fin 6 => dist (v i) (v (i + 1)) = 2) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact heq_b
        rw [← heq_set] at hmem_v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem_v
        have hne1 : k + 1 ≠ k := (fin6_ne_add k (by decide : (1 : Fin 6) ≠ 0)).symm
        simp only [v', Function.update_self, Function.update_of_ne hne1] at hmem_v
        linarith
  have := hlex (v' t) hmem htau_eq
  omega

/-- **Move 2 (`Fin 6`)**: At a lex-minimizer with all 9 diagonals `> 3.01`,
a flat vertex `poly6Angle v k = π` CANNOT have one incident edge `= 2` and the other `> 2`! -/
theorem flat_vertex_edges_eq_or_gt6 {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min)
    (hlex : ∀ w ∈ Poly6 d_min, tau6 w = tau6 v → bbIndex6 v ≤ bbIndex6 w)
    (hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)))
    (hdiag3 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 3)))
    (k : Fin 6) (hflat : poly6Angle v k = Real.pi) :
    (dist (v (k + 5)) (v k) = 2 ↔ dist (v k) (v (k + 1)) = 2) := by
  constructor
  · intro h5
    by_contra h1
    have hgt : 2 < dist (v k) (v (k + 1)) := lt_of_le_of_ne (hv.2.1 k).1 (Ne.symm h1)
    exact flat_slide_core6 hd_lo hd_hi hv hlex hdiag2 hdiag3 k hflat (k + 1) (k + 5) (Or.inl ⟨rfl, rfl⟩)
      hgt (by rw [dist_comm]; exact h5)
  · intro h1
    by_contra h5
    have h5le : 2 ≤ dist (v (k + 5)) (v k) := by
      have h := (hv.2.1 (k + 5)).1; rwa [f6_51] at h
    have hgt : 2 < dist (v k) (v (k + 5)) := by rw [dist_comm]; exact lt_of_le_of_ne h5le (Ne.symm h5)
    exact flat_slide_core6 hd_lo hd_hi hv hlex hdiag2 hdiag3 k hflat (k + 5) (k + 1) (Or.inr ⟨rfl, rfl⟩)
      hgt h1

/-! ## 4. Move 3 — 1-Vertex Rodrigues Rotation (`rodrigues (v (k+5)) θ (v k)`) -/

/-- Helper: if `det3 a b c = 0`, `0 < ‖cross3 a b‖`, `0 < ‖cross3 a c‖`, then `cross3 a c` is
either `+(‖a×c‖/‖a×b‖) • (a×b)` or `-(‖a×c‖/‖a×b‖) • (a×b)`. -/
private lemma cross3_parallel_of_det3_zero {a b c : V3}
    (_ha : 0 < ‖a‖) (hab : 0 < ‖cross3 a b‖) (_hac : 0 < ‖cross3 a c‖)
    (hdet : det3 a b c = 0) :
    cross3 a c = (‖cross3 a c‖ / ‖cross3 a b‖) • cross3 a b ∨
    cross3 a c = -(‖cross3 a c‖ / ‖cross3 a b‖) • cross3 a b := by
  have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖b‖^2) (‖c‖^2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2)
  rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4,
      ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX, hdet] at hid
  have hsq : dot3 (cross3 a b) (cross3 a c) ^ 2 = (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 := by nlinarith
  set r := ‖cross3 a c‖ / ‖cross3 a b‖
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hpos | hneg
  · left
    have hdiff0 : ‖cross3 a c - r • cross3 a b‖ ^ 2 = 0 := by
      rw [← dot3_self, dot3_sub_left, dot3_sub_right, dot3_sub_right,
          dot3_smul_left, dot3_smul_left, dot3_smul_right, dot3_smul_right,
          dot3_comm (cross3 a c) (cross3 a b), dot3_self, dot3_self, hpos]
      dsimp only [r]; field_simp [hab.ne']; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
  · right
    have hsum0 : ‖cross3 a c + r • cross3 a b‖ ^ 2 = 0 := by
      rw [← dot3_self, dot3_add_left, dot3_add_right, dot3_add_right,
          dot3_smul_left, dot3_smul_left, dot3_smul_right, dot3_smul_right,
          dot3_comm (cross3 a c) (cross3 a b), dot3_self, dot3_self, hneg]
      dsimp only [r]; field_simp [hab.ne']; ring
    have h0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsum0)
    ext i; have hi := congrArg (fun x : V3 => x.ofLp i) h0
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
    linarith

/-- Helper: if `det3 (v k) (v p) (v q) = 0` for a cyclic triple `(k, p, q)` on `Fin 6` (with `tau6 v < 0.72`
so all 15 pairs have `0 < ‖cross3‖`), then the Rodrigues derivative
`dot3 (cross3 (v (k+5)) (v k)) (cross3 (v p) (v q))` is STRICTLY POSITIVE! -/
private lemma rodrigues_det3_deriv_pos6 {d_min : ℝ} (hd_lo : 2 ≤ d_min)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min)
    (hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)))
    (htau : tau6 v < 0.72) (k : Fin 6)
    (hk_lt : poly6Angle v k < Real.pi)
    (hdet_ear_pos : 0 < det3 (v (k + 5)) (v k) (v (k + 1)))
    (hobtuse_dot : poly6Angle v (k + 1) = Real.pi →
      dot3 (cross3 (v (k + 5)) (v k)) (cross3 (v (k + 1)) (v k)) < 0)
    {p q : Fin 6} (hkpq : IsCyclic6 k p q) (hzero : det3 (v k) (v p) (v q) = 0) :
    0 < dot3 (cross3 (v (k + 5)) (v k)) (cross3 (v p) (v q)) := by
  have hcr : ∀ {x y : Fin 6}, x ≠ y → 0 < ‖cross3 (v x) (v y)‖ :=
    fun hxy => poly6_cross3_pos_all_of_tau_lt hd_lo hv hdiag2 htau hxy
  have hnorm_pos : ∀ i : Fin 6, 0 < ‖v i‖ := fun i => by linarith [(hv.1 i).1]
  have hc50 : 0 < ‖cross3 (v (k + 5)) (v k)‖ := by
    have := hcr (fin6_ne_add (k + 5) (by decide : (1 : Fin 6) ≠ 0)); rwa [f6_51] at this
  have hc10 : 0 < ‖cross3 (v (k + 1)) (v k)‖ := by
    have := hcr (fin6_ne_add (k + 1) (by decide : (5 : Fin 6) ≠ 0)); rwa [f6_15] at this
  have hc12 : 0 < ‖cross3 (v (k + 1)) (v (k + 2))‖ := by
    have := hcr (fin6_ne_add (k + 1) (by decide : (1 : Fin 6) ≠ 0)); rwa [f6_11] at this
  -- Helper: if `det3 (v k) (v (k+1)) (v m) = 0` for `m ∈ {k+2, k+3, k+4}`, then
  -- `cross3 (v (k+1)) (v m) = -(r) • cross3 (v (k+1)) (v k)` AND `poly6Angle v (k+1) = π`!
  have hcase_k1 : ∀ m : Fin 6, (m = k + 2 ∨ m = k + 3 ∨ m = k + 4) →
      det3 (v k) (v (k + 1)) (v m) = 0 →
      poly6Angle v (k + 1) = Real.pi ∧
      cross3 (v (k + 1)) (v m) = -(‖cross3 (v (k + 1)) (v m)‖ / ‖cross3 (v (k + 1)) (v k)‖) • cross3 (v (k + 1)) (v k) := by
    intro m hm hdm0
    have hcm : 0 < ‖cross3 (v (k + 1)) (v m)‖ := hcr (by
      rcases hm with rfl | rfl | rfl <;> (intro h; fin_cases k <;> simp at h))
    have hcyc_m5 : IsCyclic6 (k + 1) m (k + 5) := by
      rcases hm with rfl | rfl | rfl <;> unfold IsCyclic6 <;> fin_cases k <;> decide
    have hdet_m0 : det3 (v (k + 1)) (v k) (v m) = 0 := by rw [det3_cyclic, det3_swap]; linarith
    have hanti : cross3 (v (k + 1)) (v m) =
        -(‖cross3 (v (k + 1)) (v m)‖ / ‖cross3 (v (k + 1)) (v k)‖) • cross3 (v (k + 1)) (v k) := by
      rcases cross3_parallel_of_det3_zero (hnorm_pos (k + 1)) hc10 hcm hdet_m0 with hpar | hanti
      · exfalso
        have hge : 0 ≤ det3 (v (k + 1)) (v m) (v (k + 5)) := hv.2.2.2.2.1 _ _ _ hcyc_m5
        have heq : det3 (v (k + 1)) (v m) (v (k + 5)) =
            -(‖cross3 (v (k + 1)) (v m)‖ / ‖cross3 (v (k + 1)) (v k)‖) * det3 (v (k + 5)) (v k) (v (k + 1)) := by
          conv_lhs => rw [det3_cyclic, det3_cyclic]; unfold det3; rw [hpar, dot3_smul_right]
          have hd : dot3 (v (k + 5)) (cross3 (v (k + 1)) (v k)) = -det3 (v (k + 5)) (v k) (v (k + 1)) := by
            change det3 (v (k + 5)) (v (k + 1)) (v k) = -det3 (v (k + 5)) (v k) (v (k + 1))
            exact det3_swap (v (k + 5)) (v k) (v (k + 1))
          rw [hd]; ring
        have hr : 0 < ‖cross3 (v (k + 1)) (v m)‖ / ‖cross3 (v (k + 1)) (v k)‖ := div_pos hcm hc10
        nlinarith
      · exact hanti
    have hd120 : det3 (v (k + 1)) (v (k + 2)) (v k) = 0 := by
      rcases hm with rfl | hm'
      · rw [det3_cyclic, det3_cyclic]; exact hdm0
      · have hcyc_2m : IsCyclic6 (k + 1) (k + 2) m := by
          rcases hm' with rfl | rfl <;> unfold IsCyclic6 <;> fin_cases k <;> decide
        have hge1 : 0 ≤ det3 (v (k + 1)) (v (k + 2)) (v m) := hv.2.2.2.2.1 _ _ _ hcyc_2m
        have hge2 : 0 ≤ det3 (v (k + 1)) (v (k + 2)) (v k) := by
          have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (k + 1) 1 5 (by decide)); rwa [f6_11, f6_15] at this
        have heq : det3 (v (k + 1)) (v (k + 2)) (v m) =
            -(‖cross3 (v (k + 1)) (v m)‖ / ‖cross3 (v (k + 1)) (v k)‖) * det3 (v (k + 1)) (v (k + 2)) (v k) := by
          have hns : -(‖cross3 (v (k + 1)) (v m)‖ / ‖cross3 (v (k + 1)) (v k)‖) • cross3 (v (k + 1)) (v k) =
              (-(‖cross3 (v (k + 1)) (v m)‖ / ‖cross3 (v (k + 1)) (v k)‖)) • cross3 (v (k + 1)) (v k) := by
            ext i; simp [PiLp.smul_apply]
          conv_lhs => rw [det3_swap (v (k + 1)) (v m) (v (k + 2)), det3_cyclic, det3_cyclic]; unfold det3; rw [hanti, hns, dot3_smul_right]
          have hd : dot3 (v (k + 2)) (cross3 (v (k + 1)) (v k)) = -det3 (v (k + 1)) (v (k + 2)) (v k) := by
            change det3 (v (k + 2)) (v (k + 1)) (v k) = -det3 (v (k + 1)) (v (k + 2)) (v k)
            rw [det3_cyclic, det3_swap]
          rw [hd]; ring
        have hr : 0 < ‖cross3 (v (k + 1)) (v m)‖ / ‖cross3 (v (k + 1)) (v k)‖ := div_pos hcm hc10
        nlinarith
    have hpi1 : poly6Angle v (k + 1) = Real.pi := by
      have hpa1 := poly6Angle_eq_dihTri_adj hd_lo hv (k + 1)
      rw [f6_11, f6_15] at hpa1
      have hgt0 : 0 < dihTri (v (k + 1)) (v (k + 2)) (v k) := by
        unfold dihTri
        exact dihY_pos_of_diag_ge_301 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2 (hv.1 (k + 2)).1 (hv.1 (k + 2)).2
          (hv.1 k).1 (hv.1 k).2
          (by have := (hdiag2 k).le; rw [dist_comm]; exact this)
          (by rw [dist_comm]; exact (hv.2.1 k).1) (by rw [dist_comm]; exact (hv.2.1 k).2)
          (by have := (hv.2.1 (k + 1)).1; rwa [f6_11] at this) (by have := (hv.2.1 (k + 1)).2; rwa [f6_11] at this)
      by_contra hne_pi
      have hlt_pi := lt_of_le_of_ne (hv.2.2.2.2.2 (k + 1)) hne_pi
      rw [hpa1] at hlt_pi
      have hdet_p := det3_pos_of_dihTri_lt_pi (hnorm_pos (k + 1)) hc12 hc10 (by rw [hd120]) hgt0 hlt_pi
      linarith
    exact ⟨hpi1, hanti⟩
  rcases f6_cyc_k_split k p q hkpq with ⟨rfl, rfl⟩ | ⟨rfl, hp_mem⟩ | ⟨rfl, hq_mem⟩ | hint
  · -- (k+1, k+5): impossible since `det3 (v (k+5)) (v k) (v (k+1)) > 0`
    exfalso; rw [det3_cyclic] at hdet_ear_pos; linarith
  · -- q = k+5, p ∈ {k+2, k+3, k+4}
    have hcp : 0 < ‖cross3 (v (k + 5)) (v p)‖ := hcr (by
      rcases hp_mem with rfl | rfl | rfl <;> (intro h; fin_cases k <;> simp at h))
    have hcyc_1p : IsCyclic6 (k + 5) (k + 1) p := by
      rcases hp_mem with rfl | rfl | rfl <;> unfold IsCyclic6 <;> fin_cases k <;> decide
    have hdet_50p : det3 (v (k + 5)) (v k) (v p) = 0 := by rw [det3_cyclic]; exact hzero
    have hanti : cross3 (v (k + 5)) (v p) =
        -(‖cross3 (v (k + 5)) (v p)‖ / ‖cross3 (v (k + 5)) (v k)‖) • cross3 (v (k + 5)) (v k) := by
      rcases cross3_parallel_of_det3_zero (hnorm_pos (k + 5)) hc50 hcp hdet_50p with hpar | hanti
      · exfalso
        have hge : 0 ≤ det3 (v (k + 5)) (v (k + 1)) (v p) := hv.2.2.2.2.1 _ _ _ hcyc_1p
        have heq : det3 (v (k + 5)) (v (k + 1)) (v p) =
            -(‖cross3 (v (k + 5)) (v p)‖ / ‖cross3 (v (k + 5)) (v k)‖) * det3 (v (k + 5)) (v k) (v (k + 1)) := by
          conv_lhs => rw [det3_swap (v (k + 5)) (v p) (v (k + 1)), det3_cyclic, det3_cyclic]; unfold det3; rw [hpar, dot3_smul_right]
          have hd : dot3 (v (k + 1)) (cross3 (v (k + 5)) (v k)) = det3 (v (k + 5)) (v k) (v (k + 1)) := by
            change det3 (v (k + 1)) (v (k + 5)) (v k) = det3 (v (k + 5)) (v k) (v (k + 1))
            rw [det3_cyclic]
          rw [hd]; ring
        have hr : 0 < ‖cross3 (v (k + 5)) (v p)‖ / ‖cross3 (v (k + 5)) (v k)‖ := div_pos hcp hc50
        nlinarith
      · exact hanti
    rw [cross3_anticomm (v (k + 5)) (v p), hanti]
    have hneg_smul : -(-(‖cross3 (v (k + 5)) (v p)‖ / ‖cross3 (v (k + 5)) (v k)‖) • cross3 (v (k + 5)) (v k)) =
        (‖cross3 (v (k + 5)) (v p)‖ / ‖cross3 (v (k + 5)) (v k)‖) • cross3 (v (k + 5)) (v k) := by
      ext i; simp [PiLp.smul_apply]
    rw [hneg_smul, dot3_smul_right, dot3_self]; positivity
  · -- p = k+1, q ∈ {k+2, k+3, k+4}
    obtain ⟨hpi1, hanti⟩ := hcase_k1 q hq_mem hzero
    have hcq : 0 < ‖cross3 (v (k + 1)) (v q)‖ := hcr (by
      rcases hq_mem with rfl | rfl | rfl <;> (intro h; fin_cases k <;> simp at h))
    rw [hanti]
    have hns : -(‖cross3 (v (k + 1)) (v q)‖ / ‖cross3 (v (k + 1)) (v k)‖) • cross3 (v (k + 1)) (v k) =
        (-(‖cross3 (v (k + 1)) (v q)‖ / ‖cross3 (v (k + 1)) (v k)‖)) • cross3 (v (k + 1)) (v k) := by
      ext i; simp [PiLp.smul_apply]
    rw [hns, dot3_smul_right]
    have hobt := hobtuse_dot hpi1
    have hr : 0 < ‖cross3 (v (k + 1)) (v q)‖ / ‖cross3 (v (k + 1)) (v k)‖ := div_pos hcq hc10
    exact mul_pos_of_neg_of_neg (by linarith) hobt
  · -- Interior pair `(p, q) ∈ {(k+2, k+3), (k+2, k+4), (k+3, k+4)}`
    have hp_mem : p = k + 2 ∨ p = k + 3 ∨ p = k + 4 := by
      rcases hint with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hkp : k ≠ p := by
      rcases hp_mem with rfl | rfl | rfl <;> exact fin6_ne_add k (by decide)
    have hpq : p ≠ q := (f6_cyc_ne k p q hkpq).2.1
    have hc01 := hcr (fin6_ne_add k (by decide : (1 : Fin 6) ≠ 0))
    have hc05 := hcr (fin6_ne_add k (by decide : (5 : Fin 6) ≠ 0))
    have hc0p := hcr hkp
    have hcpq := hcr hpq
    have hpar : ∃ μ : ℝ, μ ≠ 0 ∧ cross3 (v p) (v q) = μ • cross3 (v k) (v p) := by
      have hcc0 : cross3 (cross3 (v k) (v p)) (cross3 (v p) (v q)) = 0 := by
        rw [cross3_cross3]
        have h1 : dot3 (cross3 (v k) (v p)) (v q) = 0 := by
          rw [dot3_comm]; change det3 (v q) (v k) (v p) = 0
          rw [det3_cyclic]; exact hzero
        have h2 : dot3 (cross3 (v k) (v p)) (v p) = 0 := by
          rw [dot3_comm]; exact dot3_cross3_right (v k) (v p)
        rw [h1, h2]; simp
      have hsq : dot3 (cross3 (v k) (v p)) (cross3 (v p) (v q)) ^ 2 =
          ‖cross3 (v k) (v p)‖ ^ 2 * ‖cross3 (v p) (v q)‖ ^ 2 := by
        have hlag := dot3_cross3_cross3 (cross3 (v k) (v p)) (cross3 (v p) (v q))
          (cross3 (v k) (v p)) (cross3 (v p) (v q))
        rw [hcc0, dot3_self, norm_zero, zero_pow (by norm_num), dot3_self, dot3_self,
            dot3_comm (cross3 (v p) (v q))] at hlag
        linarith
      set μ := dot3 (cross3 (v k) (v p)) (cross3 (v p) (v q)) / ‖cross3 (v k) (v p)‖ ^ 2
      have hμ_ne : μ ≠ 0 := by
        intro h0
        have hdot0 := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hc0p.ne')
        rw [hdot0, zero_pow (by norm_num)] at hsq
        have : 0 < ‖cross3 (v k) (v p)‖ ^ 2 * ‖cross3 (v p) (v q)‖ ^ 2 := by positivity
        linarith
      refine ⟨μ, hμ_ne, ?_⟩
      have hdiff0 : ‖cross3 (v p) (v q) - μ • cross3 (v k) (v p)‖ ^ 2 = 0 := by
        rw [← dot3_self, dot3_sub_left, dot3_sub_right, dot3_sub_right,
            dot3_smul_left, dot3_smul_left, dot3_smul_right, dot3_smul_right,
            dot3_self, dot3_self]
        have hcomm : dot3 (cross3 (v p) (v q)) (cross3 (v k) (v p)) =
            dot3 (cross3 (v k) (v p)) (cross3 (v p) (v q)) := dot3_comm _ _
        rw [hcomm]; dsimp only [μ]; field_simp [hc0p.ne']; nlinarith [hsq]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
    obtain ⟨μ, hμ_ne, hμ_eq⟩ := hpar
    rcases lt_or_gt_of_ne hμ_ne with hμ_neg | hμ_pos
    · have hcyc_0p5 : IsCyclic6 k p (k + 5) := by
        rcases hp_mem with rfl | rfl | rfl <;> unfold IsCyclic6 <;> fin_cases k <;> decide
      have hcyc_pq5 : IsCyclic6 p q (k + 5) := by
        rcases hint with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold IsCyclic6 <;> fin_cases k <;> decide
      have hd_0p5_nn : 0 ≤ det3 (v k) (v p) (v (k + 5)) := hv.2.2.2.2.1 _ _ _ hcyc_0p5
      have hd_pq5_nn : 0 ≤ det3 (v p) (v q) (v (k + 5)) := hv.2.2.2.2.1 _ _ _ hcyc_pq5
      have hd_eq : det3 (v p) (v q) (v (k + 5)) = μ * det3 (v k) (v p) (v (k + 5)) := by
        rw [det3_cyclic, det3_cyclic, det3_cyclic (v k), det3_cyclic (v p)]
        unfold det3; rw [hμ_eq, dot3_smul_right]
      have hd_0p5_zero : det3 (v k) (v p) (v (k + 5)) = 0 := by nlinarith
      -- `cross3 (v k) (v p)` is parallel (`+r`) to `cross3 (v k) (v (k+5))` (cannot be `-r` since `det3(k, k+1, k+5) > 0` and `det3(k, k+1, p) ≥ 0`)!
      have hcyc_01p : IsCyclic6 k (k + 1) p := by
        rcases hp_mem with rfl | rfl | rfl <;> unfold IsCyclic6 <;> fin_cases k <;> decide
      have hpar_p5 : cross3 (v k) (v p) = (‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 5))‖) • cross3 (v k) (v (k + 5)) := by
        have hdet_05p : det3 (v k) (v (k + 5)) (v p) = 0 := by rw [det3_swap]; linarith
        rcases cross3_parallel_of_det3_zero (hnorm_pos k) hc05 hc0p hdet_05p with hpar' | hanti'
        · exact hpar'
        · exfalso
          have hge1 : 0 ≤ det3 (v k) (v (k + 1)) (v p) := hv.2.2.2.2.1 _ _ _ hcyc_01p
          have heq' : det3 (v k) (v (k + 1)) (v p) =
              -(‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 5))‖) * det3 (v (k + 5)) (v k) (v (k + 1)) := by
            have hns : -(‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 5))‖) • cross3 (v k) (v (k + 5)) =
                (-(‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 5))‖)) • cross3 (v k) (v (k + 5)) := by
              ext i; simp [PiLp.smul_apply]
            conv_lhs => rw [det3_swap (v k) (v p) (v (k + 1)), det3_cyclic, det3_cyclic]; unfold det3; rw [hanti', hns, dot3_smul_right]
            have hd : dot3 (v (k + 1)) (cross3 (v k) (v (k + 5))) = -det3 (v (k + 5)) (v k) (v (k + 1)) := by
              change det3 (v (k + 1)) (v k) (v (k + 5)) = -det3 (v (k + 5)) (v k) (v (k + 1))
              rw [det3_cyclic, det3_cyclic, det3_swap]
            rw [hd]; ring
          have hr : 0 < ‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 5))‖ := div_pos hc0p hc05
          nlinarith
      rw [hμ_eq, hpar_p5, dot3_smul_right, dot3_smul_right, cross3_anticomm (v k) (v (k + 5))]
      have hneg_dot : dot3 (-(cross3 (v k) (v (k + 5)))) (cross3 (v k) (v (k + 5))) =
          -(‖cross3 (v k) (v (k + 5))‖ ^ 2) := by
        rw [← dot3_self]; unfold dot3; simp; ring
      rw [hneg_dot]
      have hr : 0 < ‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 5))‖ := div_pos hc0p hc05
      have hsq5 : 0 < ‖cross3 (v k) (v (k + 5))‖ ^ 2 := sq_pos_of_pos hc05
      exact mul_pos_of_neg_of_neg hμ_neg (mul_neg_of_pos_of_neg hr (by linarith))
    · have hcyc_01p : IsCyclic6 k (k + 1) p := by
        rcases hp_mem with rfl | rfl | rfl <;> unfold IsCyclic6 <;> fin_cases k <;> decide
      have hcyc_1pq : IsCyclic6 (k + 1) p q := by
        rcases hint with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold IsCyclic6 <;> fin_cases k <;> decide
      have hd_01p_nn : 0 ≤ det3 (v k) (v (k + 1)) (v p) := hv.2.2.2.2.1 _ _ _ hcyc_01p
      have hd_1pq_nn : 0 ≤ det3 (v (k + 1)) (v p) (v q) := hv.2.2.2.2.1 _ _ _ hcyc_1pq
      have hd_eq : det3 (v (k + 1)) (v p) (v q) = -(μ * det3 (v k) (v (k + 1)) (v p)) := by
        have h1 : det3 (v (k + 1)) (v p) (v q) = μ * det3 (v (k + 1)) (v k) (v p) := by
          unfold det3; rw [hμ_eq, dot3_smul_right]
        rw [h1, det3_cyclic (v (k + 1)), det3_swap (v k)]; ring
      have hd_01p_zero : det3 (v k) (v (k + 1)) (v p) = 0 := by nlinarith
      -- `cross3 (v k) (v p) = +r • cross3 (v k) (v (k+1))` (cannot be `-r` since `det3(k, p, k+5) ≥ 0` and `det3(k+5, k, k+1) > 0`)!
      have hcyc_0p5 : IsCyclic6 k p (k + 5) := by
        rcases hp_mem with rfl | rfl | rfl <;> unfold IsCyclic6 <;> fin_cases k <;> decide
      have hpar01p : cross3 (v k) (v p) = (‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 1))‖) • cross3 (v k) (v (k + 1)) := by
        rcases cross3_parallel_of_det3_zero (hnorm_pos k) hc01 hc0p hd_01p_zero with hpar' | hanti'
        · exact hpar'
        · exfalso
          have hge1 : 0 ≤ det3 (v k) (v p) (v (k + 5)) := hv.2.2.2.2.1 _ _ _ hcyc_0p5
          have heq' : det3 (v k) (v p) (v (k + 5)) =
              -(‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 1))‖) * det3 (v (k + 5)) (v k) (v (k + 1)) := by
            have hns : -(‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 1))‖) • cross3 (v k) (v (k + 1)) =
                (-(‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 1))‖)) • cross3 (v k) (v (k + 1)) := by
              ext i; simp [PiLp.smul_apply]
            conv_lhs => rw [det3_cyclic, det3_cyclic]; unfold det3; rw [hanti', hns, dot3_smul_right]
            rfl
          have hr : 0 < ‖cross3 (v k) (v p)‖ / ‖cross3 (v k) (v (k + 1))‖ := div_pos hc0p hc01
          nlinarith
      have hpi1 := (hcase_k1 p hp_mem hd_01p_zero).1
      rw [hμ_eq, hpar01p, dot3_smul_right, dot3_smul_right, cross3_anticomm (v (k + 1)) (v k)]
      have hobt := hobtuse_dot hpi1
      have hneg_dot : dot3 (cross3 (v (k + 5)) (v k)) (-(cross3 (v (k + 1)) (v k))) =
          -(dot3 (cross3 (v (k + 5)) (v k)) (cross3 (v (k + 1)) (v k))) := by
        unfold dot3; simp; ring
      rw [hneg_dot]
      have hpos_dot : 0 < -(dot3 (cross3 (v (k + 5)) (v k)) (cross3 (v (k + 1)) (v k))) := by linarith
      rw [norm_neg]; exact mul_pos hμ_pos (mul_pos (div_pos hc0p hc10) hpos_dot)

/-- **Move 3 (`Fin 6`)**:
If `v` minimizes `tau6` on `Poly6 d_min` with `tau6 v < 0.72`, all 9 diagonals are `> 3.01`,
`poly6Angle v k < π`, AND (`poly6Angle v (k+1) < π` OR `π / 2 < poly6Angle v k`),
then **`dist (v k) (v (k+1)) = 2`**! -/
theorem rodrigues_shrink_edge_eq_two6 {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    (h_mono : TaumMonoY5)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min)
    (hmin : ∀ w ∈ Poly6 d_min, tau6 v ≤ tau6 w)
    (hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)))
    (hdiag3 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 3)))
    (htau : tau6 v < 0.72)
    (k : Fin 6)
    (hk_lt : poly6Angle v k < Real.pi)
    (h_next_or_obtuse : poly6Angle v (k + 1) < Real.pi ∨ Real.pi / 2 < poly6Angle v k) :
    dist (v k) (v (k + 1)) = 2 := by
  by_contra hne
  have he_gt2 : 2 < dist (v k) (v (k + 1)) := lt_of_le_of_ne (hv.2.1 k).1 (Ne.symm hne)
  obtain ⟨hc1, _, _, hc5⟩ := poly6_cross3_step12 hd_lo hv k
  have hnorm_pos : ∀ i : Fin 6, 0 < ‖v i‖ := fun i => by linarith [(hv.1 i).1]
  have hu_ne : v (k + 5) ≠ 0 := norm_pos_iff.mp (hnorm_pos (k + 5))
  have hk_pos : 0 < poly6Angle v k := by
    rw [poly6Angle_eq_dihTri_adj hd_lo hv k]; unfold dihTri
    have h301 : 3.01 ≤ dist (v (k + 1)) (v (k + 5)) := by
      have h := (hdiag2 (k + 5)).le; rw [f6_52, dist_comm] at h; exact h
    have he5 : 2 ≤ dist (v k) (v (k + 5)) ∧ dist (v k) (v (k + 5)) ≤ 2.52 := by
      have h := hv.2.1 (k + 5); rw [f6_51, dist_comm] at h; exact h
    exact dihY_pos_of_diag_ge_301 (hv.1 k).1 (hv.1 k).2 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2
      (hv.1 (k + 5)).1 (hv.1 (k + 5)).2 h301 he5.1 he5.2 (hv.2.1 k).1 (hv.2.1 k).2
  have hdet_ear_pos : 0 < det3 (v (k + 5)) (v k) (v (k + 1)) := by
    rw [det3_cyclic]
    have h_eq := poly6Angle_eq_dihTri_adj hd_lo hv k
    rw [h_eq] at hk_pos hk_lt
    exact det3_pos_of_dihTri_lt_pi (hnorm_pos k) hc1 hc5
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift k 1 5 (by decide))) hk_pos hk_lt
  have hobtuse_dot : poly6Angle v (k + 1) = Real.pi →
      dot3 (cross3 (v (k + 5)) (v k)) (cross3 (v (k + 1)) (v k)) < 0 := by
    intro hpi1
    have hobt : Real.pi / 2 < poly6Angle v k := by
      rcases h_next_or_obtuse with hlt1 | hobt
      · linarith
      · exact hobt
    rw [poly6Angle_eq_dihTri_adj hd_lo hv k] at hobt
    have hcos_neg : Real.cos (dihTri (v k) (v (k + 1)) (v (k + 5))) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hobt (by linarith [poly6Angle_eq_dihTri_adj hd_lo hv k])
    have hc_eq := (cos_sin_dihTri (hnorm_pos k) hc1 hc5
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift k 1 5 (by decide)))).1
    rw [hc_eq] at hcos_neg
    have hdot_neg : dot3 (cross3 (v k) (v (k + 1))) (cross3 (v k) (v (k + 5))) < 0 := by
      have hden := mul_pos hc1 hc5
      have := (div_lt_iff₀ hden).mp hcos_neg; linarith
    rw [cross3_anticomm (v k) (v (k + 5)), cross3_anticomm (v k) (v (k + 1)), dot3_comm]
    have hneg2 : ∀ x y : V3, dot3 (-x) (-y) = dot3 x y := fun x y => by unfold dot3; simp
    rw [hneg2]; exact hdot_neg
  let v' : ℝ → Fin 6 → V3 := fun θ => Function.update v k (rodrigues (v (k + 5)) θ (v k))
  have hv'_cont : Continuous v' := by
    rw [continuous_pi_iff]; intro i
    by_cases hik : i = k
    · rw [hik]; simp only [v', Function.update_self]; exact continuous_rodrigues _ _
    · simp only [v', Function.update_of_ne hik]; exact continuous_const
  have hv'0 : v' 0 = v := by
    ext i; by_cases hik : i = k
    · rw [hik]; simp [v', rodrigues_zero]
    · simp [v', Function.update_of_ne hik]
  have hev_e_lt : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      dist (rodrigues (v (k + 5)) θ (v k)) (v (k + 1)) < dist (v k) (v (k + 1)) := by
    have hd := hasDerivAt_dist_sq_rodrigues hu_ne (v k) (v (k + 1))
    have hd_neg : -2 * (‖v (k + 5)‖⁻¹ * det3 (v (k + 5)) (v k) (v (k + 1))) < 0 := by
      have hinv : 0 < ‖v (k + 5)‖⁻¹ := inv_pos.mpr (hnorm_pos (k + 5))
      nlinarith
    have hev := eventually_lt_of_hasDerivAt_neg hd hd_neg
    filter_upwards [hev] with θ hθ
    rw [rodrigues_zero] at hθ
    nlinarith [dist_nonneg (x := rodrigues (v (k + 5)) θ (v k)) (y := v (k + 1)),
               dist_nonneg (x := v k) (y := v (k + 1))]
  have hev_e_gt2 : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      2 < dist (rodrigues (v (k + 5)) θ (v k)) (v (k + 1)) := by
    have hc : Continuous (fun θ => dist (rodrigues (v (k + 5)) θ (v k)) (v (k + 1))) :=
      (continuous_rodrigues _ _).dist continuous_const
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa [rodrigues_zero] using he_gt2))).filter_mono nhdsWithin_le_nhds
  have hev_diag2 : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 6, 3.01 < dist (v' θ i) (v' θ (i + 2)) := by
    rw [Filter.eventually_all]; intro i
    have hc : Continuous (fun θ => dist (v' θ i) (v' θ (i + 2))) :=
      ((continuous_apply i).comp hv'_cont).dist ((continuous_apply (i + 2)).comp hv'_cont)
    exact (hc.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [hv'0]; exact hdiag2 i))).filter_mono nhdsWithin_le_nhds
  have hev_diag3 : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 6, 3.01 < dist (v' θ i) (v' θ (i + 3)) := by
    rw [Filter.eventually_all]; intro i
    have hc : Continuous (fun θ => dist (v' θ i) (v' θ (i + 3))) :=
      ((continuous_apply i).comp hv'_cont).dist ((continuous_apply (i + 3)).comp hv'_cont)
    exact (hc.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [hv'0]; exact hdiag3 i))).filter_mono nhdsWithin_le_nhds
  have hev_ang : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 6, poly6Angle (v' θ) i < 2 * Real.pi := by
    rw [Filter.eventually_all]; intro i
    have hc : ContinuousAt (fun θ => poly6Angle (v' θ) i) 0 :=
      (hv'0 ▸ continuousAt_poly6Angle hd_lo hv i).comp (hv'_cont.continuousAt (x := (0 : ℝ)))
    exact (hc.eventually (gt_mem_nhds (by dsimp only; rw [hv'0]; linarith [hv.2.2.2.2.2 i, Real.pi_pos]))).filter_mono nhdsWithin_le_nhds
  have hev_det : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ p q : Fin 6, IsCyclic6 k p q → 0 ≤ det3 (rodrigues (v (k + 5)) θ (v k)) (v p) (v q) := by
    rw [Filter.eventually_all]; intro p
    rw [Filter.eventually_all]; intro q
    rw [Filter.eventually_all]; intro hkpq
    by_cases hpos : 0 < det3 (v k) (v p) (v q)
    · have hc : Continuous (fun θ => det3 (rodrigues (v (k + 5)) θ (v k)) (v p) (v q)) :=
        show Continuous ((fun x : V3 × V3 × V3 => det3 x.1 x.2.1 x.2.2) ∘
          fun θ => (rodrigues (v (k + 5)) θ (v k), v p, v q)) from
          continuous_det3.comp ((continuous_rodrigues _ _).prodMk continuous_const)
      have hpos0 : 0 < det3 (rodrigues (v (k + 5)) 0 (v k)) (v p) (v q) := by rwa [rodrigues_zero]
      have hev : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < det3 (rodrigues (v (k + 5)) θ (v k)) (v p) (v q) :=
        (hc.continuousAt.eventually (lt_mem_nhds hpos0)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev] with θ hθ; exact hθ.le
    · have hzero : det3 (v k) (v p) (v q) = 0 := le_antisymm (le_of_not_gt hpos) (hv.2.2.2.2.1 _ _ _ hkpq)
      have hderiv_pos : 0 < ‖v (k + 5)‖⁻¹ * dot3 (cross3 (v (k + 5)) (v k)) (cross3 (v p) (v q)) :=
        mul_pos (inv_pos.mpr (hnorm_pos (k + 5)))
          (rodrigues_det3_deriv_pos6 hd_lo hv hdiag2 htau k hk_lt hdet_ear_pos hobtuse_dot hkpq hzero)
      have hev := eventually_gt_of_hasDerivAt_pos (hasDerivAt_det3_rodrigues (v (k + 5)) (v k) (v p) (v q)) hderiv_pos
      filter_upwards [hev] with θ hθ
      rw [rodrigues_zero, hzero] at hθ
      exact hθ.le
  obtain ⟨θ, _hθ_pos, he_lt, he_gt2', htdiag2, htdiag3, htang, htdet⟩ :=
    exists_pos_of_eventually_nhdsWithin (hev_e_lt.and (hev_e_gt2.and (hev_diag2.and (hev_diag3.and (hev_ang.and hev_det)))))
  have hnorm' : ∀ i : Fin 6, 2 ≤ ‖v' θ i‖ ∧ ‖v' θ i‖ ≤ 2.52 := by
    intro i; by_cases hik : i = k
    · rw [hik]; simp only [v', Function.update_self, norm_rodrigues hu_ne]; exact hv.1 k
    · simp only [v', Function.update_of_ne hik]; exact hv.1 i
  have hedge' : ∀ i : Fin 6, 2 ≤ dist (v' θ i) (v' θ (i + 1)) ∧ dist (v' θ i) (v' θ (i + 1)) ≤ 2.52 := by
    intro i
    by_cases hi1 : i = k
    · rw [hi1]
      have hne1 : k + 1 ≠ k := (fin6_ne_add k (by decide : (1 : Fin 6) ≠ 0)).symm
      simp only [v', Function.update_self, Function.update_of_ne hne1]
      exact ⟨he_gt2'.le, le_trans he_lt.le (hv.2.1 k).2⟩
    · by_cases hi5 : i = k + 5
      · rw [hi5, f6_51]
        have hne5 : k + 5 ≠ k := (fin6_ne_add k (by decide : (5 : Fin 6) ≠ 0)).symm
        simp only [v', Function.update_self, Function.update_of_ne hne5, dist_rodrigues_axis hu_ne]
        have h := hv.2.1 (k + 5); rwa [f6_51] at h
      · have hi1' : i + 1 ≠ k := f6_succ_ne i k hi5
        simp only [v', Function.update_of_ne hi1, Function.update_of_ne hi1']; exact hv.2.1 i
  have hdiag2' : ∀ i : Fin 6, d_min ≤ dist (v' θ i) (v' θ (i + 2)) :=
    fun i => le_trans hd_hi (htdiag2 i).le
  have hdiag3' : ∀ i : Fin 6, d_min ≤ dist (v' θ i) (v' θ (i + 3)) :=
    fun i => le_trans hd_hi (htdiag3 i).le
  have hdet' : ∀ a b c : Fin 6, IsCyclic6 a b c → 0 ≤ det3 (v' θ a) (v' θ b) (v' θ c) := by
    intro a b c hcyc
    have hdist_abc := f6_cyc_ne a b c hcyc
    by_cases ha : a = k
    · rw [ha]
      simp only [v', Function.update_self, Function.update_of_ne (ha ▸ hdist_abc.1.symm),
                 Function.update_of_ne (ha ▸ hdist_abc.2.2)]
      exact htdet b c (ha ▸ hcyc)
    · by_cases hb : b = k
      · rw [hb]
        simp only [v', Function.update_self, Function.update_of_ne ha,
                   Function.update_of_ne (hb ▸ hdist_abc.2.1.symm)]
        rw [det3_cyclic]; exact htdet c a (f6_cyc_rot _ _ _ (hb ▸ hcyc))
      · by_cases hc : c = k
        · rw [hc]
          simp only [v', Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]
          rw [det3_cyclic, det3_cyclic]; exact htdet a b (f6_cyc_rot _ _ _ (f6_cyc_rot _ _ _ (hc ▸ hcyc)))
        · simp only [v', Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc]
          exact hv.2.2.2.2.1 a b c hcyc
  have hmem : v' θ ∈ Poly6 d_min := by
    refine ⟨hnorm', hedge', hdiag2', hdiag3', hdet', fun i => ?_⟩
    obtain ⟨h1, h2, h4, h5⟩ := cross3_pos_step12_6 hd_lo hnorm' hedge' hdiag2' i
    exact angle_sum3_le_pi_of_lt_two_pi (by linarith [(hnorm' i).1]) h1 h2 h4 h5
      (hdet' _ _ _ (isCyclic6_shift i 1 2 (by decide)))
      (hdet' _ _ _ (isCyclic6_shift i 2 4 (by decide)))
      (hdet' _ _ _ (isCyclic6_shift i 4 5 (by decide)))
      (hdet' _ _ _ (isCyclic6_shift i 1 5 (by decide)))
      (htang i)
  have htau_lt : tau6 (v' θ) < tau6 v := by
    rw [tau6_eq_ear_add_rest hd_lo hmem k, tau6_eq_ear_add_rest hd_lo hv k]
    have hne1 : k + 1 ≠ k := (fin6_ne_add k (by decide : (1 : Fin 6) ≠ 0)).symm
    have hne2 : k + 2 ≠ k := (fin6_ne_add k (by decide : (2 : Fin 6) ≠ 0)).symm
    have hne3 : k + 3 ≠ k := (fin6_ne_add k (by decide : (3 : Fin 6) ≠ 0)).symm
    have hne4 : k + 4 ≠ k := (fin6_ne_add k (by decide : (4 : Fin 6) ≠ 0)).symm
    have hne5 : k + 5 ≠ k := (fin6_ne_add k (by decide : (5 : Fin 6) ≠ 0)).symm
    simp only [v', Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2,
               Function.update_of_ne hne3, Function.update_of_ne hne4, Function.update_of_ne hne5]
    have htau_swap : ∀ a b c : V3, tauTri a b c = tauTri a c b := by
      intro a b c
      rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum, dihTri_sym a b c, dihTri_sym b c a, dihTri_sym c a b]
      ring
    suffices hlt : tauTri (rodrigues (v (k + 5)) θ (v k)) (v (k + 5)) (v (k + 1)) <
        tauTri (v k) (v (k + 5)) (v (k + 1)) by
      rw [htau_swap (rodrigues _ _ _), htau_swap (v k)]; linarith
    unfold tauTri
    rw [norm_rodrigues hu_ne, dist_comm (rodrigues (v (k + 5)) θ (v k)) (v (k + 5)),
        dist_rodrigues_axis hu_ne, dist_comm (v (k + 5)) (v k)]
    have h301 : 3.01 ≤ dist (v (k + 5)) (v (k + 1)) := by
      have h := (hdiag2 (k + 5)).le; rwa [f6_52] at h
    have he5 : 2 ≤ dist (v k) (v (k + 5)) ∧ dist (v k) (v (k + 5)) ≤ 2.52 := by
      have h := hv.2.1 (k + 5); rw [f6_51, dist_comm] at h; exact h
    have hdel1 : 0 ≤ deltaY ‖v k‖ ‖v (k + 5)‖ ‖v (k + 1)‖ (dist (v (k + 5)) (v (k + 1)))
        (dist (rodrigues (v (k + 5)) θ (v k)) (v (k + 1))) (dist (v k) (v (k + 5))) := by
      unfold deltaY
      have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
      simp only [hsq]
      rw [← norm_rodrigues hu_ne θ (v k), dist_comm (v k) (v (k + 5)),
          ← dist_rodrigues_axis hu_ne θ (v k), dist_comm (v (k + 5)) (rodrigues (v (k + 5)) θ (v k)),
          ← four_det3_sq_eq_deltaX]
      positivity
    have hdel2 : 0 ≤ deltaY ‖v k‖ ‖v (k + 5)‖ ‖v (k + 1)‖ (dist (v (k + 5)) (v (k + 1)))
        (dist (v k) (v (k + 1))) (dist (v k) (v (k + 5))) := by
      unfold deltaY
      have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
      simp only [hsq, ← four_det3_sq_eq_deltaX]
      positivity
    exact h_mono ‖v k‖ ‖v (k + 5)‖ ‖v (k + 1)‖ (dist (v (k + 5)) (v (k + 1)))
      (dist (v k) (v (k + 1))) (dist (rodrigues (v (k + 5)) θ (v k)) (v (k + 1)))
      (dist (v k) (v (k + 5)))
      (hv.1 k).1 (hv.1 k).2 (hv.1 (k + 5)).1 (hv.1 (k + 5)).2 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2
      h301 he_gt2'.le he_lt (by linarith [(hv.2.1 k).2]) he5.1 (by linarith [he5.2])
      (Or.inl (hv.2.1 k).2) hdel1 hdel2
  linarith [hmin (v' θ) hmem]

/-! ## 5. MASTER VARIATIONAL DICHOTOMY THEOREM (`poly6_lexMin_dichotomy`) -/

/-- **MASTER VARIATIONAL REDUCTION FOR `Fin 6 → V3`**:
Any lexicographic minimizer `v` of `(tau6, bbIndex6)` on `Poly6 d_min` (`2 ≤ d_min ≤ 3.01`)
with `tau6 v < 0.72` satisfies:
- **EITHER** some short diagonal `dist (v i) (v (i + 2)) ≤ 3.01` (ear + prolonged 5-gon!),
- **OR** some main diagonal `dist (v i) (v (i + 3)) ≤ 3.01` (two 4-gons!),
- **OR** ALL 6 perimeter edges equal `2` AND all 9 diagonals are `> 3.01` (`6T1`)! -/
theorem poly6_lexMin_dichotomy {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    (h_mono : TaumMonoY5)
    {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min)
    (hmin : ∀ w ∈ Poly6 d_min, tau6 v ≤ tau6 w)
    (hlex : ∀ w ∈ Poly6 d_min, tau6 w = tau6 v → bbIndex6 v ≤ bbIndex6 w)
    (htau : tau6 v < 0.72) :
    (∃ i : Fin 6, dist (v i) (v (i + 2)) ≤ 3.01) ∨
    (∃ i : Fin 6, dist (v i) (v (i + 3)) ≤ 3.01) ∨
    (∀ i : Fin 6, dist (v i) (v (i + 1)) = 2 ∧ 3.01 < dist (v i) (v (i + 2)) ∧ 3.01 < dist (v i) (v (i + 3))) := by
  by_cases hex_d2 : ∃ i : Fin 6, dist (v i) (v (i + 2)) ≤ 3.01
  · exact Or.inl hex_d2
  · by_cases hex_d3 : ∃ i : Fin 6, dist (v i) (v (i + 3)) ≤ 3.01
    · exact Or.inr (Or.inl hex_d3)
    · right; right
      have hdiag2 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)) :=
        fun i => lt_of_not_ge (fun h => hex_d2 ⟨i, h⟩)
      have hdiag3 : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 3)) :=
        fun i => lt_of_not_ge (fun h => hex_d3 ⟨i, h⟩)
      -- Step 1 (`JCYFMRP`): at least one perimeter edge equals 2!
      have hex_eq2 : ∃ i : Fin 6, dist (v i) (v (i + 1)) = 2 := by
        by_contra hnone
        have hall_gt : ∀ i : Fin 6, 2 < dist (v i) (v (i + 1)) :=
          fun i => lt_of_le_of_ne (hv.2.1 i).1 (fun h => hnone ⟨i, h.symm⟩)
        have hall_norm2 : ∀ i : Fin 6, ‖v i‖ = 2 := fun i =>
          norm_eq_two_of_both_edges_gt_two6 hd_lo hd_hi hv hmin hdiag2 hdiag3 i (hall_gt i)
            (by have h := hall_gt (i + 5); rwa [f6_51] at h)
        obtain ⟨k, hk_lt⟩ := exists_angle_lt_pi6 hd_lo hv htau
        have hk_obt : Real.pi / 2 < poly6Angle v k := by
          rw [poly6Angle_eq_dihTri_adj hd_lo hv k]; unfold dihTri
          have h301 : 3.01 ≤ dist (v (k + 1)) (v (k + 5)) := by
            have h := (hdiag2 (k + 5)).le; rw [f6_52, dist_comm] at h; exact h
          have he5 : 2 ≤ dist (v k) (v (k + 5)) ∧ dist (v k) (v (k + 5)) ≤ 2.52 := by
            have h := hv.2.1 (k + 5); rw [f6_51, dist_comm] at h; exact h
          exact dihY_gt_pi_div_two_of_deltaX4_neg
            (deltaX4_neg_of_y2_y3_eq2 (hv.1 k).1 (hv.1 k).2 (hall_norm2 (k + 1)) (hall_norm2 (k + 5))
              h301 he5.1 he5.2 (hv.2.1 k).1 (hv.2.1 k).2)
        have heq := rodrigues_shrink_edge_eq_two6 hd_lo hd_hi h_mono hv hmin hdiag2 hdiag3 htau k hk_lt (Or.inr hk_obt)
        linarith [hall_gt k]
      -- Step 2 (`JLXFDMJ`): ALL 6 perimeter edges equal 2!
      have hall_eq2 : ∀ i : Fin 6, dist (v i) (v (i + 1)) = 2 := by
        have hprop : ∀ m : Fin 6, dist (v (m + 5)) (v m) = 2 → dist (v m) (v (m + 1)) = 2 := by
          intro m hm5
          by_contra hne1
          have hm1_gt : 2 < dist (v m) (v (m + 1)) := lt_of_le_of_ne (hv.2.1 m).1 (Ne.symm hne1)
          have hm_lt : poly6Angle v m < Real.pi := by
            apply lt_of_le_of_ne (hv.2.2.2.2.2 m)
            intro hflat
            exact hne1 ((flat_vertex_edges_eq_or_gt6 hd_lo hd_hi hv hlex hdiag2 hdiag3 m hflat).mp hm5)
          by_cases hm1_flat : poly6Angle v (m + 1) = Real.pi
          · have hm1_next_gt : 2 < dist (v (m + 1)) (v (m + 1 + 1)) := by
              apply lt_of_le_of_ne (hv.2.1 (m + 1)).1
              intro heq
              have := (flat_vertex_edges_eq_or_gt6 hd_lo hd_hi hv hlex hdiag2 hdiag3 (m + 1) hm1_flat).mpr heq.symm
              rw [f6_15] at this; exact hne1 this
            have hnorm_m1 : ‖v (m + 1)‖ = 2 :=
              norm_eq_two_of_both_edges_gt_two6 hd_lo hd_hi hv hmin hdiag2 hdiag3 (m + 1) hm1_next_gt
                (by rw [f6_15]; exact hm1_gt)
            have hm_obt : Real.pi / 2 < poly6Angle v m := by
              rw [poly6Angle_eq_dihTri_adj hd_lo hv m]; unfold dihTri
              have h301 : 3.01 ≤ dist (v (m + 1)) (v (m + 5)) := by
                have h := (hdiag2 (m + 5)).le; rw [f6_52, dist_comm] at h; exact h
              exact dihY_gt_pi_div_two_of_deltaX4_neg
                (deltaX4_neg_of_y2_y5_eq2 (hv.1 m).1 (hv.1 m).2 hnorm_m1 (hv.1 (m + 5)).1 (hv.1 (m + 5)).2
                  h301 (by rw [dist_comm]; exact hm5) (hv.2.1 m).1 (hv.2.1 m).2)
            exact hne1 (rodrigues_shrink_edge_eq_two6 hd_lo hd_hi h_mono hv hmin hdiag2 hdiag3 htau m hm_lt (Or.inr hm_obt))
          · have hm1_lt : poly6Angle v (m + 1) < Real.pi := lt_of_le_of_ne (hv.2.2.2.2.2 (m + 1)) hm1_flat
            exact hne1 (rodrigues_shrink_edge_eq_two6 hd_lo hd_hi h_mono hv hmin hdiag2 hdiag3 htau m hm_lt (Or.inl hm1_lt))
        have hstep : ∀ i : Fin 6, dist (v i) (v (i + 1)) = 2 → dist (v (i + 1)) (v (i + 1 + 1)) = 2 := by
          intro i hi; exact hprop (i + 1) (by rw [f6_15]; exact hi)
        obtain ⟨j, hj⟩ := hex_eq2
        have h1 : dist (v (j + 1)) (v (j + 2)) = 2 := by have h := hstep j hj; rwa [f6_11] at h
        have h2 : dist (v (j + 2)) (v (j + 3)) = 2 := by
          have := hstep (j + 1) (by rw [f6_11]; exact h1); rwa [f6_11, f6_21] at this
        have h3 : dist (v (j + 3)) (v (j + 4)) = 2 := by
          have := hstep (j + 2) (by rw [f6_21]; exact h2); rwa [f6_21, f6_31] at this
        have h4 : dist (v (j + 4)) (v (j + 5)) = 2 := by
          have := hstep (j + 3) (by rw [f6_31]; exact h3); rwa [f6_31, f6_41] at this
        have h5 : dist (v (j + 5)) (v j) = 2 := by
          have := hstep (j + 4) (by rw [f6_41]; exact h4); rwa [f6_41, f6_51] at this
        intro i
        rcases f6_exhaustive i j with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hj
        · rw [f6_11]; exact h1
        · rw [f6_21]; exact h2
        · rw [f6_31]; exact h3
        · rw [f6_41]; exact h4
        · rw [f6_51]; exact h5
      exact fun i => ⟨hall_eq2 i, hdiag2 i, hdiag3 i⟩

end Kepler.Text.Local.PentHexDirect
