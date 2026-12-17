/-
  Kepler.Text.LP.GeoCore.LpModelSatXYapexLemma — stage S2b of the
  `yapex_sup_flat` upstream chain (lane `hlp-modelsatx-yapex-ivt-w1`,
  2026-12-10; pure addition).

  Ports HOL `Lp_details.LEMMA_8673686234` (`lp_details.hl:864-1050`), the
  nonlinear core consumed by `yapex_sup_flat_fan`
  (`lp_ineqs_proofs2-compiled.hl:507`).

  ## Structure (same as HOL)

  * `WLOG_8673686234` (`lp_details.hl:818`) is applied through
    `REAL_WLOG_DS_LEMMA_p11` and reduces to the case
    `y3 ≤ y2 ∧ y5 ≤ y2 ∧ y6 ≤ y2`;
  * case `y2 ≤ 2.07` uses database conjunct `8673686234 a` (hypothesis `h2`);
  * case `2.07 < y2`, `y4 ≤ 3` uses `8673686234 c` (hypothesis `h4`);
  * case `2.07 < y2`, `3 < y4` is the **ups branch**: construct `y4' ≥ y4` with
    `delta_y = 0` (`delta_y_root_exists_p11`), run `IVT_delta_y_full_p11` with
    the box `(3, y4') × (2.07, y2) × (2, y6) × (1, y5) × (2, y3)`, and
      - a root in the four-box contradicts nothing but *does* satisfy the
        guards of `8673686234 c` at `(3, y2', y3', y1, y5', y6')` with
        `delta_y = 0`, which gives the perimeter bound directly;
      - a root at `y1' > 3` with `delta_y y1' 2.07 2 y1 2 2 = 0` is
        impossible: `-delta_x (9+u) (2.07²) 4 (8+v) 4 4` is a polynomial with
        strictly positive constant term and nonnegative coefficients in
        `u = y1'² - 9 ≥ 0`, `v = y1² - 8 ≥ 0`
        (`51.81187204 + 77.7208u + 8u² + 78.4359v + 17.7151uv + u²v + 9v² + uv²`).

  The database conjunct `8673686234 b` (`h3`, `y4 ∈ [3,3]`) is carried for
  statement fidelity; the HOL proof text's case split above does not consume
  it either (the `y4 ≤ 3` side is `c`, the `y4 > 3` side is the IVT branch).

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpModelSatXYapexDfull

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.ModelX.YapexIvt

open Kepler.Text

/-! ## §1 `ineq_p11` as "some bound is violated, or the conclusion" -/

/-- `ineq_p11` is the disjunction "some entry's bound is violated, or `u`". -/
theorem ineq_p11_iff_exists_p11 (l : List (ℝ × ℝ × ℝ)) (u : Prop) :
    ineq_p11 l u ↔ (∃ e ∈ l, (e.2.1 < e.1 ∨ e.2.2 < e.2.1)) ∨ u := by
  induction l with
  | nil => simp [ineq_p11]
  | cons e t ih =>
    obtain ⟨p, x, q⟩ := e
    simp only [ineq_p11, ih, List.mem_cons, exists_eq_or_imp]
    simp only [or_assoc, or_left_comm, or_comm]

/-- Discharge the six box guards of an `ineq_p11` over six entries. -/
theorem ineq_p11_six_p11 {p1 x1 q1 p2 x2 q2 p3 x3 q3 p4 x4 q4 p5 x5 q5 p6 x6 q6 : ℝ}
    {u : Prop}
    (h : ineq_p11 [(p1, x1, q1), (p2, x2, q2), (p3, x3, q3), (p4, x4, q4),
      (p5, x5, q5), (p6, x6, q6)] u)
    (g1 : p1 ≤ x1) (g1' : x1 ≤ q1) (g2 : p2 ≤ x2) (g2' : x2 ≤ q2)
    (g3 : p3 ≤ x3) (g3' : x3 ≤ q3) (g4 : p4 ≤ x4) (g4' : x4 ≤ q4)
    (g5 : p5 ≤ x5) (g5' : x5 ≤ q5) (g6 : p6 ≤ x6) (g6' : x6 ≤ q6) : u := by
  rw [ineq_p11_iff_exists_p11] at h
  rcases h with ⟨e, he, hv⟩ | hu
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      (exfalso
       rcases hv with hv | hv
       · linarith [g1, g1', g2, g2', g3, g3', g4, g4', g5, g5', g6, g6']
       · linarith [g1, g1', g2, g2', g3, g3', g4, g4', g5, g5', g6, g6'])
  · exact hu

/-! ## §2 Small symmetry / positivity kit -/

/-- `delta_y` symmetry `(1 4)(3 6)` (`g4d_deltaY_p426153`). -/
theorem deltaY_sym_14_36_p11 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y4 y2 y6 y1 y5 y3 = deltaY y1 y2 y3 y4 y5 y6 := by
  simp only [deltaY, deltaX]; ring

/-- `ups_x` at squared lengths is Heron's product; positive whenever the
three lengths are in `[2, 4)` (`Merge_ineq.UPS_X_POS`). -/
theorem upsX_sq_pos_p11 {a b c : ℝ}
    (ha : 2 ≤ a) (ha' : a < 4) (hb : 2 ≤ b) (hb' : b < 4)
    (hc : 2 ≤ c) (hc' : c < 4) : 0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c)
      = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
    simp only [upsX]; ring
  rw [hfac]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < -a + b + c := by linarith
  have h3 : 0 < a - b + c := by linarith
  have h4 : 0 < a + b - c := by linarith
  exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4

/-! ## §3 `LEMMA_8673686234` (`lp_details.hl:864`) -/

/-- HOL `Lp_details.LEMMA_8673686234` (`lp_details.hl:864-920`).

Antecedent = the four database conjuncts (`6170936724`, `8673686234 a/b/c`);
conclusion = the `yapex_sup_flat_fan` nonlinear core. -/
theorem LEMMA_8673686234_p11
    (h1 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
      [(3, y1, 3), (2, y2, 2.52), (2, y3, 2.52), (Real.sqrt 8, y4, 4 * h0),
        (2, y5, 2.52), (2, y6, 2.52)]
      (yOfX deltaX1f_p11 y1 y2 y3 y4 y5 y6 < 0))
    (h2 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
      [(Real.sqrt 8, y1, 3), (2, y2, 2.07), (2, y3, 2.07), (Real.sqrt 8, y4, 4 * h0),
        (2, y5, 2.07), (2, y6, 2.07)]
      (y2 + y3 + y5 + y6 - 7.99 - 0.00385 * deltaY y1 y2 y3 y4 y5 y6
        > 2.75 * ((y1 + y4) / 2 - Real.sqrt 8)))
    (h3 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
      [(Real.sqrt 8, y1, 3), (2.07, y2, 2 * h0), (2, y3, 2 * h0),
        (3, y4, 3), (2, y5, 2 * h0), (2, y6, 2 * h0)]
      (y2 + y3 + y5 + y6 - 7.99 > 2.75 * (y1 - Real.sqrt 8) ∨
        deltaY y1 y2 y3 y4 y5 y6 < 0))
    (h4 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
      [(Real.sqrt 8, y1, 3), (2.07, y2, 2 * h0), (2, y3, 2 * h0),
        (Real.sqrt 8, y4, 3), (2, y5, 2 * h0), (2, y6, 2 * h0)]
      (y2 + y3 + y5 + y6 - 7.99 > 2.75 * ((y1 + y4) / 2 - Real.sqrt 8) ∨
        y2 + y3 + y5 + y6 - 7.99 - 0.00385 * deltaY y1 y2 y3 y4 y5 y6
          > 2.75 * ((y1 + y4) / 2 - Real.sqrt 8) ∨
        deltaY y1 y2 y3 y4 y5 y6 < 0)) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
      [(Real.sqrt 8, y1, 3), (2, y2, 2 * h0), (2, y3, 2 * h0),
        (Real.sqrt 8, y4, 4 * h0), (2, y5, 2 * h0), (2, y6, 2 * h0)]
      (y2 + y3 + y5 + y6 - 7.99 > 2.75 * (y1 - Real.sqrt 8) ∨
        deltaY y1 y2 y3 y4 y5 y6 < 0 ∨ y4 < y1) := by
  · -- WLOG reduction (`lp_details.hl:925`)
    refine REAL_WLOG_DS_LEMMA_p11
      (P := fun y1 y2 y3 y4 y5 y6 => ineq_p11
        [(Real.sqrt 8, y1, 3), (2, y2, 2 * h0), (2, y3, 2 * h0),
          (Real.sqrt 8, y4, 4 * h0), (2, y5, 2 * h0), (2, y6, 2 * h0)]
        (y2 + y3 + y5 + y6 - 7.99 > 2.75 * (y1 - Real.sqrt 8) ∨
          deltaY y1 y2 y3 y4 y5 y6 < 0 ∨ y4 < y1)) ?_ ?_ ?_
    ·
      intro y1 y2 y3 y4 y5 y6
      have e : deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by
        simp only [deltaY, deltaX]; ring
      simp only [ineq_p11]
      rw [e]
      ring_nf
      simp only [or_assoc, or_left_comm, or_comm]
    ·
      intro y1 y2 y3 y4 y5 y6
      have e : deltaY y1 y5 y6 y4 y2 y3 = deltaY y1 y2 y3 y4 y5 y6 := by
        simp only [deltaY, deltaX]; ring
      simp only [ineq_p11]
      rw [e]
      ring_nf
      simp only [or_assoc, or_left_comm, or_comm]
    intro y1 y2 y3 y4 y5 y6 h32 h52 h62
    -- unpack the twelve box bounds of the goal
    rw [ineq_p11_iff_exists_p11]
    by_cases hv : ∃ e ∈ ([(Real.sqrt 8, y1, 3), (2, y2, 2 * h0), (2, y3, 2 * h0),
        (Real.sqrt 8, y4, 4 * h0), (2, y5, 2 * h0), (2, y6, 2 * h0)] :
        List (ℝ × ℝ × ℝ)), (e.2.1 < e.1 ∨ e.2.2 < e.2.1)
    · exact Or.inl hv
    push_neg at hv
    right
    -- normalized box facts
    have h1lo : Real.sqrt 8 ≤ y1 := hv (Real.sqrt 8, y1, 3) (by simp) |>.1
    have h1hi : y1 ≤ 3 := hv (Real.sqrt 8, y1, 3) (by simp) |>.2
    have h2lo : (2:ℝ) ≤ y2 := hv (2, y2, 2 * h0) (by simp) |>.1
    have h2hi0 : y2 ≤ 2 * h0 := hv (2, y2, 2 * h0) (by simp) |>.2
    have h3lo : (2:ℝ) ≤ y3 := hv (2, y3, 2 * h0) (by simp) |>.1
    have h3hi0 : y3 ≤ 2 * h0 := hv (2, y3, 2 * h0) (by simp) |>.2
    have h4lo : Real.sqrt 8 ≤ y4 := hv (Real.sqrt 8, y4, 4 * h0) (by simp) |>.1
    have h4hi : y4 ≤ 4 * h0 := hv (Real.sqrt 8, y4, 4 * h0) (by simp) |>.2
    have h5lo : (2:ℝ) ≤ y5 := hv (2, y5, 2 * h0) (by simp) |>.1
    have h5hi0 : y5 ≤ 2 * h0 := hv (2, y5, 2 * h0) (by simp) |>.2
    have h6lo : (2:ℝ) ≤ y6 := hv (2, y6, 2 * h0) (by simp) |>.1
    have h6hi0 : y6 ≤ 2 * h0 := hv (2, y6, 2 * h0) (by simp) |>.2
    -- numeric constant `2 * h0 = 2.52`
    have h2h0 : 2 * h0 = 2.52 := by norm_num [h0]
    have h2hi : y2 ≤ 2.52 := by rw [← h2h0]; exact h2hi0
    have h3hi : y3 ≤ 2.52 := by rw [← h2h0]; exact h3hi0
    have h5hi : y5 ≤ 2.52 := by rw [← h2h0]; exact h5hi0
    have h6hi : y6 ≤ 2.52 := by rw [← h2h0]; exact h6hi0
    -- the sqrt8 facts
    have hsq8pos : (0:ℝ) < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
    have hsq8ge2 : (2:ℝ) ≤ Real.sqrt 8 := by
      rw [show (2:ℝ) = Real.sqrt 4 from by norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsq8sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have hsq8le3 : Real.sqrt 8 ≤ 3 := by
      rw [show (3:ℝ) = Real.sqrt 9 from by norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    -- case analysis
    by_cases hd : deltaY y1 y2 y3 y4 y5 y6 < 0
    · exact Or.inr (Or.inl hd)
    push_neg at hd
    by_cases h41 : y4 < y1
    · exact Or.inr (Or.inr h41)
    push_neg at h41
    by_cases hy2 : y2 ≤ 2.07
    · -- ===== case a: `8673686234 a` =====
      have key := ineq_p11_six_p11 (h2 y1 y2 y3 y4 y5 y6)
        h1lo h1hi h2lo hy2 h3lo (by linarith) h4lo h4hi
        h5lo (by linarith) h6lo (by linarith)
      have hlow : 2.75 * (y1 - Real.sqrt 8) ≤ 2.75 * ((y1 + y4) / 2 - Real.sqrt 8) := by
        nlinarith [h41]
      have hdd : (0:ℝ) ≤ 0.00385 * deltaY y1 y2 y3 y4 y5 y6 :=
        mul_nonneg (by norm_num) hd
      left
      nlinarith [key, hlow, hdd]
    push_neg at hy2
    by_cases hy4 : y4 ≤ 3
    · -- ===== case c: `8673686234 c` =====
      have key := ineq_p11_six_p11 (h4 y1 y2 y3 y4 y5 y6)
        h1lo h1hi (by linarith) h2hi0 h3lo h3hi0 h4lo hy4 h5lo h5hi0 h6lo h6hi0
      have hlow : 2.75 * (y1 - Real.sqrt 8) ≤ 2.75 * ((y1 + y4) / 2 - Real.sqrt 8) := by
        nlinarith [h41]
      have hdd : (0:ℝ) ≤ 0.00385 * deltaY y1 y2 y3 y4 y5 y6 :=
        mul_nonneg (by norm_num) hd
      rcases key with hk | hk | hk
      · left; nlinarith [hk, hlow]
      · left; nlinarith [hk, hlow, hdd]
      · exact absurd hk (not_lt.mpr hd)
    push_neg at hy4
    -- ===== ups branch: `3 < y4` =====
    -- construct `y4' ≥ y4` with `deltaY y1 y2 y3 y4' y5 y6 = 0`
    obtain ⟨y4', hy4'ge, hy4'root⟩ := delta_y_root_exists_p11
      (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6)
      hd (by linarith) (by linarith)
    have hrootSym : deltaY y4' y2 y6 y1 y5 y3 = 0 := by
      rw [deltaY_sym_14_36_p11]; exact hy4'root
    have hups23 : ∀ q2 q3 : ℝ, 2.07 ≤ q2 → q2 ≤ y2 → 2 ≤ q3 → q3 ≤ y6 →
        0 < upsX (q2 * q2) (q3 * q3) (y1 * y1) := by
      intro q2 q3 k2 k2' k3 k3'
      exact upsX_sq_pos_p11 (by linarith) (by linarith [h2hi])
        k3 (by linarith [h6hi]) (by linarith [hsq8ge2]) (by linarith [h1hi])
    have hups56 : ∀ q5 q6 : ℝ, 2 ≤ q5 → q5 ≤ y5 → 2 ≤ q6 → q6 ≤ y3 →
        0 < upsX (y1 * y1) (q5 * q5) (q6 * q6) := by
      intro q5 q6 k5 k5' k6 k6'
      exact upsX_sq_pos_p11 (by linarith [hsq8ge2]) (by linarith [h1hi])
        k5 (by linarith [h5hi]) k6 (by linarith [h3hi])
    have hmono : ∀ q2 q3 q5 q6 : ℝ, 2.07 ≤ q2 → q2 ≤ y2 → 2 ≤ q3 → q3 ≤ y6 →
        2 ≤ q5 → q5 ≤ y5 → 2 ≤ q6 → q6 ≤ y3 →
        yOfX deltaX1f_p11 3 q2 q3 y1 q5 q6 < 0 := by
      intro q2 q3 q5 q6 k2 k2' k3 k3' k5 k5' k6 k6'
      exact ineq_p11_six_p11 (h1 3 q2 q3 y1 q5 q6)
        (le_refl 3) (by norm_num) (by linarith [k2]) (by linarith [h2hi])
        k3 (by linarith [h6hi])
        h1lo (by linarith [h1hi]) k5 (by linarith [h5hi]) k6 (by linarith [h3hi])
    rcases IVT_delta_y_full_p11
      (y1m := 3) (y1M := y4') (y2m := 2.07) (y2M := y2) (y3m := 2) (y3M := y6)
      (y4 := y1) (y5m := 2) (y5M := y5) (y6m := 2) (y6M := y3)
      (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      hups23 hups56 (by linarith) hy2.le h6lo h5lo h3lo
      hrootSym hmono with
      ⟨q2, q3, q5, q6, k2a, k2b, k3a, k3b, k5a, k5b, k6a, k6b, kroot⟩ |
      ⟨y1', hy1'gt, hy1'root⟩
    · -- root in the four-box: `8673686234 c` at `(3, q2, q3, y1, q5, q6)`
      have key := ineq_p11_six_p11 (h4 3 q2 q3 y1 q5 q6)
        hsq8le3 (by norm_num) k2a (by linarith [h2hi0]) k3a (by linarith [h6hi0])
        h1lo h1hi k5a (by linarith [h5hi0]) k6a (by linarith [h6hi0])
      have hS : q2 + q3 + q5 + q6 ≤ y2 + y3 + y5 + y6 := by linarith
      have hlow : 2.75 * (y1 - Real.sqrt 8) ≤ 2.75 * ((3 + y1) / 2 - Real.sqrt 8) := by
        nlinarith [h1hi]
      have hz : deltaY 3 q2 q3 y1 q5 q6 = 0 := kroot
      rcases key with hk | hk | hk
      · left; nlinarith [hk, hS, hlow]
      · left
        rw [hz] at hk
        nlinarith [hk, hS, hlow]
      · rw [hz] at hk
        exact absurd hk (lt_irrefl (0:ℝ))
    · -- root at `y1' > 3`: the polynomial obstruction
      exfalso
      have hy1'3 : (3:ℝ) < y1' := hy1'gt
      have hzero : deltaX (y1' * y1') (2.07 * 2.07) (2 * 2) (y1 * y1) (2 * 2) (2 * 2) = 0 :=
        hy1'root
      set u : ℝ := y1' * y1' - 9 with hu
      set v : ℝ := y1 * y1 - 8 with hv
      have hu1 : y1' * y1' = 9 + u := by rw [hu]; ring
      have hv1 : y1 * y1 = 8 + v := by rw [hv]; ring
      rw [hu1, hv1] at hzero
      have hu0 : 0 ≤ u := by
        rw [hu]
        nlinarith [hy1'3]
      have hv0 : 0 ≤ v := by
        rw [hv]
        nlinarith [hsq8sq]
      have hid : deltaX (9 + u) (2.07 * 2.07) (2 * 2) (8 + v) (2 * 2) (2 * 2)
          = -(51.81187204 + 77.7208 * u + 8 * u ^ 2 + 78.4359 * v
              + 17.7151 * u * v + u ^ 2 * v + 9 * v ^ 2 + u * v ^ 2) := by
        simp only [deltaX]; ring
      rw [hid] at hzero
      nlinarith [hu0, hv0, sq_nonneg u, sq_nonneg v, mul_nonneg hu0 hv0,
        mul_nonneg (mul_nonneg hu0 hu0) hv0, mul_nonneg hu0 (mul_nonneg hv0 hv0)]

/-! ## §4 S3 interface: the plain-inequality form consumed by the fan layer -/

/-- **`yapex_sup_flat_fan` numeric core, plain form** (S3 interface).

This is `LEMMA_8673686234_p11` with the `ineq` guard unrolled: given the
twelve box bounds, `delta_y ≥ 0` and the short-diagonal ordering `y1 ≤ y4`,
the four database conjuncts yield

`2.75 (y1 − √8) ≤ y2 + y3 + y5 + y6 − 7.99`.

The fan layer instantiates `(y1, y2, y3, y4, y5, y6) ↦
(y4_fan d, y5_fan d2, y6_fan d, ye_fan (FST d, FST d2), y5_fan d, y6_fan d2)`
(`lp_ineqs_proofs2-compiled.hl:507-521`); the remaining inputs there are the
geometric guard (`YapexFanGuard`: the bounds plus
`delta_y ≥ 0` from `Collect_geom.DELTA_POS_4POINTS`, i.e.
`g482w3_deltaY_pos` in `LocalAuto21`) and the four database bank statements. -/
theorem yapex_8673686234_plain_p11
    (h1 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
      [(3, y1, 3), (2, y2, 2.52), (2, y3, 2.52), (Real.sqrt 8, y4, 4 * h0),
        (2, y5, 2.52), (2, y6, 2.52)]
      (yOfX deltaX1f_p11 y1 y2 y3 y4 y5 y6 < 0))
    (h2 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
      [(Real.sqrt 8, y1, 3), (2, y2, 2.07), (2, y3, 2.07), (Real.sqrt 8, y4, 4 * h0),
        (2, y5, 2.07), (2, y6, 2.07)]
      (y2 + y3 + y5 + y6 - 7.99 - 0.00385 * deltaY y1 y2 y3 y4 y5 y6
        > 2.75 * ((y1 + y4) / 2 - Real.sqrt 8)))
    (h3 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
      [(Real.sqrt 8, y1, 3), (2.07, y2, 2 * h0), (2, y3, 2 * h0),
        (3, y4, 3), (2, y5, 2 * h0), (2, y6, 2 * h0)]
      (y2 + y3 + y5 + y6 - 7.99 > 2.75 * (y1 - Real.sqrt 8) ∨
        deltaY y1 y2 y3 y4 y5 y6 < 0))
    (h4 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
      [(Real.sqrt 8, y1, 3), (2.07, y2, 2 * h0), (2, y3, 2 * h0),
        (Real.sqrt 8, y4, 3), (2, y5, 2 * h0), (2, y6, 2 * h0)]
      (y2 + y3 + y5 + y6 - 7.99 > 2.75 * ((y1 + y4) / 2 - Real.sqrt 8) ∨
        y2 + y3 + y5 + y6 - 7.99 - 0.00385 * deltaY y1 y2 y3 y4 y5 y6
          > 2.75 * ((y1 + y4) / 2 - Real.sqrt 8) ∨
        deltaY y1 y2 y3 y4 y5 y6 < 0))
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : Real.sqrt 8 ≤ y1) (hb1' : y1 ≤ 3)
    (hb2 : (2:ℝ) ≤ y2) (hb2' : y2 ≤ 2 * h0)
    (hb3 : (2:ℝ) ≤ y3) (hb3' : y3 ≤ 2 * h0)
    (hb4 : Real.sqrt 8 ≤ y4) (hb4' : y4 ≤ 4 * h0)
    (hb5 : (2:ℝ) ≤ y5) (hb5' : y5 ≤ 2 * h0)
    (hb6 : (2:ℝ) ≤ y6) (hb6' : y6 ≤ 2 * h0)
    (hd : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) (h14 : y1 ≤ y4) :
    (2.75:ℝ) * (y1 - Real.sqrt 8) ≤ y2 + y3 + y5 + y6 - 7.99 := by
  have h := LEMMA_8673686234_p11 h1 h2 h3 h4 y1 y2 y3 y4 y5 y6
  rw [ineq_p11_iff_exists_p11] at h
  rcases h with ⟨e, he, hv⟩ | hconcl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      (exfalso
       rcases hv with hv | hv
       · linarith [hb1, hb1', hb2, hb2', hb3, hb3', hb4, hb4', hb5, hb5',
           hb6, hb6']
       · linarith [hb1, hb1', hb2, hb2', hb3, hb3', hb4, hb4', hb5, hb5',
           hb6, hb6'])
  · rcases hconcl with hA | hB | hC
    · linarith
    · linarith
    · linarith

end Kepler.Text.LP.GeoCore.ModelX.YapexIvt

