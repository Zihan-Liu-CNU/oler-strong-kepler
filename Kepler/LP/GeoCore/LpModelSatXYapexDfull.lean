/-
  Kepler.Text.LP.GeoCore.LpModelSatXYapexDfull — stage S2a of the
  `yapex_sup_flat` upstream chain (lane `hlp-modelsatx-yapex-ivt-w1`,
  2026-12-10; pure addition).

  Ports the middle and upper links of the IVT chain of
  `Lp_details.LEMMA_8673686234` (`lp_details.hl:864`):

  * `IVT_delta_x_3`  (:458)  — move `x3`'s box corner in;
  * `IVT_delta_x_5`  (:492)  — move `x5`'s;
  * `IVT_delta_x_6`  (:523)  — move `x6`'s;
  * `IVT_delta_x_full` (:554) — the four-variable marching argument;
  * `IVT_delta_y_full` (:713) — the `y`-coordinate form.

  The three moving lemmas are HOL's symmetry re-instantiations of
  `IVT_delta_x` (`delta_x_sym`/`delta_x1_sym`); the Lean statements use the
  `_p11` symmetry lemmas of `LpModelSatXYapexIvt`, and the `ups_x`
  permutations are proved by `ring` (`Collect_geom.UPS_X_SYM`).

  `IVT_delta_y_full` transports `IVT_delta_x_full` across the squared-length
  substitution: the hypothesis side through `FORALL_BIJ_SQUARE` (HOL's
  `GMATCH_SIMP_TAC FORALL_BIJ_SQUARE`), the conclusion side through
  `yᵢ = sqrt xᵢ` (`Real.mul_self_sqrt`).

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpModelSatXYapexIvt

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.ModelX.YapexIvt

open Kepler.Text

/-! ## §1 The three corner-moving variants (`lp_details.hl:458/492/523`) -/

/-- HOL `Lp_details.IVT_delta_x_3` (`lp_details.hl:458`). -/
theorem IVT_delta_x_3_p11 {x1m x1M x2 x3m x3M x4 x5 x6 : ℝ}
    (hups3 : ∀ x3, x3m ≤ x3 → x3 ≤ x3M → 0 < upsX x2 x3 x4)
    (hups4 : 0 < upsX x4 x5 x6)
    (hx4 : 0 < x4)
    (hx1 : x1m ≤ x1M)
    (hx3 : x3m ≤ x3M)
    (hroot : deltaX x1M x2 x3M x4 x5 x6 = 0)
    (hmono : ∀ x3, x3m ≤ x3 → x3 ≤ x3M →
      deltaX1f_p11 x1m x2 x3 x4 x5 x6 < 0) :
    (∃ x3, x3m ≤ x3 ∧ x3 ≤ x3M ∧ deltaX x1m x2 x3 x4 x5 x6 = 0) ∨
    (∃ x1, x1m < x1 ∧ deltaX x1 x2 x3m x4 x5 x6 = 0) := by
  have hroot' : deltaX x1M x3M x2 x4 x6 x5 = 0 := by
    rw [deltaX_sym_23_56_p11]; exact hroot
  rcases IVT_delta_x_p11 (x1m := x1m) (x1M := x1M) (x2m := x3m) (x2M := x3M)
      (x3 := x2) (x4 := x4) (x5 := x6) (x6 := x5)
      (fun q h1 h2 => by rw [upsX_swap12_p11]; exact hups3 q h1 h2)
      (by rw [upsX_swap23_p11]; exact hups4) hx4 hx1 hx3 hroot'
      (fun q h1 h2 => by
        rw [show deltaX1f_p11 x1m q x2 x4 x6 x5
          = deltaX1f_p11 x1m x2 q x4 x5 x6 from by
            simp only [deltaX1f_p11]; ring]
        exact hmono q h1 h2) with
    ⟨q, h1, h2, h3⟩ | ⟨x1, h1, h2⟩
  · exact Or.inl ⟨q, h1, h2, by
      have h := h3; rw [deltaX_sym_23_56_p11] at h; exact h⟩
  · exact Or.inr ⟨x1, h1, by
      have h := h2; rw [deltaX_sym_23_56_p11] at h; exact h⟩

/-- HOL `Lp_details.IVT_delta_x_5` (`lp_details.hl:492`). -/
theorem IVT_delta_x_5_p11 {x1m x1M x2 x3 x4 x5m x5M x6 : ℝ}
    (hups5 : ∀ x5, x5m ≤ x5 → x5 ≤ x5M → 0 < upsX x4 x5 x6)
    (hups4 : 0 < upsX x2 x3 x4)
    (hx4 : 0 < x4)
    (hx1 : x1m ≤ x1M)
    (hx5 : x5m ≤ x5M)
    (hroot : deltaX x1M x2 x3 x4 x5M x6 = 0)
    (hmono : ∀ x5, x5m ≤ x5 → x5 ≤ x5M →
      deltaX1f_p11 x1m x2 x3 x4 x5 x6 < 0) :
    (∃ x5, x5m ≤ x5 ∧ x5 ≤ x5M ∧ deltaX x1m x2 x3 x4 x5 x6 = 0) ∨
    (∃ x1, x1m < x1 ∧ deltaX x1 x2 x3 x4 x5m x6 = 0) := by
  have hroot' : deltaX x1M x5M x6 x4 x2 x3 = 0 := by
    rw [deltaX_sym_25_36_p11]; exact hroot
  rcases IVT_delta_x_p11 (x1m := x1m) (x1M := x1M) (x2m := x5m) (x2M := x5M)
      (x3 := x6) (x4 := x4) (x5 := x2) (x6 := x3)
      (fun q h1 h2 => by
        have h := hups5 q h1 h2
        rw [show upsX q x6 x4 = upsX x4 q x6 from by simp only [upsX]; ring]
        exact h)
      (by
        have h := hups4
        rw [show upsX x4 x2 x3 = upsX x2 x3 x4 from by simp only [upsX]; ring]
        exact h) hx4 hx1 hx5 hroot'
      (fun q h1 h2 => by
        have h := hmono q h1 h2
        rw [show deltaX1f_p11 x1m q x6 x4 x2 x3
          = deltaX1f_p11 x1m x2 x3 x4 q x6 from by
            simp only [deltaX1f_p11]; ring]
        exact h) with
    ⟨q, h1, h2, h3⟩ | ⟨x1, h1, h2⟩
  · exact Or.inl ⟨q, h1, h2, by
      have h := h3; rw [deltaX_sym_25_36_p11] at h; exact h⟩
  · exact Or.inr ⟨x1, h1, by
      have h := h2; rw [deltaX_sym_25_36_p11] at h; exact h⟩

/-- HOL `Lp_details.IVT_delta_x_6` (`lp_details.hl:523`). -/
theorem IVT_delta_x_6_p11 {x1m x1M x2 x3 x4 x5 x6m x6M : ℝ}
    (hups6 : ∀ x6, x6m ≤ x6 → x6 ≤ x6M → 0 < upsX x4 x5 x6)
    (hups4 : 0 < upsX x2 x3 x4)
    (hx4 : 0 < x4)
    (hx1 : x1m ≤ x1M)
    (hx6 : x6m ≤ x6M)
    (hroot : deltaX x1M x2 x3 x4 x5 x6M = 0)
    (hmono : ∀ x6, x6m ≤ x6 → x6 ≤ x6M →
      deltaX1f_p11 x1m x2 x3 x4 x5 x6 < 0) :
    (∃ x6, x6m ≤ x6 ∧ x6 ≤ x6M ∧ deltaX x1m x2 x3 x4 x5 x6 = 0) ∨
    (∃ x1, x1m < x1 ∧ deltaX x1 x2 x3 x4 x5 x6m = 0) := by
  have hroot' : deltaX x1M x6M x5 x4 x3 x2 = 0 := by
    rw [deltaX_sym_26_35_p11]; exact hroot
  rcases IVT_delta_x_p11 (x1m := x1m) (x1M := x1M) (x2m := x6m) (x2M := x6M)
      (x3 := x5) (x4 := x4) (x5 := x3) (x6 := x2)
      (fun q h1 h2 => by
        have h := hups6 q h1 h2
        rw [show upsX q x5 x4 = upsX x4 x5 q from by simp only [upsX]; ring]
        exact h)
      (by
        have h := hups4
        rw [show upsX x4 x3 x2 = upsX x2 x3 x4 from by simp only [upsX]; ring]
        exact h) hx4 hx1 hx6 hroot'
      (fun q h1 h2 => by
        have h := hmono q h1 h2
        rw [show deltaX1f_p11 x1m q x5 x4 x3 x2
          = deltaX1f_p11 x1m x2 x3 x4 x5 q from by
            simp only [deltaX1f_p11]; ring]
        exact h) with
    ⟨q, h1, h2, h3⟩ | ⟨x1, h1, h2⟩
  · exact Or.inl ⟨q, h1, h2, by
      have h := h3; rw [deltaX_sym_26_35_p11] at h; exact h⟩
  · exact Or.inr ⟨x1, h1, by
      have h := h2; rw [deltaX_sym_26_35_p11] at h; exact h⟩

/-! ## §2 `IVT_delta_x_full` (`lp_details.hl:554`) -/

/-- HOL `Lp_details.IVT_delta_x_full` (`lp_details.hl:554-569`).

HOL proves it by contradiction and four nested applications
(`IVT_delta_x`, `IVT_delta_x_3`, `IVT_delta_x_5`, `IVT_delta_x_6`); the Lean
proof runs the same four calls forward and feeds every witness into the
negated disjuncts. -/
theorem IVT_delta_x_full_p11 {x1m x1M x2m x2M x3m x3M x4 x5m x5M x6m x6M : ℝ}
    (hx4 : 0 < x4)
    (hups23 : ∀ x2 x3, x2m ≤ x2 → x2 ≤ x2M → x3m ≤ x3 → x3 ≤ x3M →
      0 < upsX x2 x3 x4)
    (hups56 : ∀ x5 x6, x5m ≤ x5 → x5 ≤ x5M → x6m ≤ x6 → x6 ≤ x6M →
      0 < upsX x4 x5 x6)
    (hx1 : x1m ≤ x1M)
    (hx2 : x2m ≤ x2M)
    (hx3 : x3m ≤ x3M)
    (hx5 : x5m ≤ x5M)
    (hx6 : x6m ≤ x6M)
    (hroot : deltaX x1M x2M x3M x4 x5M x6M = 0)
    (hmono : ∀ x2 x3 x5 x6, x2m ≤ x2 → x2 ≤ x2M → x3m ≤ x3 → x3 ≤ x3M →
      x5m ≤ x5 → x5 ≤ x5M → x6m ≤ x6 → x6 ≤ x6M →
      deltaX1f_p11 x1m x2 x3 x4 x5 x6 < 0) :
    (∃ x2 x3 x5 x6, x2m ≤ x2 ∧ x2 ≤ x2M ∧ x3m ≤ x3 ∧ x3 ≤ x3M ∧
      x5m ≤ x5 ∧ x5 ≤ x5M ∧ x6m ≤ x6 ∧ x6 ≤ x6M ∧
      deltaX x1m x2 x3 x4 x5 x6 = 0) ∨
    (∃ x1, x1m < x1 ∧ deltaX x1 x2m x3m x4 x5m x6m = 0) := by
  by_contra h
  push_neg at h
  obtain ⟨hno1, hno2⟩ := h
  -- step 1: `x2` from `IVT_delta_x` (x3/x5/x6 frozen at the high corners)
  rcases IVT_delta_x_p11 (x1m := x1m) (x1M := x1M) (x2m := x2m) (x2M := x2M)
      (x3 := x3M) (x4 := x4) (x5 := x5M) (x6 := x6M)
      (fun q h1 h2 => hups23 q x3M h1 h2 hx3 le_rfl)
      (hups56 x5M x6M hx5 le_rfl hx6 le_rfl) hx4 hx1 hx2 hroot
      (fun q h1 h2 => hmono q x3M x5M x6M h1 h2 hx3 le_rfl hx5 le_rfl hx6 le_rfl)
      with ⟨q2, h2a, h2b, h2root⟩ | ⟨x1', hx1', hx1'root⟩
  · exact hno1 q2 x3M x5M x6M h2a h2b hx3 le_rfl hx5 le_rfl hx6 le_rfl h2root
  -- step 2: `x3` down to its box
  rcases IVT_delta_x_3_p11 (x1m := x1m) (x1M := x1') (x2 := x2m)
      (x3m := x3m) (x3M := x3M) (x4 := x4) (x5 := x5M) (x6 := x6M)
      (fun q h1 h2 => hups23 x2m q le_rfl hx2 h1 h2)
      (hups56 x5M x6M hx5 le_rfl hx6 le_rfl) hx4 hx1'.le hx3 hx1'root
      (fun q h1 h2 => hmono x2m q x5M x6M le_rfl hx2 h1 h2 hx5 le_rfl hx6 le_rfl)
      with ⟨q3, h3a, h3b, h3root⟩ | ⟨x1'', hx1'', hx1''root⟩
  · exact hno1 x2m q3 x5M x6M le_rfl hx2 h3a h3b hx5 le_rfl hx6 le_rfl h3root
  -- step 3: `x5` down to its box
  rcases IVT_delta_x_5_p11 (x1m := x1m) (x1M := x1'') (x2 := x2m) (x3 := x3m)
      (x4 := x4) (x5m := x5m) (x5M := x5M) (x6 := x6M)
      (fun q h1 h2 => hups56 q x6M h1 h2 hx6 le_rfl)
      (hups23 x2m x3m le_rfl hx2 le_rfl hx3) hx4 hx1''.le hx5 hx1''root
      (fun q h1 h2 => hmono x2m x3m q x6M le_rfl hx2 le_rfl hx3 h1 h2 hx6 le_rfl)
      with ⟨q5, h5a, h5b, h5root⟩ | ⟨x1''', hx1''', hx1'''root⟩
  · exact hno1 x2m x3m q5 x6M le_rfl hx2 le_rfl hx3 h5a h5b hx6 le_rfl h5root
  -- step 4: `x6` down to its box; the second branch is `hno2` directly
  rcases IVT_delta_x_6_p11 (x1m := x1m) (x1M := x1''') (x2 := x2m) (x3 := x3m)
      (x4 := x4) (x5 := x5m) (x6m := x6m) (x6M := x6M)
      (fun q h1 h2 => hups56 x5m q le_rfl hx5 h1 h2)
      (hups23 x2m x3m le_rfl hx2 le_rfl hx3) hx4 hx1'''.le hx6 hx1'''root
      (fun q h1 h2 => hmono x2m x3m x5m q le_rfl hx2 le_rfl hx3 le_rfl hx5 h1 h2)
      with ⟨q6, h6a, h6b, h6root⟩ | ⟨x1'''', hx1'''', hx1''''root⟩
  · exact hno1 x2m x3m x5m q6 le_rfl hx2 le_rfl hx3 le_rfl hx5 h6a h6b h6root
  · exact hno2 x1'''' hx1'''' hx1''''root

/-! ## §3 `IVT_delta_y_full` (`lp_details.hl:713`) -/

/-- Pointwise form of the `←` direction of `FORALL_BIJ_SQUARE`
(the `FORALL_BIJ_SQUARE` rendering uses a conjunction antecedent). -/
theorem forall_bij_square_apply_p11 {P : ℝ → Prop} {ym yM x : ℝ}
    (h1 : 0 ≤ ym) (h2 : 0 ≤ yM) (h : ∀ y, ym ≤ y ∧ y ≤ yM → P (y * y))
    (hx1 : ym * ym ≤ x) (hx2 : x ≤ yM * yM) : P x :=
  (FORALL_BIJ_SQUARE_p11 (P := P) h1 h2).2 h x ⟨hx1, hx2⟩

/-- HOL `Lp_details.IVT_delta_y_full` (`lp_details.hl:713-728`).

`delta_y` is `delta_x` at squared lengths; the `0 ≤ yᵢ` hypotheses let the
hypothesis side transport through `FORALL_BIJ_SQUARE` (the HOL proof does the
same with `GMATCH_SIMP_TAC FORALL_BIJ_SQUARE`), and the conclusion side
through `yᵢ = sqrt xᵢ`. -/
theorem IVT_delta_y_full_p11 {y1m y1M y2m y2M y3m y3M y4 y5m y5M y6m y6M : ℝ}
    (hy4 : 0 < y4)
    (hy1m : 0 ≤ y1m) (hy2m : 0 ≤ y2m) (hy3m : 0 ≤ y3m)
    (hy5m : 0 ≤ y5m) (hy6m : 0 ≤ y6m)
    (hups23 : ∀ y2 y3, y2m ≤ y2 → y2 ≤ y2M → y3m ≤ y3 → y3 ≤ y3M →
      0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hups56 : ∀ y5 y6, y5m ≤ y5 → y5 ≤ y5M → y6m ≤ y6 → y6 ≤ y6M →
      0 < upsX (y4 * y4) (y5 * y5) (y6 * y6))
    (hy1 : y1m ≤ y1M)
    (hy2 : y2m ≤ y2M)
    (hy3 : y3m ≤ y3M)
    (hy5 : y5m ≤ y5M)
    (hy6 : y6m ≤ y6M)
    (hroot : deltaY y1M y2M y3M y4 y5M y6M = 0)
    (hmono : ∀ y2 y3 y5 y6, y2m ≤ y2 → y2 ≤ y2M → y3m ≤ y3 → y3 ≤ y3M →
      y5m ≤ y5 → y5 ≤ y5M → y6m ≤ y6 → y6 ≤ y6M →
      yOfX deltaX1f_p11 y1m y2 y3 y4 y5 y6 < 0) :
    (∃ y2 y3 y5 y6, y2m ≤ y2 ∧ y2 ≤ y2M ∧ y3m ≤ y3 ∧ y3 ≤ y3M ∧
      y5m ≤ y5 ∧ y5 ≤ y5M ∧ y6m ≤ y6 ∧ y6 ≤ y6M ∧
      deltaY y1m y2 y3 y4 y5 y6 = 0) ∨
    (∃ y1, y1m < y1 ∧ deltaY y1 y2m y3m y4 y5m y6m = 0) := by
  have hy2M : 0 ≤ y2M := le_trans hy2m hy2
  have hy3M : 0 ≤ y3M := le_trans hy3m hy3
  have hy5M : 0 ≤ y5M := le_trans hy5m hy5
  have hy6M : 0 ≤ y6M := le_trans hy6m hy6
  -- positivity on the x-side: substitute `yᵢ = sqrt xᵢ` (the `√` inverse
  -- of the squared-length map, HOL's `FORALL_BIJ_SQUARE` backward direction)
  have hy2sqrt : ∀ x2, y2m * y2m ≤ x2 → x2 ≤ y2M * y2M →
      y2m ≤ Real.sqrt x2 ∧ Real.sqrt x2 ≤ y2M := by
    intro x2 h1 h2
    have hn : 0 ≤ x2 := le_trans (by nlinarith) h1
    exact ⟨Real.le_sqrt_of_sq_le (by rw [pow_two]; exact h1), (Real.sqrt_le_left hy2M).2 (by rw [pow_two]; exact h2)⟩
  have hy3sqrt : ∀ x3, y3m * y3m ≤ x3 → x3 ≤ y3M * y3M →
      y3m ≤ Real.sqrt x3 ∧ Real.sqrt x3 ≤ y3M := by
    intro x3 h1 h2
    have hn : 0 ≤ x3 := le_trans (by nlinarith) h1
    exact ⟨Real.le_sqrt_of_sq_le (by rw [pow_two]; exact h1), (Real.sqrt_le_left hy3M).2 (by rw [pow_two]; exact h2)⟩
  have hy5sqrt : ∀ x5, y5m * y5m ≤ x5 → x5 ≤ y5M * y5M →
      y5m ≤ Real.sqrt x5 ∧ Real.sqrt x5 ≤ y5M := by
    intro x5 h1 h2
    have hn : 0 ≤ x5 := le_trans (by nlinarith) h1
    exact ⟨Real.le_sqrt_of_sq_le (by rw [pow_two]; exact h1), (Real.sqrt_le_left hy5M).2 (by rw [pow_two]; exact h2)⟩
  have hy6sqrt : ∀ x6, y6m * y6m ≤ x6 → x6 ≤ y6M * y6M →
      y6m ≤ Real.sqrt x6 ∧ Real.sqrt x6 ≤ y6M := by
    intro x6 h1 h2
    have hn : 0 ≤ x6 := le_trans (by nlinarith) h1
    exact ⟨Real.le_sqrt_of_sq_le (by rw [pow_two]; exact h1), (Real.sqrt_le_left hy6M).2 (by rw [pow_two]; exact h2)⟩
  have hups23x : ∀ x2 x3, y2m * y2m ≤ x2 → x2 ≤ y2M * y2M →
      y3m * y3m ≤ x3 → x3 ≤ y3M * y3M → 0 < upsX x2 x3 (y4 * y4) := by
    intro x2 x3 hx2 hx2' hx3 hx3'
    obtain ⟨k2a, k2b⟩ := hy2sqrt x2 hx2 hx2'
    obtain ⟨k3a, k3b⟩ := hy3sqrt x3 hx3 hx3'
    have h := hups23 (Real.sqrt x2) (Real.sqrt x3) k2a k2b k3a k3b
    have hn2 : 0 ≤ x2 := le_trans (by nlinarith) hx2
    have hn3 : 0 ≤ x3 := le_trans (by nlinarith) hx3
    rwa [Real.mul_self_sqrt hn2, Real.mul_self_sqrt hn3] at h
  have hups56x : ∀ x5 x6, y5m * y5m ≤ x5 → x5 ≤ y5M * y5M →
      y6m * y6m ≤ x6 → x6 ≤ y6M * y6M → 0 < upsX (y4 * y4) x5 x6 := by
    intro x5 x6 hx5 hx5' hx6 hx6'
    obtain ⟨k5a, k5b⟩ := hy5sqrt x5 hx5 hx5'
    obtain ⟨k6a, k6b⟩ := hy6sqrt x6 hx6 hx6'
    have h := hups56 (Real.sqrt x5) (Real.sqrt x6) k5a k5b k6a k6b
    have hn5 : 0 ≤ x5 := le_trans (by nlinarith) hx5
    have hn6 : 0 ≤ x6 := le_trans (by nlinarith) hx6
    rwa [Real.mul_self_sqrt hn5, Real.mul_self_sqrt hn6] at h
  have hmonoX : ∀ x2 x3 x5 x6, y2m * y2m ≤ x2 → x2 ≤ y2M * y2M →
      y3m * y3m ≤ x3 → x3 ≤ y3M * y3M →
      y5m * y5m ≤ x5 → x5 ≤ y5M * y5M →
      y6m * y6m ≤ x6 → x6 ≤ y6M * y6M →
      deltaX1f_p11 (y1m * y1m) x2 x3 (y4 * y4) x5 x6 < 0 := by
    intro x2 x3 x5 x6 h2 h2' h3 h3' h5 h5' h6 h6'
    obtain ⟨k2a, k2b⟩ := hy2sqrt x2 h2 h2'
    obtain ⟨k3a, k3b⟩ := hy3sqrt x3 h3 h3'
    obtain ⟨k5a, k5b⟩ := hy5sqrt x5 h5 h5'
    obtain ⟨k6a, k6b⟩ := hy6sqrt x6 h6 h6'
    have h := hmono (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x5) (Real.sqrt x6)
      k2a k2b k3a k3b k5a k5b k6a k6b
    simp only [yOfX] at h
    have hn2 : 0 ≤ x2 := le_trans (by nlinarith) h2
    have hn3 : 0 ≤ x3 := le_trans (by nlinarith) h3
    have hn5 : 0 ≤ x5 := le_trans (by nlinarith) h5
    have hn6 : 0 ≤ x6 := le_trans (by nlinarith) h6
    rwa [Real.mul_self_sqrt hn2, Real.mul_self_sqrt hn3,
      Real.mul_self_sqrt hn5, Real.mul_self_sqrt hn6] at h
  have hx1m : y1m * y1m ≤ y1M * y1M := by nlinarith
  have hx2 : y2m * y2m ≤ y2M * y2M := by nlinarith
  have hx3 : y3m * y3m ≤ y3M * y3M := by nlinarith
  have hx5 : y5m * y5m ≤ y5M * y5M := by nlinarith
  have hx6 : y6m * y6m ≤ y6M * y6M := by nlinarith
  have hx4pos : 0 < y4 * y4 := by nlinarith
  rcases IVT_delta_x_full_p11 (x1m := y1m * y1m) (x1M := y1M * y1M)
      (x2m := y2m * y2m) (x2M := y2M * y2M) (x3m := y3m * y3m)
      (x3M := y3M * y3M) (x4 := y4 * y4) (x5m := y5m * y5m)
      (x5M := y5M * y5M) (x6m := y6m * y6m) (x6M := y6M * y6M)
      hx4pos hups23x hups56x hx1m hx2 hx3 hx5 hx6 hroot hmonoX with
    ⟨x2, x3, x5, x6, h2a, h2b, h3a, h3b, h5a, h5b, h6a, h6b, hdx⟩ |
    ⟨x1, hx1, hx1root⟩
  · -- first disjunct: `yᵢ = sqrt xᵢ`
    have hn2 : 0 ≤ x2 := le_trans (by nlinarith) h2a
    have hn3 : 0 ≤ x3 := le_trans (by nlinarith) h3a
    have hn5 : 0 ≤ x5 := le_trans (by nlinarith) h5a
    have hn6 : 0 ≤ x6 := le_trans (by nlinarith) h6a
    refine Or.inl ⟨Real.sqrt x2, ?_⟩
    refine ⟨Real.sqrt x3, ?_⟩
    refine ⟨Real.sqrt x5, ?_⟩
    refine ⟨Real.sqrt x6, ?_⟩
    refine ⟨Real.le_sqrt_of_sq_le (by rw [pow_two]; exact h2a),
      (Real.sqrt_le_left hy2M).2 (by rw [pow_two]; exact h2b),
      Real.le_sqrt_of_sq_le (by rw [pow_two]; exact h3a),
      (Real.sqrt_le_left hy3M).2 (by rw [pow_two]; exact h3b),
      Real.le_sqrt_of_sq_le (by rw [pow_two]; exact h5a),
      (Real.sqrt_le_left hy5M).2 (by rw [pow_two]; exact h5b),
      Real.le_sqrt_of_sq_le (by rw [pow_two]; exact h6a),
      (Real.sqrt_le_left hy6M).2 (by rw [pow_two]; exact h6b), ?_⟩
    show deltaX (y1m * y1m) (Real.sqrt x2 * Real.sqrt x2)
      (Real.sqrt x3 * Real.sqrt x3) (y4 * y4)
      (Real.sqrt x5 * Real.sqrt x5) (Real.sqrt x6 * Real.sqrt x6) = 0
    rw [Real.mul_self_sqrt hn2, Real.mul_self_sqrt hn3,
      Real.mul_self_sqrt hn5, Real.mul_self_sqrt hn6]
    exact hdx
  · -- second disjunct: `y1 = sqrt x1`
    have hx1nn : 0 ≤ x1 := le_trans (by nlinarith) hx1.le
    refine Or.inr ⟨Real.sqrt x1, ?_, ?_⟩
    · rw [Real.lt_sqrt hy1m, pow_two]
      exact hx1
    · show deltaX (Real.sqrt x1 * Real.sqrt x1) (y2m * y2m) (y3m * y3m)
        (y4 * y4) (y5m * y5m) (y6m * y6m) = 0
      rw [Real.mul_self_sqrt hx1nn]
      exact hx1root

end Kepler.Text.LP.GeoCore.ModelX.YapexIvt

