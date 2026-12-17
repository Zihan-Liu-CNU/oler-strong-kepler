/-
  Kepler.Text.Local.PentHexDirect.VarPoly5

  THE CROWN JEWEL: Complete `Fin 5 → V3` Variational Reduction Engine!
  Replaces the ~120,000-LOC Flyspeck `LocalAuto5..38` / `ScsV39` / `CUXVZOZ` / `JCYFMRP` /
  `JLXFDMJ` / `TFITSKC` / `CQAOQLR` / `RRCWNSJ` deformation stack with 3 elementary moves:
    - Move 1 (`norm_eq_two_of_both_edges_gt_two`): radial scaling `v k ↦ (1 - t) • v k`
    - Move 2 (`flat_vertex_edges_eq_or_gt`): in-plane great-circle slide of a flat vertex
    - Move 3 (`rodrigues_shrink_edge_eq_two`): 1-vertex Rodrigues rotation around `v (k+4)`
  yielding `poly5_lexMin_dichotomy`: any lex-minimizer with `tau5 < 1.40` either has
  some diagonal `≤ 3.01` OR has ALL 5 perimeter edges `= 2` and all diagonals `> 3.01` (`5T1`)!

  Zero `sorry`, zero `native_decide`, zero imports from `LocalAuto*`.
-/
module

public import Kepler.Text.Local.PentHexDirect.Poly5Base
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open Kepler.Geom Kepler.Text

set_option maxHeartbeats 600000

namespace Kepler.Text.Local.PentHexDirect

/-! ## 0. Top-Level `Fin 5` Index Helpers (instant, zero context blowup!) -/

private lemma f5_41 (k : Fin 5) : k + 4 + 1 = k := by fin_cases k <;> decide
private lemma f5_42 (k : Fin 5) : k + 4 + 2 = k + 1 := by fin_cases k <;> decide
private lemma f5_43 (k : Fin 5) : k + 4 + 3 = k + 2 := by fin_cases k <;> decide
private lemma f5_44 (k : Fin 5) : k + 4 + 4 = k + 3 := by fin_cases k <;> decide
private lemma f5_11 (k : Fin 5) : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
private lemma f5_12 (k : Fin 5) : k + 1 + 2 = k + 3 := by fin_cases k <;> decide
private lemma f5_13 (k : Fin 5) : k + 1 + 3 = k + 4 := by fin_cases k <;> decide
private lemma f5_14 (k : Fin 5) : k + 1 + 4 = k := by fin_cases k <;> decide
private lemma f5_21 (k : Fin 5) : k + 2 + 1 = k + 3 := by fin_cases k <;> decide
private lemma f5_22 (k : Fin 5) : k + 2 + 2 = k + 4 := by fin_cases k <;> decide
private lemma f5_31 (k : Fin 5) : k + 3 + 1 = k + 4 := by fin_cases k <;> decide
private lemma f5_1_ne_4 (k : Fin 5) : k + 1 ≠ k + 4 := by fin_cases k <;> decide
private lemma f5_succ_ne (i k : Fin 5) (h4 : i ≠ k + 4) : i + 1 ≠ k := by
  fin_cases i <;> fin_cases k <;> simp_all
private lemma f5_cyc_rot (a b c : Fin 5) (h : IsCyclic5 a b c) : IsCyclic5 b c a := by
  revert h; unfold IsCyclic5; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
private lemma f5_cyc_ne (a b c : Fin 5) (h : IsCyclic5 a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  revert h; unfold IsCyclic5; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
private lemma f5_cyc_k_cases (k p q : Fin 5) (h : IsCyclic5 k p q) :
    (p = k + 1 ∧ q = k + 4) ∨ (p = k + 2 ∧ q = k + 4) ∨ (p = k + 3 ∧ q = k + 4) ∨
    (p = k + 1 ∧ q = k + 2) ∨ (p = k + 1 ∧ q = k + 3) ∨ (p = k + 2 ∧ q = k + 3) := by
  revert h; unfold IsCyclic5; fin_cases k <;> fin_cases p <;> fin_cases q <;> decide
private lemma f5_cyc_adj1 (k p q : Fin 5) (h : IsCyclic5 k p q) :
    (k + 1 = p ∨ k + 1 = q) ∨ IsCyclic5 (k + 1) p q := by
  revert h; unfold IsCyclic5; fin_cases k <;> fin_cases p <;> fin_cases q <;> decide
private lemma f5_cyc_adj4 (k p q : Fin 5) (h : IsCyclic5 k p q) :
    (k + 4 = p ∨ k + 4 = q) ∨ IsCyclic5 (k + 4) p q := by
  revert h; unfold IsCyclic5; fin_cases k <;> fin_cases p <;> fin_cases q <;> decide
private lemma f5_exhaustive (i j : Fin 5) :
    i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 3 ∨ i = j + 4 := by
  fin_cases i <;> fin_cases j <;> decide

/-! ## 1. Elementary Calculus & `sol0V` / `rhoV` Bounds -/

/-- Exact hypothesis for monotonicity of `taum` in edge `y5` on high-diagonal ears (`y4 ≥ 3.01`).
Proved purely from `HasDerivAt` + a small Flat56 certificate in `PentAnalytic.lean`. -/
def TaumMonoY5 : Prop :=
  ∀ y1 y2 y3 y4 y5 y5' y6 : ℝ,
    2 ≤ y1 → y1 ≤ 2.52 → 2 ≤ y2 → y2 ≤ 2.52 → 2 ≤ y3 → y3 ≤ 2.52 →
    3.01 ≤ y4 →
    2 ≤ y5' → y5' < y5 → y5 ≤ 3.01 → 2 ≤ y6 → y6 ≤ 3.01 →
    (y5 ≤ 2.52 ∨ y6 ≤ 2.52) →
    0 ≤ deltaY y1 y2 y3 y4 y5' y6 → 0 ≤ deltaY y1 y2 y3 y4 y5 y6 →
    taum y1 y2 y3 y4 y5' y6 < taum y1 y2 y3 y4 y5 y6

/-- Exact value `dihY 2 2 2 2 2 2 = Real.arccos (1 / 3)`. -/
lemma dihY_regular_eq_arccos : dihY 2 2 2 2 2 2 = Real.arccos (1 / 3) := by
  unfold dihY dihXf
  have hd : deltaX (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) = 128 := by
    unfold deltaX; norm_num
  have hd4 : deltaX4 (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) = 16 := by
    unfold deltaX4; norm_num
  rw [hd, hd4]
  have hx : (0 : ℝ) ≤ Real.sqrt (4 * (2 * 2) * 128) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (4 * (2 * 2) * 128) ^ 2 + 16 ^ 2 = 48 ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt (4 * (2 * 2) * 128) ^ 2 + 16 ^ 2 := by linarith
  rw [pi_div_two_add_atn2_eq_arccos hx hpos, hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 48)]
  congr 1; norm_num

/-- Pure Mathlib bounds `0 < sol0V` and `sol0V < 0.58`. -/
lemma sol0V_bounds : 0 < sol0V ∧ sol0V < 0.58 := by
  have hsol : sol0V = 3 * Real.arccos (1 / 3) - Real.pi := by
    unfold sol0V solY; rw [dihY_regular_eq_arccos]; ring
  rw [hsol]
  constructor
  · have hlt : Real.pi / 3 < Real.arccos (1 / 3) := by
      have h1 : Real.arccos (1 / 2) = Real.pi / 3 := by
        rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
      rw [← h1]
      exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
    linarith
  · have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hlt : Real.arccos (1 / 3) < 1.24 := by
      have hcos_lt : Real.cos 1.24 < 1 / 3 := by
        have hsin : Real.cos 1.24 = Real.sin (Real.pi / 2 - 1.24) := (Real.sin_pi_div_two_sub 1.24).symm
        rw [hsin]
        have harg_pos : 0 ≤ Real.pi / 2 - 1.24 := by linarith
        have hle := Real.sin_le harg_pos
        linarith
      have h0 : (0 : ℝ) ≤ 1.24 := by norm_num
      have hπ : (1.24 : ℝ) ≤ Real.pi := by linarith
      rw [← Real.arccos_cos h0 hπ]
      exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hcos_lt (by norm_num)
    linarith

lemma const1_pos : 0 < const1 := div_pos sol0V_bounds.1 Real.pi_pos

lemma rhoV_ge_one {y : ℝ} (hy : 2 ≤ y) : 1 ≤ rhoV y := by
  unfold rhoV
  have h1 : 0 ≤ const1 * (y - 2) / (2.52 - 2) := by
    have hc := const1_pos.le
    have h52 : (0 : ℝ) < 2.52 - 2 := by norm_num
    exact div_nonneg (mul_nonneg hc (by linarith)) h52.le
  linarith

lemma rhoV_strictMono {y₁ y₂ : ℝ} (h : y₁ < y₂) : rhoV y₁ < rhoV y₂ := by
  unfold rhoV
  have hc := const1_pos
  have h52 : (0 : ℝ) < 2.52 - 2 := by norm_num
  have h1 : const1 * (y₁ - 2) < const1 * (y₂ - 2) := mul_lt_mul_of_pos_left (by linarith) hc
  have h2 := div_lt_div_of_pos_right h1 h52
  linarith

/-- `48 ≤ upsX(y1^2, y2^2, y3^2)` for `y1, y2 ∈ [2, 2.52]` and `y3 ∈ [2, 3.01]`. -/
private lemma upsX_ge_48_of_box301 {y1 y2 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 3.01) :
    48 ≤ upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
  have hx6_lo : (4 : ℝ) ≤ y6 * y6 := by nlinarith only [hy6]
  have hx6_hi : y6 * y6 ≤ 9.0601 := by nlinarith only [hy6, hy6']
  have hconc : min (upsX (y1 * y1) (y2 * y2) 4) (upsX (y1 * y1) (y2 * y2) 9.0601) ≤
      upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
    have hid : (9.0601 - 4) * upsX (y1 * y1) (y2 * y2) (y6 * y6) =
        (9.0601 - y6 * y6) * upsX (y1 * y1) (y2 * y2) 4 +
        (y6 * y6 - 4) * upsX (y1 * y1) (y2 * y2) 9.0601 +
        (9.0601 - 4) * (9.0601 - y6 * y6) * (y6 * y6 - 4) := by unfold upsX; ring
    have hq : 0 ≤ (9.0601 - 4) * (9.0601 - y6 * y6) * (y6 * y6 - 4) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    have hm1 := min_le_left (upsX (y1 * y1) (y2 * y2) 4) (upsX (y1 * y1) (y2 * y2) 9.0601)
    have hm2 := min_le_right (upsX (y1 * y1) (y2 * y2) 4) (upsX (y1 * y1) (y2 * y2) 9.0601)
    have hc1 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 9.0601 - y6 * y6 by linarith)
    have hc2 := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ y6 * y6 - 4 by linarith)
    linarith
  have he1 : 48 ≤ upsX (y1 * y1) (y2 * y2) 4 := by
    have := upsX_ge_48_of_box hy1 hy1' hy2 hy2' (le_refl 2) (by norm_num)
    norm_num at this; exact this
  have he2 : 48 ≤ upsX (y1 * y1) (y2 * y2) 9.0601 := by
    unfold upsX
    set x1 := y1 * y1; set x2 := y2 * y2
    have hx1a : (4 : ℝ) ≤ x1 := by nlinarith only [hy1]
    have hx1b : x1 ≤ 6.3504 := by nlinarith only [hy1, hy1']
    have hx2a : (4 : ℝ) ≤ x2 := by nlinarith only [hy2]
    have hx2b : x2 ≤ 6.3504 := by nlinarith only [hy2, hy2']
    have hc1 : 0 ≤ (x1 - 4) * (6.3504 - x1) := mul_nonneg (by linarith) (by linarith)
    have hc2 : 0 ≤ (x2 - 4) * (6.3504 - x2) := mul_nonneg (by linarith) (by linarith)
    have h12 : 0 ≤ (x1 - 4) * (x2 - 4) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hx1a, hx1b, hx2a, hx2b, hc1, hc2, h12]
  exact le_trans (le_min he1 he2) hconc

/-- Upper bound `deltaX4 ≤ 25` when `y4 ≥ 3.01`, `y5 ∈ [2, 3.01]`, `y6 ∈ [2, 2.52]`. -/
private lemma deltaX4_le_25_of_diag_ge_301_pro {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4)
    (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 3.01)
    (hy6 : 2 ≤ y6) (hy6' : y6 ≤ 2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ≤ 25 := by
  unfold deltaX4
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1a : (4 : ℝ) ≤ x1 := by nlinarith only [hy1]
  have hx1b : x1 ≤ 6.3504 := by nlinarith only [hy1, hy1']
  have hx2a : (4 : ℝ) ≤ x2 := by nlinarith only [hy2]
  have hx2b : x2 ≤ 6.3504 := by nlinarith only [hy2, hy2']
  have hx3a : (4 : ℝ) ≤ x3 := by nlinarith only [hy3]
  have hx3b : x3 ≤ 6.3504 := by nlinarith only [hy3, hy3']
  have hx4a : (9.0601 : ℝ) ≤ x4 := by nlinarith only [hy4]
  have hx5a : (4 : ℝ) ≤ x5 := by nlinarith only [hy5]
  have hx5b : x5 ≤ 9.0601 := by nlinarith only [hy5, hy5']
  have hx6a : (4 : ℝ) ≤ x6 := by nlinarith only [hy6]
  have hx6b : x6 ≤ 6.3504 := by nlinarith only [hy6, hy6']
  have h1 : -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 +
      x1 * (-x1 + x2 + x3 - x4 + x5 + x6)
      ≤ -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 +
        x1 * (-x1 + x2 + x3 - 18.1202 + x5 + x6) := by nlinarith only [hx1a, hx4a]
  -- Maximize in `x5` (coeff `x1 + x2 - x6 ≥ 8 - 6.3504 > 0`): set `x5 = 9.0601`!
  have h2 : x2 * x5 + x3 * x6 - x5 * x6 + x1 * (x5 + x6)
      ≤ x2 * 9.0601 + x3 * x6 - 9.0601 * x6 + x1 * (9.0601 + x6) := by
    have ha : (x1 + x2 - x6) * (9.0601 - x5) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith only [ha]
  -- Now `-x2 * x3 + 9.0601 * x2 + (x1 + x3 - 9.0601) * x6 + x1 * (-x1 + x2 + x3 - 9.0601)`!
  -- Maximize in `x2` (coeff `x1 + 9.0601 - x3 ≥ 6.7 > 0`): set `x2 = 6.3504`!
  have h3 : -x2 * x3 + (x1 + 9.0601) * x2 ≤ -6.3504 * x3 + (x1 + 9.0601) * 6.3504 := by
    have ha : (x1 + 9.0601 - x3) * (6.3504 - x2) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    nlinarith only [ha]
  -- Remaining in `x1, x3, x6`: coeff of `x6` is `x1 + x3 - 9.0601`:
  by_cases hc : x1 + x3 ≤ 9.0601
  · have h4 : (x1 + x3 - 9.0601) * (x6 - 4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hq : 0 ≤ (x1 - 4) * (6.3504 - x1) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [h1, h2, h3, h4, hq, hx1a, hx1b, hx3a, hx3b, hx6a, hx6b]
  · have h4 : (x1 + x3 - 9.0601) * (6.3504 - x6) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    have h5 : x1 * (6.3504 - x3) ≥ 0 := mul_nonneg (by linarith) (by linarith)
    have hq : 0 ≤ (x1 - 5) ^ 2 := sq_nonneg _
    nlinarith only [h1, h2, h3, h4, h5, hq, hx1a, hx1b, hx3a, hx3b, hx6a, hx6b]

/-- Strict positivity `0 < dihY` when `y4 ≥ 3.01` and `(y5 ≤ 3.01, y6 ≤ 2.52)` OR `(y5 ≤ 2.52, y6 ≤ 3.01)`. -/
private theorem dihY_pos_of_diag_ge_301_pro {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4)
    (hy5 : 2 ≤ y5) (hy6 : 2 ≤ y6)
    (h56 : (y5 ≤ 3.01 ∧ y6 ≤ 2.52) ∨ (y5 ≤ 2.52 ∧ y6 ≤ 3.01)) :
    0 < dihY y1 y2 y3 y4 y5 y6 := by
  by_cases hd4 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) < 0
  · linarith [dihY_gt_pi_div_two_of_deltaX4_neg hd4, Real.pi_pos]
  · have hd4' : 0 ≤ deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := le_of_not_gt hd4
    have hd4_le : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ≤ 25 := by
      rcases h56 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · exact deltaX4_le_25_of_diag_ge_301_pro hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 h5 hy6 h6
      · rw [← deltaX4_sym]
        exact deltaX4_le_25_of_diag_ge_301_pro hy1 hy1' hy3 hy3' hy2 hy2' hy4 hy6 h6 hy5 h5
    have hu1 : 48 ≤ upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
      rcases h56 with ⟨_, h6⟩ | ⟨_, h6⟩
      · exact upsX_ge_48_of_box hy1 hy1' hy2 hy2' hy6 h6
      · exact upsX_ge_48_of_box301 hy1 hy1' hy2 hy2' hy6 h6
    have hu2 : 48 ≤ upsX (y1 * y1) (y3 * y3) (y5 * y5) := by
      rcases h56 with ⟨h5, _⟩ | ⟨h5, _⟩
      · exact upsX_ge_48_of_box301 hy1 hy1' hy3 hy3' hy5 h5
      · exact upsX_ge_48_of_box hy1 hy1' hy3 hy3' hy5 h5
    have hid := four_x1_deltaX_add_deltaX4_sq (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    have h4xd_pos : 0 < 4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      nlinarith only [hd4', hd4_le, hu1, hu2, hid]
    have hsq_pos : 0 < Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :=
      Real.sqrt_pos.mpr h4xd_pos
    unfold dihY dihXf
    linarith [neg_pi_div_two_lt_atn2 (y := -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) hsq_pos]

/-- Helper: at any vertex `k` of `v ∈ Poly5G e0_hi d_min`, one of the two incident edges is `≤ 3.01`
and the other is `≤ 2.52`. -/
private lemma poly5G_adj_edges_pro {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (k : Fin 5) :
    (dist (v k) (v (k + 4)) ≤ 3.01 ∧ dist (v k) (v (k + 1)) ≤ 2.52) ∨
    (dist (v k) (v (k + 4)) ≤ 2.52 ∧ dist (v k) (v (k + 1)) ≤ 3.01) := by
  have he4 : dist (v k) (v (k + 4)) ≤ edgeHi5 e0_hi (k + 4) := by
    have h := (hv.2.1 (k + 4)).2; rw [f5_41, dist_comm] at h; exact h
  have he1 : dist (v k) (v (k + 1)) ≤ edgeHi5 e0_hi k := (hv.2.1 k).2
  by_cases hk0 : k = 0
  · right
    have h4ne : k + 4 ≠ 0 := by subst hk0; decide
    unfold edgeHi5 at he4 he1
    simp only [h4ne, ↓reduceIte] at he4
    exact ⟨he4, le_trans he1 (by rw [if_pos hk0]; exact he_hi)⟩
  · left
    unfold edgeHi5 at he1
    simp only [hk0, ↓reduceIte] at he1
    exact ⟨le_trans he4 (edgeHi5_le he_hi (k + 4)), he1⟩

/-- If `tau5 v < 1.40` on `Poly5 d_min`, then `∑ poly5Angle v i < 4 * π`, so `∃ i, poly5Angle v i < π`! -/
lemma exists_angle_lt_pi {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min) {v : Fin 5 → V3}
    (hv : v ∈ Poly5G e0_hi d_min) (htau : tau5 v < 1.40) :
    ∃ i : Fin 5, poly5Angle v i < Real.pi := by
  have hsum_le : (∑ i : Fin 5, poly5Angle v i) ≤ ∑ i : Fin 5, rhoV ‖v i‖ * poly5Angle v i := by
    refine Finset.sum_le_sum fun i _ => ?_
    have ha_nn : 0 ≤ poly5Angle v i := by
      rw [poly5Angle_eq_dihTri_adj_G he hd hv i,
          dihTri_eq_arccos (poly5G_cross3_pos he hd hv (fin5_ne_add i (by decide)))
            (poly5G_cross3_pos he hd hv (fin5_ne_add i (by decide)))]
      exact Real.arccos_nonneg _
    have hr := rhoV_ge_one (hv.1 i).1
    nlinarith
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsol_lt : sol0V < 0.58 := sol0V_bounds.2
  have hlt4 : (∑ i : Fin 5, poly5Angle v i) < 4 * Real.pi := by
    unfold tau5 at htau; linarith
  by_contra hall
  push Not at hall
  have hge5 : 5 * Real.pi ≤ ∑ i : Fin 5, poly5Angle v i := by
    have : ∑ _i : Fin 5, Real.pi ≤ ∑ i : Fin 5, poly5Angle v i :=
      Finset.sum_le_sum fun i _ => hall i
    simpa [Finset.sum_const, Finset.card_fin] using this
  linarith [Real.pi_pos]

/-- Positive derivative at `0` implies strictly greater than `f 0` on a right neighborhood `(0, ε)`. -/
lemma eventually_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : 0 < d) :
    ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), f 0 < f t := by
  have htend := hf.tendsto_slope_zero_right
  have hev := htend.eventually (lt_mem_nhds hd)
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
  have htpos' : (0 : ℝ) < t := htpos
  simp only [smul_eq_mul, zero_add] at ht
  have hdiff : 0 < f t - f 0 := pos_of_mul_pos_right ht (inv_pos.mpr htpos').le
  linarith

/-- Negative derivative at `0` implies strictly less than `f 0` on a right neighborhood `(0, ε)`. -/
lemma eventually_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : d < 0) :
    ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), f t < f 0 := by
  have h := eventually_gt_of_hasDerivAt_pos hf.neg (neg_pos.mpr hd)
  filter_upwards [h] with t ht
  change -(f 0) < -(f t) at ht
  linarith

/-- Convert `∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), P t` into `∃ t > 0, P t`. -/
lemma exists_pos_of_eventually_nhdsWithin {P : ℝ → Prop}
    (h : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), P t) : ∃ t : ℝ, 0 < t ∧ P t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hP⟩ := h
  refine ⟨ε / 2, half_pos hε, hP ?_ (half_pos hε)⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  linarith

/-! ## 2. Move 1 — Radial Scaling (`v k ↦ (1 - t) • v k`) -/

/-- **Move 1**: If `v` minimizes `tau5` on `Poly5 d_min`, all diagonals are `> 3.01`,
and BOTH edges incident to `v k` are strictly `> 2`, then `‖v k‖ = 2`! -/
theorem norm_eq_two_of_both_edges_gt_two {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01)
    (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (hmin : ∀ w ∈ Poly5G e0_hi d_min, tau5 v ≤ tau5 w)
    (hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i + 2)))
    (k : Fin 5)
    (he_next : 2 < dist (v k) (v (k + 1)))
    (he_prev : 2 < dist (v (k + 4)) (v k)) :
    ‖v k‖ = 2 := by
  by_contra hne
  have hgt : 2 < ‖v k‖ := lt_of_le_of_ne (hv.1 k).1 (Ne.symm hne)
  let v' : ℝ → Fin 5 → V3 := fun t => Function.update v k ((1 - t) • v k)
  have hv'_cont : Continuous v' := by
    rw [continuous_pi_iff]
    intro i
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
  have hev_e4_lo : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 2 < dist (v (k + 4)) ((1 - t) • v k) := by
    have hc : Continuous (fun t : ℝ => dist (v (k + 4)) ((1 - t) • v k)) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using he_prev))).filter_mono nhdsWithin_le_nhds
  have hev_e4_hi := hdist_dec (v (k + 4)) (hv.1 (k + 4)).1 (hv.1 (k + 4)).2 (by rw [dist_comm]; exact he_prev.le)
  have hev_diag : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 5, 3.01 < dist (v' t i) (v' t (i + 2)) := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun t : ℝ => dist (v' t i) (v' t (i + 2))) :=
      ((continuous_apply i).comp hv'_cont).dist ((continuous_apply (i + 2)).comp hv'_cont)
    exact (hc.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [hv'0]; exact hdiag i))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht_pos, ht1, htnorm, he1_lo, he1_hi, he4_lo, he4_hi, htdiag⟩ :=
    exists_pos_of_eventually_nhdsWithin (hev_t1.and (hev_norm.and (hev_e1_lo.and (hev_e1_hi.and
      (hev_e4_lo.and (hev_e4_hi.and hev_diag))))))
  have hstep : ∀ x : Fin 5, v' t x = (if x = k then (1 - t) else 1) • v x := by
    intro x; by_cases hxk : x = k
    · rw [hxk]; simp [v']
    · simp [v', hxk]
  have hdih_eq : ∀ a b c : Fin 5, dihTri (v' t a) (v' t b) (v' t c) = dihTri (v a) (v b) (v c) := by
    intro a b c
    rw [hstep a, hstep b, hstep c]
    have ha : 0 < (if a = k then (1 - t) else 1) := by split_ifs <;> linarith
    have hb : 0 < (if b = k then (1 - t) else 1) := by split_ifs <;> linarith
    have hc : 0 < (if c = k then (1 - t) else 1) := by split_ifs <;> linarith
    rw [dihTri_smul_a ha, dihTri_smul_b hb, dihTri_smul_c hc]
  have hang_eq : ∀ i : Fin 5, poly5Angle (v' t) i = poly5Angle v i := by
    intro i; unfold poly5Angle; rw [hdih_eq, hdih_eq, hdih_eq]
  have hmem : v' t ∈ Poly5G e0_hi d_min := by
    refine ⟨?_, ?_, ?_, ?_, fun i => by rw [hang_eq]; exact hv.2.2.2.2 i⟩
    · intro i; by_cases hik : i = k
      · rw [hik]; simp only [v', Function.update_self]
        refine ⟨htnorm.le, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht1]
        nlinarith [(hv.1 k).1, (hv.1 k).2]
      · simp only [v', Function.update_of_ne hik]; exact hv.1 i
    · intro i
      by_cases hi1 : i = k
      · rw [hi1]
        have hne1 : k + 1 ≠ k := (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0)).symm
        simp only [v', Function.update_self, Function.update_of_ne hne1]
        exact ⟨he1_lo.le, le_trans he1_hi.le (hv.2.1 k).2⟩
      · by_cases hi4 : i = k + 4
        · rw [hi4, f5_41]
          have hne4 : k + 4 ≠ k := (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0)).symm
          simp only [v', Function.update_self, Function.update_of_ne hne4]
          rw [dist_comm (v (k + 4)) ((1 - t) • v k)] at he4_lo ⊢
          have he4_ub : dist (v k) (v (k + 4)) ≤ edgeHi5 e0_hi (k + 4) := by
            have h := (hv.2.1 (k + 4)).2; rw [f5_41, dist_comm] at h; exact h
          exact ⟨he4_lo.le, le_trans he4_hi.le he4_ub⟩
        · have hi1' : i + 1 ≠ k := f5_succ_ne i k hi4
          simp only [v', Function.update_of_ne hi1, Function.update_of_ne hi1']
          exact hv.2.1 i
    · intro i; exact le_trans hd_hi (htdiag i).le
    · intro a b c hcyc
      rw [hstep a, hstep b, hstep c, det3_smul_left, det3_smul_mid, det3_smul_right]
      have ha : 0 ≤ (if a = k then (1 - t) else 1) := by split_ifs <;> linarith
      have hb : 0 ≤ (if b = k then (1 - t) else 1) := by split_ifs <;> linarith
      have hc : 0 ≤ (if c = k then (1 - t) else 1) := by split_ifs <;> linarith
      have hdet := hv.2.2.2.1 a b c hcyc
      positivity
  have hang_pos : 0 < poly5Angle v k := by
    rw [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv k]; unfold dihTri
    have h301 : 3.01 ≤ dist (v (k + 1)) (v (k + 4)) := by
      have h := (hdiag (k + 4)).le; rw [f5_42, dist_comm] at h; exact h
    have he4_lo : 2 ≤ dist (v k) (v (k + 4)) := by
      have h := (hv.2.1 (k + 4)).1; rw [f5_41, dist_comm] at h; exact h
    exact dihY_pos_of_diag_ge_301_pro (hv.1 k).1 (hv.1 k).2 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2
      (hv.1 (k + 4)).1 (hv.1 (k + 4)).2 h301 he4_lo (hv.2.1 k).1 (poly5G_adj_edges_pro he_hi hv k)
  have hnorm_lt : ‖v' t k‖ < ‖v k‖ := by
    simp only [v', Function.update_self, norm_smul, Real.norm_eq_abs, abs_of_pos ht1]
    nlinarith [(hv.1 k).1]
  have htau_lt : tau5 (v' t) < tau5 v := by
    unfold tau5
    have hdiff : (∑ i : Fin 5, rhoV ‖v' t i‖ * poly5Angle (v' t) i) <
        ∑ i : Fin 5, rhoV ‖v i‖ * poly5Angle v i := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨k, Finset.mem_univ k, ?_⟩
      · rw [hang_eq i]
        by_cases hik : i = k
        · rw [hik]; exact le_of_lt (mul_lt_mul_of_pos_right (rhoV_strictMono hnorm_lt) hang_pos)
        · simp [v', Function.update_of_ne hik]
      · rw [hang_eq k]
        exact mul_lt_mul_of_pos_right (rhoV_strictMono hnorm_lt) hang_pos
    linarith
  linarith [hmin (v' t) hmem]

/-! ## 3. Move 2 — Great-Circle Slide of a Flat Vertex (`poly5Angle v k = π`) -/

/-- Helper: if `det3 v a b = 0`, `dot3 (v × a) (v × b) < 0`, `dot3 v a > 0`, `dot3 v b > 0`,
and `‖v‖ > 0`, then `v` is a strictly positive linear combination `c1 • a + c2 • b` (`c1 > 0, c2 > 0`),
and there exists a unit vector `u` in `span {a, b}` orthogonal to `v` with `dot3 u a > 0` and `dot3 u b < 0`! -/
lemma flat_vertex_cone_decomp {v a b : V3}
    (hv : 0 < ‖v‖) (hva : 0 < ‖cross3 v a‖) (hvb : 0 < ‖cross3 v b‖)
    (hdet : det3 v a b = 0)
    (hneg : dot3 (cross3 v a) (cross3 v b) < 0)
    (hdenom_pos : 0 < ‖cross3 v b‖ * dot3 v a + ‖cross3 v a‖ * dot3 v b) :
    ∃ (c1 c2 : ℝ) (u : V3),
      0 < c1 ∧ 0 < c2 ∧ v = c1 • a + c2 • b ∧
      dot3 u u = 1 ∧ dot3 u v = 0 ∧
      0 < dot3 u a ∧ dot3 u b < 0 ∧
      ∃ α β : ℝ, u = α • a + β • b := by
  set pa : V3 := (‖v‖ ^ 2) • a - (dot3 v a) • v
  set pb : V3 := (‖v‖ ^ 2) • b - (dot3 v b) • v
  have hpa_norm : dot3 pa pa = ‖v‖ ^ 2 * ‖cross3 v a‖ ^ 2 := by
    have hcr : ‖cross3 v a‖ ^ 2 = ‖v‖ ^ 2 * ‖a‖ ^ 2 - dot3 v a ^ 2 := by
      rw [← dot3_self (cross3 v a), dot3_cross3_cross3, dot3_self, dot3_self, dot3_comm a v]; ring
    rw [hcr]
    change dot3 ((‖v‖ ^ 2) • a - (dot3 v a) • v) ((‖v‖ ^ 2) • a - (dot3 v a) • v) = _
    rw [dot3_sub_left, dot3_sub_right, dot3_sub_right,
        dot3_smul_left, dot3_smul_left, dot3_smul_left, dot3_smul_left,
        dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
        dot3_self, dot3_self, dot3_comm a v]
    ring
  have hpb_norm : dot3 pb pb = ‖v‖ ^ 2 * ‖cross3 v b‖ ^ 2 := by
    have hcr : ‖cross3 v b‖ ^ 2 = ‖v‖ ^ 2 * ‖b‖ ^ 2 - dot3 v b ^ 2 := by
      rw [← dot3_self (cross3 v b), dot3_cross3_cross3, dot3_self, dot3_self, dot3_comm b v]; ring
    rw [hcr]
    change dot3 ((‖v‖ ^ 2) • b - (dot3 v b) • v) ((‖v‖ ^ 2) • b - (dot3 v b) • v) = _
    rw [dot3_sub_left, dot3_sub_right, dot3_sub_right,
        dot3_smul_left, dot3_smul_left, dot3_smul_left, dot3_smul_left,
        dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
        dot3_self, dot3_self, dot3_comm b v]
    ring
  have hpab_dot : dot3 pa pb = ‖v‖ ^ 2 * dot3 (cross3 v a) (cross3 v b) := by
    rw [dot3_cross3_cross3, dot3_self]
    change dot3 ((‖v‖ ^ 2) • a - (dot3 v a) • v) ((‖v‖ ^ 2) • b - (dot3 v b) • v) = _
    rw [dot3_sub_left, dot3_sub_right, dot3_sub_right,
        dot3_smul_left, dot3_smul_left, dot3_smul_left, dot3_smul_left,
        dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
        dot3_self, dot3_comm a v]
    ring
  have hdot_eq : dot3 (cross3 v a) (cross3 v b) = -(‖cross3 v a‖ * ‖cross3 v b‖) := by
    have hid := four_x1_deltaX_add_deltaX4_sq (‖v‖^2) (‖a‖^2) (‖b‖^2) (dist a b ^ 2) (dist v b ^ 2) (dist v a ^ 2)
    rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4,
        ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX, hdet] at hid
    nlinarith [mul_pos hva hvb]
  set lam1 := ‖cross3 v b‖
  set lam2 := ‖cross3 v a‖
  have hlin0 : lam1 • pa + lam2 • pb = 0 := by
    have hsq0 : ‖lam1 • pa + lam2 • pb‖ ^ 2 = 0 := by
      rw [← dot3_self, dot3_add_left, dot3_add_right, dot3_add_right,
          dot3_smul_left, dot3_smul_left, dot3_smul_left, dot3_smul_left,
          dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
          dot3_comm pb pa, hpa_norm, hpb_norm, hpab_dot, hdot_eq]
      dsimp only [lam1, lam2]; ring
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  set denom := lam1 * dot3 v a + lam2 * dot3 v b
  have hv_eq : v = (lam1 * ‖v‖ ^ 2 / denom) • a + (lam2 * ‖v‖ ^ 2 / denom) • b := by
    have hexp : (denom • v) = (lam1 * ‖v‖ ^ 2) • a + (lam2 * ‖v‖ ^ 2) • b := by
      ext i
      have hi := congrArg (fun x : V3 => x.ofLp i) hlin0
      simp only [pa, pb, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi
      simp only [denom, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    ext i
    have hi := congrArg (fun x : V3 => x.ofLp i) hexp
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [hdenom_pos.ne']
    linarith
  set nrm := ‖v‖ * ‖cross3 v a‖
  have hnrm_pos : 0 < nrm := mul_pos hv hva
  set u : V3 := nrm⁻¹ • pa
  have hu1 : dot3 u u = 1 := by
    rw [dot3_smul_left, dot3_smul_right, hpa_norm]
    have hva' : ‖cross3 v a‖ ≠ 0 := hva.ne'
    dsimp only [nrm, lam2]; field_simp [hv.ne', hva']
  have huv : dot3 u v = 0 := by
    rw [dot3_smul_left]
    have hpav : dot3 pa v = 0 := by
      change dot3 ((‖v‖ ^ 2) • a - (dot3 v a) • v) v = 0
      rw [dot3_sub_left, dot3_smul_left, dot3_smul_left, dot3_self, dot3_comm a v]; ring
    rw [hpav, mul_zero]
  have hua : 0 < dot3 u a := by
    rw [dot3_smul_left]
    have hpaa : dot3 pa a = ‖cross3 v a‖ ^ 2 := by
      rw [← dot3_self (cross3 v a), dot3_cross3_cross3, dot3_self]
      change dot3 ((‖v‖ ^ 2) • a - (dot3 v a) • v) a = _
      rw [dot3_sub_left, dot3_smul_left, dot3_smul_left, dot3_comm a v]
    rw [hpaa]; positivity
  have hub : dot3 u b < 0 := by
    rw [dot3_smul_left]
    have hpab : dot3 pa b = dot3 (cross3 v a) (cross3 v b) := by
      rw [dot3_cross3_cross3, dot3_self]
      change dot3 ((‖v‖ ^ 2) • a - (dot3 v a) • v) b = _
      rw [dot3_sub_left, dot3_smul_left, dot3_smul_left, dot3_comm a v]; ring
    rw [hpab]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hnrm_pos) hneg
  refine ⟨lam1 * ‖v‖ ^ 2 / denom, lam2 * ‖v‖ ^ 2 / denom, u,
    by positivity, by positivity, hv_eq, hu1, huv, hua, hub,
    nrm⁻¹ * (‖v‖ ^ 2 - dot3 v a * (lam1 * ‖v‖ ^ 2 / denom)),
    nrm⁻¹ * (-(dot3 v a * (lam2 * ‖v‖ ^ 2 / denom))), ?_⟩
  ext i
  have hvi := congrArg (fun x : V3 => x.ofLp i) hv_eq
  simp only [u, pa, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hvi ⊢
  rw [hvi]; ring

/-- Core great-circle slide lemma (parametrized by which adjacent edge is `= 2` vs `> 2`). -/
private lemma flat_slide_core {e0_hi d_min : ℝ} (he_lo : 2.52 ≤ e0_hi) (he_hi : e0_hi ≤ 3.01)
    (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (hlex : ∀ w ∈ Poly5G e0_hi d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w)
    (hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i + 2)))
    (k : Fin 5) (hflat : poly5Angle v k = Real.pi)
    (a_idx b_idx : Fin 5)
    (hab_pair : (a_idx = k + 1 ∧ b_idx = k + 4) ∨ (a_idx = k + 4 ∧ b_idx = k + 1))
    (hgt_a : 2 < dist (v k) (v a_idx))
    (heq_b : dist (v k) (v b_idx) = 2) : False := by
  have hvk_pos : 0 < ‖v k‖ := by linarith [(hv.1 k).1]
  have hne_a : k ≠ a_idx := by
    rcases hab_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact fin5_ne_add k (by decide)
  have hne_b : k ≠ b_idx := by
    rcases hab_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact fin5_ne_add k (by decide)
  have hca := poly5G_cross3_pos he_hi hd_lo hv hne_a
  have hcb := poly5G_cross3_pos he_hi hd_lo hv hne_b
  have hdih_pi : dihTri (v k) (v a_idx) (v b_idx) = Real.pi := by
    have h0 := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv k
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
  have hdenom_pos : 0 < ‖cross3 (v k) (v b_idx)‖ * dot3 (v k) (v a_idx) +
      ‖cross3 (v k) (v a_idx)‖ * dot3 (v k) (v b_idx) := by
    have he_a : dist (v k) (v a_idx) ≤ 3.01 := by
      rcases hab_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact le_trans (hv.2.1 k).2 (edgeHi5_le he_hi k)
      · have h := (hv.2.1 (k + 4)).2; rw [f5_41, dist_comm] at h
        exact le_trans h (edgeHi5_le he_hi (k + 4))
    have hda_ge : (-0.53005 : ℝ) ≤ dot3 (v k) (v a_idx) := by
      have hlaw := dist_sq_eq_dot3 (v k) (v a_idx)
      have h1 : (4 : ℝ) ≤ ‖v k‖ ^ 2 := by nlinarith only [(hv.1 k).1]
      have h2 : (4 : ℝ) ≤ ‖v a_idx‖ ^ 2 := by nlinarith only [(hv.1 a_idx).1]
      have h3 : dist (v k) (v a_idx) ^ 2 ≤ 9.0601 := by nlinarith only [he_a, dist_nonneg (x := v k) (y := v a_idx)]
      linarith
    have hdb_ge : (2 : ℝ) ≤ dot3 (v k) (v b_idx) := by
      have hlaw := dist_sq_eq_dot3 (v k) (v b_idx)
      rw [heq_b] at hlaw
      have h1 : (4 : ℝ) ≤ ‖v k‖ ^ 2 := by nlinarith only [(hv.1 k).1]
      have h2 : (4 : ℝ) ≤ ‖v b_idx‖ ^ 2 := by nlinarith only [(hv.1 b_idx).1]
      linarith
    have hca_ge : (3.4 : ℝ) ≤ ‖cross3 (v k) (v a_idx)‖ := by
      have hu := upsX_ge_48_of_box301 (hv.1 k).1 (hv.1 k).2 (hv.1 a_idx).1 (hv.1 a_idx).2 hgt_a.le he_a
      have h4 := four_norm_cross3_sq_eq_upsX (v k) (v a_idx)
      have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
      simp only [hsq] at hu
      nlinarith only [hu, h4, hca]
    have hcb_le : ‖cross3 (v k) (v b_idx)‖ ≤ 6.4 := by
      have h4 := four_norm_cross3_sq_eq_upsX (v k) (v b_idx)
      have hlaw : upsX (‖v k‖ ^ 2) (‖v b_idx‖ ^ 2) (dist (v k) (v b_idx) ^ 2) ≤ 4 * (‖v k‖ ^ 2 * ‖v b_idx‖ ^ 2) := by
        unfold upsX; nlinarith [sq_nonneg (‖v k‖ ^ 2 + ‖v b_idx‖ ^ 2 - dist (v k) (v b_idx) ^ 2)]
      have h1 : ‖v k‖ ^ 2 ≤ 6.3504 := by nlinarith only [(hv.1 k).1, (hv.1 k).2]
      have h2 : ‖v b_idx‖ ^ 2 ≤ 6.3504 := by nlinarith only [(hv.1 b_idx).1, (hv.1 b_idx).2]
      nlinarith only [h4, hlaw, h1, h2, hcb]
    nlinarith only [hda_ge, hdb_ge, hca_ge, hcb_le, hcb]
  obtain ⟨c1, c2, u, hc1, hc2, hvk_eq, hu1, huv, hua, hub, α, β, hu_eq⟩ :=
    flat_vertex_cone_decomp hvk_pos hca hcb hdet0 hneg_dot hdenom_pos
  let vk_slide : ℝ → V3 := fun t => Real.cos t • v k + (‖v k‖ * Real.sin t) • u
  let v' : ℝ → Fin 5 → V3 := fun t => Function.update v k (vk_slide t)
  have hnorm_slide : ∀ t : ℝ, ‖vk_slide t‖ = ‖v k‖ := by
    intro t
    have hsq : ‖vk_slide t‖ ^ 2 = ‖v k‖ ^ 2 := by
      rw [← dot3_self, ← dot3_self]
      unfold vk_slide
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
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hc1))).filter_mono nhdsWithin_le_nhds
  have hev_c2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < Real.cos t * c2 + ‖v k‖ * Real.sin t * β := by
    have hc : Continuous (fun t => Real.cos t * c2 + ‖v k‖ * Real.sin t * β) := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hc2))).filter_mono nhdsWithin_le_nhds
  have hev_diag : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 5, 3.01 < dist (v' t i) (v' t (i + 2)) := by
    rw [Filter.eventually_all]; intro i
    have hc : Continuous (fun t => dist (v' t i) (v' t (i + 2))) :=
      ((continuous_apply i).comp hv'_cont).dist ((continuous_apply (i + 2)).comp hv'_cont)
    exact (hc.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [hv'0]; exact hdiag i))).filter_mono nhdsWithin_le_nhds
  have hev_ang : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 5, poly5Angle (v' t) i < 2 * Real.pi := by
    rw [Filter.eventually_all]; intro i
    have hc : ContinuousAt (fun t => poly5Angle (v' t) i) 0 :=
      (hv'0 ▸ continuousAt_poly5Angle_G he_hi hd_lo hv i).comp (hv'_cont.continuousAt (x := (0 : ℝ)))
    exact (hc.eventually (gt_mem_nhds (by dsimp only; rw [hv'0]; linarith [hv.2.2.2.2 i, Real.pi_pos]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, _ht_pos, ha_lt, ha_gt2, hb_gt2, hb_le, htc1, htc2, htdiag, htang⟩ :=
    exists_pos_of_eventually_nhdsWithin (hev_a_lt.and (hev_a_gt2.and (hev_b_gt2.and
      (hev_b_le.and (hev_c1.and (hev_c2.and (hev_diag.and hev_ang)))))))
  set γ1 := Real.cos t * c1 + ‖v k‖ * Real.sin t * α
  set γ2 := Real.cos t * c2 + ‖v k‖ * Real.sin t * β
  have hcomb : vk_slide t = γ1 • v a_idx + γ2 • v b_idx := hslide_comb t
  have hnorm' : ∀ i : Fin 5, 2 ≤ ‖v' t i‖ ∧ ‖v' t i‖ ≤ 2.52 := by
    intro i; by_cases hik : i = k
    · rw [hik]; simp only [v', Function.update_self, hnorm_slide]; exact hv.1 k
    · simp only [v', Function.update_of_ne hik]; exact hv.1 i
  have hedge' : ∀ i : Fin 5, 2 ≤ dist (v' t i) (v' t (i + 1)) ∧ dist (v' t i) (v' t (i + 1)) ≤ edgeHi5 e0_hi i := by
    intro i
    by_cases hi1 : i = k
    · rw [hi1]
      have hne1 : k + 1 ≠ k := (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0)).symm
      simp only [v', Function.update_self, Function.update_of_ne hne1]
      rcases hab_pair with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact ⟨ha_gt2.le, le_trans ha_lt.le (hv.2.1 k).2⟩
      · exact ⟨hb_gt2.le, le_trans hb_le.le (edgeHi5_ge he_lo k)⟩
    · by_cases hi4 : i = k + 4
      · rw [hi4, f5_41]
        have hne4 : k + 4 ≠ k := (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0)).symm
        simp only [v', Function.update_self, Function.update_of_ne hne4, dist_comm (v (k + 4))]
        rcases hab_pair with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact ⟨hb_gt2.le, le_trans hb_le.le (edgeHi5_ge he_lo (k + 4))⟩
        · have he4_ub : dist (v k) (v (k + 4)) ≤ edgeHi5 e0_hi (k + 4) := by
            have h := (hv.2.1 (k + 4)).2; rw [f5_41, dist_comm] at h; exact h
          exact ⟨ha_gt2.le, le_trans ha_lt.le he4_ub⟩
      · have hi1' : i + 1 ≠ k := f5_succ_ne i k hi4
        simp only [v', Function.update_of_ne hi1, Function.update_of_ne hi1']; exact hv.2.1 i
  have hdiag' : ∀ i : Fin 5, d_min ≤ dist (v' t i) (v' t (i + 2)) :=
    fun i => le_trans hd_hi (htdiag i).le
  have hdet' : ∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (v' t a) (v' t b) (v' t c) := by
    intro a b c hcyc
    have hshift_nonneg : ∀ p q : Fin 5, IsCyclic5 k p q → 0 ≤ det3 (vk_slide t) (v p) (v q) := by
      intro p q hkpq
      rw [hcomb, det3_add_left, det3_smul_left, det3_smul_left]
      have h1 : 0 ≤ det3 (v a_idx) (v p) (v q) := by
        have hcases : (a_idx = p ∨ a_idx = q) ∨ IsCyclic5 a_idx p q := by
          rcases hab_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact f5_cyc_adj1 k p q hkpq
          · exact f5_cyc_adj4 k p q hkpq
        rcases hcases with (rfl | rfl) | hc
        · rw [det3_self_left]
        · rw [det3_cyclic, det3_self_right]
        · exact hv.2.2.2.1 _ _ _ hc
      have h2 : 0 ≤ det3 (v b_idx) (v p) (v q) := by
        have hcases : (b_idx = p ∨ b_idx = q) ∨ IsCyclic5 b_idx p q := by
          rcases hab_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact f5_cyc_adj4 k p q hkpq
          · exact f5_cyc_adj1 k p q hkpq
        rcases hcases with (rfl | rfl) | hc
        · rw [det3_self_left]
        · rw [det3_cyclic, det3_self_right]
        · exact hv.2.2.2.1 _ _ _ hc
      positivity
    have hdist_abc := f5_cyc_ne a b c hcyc
    by_cases ha : a = k
    · rw [ha]
      simp only [v', Function.update_self, Function.update_of_ne (ha ▸ hdist_abc.1.symm),
                 Function.update_of_ne (ha ▸ hdist_abc.2.2)]
      exact hshift_nonneg b c (ha ▸ hcyc)
    · by_cases hb : b = k
      · rw [hb]
        simp only [v', Function.update_self, Function.update_of_ne ha,
                   Function.update_of_ne (hb ▸ hdist_abc.2.1.symm)]
        rw [det3_cyclic]; exact hshift_nonneg c a (f5_cyc_rot _ _ _ (hb ▸ hcyc))
      · by_cases hc : c = k
        · rw [hc]
          simp only [v', Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]
          rw [det3_cyclic, det3_cyclic]; exact hshift_nonneg a b (f5_cyc_rot _ _ _ (f5_cyc_rot _ _ _ (hc ▸ hcyc)))
        · simp only [v', Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc]
          exact hv.2.2.2.1 a b c hcyc
  have hmem : v' t ∈ Poly5G e0_hi d_min := by
    refine ⟨hnorm', hedge', hdiag', hdet', fun i => ?_⟩
    have hcr := fun {x y : Fin 5} (hxy : x ≠ y) => cross3_pos_of_bounds_G he_hi hd_lo hnorm' hedge' hdiag' hxy
    exact angle_sum3_le_pi_of_lt_two_pi (by linarith [(hnorm' i).1])
      (hcr (fin5_ne_add i (by decide))) (hcr (fin5_ne_add i (by decide)))
      (hcr (fin5_ne_add i (by decide))) (hcr (fin5_ne_add i (by decide)))
      (hdet' _ _ _ (isCyclic5_shift i 1 2 (by decide)))
      (hdet' _ _ _ (isCyclic5_shift i 2 3 (by decide)))
      (hdet' _ _ _ (isCyclic5_shift i 3 4 (by decide)))
      (hdet' _ _ _ (isCyclic5_shift i 1 4 (by decide)))
      (htang i)
  have htau_eq : tau5 (v' t) = tau5 v := by
    rw [tau5_eq_ear_add_rest_G he_hi hd_lo hmem k, tau5_eq_ear_add_rest_G he_hi hd_lo hv k]
    have hne1 : k + 1 ≠ k := (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0)).symm
    have hne2 : k + 2 ≠ k := (fin5_ne_add k (by decide : (2 : Fin 5) ≠ 0)).symm
    have hne3 : k + 3 ≠ k := (fin5_ne_add k (by decide : (3 : Fin 5) ≠ 0)).symm
    have hne4 : k + 4 ≠ k := (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0)).symm
    simp only [v', Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2,
               Function.update_of_ne hne3, Function.update_of_ne hne4]
    have hflat_tau : ∀ x : V3, ∀ p1 p4 : ℝ, 0 < p1 → 0 < p4 →
        x = p1 • v a_idx + p4 • v b_idx → ‖x‖ = ‖v k‖ →
        0 < ‖cross3 x (v (k + 1))‖ → 0 < ‖cross3 x (v (k + 4))‖ →
        tauTri x (v (k + 1)) (v (k + 4)) = rhoV ‖v k‖ * Real.pi - (Real.pi + sol0V) := by
      intro x p1 p4 hp1 hp4 hx hnx hcx1 hcx4
      rw [tauTri_eq_rho_sum, hnx]
      have hc14 := poly5G_cross3_pos he_hi hd_lo hv (f5_1_ne_4 k)
      have hx_ab : ∀ r1 r4 : ℝ, 0 < r1 → 0 < r4 → x = r1 • v (k + 1) + r4 • v (k + 4) →
          dihTri x (v (k + 1)) (v (k + 4)) = Real.pi ∧
          dihTri (v (k + 1)) (v (k + 4)) x = 0 ∧
          dihTri (v (k + 4)) x (v (k + 1)) = 0 := by
        intro r1 r4 hr1 hr4 hxr
        have hcross_1x : cross3 (v (k + 1)) x = r4 • cross3 (v (k + 1)) (v (k + 4)) := by
          ext i; fin_cases i <;> simp [cross3, hxr, PiLp.add_apply, PiLp.smul_apply] <;> ring
        have hcross_4x : cross3 (v (k + 4)) x = r1 • cross3 (v (k + 4)) (v (k + 1)) := by
          ext i; fin_cases i <;> simp [cross3, hxr, PiLp.add_apply, PiLp.smul_apply] <;> ring
        have hcross_x1 : cross3 x (v (k + 1)) = (-r4) • cross3 (v (k + 1)) (v (k + 4)) := by
          rw [cross3_anticomm, hcross_1x]; ext i; simp [PiLp.smul_apply]
        have hcross_x4 : cross3 x (v (k + 4)) = r1 • cross3 (v (k + 1)) (v (k + 4)) := by
          rw [cross3_anticomm, hcross_4x, cross3_anticomm (v (k + 4)) (v (k + 1))]
          ext i; simp [PiLp.smul_apply]
        refine ⟨?_, ?_, ?_⟩
        · rw [dihTri_eq_arccos hcx1 hcx4, hcross_x1, hcross_x4,
              dot3_smul_left, dot3_smul_right, dot3_self,
              norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_neg, abs_of_pos hr4, abs_of_pos hr1]
          have hval : (-r4 * (r1 * ‖cross3 (v (k + 1)) (v (k + 4))‖ ^ 2)) /
              (r4 * ‖cross3 (v (k + 1)) (v (k + 4))‖ * (r1 * ‖cross3 (v (k + 1)) (v (k + 4))‖)) = -1 := by
            field_simp [hr1.ne', hr4.ne', hc14.ne']
          rw [hval, Real.arccos_neg_one]
        · have hc1x : 0 < ‖cross3 (v (k + 1)) x‖ := by rw [cross3_anticomm, norm_neg]; exact hcx1
          rw [dihTri_eq_arccos hc14 hc1x, hcross_1x, dot3_smul_right, dot3_self,
              norm_smul, Real.norm_eq_abs, abs_of_pos hr4]
          have hval : (r4 * ‖cross3 (v (k + 1)) (v (k + 4))‖ ^ 2) /
              (‖cross3 (v (k + 1)) (v (k + 4))‖ * (r4 * ‖cross3 (v (k + 1)) (v (k + 4))‖)) = 1 := by
            field_simp [hr4.ne', hc14.ne']
          rw [hval, Real.arccos_one]
        · have hc4x : 0 < ‖cross3 (v (k + 4)) x‖ := by rw [cross3_anticomm, norm_neg]; exact hcx4
          have hc41 : 0 < ‖cross3 (v (k + 4)) (v (k + 1))‖ := by rw [cross3_anticomm, norm_neg]; exact hc14
          rw [dihTri_eq_arccos hc4x hc41, hcross_4x, dot3_smul_left, dot3_self,
              norm_smul, Real.norm_eq_abs, abs_of_pos hr1]
          have hval : (r1 * ‖cross3 (v (k + 4)) (v (k + 1))‖ ^ 2) /
              (r1 * ‖cross3 (v (k + 4)) (v (k + 1))‖ * ‖cross3 (v (k + 4)) (v (k + 1))‖) = 1 := by
            field_simp [hr1.ne', hc41.ne']
          rw [hval, Real.arccos_one]
      have h3 : dihTri x (v (k + 1)) (v (k + 4)) = Real.pi ∧
          dihTri (v (k + 1)) (v (k + 4)) x = 0 ∧ dihTri (v (k + 4)) x (v (k + 1)) = 0 := by
        rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx_ab p1 p4 hp1 hp4 hx
        · exact hx_ab p4 p1 hp4 hp1 (by rw [add_comm]; exact hx)
      rw [h3.1, h3.2.1, h3.2.2]; ring
    have hc_s1 := poly5G_cross3_pos he_hi hd_lo hmem (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0))
    have hc_s4 := poly5G_cross3_pos he_hi hd_lo hmem (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0))
    simp only [v', Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne4] at hc_s1 hc_s4
    have hc_v1 := poly5G_cross3_pos he_hi hd_lo hv (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0))
    have hc_v4 := poly5G_cross3_pos he_hi hd_lo hv (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0))
    rw [hflat_tau (vk_slide t) γ1 γ2 htc1 htc2 hcomb (hnorm_slide t) hc_s1 hc_s4,
        hflat_tau (v k) c1 c2 hc1 hc2 hvk_eq rfl hc_v1 hc_v4]
  have hbb_lt : bbIndex5 (v' t) < bbIndex5 v := by
    unfold bbIndex5
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases hi1 : i = k
      · rw [hi1] at hi ⊢
        have hne1 : k + 1 ≠ k := (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0)).symm
        simp only [v', Function.update_self, Function.update_of_ne hne1] at hi
        rcases hab_pair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> linarith
      · by_cases hi4 : i = k + 4
        · rw [hi4, f5_41] at hi ⊢
          have hne4 : k + 4 ≠ k := (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0)).symm
          simp only [v', Function.update_self, Function.update_of_ne hne4, dist_comm (v (k + 4))] at hi
          rcases hab_pair with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> linarith
        · have hi1' : i + 1 ≠ k := f5_succ_ne i k hi4
          simp only [v', Function.update_of_ne hi1, Function.update_of_ne hi1'] at hi
          exact hi
    · intro heq_set
      rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hmem_v : k + 4 ∈ Finset.univ.filter (fun i : Fin 5 => dist (v i) (v (i + 1)) = 2) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f5_41, dist_comm]; exact heq_b
        rw [← heq_set] at hmem_v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f5_41] at hmem_v
        have hne4 : k + 4 ≠ k := (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0)).symm
        simp only [v', Function.update_self, Function.update_of_ne hne4, dist_comm (v (k + 4))] at hmem_v
        linarith
      · have hmem_v : k ∈ Finset.univ.filter (fun i : Fin 5 => dist (v i) (v (i + 1)) = 2) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact heq_b
        rw [← heq_set] at hmem_v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem_v
        have hne1 : k + 1 ≠ k := (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0)).symm
        simp only [v', Function.update_self, Function.update_of_ne hne1] at hmem_v
        linarith
  have := hlex (v' t) hmem htau_eq
  omega

/-- **Move 2 (Flat-Vertex Edge Parity)**: At a lex-minimizer with all diagonals `> 3.01`,
a flat vertex `poly5Angle v k = π` CANNOT have one incident edge `= 2` and the other `> 2`! -/
theorem flat_vertex_edges_eq_or_gt {e0_hi d_min : ℝ} (he_lo : 2.52 ≤ e0_hi) (he_hi : e0_hi ≤ 3.01)
    (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (hlex : ∀ w ∈ Poly5G e0_hi d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w)
    (hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i + 2)))
    (k : Fin 5) (hflat : poly5Angle v k = Real.pi) :
    (dist (v (k + 4)) (v k) = 2 ↔ dist (v k) (v (k + 1)) = 2) := by
  constructor
  · intro h4
    by_contra h1
    have hgt : 2 < dist (v k) (v (k + 1)) := lt_of_le_of_ne (hv.2.1 k).1 (Ne.symm h1)
    exact flat_slide_core he_lo he_hi hd_lo hd_hi hv hlex hdiag k hflat (k + 1) (k + 4) (Or.inl ⟨rfl, rfl⟩)
      hgt (by rw [dist_comm]; exact h4)
  · intro h1
    by_contra h4
    have h4le : 2 ≤ dist (v (k + 4)) (v k) := by
      have h := (hv.2.1 (k + 4)).1; rwa [f5_41] at h
    have hgt : 2 < dist (v k) (v (k + 4)) := by rw [dist_comm]; exact lt_of_le_of_ne h4le (Ne.symm h4)
    exact flat_slide_core he_lo he_hi hd_lo hd_hi hv hlex hdiag k hflat (k + 4) (k + 1) (Or.inr ⟨rfl, rfl⟩)
      hgt h1

/-! ## 4. Move 3 — 1-Vertex Rodrigues Rotation (`rodrigues (v (k+4)) θ (v k)`) -/

/-- Helper: if `0 < ‖cross3 a b‖`, `0 < ‖cross3 a c‖`, and `dihTri a b c = π`,
then `cross3 a c = -(‖cross3 a c‖ / ‖cross3 a b‖) • cross3 a b`. -/
lemma cross3_antiparallel_of_dihTri_pi {a b c : V3}
    (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖)
    (hpi : dihTri a b c = Real.pi) :
    cross3 a c = -(‖cross3 a c‖ / ‖cross3 a b‖) • cross3 a b := by
  have hcos : Real.cos (dihTri a b c) = -1 := by rw [hpi, Real.cos_pi]
  have hpos := mul_pos hab hac
  rw [dihTri_eq_arccos hab hac, Real.cos_arccos] at hcos
  · have hdot : dot3 (cross3 a b) (cross3 a c) = -(‖cross3 a b‖ * ‖cross3 a c‖) := by
      have := (div_eq_iff hpos.ne').mp hcos; linarith
    set r := ‖cross3 a c‖ / ‖cross3 a b‖
    have hsq : ‖cross3 a c + r • cross3 a b‖ ^ 2 = 0 := by
      rw [← dot3_self, dot3_add_left, dot3_add_right, dot3_add_right,
          dot3_smul_left, dot3_smul_left, dot3_smul_right, dot3_smul_right,
          dot3_comm (cross3 a c) (cross3 a b), dot3_self, dot3_self, hdot]
      dsimp only [r]; field_simp [hab.ne']; ring
    have h0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    ext i
    have hi := congrArg (fun x : V3 => x.ofLp i) h0
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  · have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖b‖^2) (‖c‖^2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2)
    rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
    rw [le_div_iff₀ hpos]; nlinarith
  · have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖b‖^2) (‖c‖^2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2)
    rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
    rw [div_le_iff₀ hpos]; nlinarith

/-- Helper: if `0 ≤ det3 a b c`, `0 < ‖a‖`, `0 < ‖cross3 a b‖`, `0 < ‖cross3 a c‖`, and `0 < dihTri a b c < π`,
then `0 < det3 a b c`. -/
lemma det3_pos_of_dihTri_lt_pi {a b c : V3}
    (ha : 0 < ‖a‖) (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖)
    (hdet : 0 ≤ det3 a b c) (hpos : 0 < dihTri a b c) (hlt : dihTri a b c < Real.pi) :
    0 < det3 a b c := by
  have hs := (cos_sin_dihTri ha hab hac hdet).2
  have hs_pos : 0 < Real.sin (dihTri a b c) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  rw [hs] at hs_pos
  have hden := mul_pos hab hac
  have := (lt_div_iff₀ hden).mp hs_pos
  nlinarith

/-- Standalone helper: if `det3 (v k) (v p) (v q) = 0` for a cyclic triple `(k, p, q)`,
then the Rodrigues derivative `dot3 (cross3 (v (k+4)) (v k)) (cross3 (v p) (v q))` is STRICTLY POSITIVE! -/
private lemma rodrigues_det3_deriv_pos {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (k : Fin 5)
    (hk_lt : poly5Angle v k < Real.pi)
    (hdet_ear_pos : 0 < det3 (v (k + 4)) (v k) (v (k + 1)))
    (hobtuse_dot : poly5Angle v (k + 1) = Real.pi →
      dot3 (cross3 (v (k + 4)) (v k)) (cross3 (v (k + 1)) (v k)) < 0)
    {p q : Fin 5} (hkpq : IsCyclic5 k p q) (hzero : det3 (v k) (v p) (v q) = 0) :
    0 < dot3 (cross3 (v (k + 4)) (v k)) (cross3 (v p) (v q)) := by
  have hcr := fun {x y : Fin 5} (hxy : x ≠ y) => poly5G_cross3_pos he_hi hd_lo hv hxy
  have hnorm_pos : ∀ i : Fin 5, 0 < ‖v i‖ := fun i => by linarith [(hv.1 i).1]
  have hc40 : 0 < ‖cross3 (v (k + 4)) (v k)‖ := by
    have := hcr (fin5_ne_add (k + 4) (by decide : (1 : Fin 5) ≠ 0)); rwa [f5_41] at this
  have hc41 : 0 < ‖cross3 (v (k + 4)) (v (k + 1))‖ := by
    have := hcr (fin5_ne_add (k + 4) (by decide : (2 : Fin 5) ≠ 0)); rwa [f5_42] at this
  have hc42 : 0 < ‖cross3 (v (k + 4)) (v (k + 2))‖ := by
    have := hcr (fin5_ne_add (k + 4) (by decide : (3 : Fin 5) ≠ 0)); rwa [f5_43] at this
  have hc43 : 0 < ‖cross3 (v (k + 4)) (v (k + 3))‖ := by
    have := hcr (fin5_ne_add (k + 4) (by decide : (4 : Fin 5) ≠ 0)); rwa [f5_44] at this
  have hc12 : 0 < ‖cross3 (v (k + 1)) (v (k + 2))‖ := by
    have := hcr (fin5_ne_add (k + 1) (by decide : (1 : Fin 5) ≠ 0)); rwa [f5_11] at this
  have hc13 : 0 < ‖cross3 (v (k + 1)) (v (k + 3))‖ := by
    have := hcr (fin5_ne_add (k + 1) (by decide : (2 : Fin 5) ≠ 0)); rwa [f5_12] at this
  have hc14 : 0 < ‖cross3 (v (k + 1)) (v (k + 4))‖ := by
    have := hcr (fin5_ne_add (k + 1) (by decide : (3 : Fin 5) ≠ 0)); rwa [f5_13] at this
  have hc10 : 0 < ‖cross3 (v (k + 1)) (v k)‖ := by
    have := hcr (fin5_ne_add (k + 1) (by decide : (4 : Fin 5) ≠ 0)); rwa [f5_14] at this
  have h40_pos : 0 < dihTri (v (k + 4)) (v k) (v (k + 1)) := by
    have h1 := (cos_sin_dihTri (hnorm_pos (k + 4)) hc40 hc41 hdet_ear_pos.le).2
    have hs_pos : 0 < Real.sin (dihTri (v (k + 4)) (v k) (v (k + 1))) := by
      rw [h1]; exact div_pos (mul_pos (hnorm_pos (k + 4)) hdet_ear_pos) (mul_pos hc40 hc41)
    by_contra hle0
    have hnn : 0 ≤ dihTri (v (k + 4)) (v k) (v (k + 1)) := by rw [dihTri_eq_arccos hc40 hc41]; exact Real.arccos_nonneg _
    have h0 : dihTri (v (k + 4)) (v k) (v (k + 1)) = 0 := by linarith
    rw [h0, Real.sin_zero] at hs_pos; linarith
  have h140_pos : 0 < dihTri (v (k + 1)) (v (k + 4)) (v k) := by
    have hdet1 : 0 < det3 (v (k + 1)) (v (k + 4)) (v k) := by rw [det3_cyclic]; exact hdet_ear_pos
    have h1 := (cos_sin_dihTri (hnorm_pos (k + 1)) hc14 hc10 hdet1.le).2
    have hs_pos : 0 < Real.sin (dihTri (v (k + 1)) (v (k + 4)) (v k)) := by
      rw [h1]; exact div_pos (mul_pos (hnorm_pos (k + 1)) hdet1) (mul_pos hc14 hc10)
    by_contra hle0
    have hnn : 0 ≤ dihTri (v (k + 1)) (v (k + 4)) (v k) := by rw [dihTri_eq_arccos hc14 hc10]; exact Real.arccos_nonneg _
    have h0 : dihTri (v (k + 1)) (v (k + 4)) (v k) = 0 := by linarith
    rw [h0, Real.sin_zero] at hs_pos; linarith
  have hpi1_of_det012 : det3 (v k) (v (k + 1)) (v (k + 2)) = 0 → poly5Angle v (k + 1) = Real.pi := by
    intro hd012
    have hpa1 := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (k + 1)
    rw [f5_11, f5_14] at hpa1
    have hgt0 : 0 < dihTri (v (k + 1)) (v (k + 2)) (v k) := by
      rw [← hpa1]; unfold poly5Angle; rw [f5_11, f5_12, f5_13, f5_14]
      have h1_nn : 0 ≤ dihTri (v (k + 1)) (v (k + 2)) (v (k + 3)) := by rw [dihTri_eq_arccos hc12 hc13]; exact Real.arccos_nonneg _
      have h2_nn : 0 ≤ dihTri (v (k + 1)) (v (k + 3)) (v (k + 4)) := by rw [dihTri_eq_arccos hc13 hc14]; exact Real.arccos_nonneg _
      linarith
    by_contra hne_pi
    have hlt_pi := lt_of_le_of_ne (hv.2.2.2.2 (k + 1)) hne_pi
    rw [hpa1] at hlt_pi
    have hdet_p := det3_pos_of_dihTri_lt_pi (hnorm_pos (k + 1)) hc12 hc10
      (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 1) 1 4 (by decide)); rwa [f5_11, f5_14] at this) hgt0 hlt_pi
    rw [det3_cyclic, det3_cyclic] at hdet_p; linarith
  rcases f5_cyc_k_cases k p q hkpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exfalso; rw [det3_cyclic] at hdet_ear_pos; linarith
  · -- (k+2, k+4)
    have hdih_add : dihTri (v (k + 4)) (v k) (v (k + 2)) =
        dihTri (v (k + 4)) (v k) (v (k + 1)) + dihTri (v (k + 4)) (v (k + 1)) (v (k + 2)) := by
      have hle := hv.2.2.2.2 (k + 4)
      have h34_nn : 0 ≤ dihTri (v (k + 4)) (v (k + 2)) (v (k + 3)) := by rw [dihTri_eq_arccos hc42 hc43]; exact Real.arccos_nonneg _
      have hsum_le : dihTri (v (k + 4)) (v k) (v (k + 1)) + dihTri (v (k + 4)) (v (k + 1)) (v (k + 2)) ≤ Real.pi := by
        unfold poly5Angle at hle; rw [f5_41, f5_42, f5_43, f5_44] at hle; linarith
      exact dihTri_add_of_det3_nonneg (hnorm_pos (k + 4)) hc40 hc41 hc42 hdet_ear_pos.le
        (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 4) 2 3 (by decide)); rwa [f5_42, f5_43] at this) hsum_le
    have hdih_pi : dihTri (v (k + 4)) (v k) (v (k + 2)) = Real.pi := by
      have h23_nn : 0 ≤ dihTri (v (k + 4)) (v (k + 1)) (v (k + 2)) := by rw [dihTri_eq_arccos hc41 hc42]; exact Real.arccos_nonneg _
      have hgt0 : 0 < dihTri (v (k + 4)) (v k) (v (k + 2)) := by linarith
      have hle_pi : dihTri (v (k + 4)) (v k) (v (k + 2)) ≤ Real.pi := by rw [dihTri_eq_arccos hc40 hc42]; exact Real.arccos_le_pi _
      by_contra hne_pi
      have hdet_p := det3_pos_of_dihTri_lt_pi (hnorm_pos (k + 4)) hc40 hc42
        (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 4) 1 3 (by decide)); rwa [f5_41, f5_43] at this)
        hgt0 (lt_of_le_of_ne hle_pi hne_pi)
      rw [det3_cyclic] at hdet_p; linarith
    have hanti := cross3_antiparallel_of_dihTri_pi hc40 hc42 hdih_pi
    rw [cross3_anticomm (v (k + 4)) (v (k + 2)), hanti]
    have hneg_smul : -( -(‖cross3 (v (k + 4)) (v (k + 2))‖ / ‖cross3 (v (k + 4)) (v k)‖) • cross3 (v (k + 4)) (v k)) =
        (‖cross3 (v (k + 4)) (v (k + 2))‖ / ‖cross3 (v (k + 4)) (v k)‖) • cross3 (v (k + 4)) (v k) := by
      ext i; simp [PiLp.smul_apply]
    rw [hneg_smul, dot3_smul_right, dot3_self]; positivity
  · -- (k+3, k+4)
    have hdih_pi : dihTri (v (k + 4)) (v k) (v (k + 3)) = Real.pi := by
      have hpa := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (k + 4)
      rw [f5_41, f5_44] at hpa
      have hle_pi : dihTri (v (k + 4)) (v k) (v (k + 3)) ≤ Real.pi := by rw [← hpa]; exact hv.2.2.2.2 (k + 4)
      have hgt0 : 0 < dihTri (v (k + 4)) (v k) (v (k + 3)) := by
        rw [← hpa]; unfold poly5Angle; rw [f5_41, f5_42, f5_43, f5_44]
        have h23_nn : 0 ≤ dihTri (v (k + 4)) (v (k + 1)) (v (k + 2)) := by rw [dihTri_eq_arccos hc41 hc42]; exact Real.arccos_nonneg _
        have h34_nn : 0 ≤ dihTri (v (k + 4)) (v (k + 2)) (v (k + 3)) := by rw [dihTri_eq_arccos hc42 hc43]; exact Real.arccos_nonneg _
        linarith
      by_contra hne_pi
      have hdet_p := det3_pos_of_dihTri_lt_pi (hnorm_pos (k + 4)) hc40 hc43
        (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 4) 1 4 (by decide)); rwa [f5_41, f5_44] at this)
        hgt0 (lt_of_le_of_ne hle_pi hne_pi)
      rw [det3_cyclic] at hdet_p; linarith
    have hanti := cross3_antiparallel_of_dihTri_pi hc40 hc43 hdih_pi
    rw [cross3_anticomm (v (k + 4)) (v (k + 3)), hanti]
    have hneg_smul : -( -(‖cross3 (v (k + 4)) (v (k + 3))‖ / ‖cross3 (v (k + 4)) (v k)‖) • cross3 (v (k + 4)) (v k)) =
        (‖cross3 (v (k + 4)) (v (k + 3))‖ / ‖cross3 (v (k + 4)) (v k)‖) • cross3 (v (k + 4)) (v k) := by
      ext i; simp [PiLp.smul_apply]
    rw [hneg_smul, dot3_smul_right, dot3_self]; positivity
  · -- (k+1, k+2)
    have hpi1 := hpi1_of_det012 hzero
    have hpa1 := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (k + 1)
    rw [f5_11, f5_14] at hpa1
    have hanti := cross3_antiparallel_of_dihTri_pi hc10 hc12 (by rw [dihTri_sym, ← hpa1, hpi1])
    rw [hanti, dot3_smul_right]
    have hobt := hobtuse_dot hpi1
    have hr : 0 < ‖cross3 (v (k + 1)) (v (k + 2))‖ / ‖cross3 (v (k + 1)) (v k)‖ := div_pos hc12 hc10
    exact mul_pos_of_neg_of_neg (by linarith) hobt
  · -- (k+1, k+3)
    have hadd234 : dihTri (v (k + 1)) (v (k + 3)) (v k) =
        dihTri (v (k + 1)) (v (k + 3)) (v (k + 4)) + dihTri (v (k + 1)) (v (k + 4)) (v k) := by
      have hle := hv.2.2.2.2 (k + 1)
      have h1_nn : 0 ≤ dihTri (v (k + 1)) (v (k + 2)) (v (k + 3)) := by rw [dihTri_eq_arccos hc12 hc13]; exact Real.arccos_nonneg _
      have hsum_le : dihTri (v (k + 1)) (v (k + 3)) (v (k + 4)) + dihTri (v (k + 1)) (v (k + 4)) (v k) ≤ Real.pi := by
        unfold poly5Angle at hle; rw [f5_11, f5_12, f5_13, f5_14] at hle; linarith
      exact dihTri_add_of_det3_nonneg (hnorm_pos (k + 1)) hc13 hc14 hc10
        (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 1) 2 3 (by decide)); rwa [f5_12, f5_13] at this)
        (by rw [det3_cyclic]; exact hdet_ear_pos.le) hsum_le
    have hdih_pi : dihTri (v (k + 1)) (v (k + 3)) (v k) = Real.pi := by
      have h2_nn : 0 ≤ dihTri (v (k + 1)) (v (k + 3)) (v (k + 4)) := by rw [dihTri_eq_arccos hc13 hc14]; exact Real.arccos_nonneg _
      have hgt0 : 0 < dihTri (v (k + 1)) (v (k + 3)) (v k) := by linarith
      have hle_pi : dihTri (v (k + 1)) (v (k + 3)) (v k) ≤ Real.pi := by rw [dihTri_eq_arccos hc13 hc10]; exact Real.arccos_le_pi _
      by_contra hne_pi
      have hdet_p := det3_pos_of_dihTri_lt_pi (hnorm_pos (k + 1)) hc13 hc10
        (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 1) 2 4 (by decide)); rwa [f5_12, f5_14] at this)
        hgt0 (lt_of_le_of_ne hle_pi hne_pi)
      rw [det3_cyclic, det3_cyclic] at hdet_p; linarith
    have hpi1 : poly5Angle v (k + 1) = Real.pi := by
      have hle := hv.2.2.2.2 (k + 1)
      have h1_nn : 0 ≤ dihTri (v (k + 1)) (v (k + 2)) (v (k + 3)) := by rw [dihTri_eq_arccos hc12 hc13]; exact Real.arccos_nonneg _
      unfold poly5Angle at hle ⊢; rw [f5_11, f5_12, f5_13, f5_14] at hle ⊢; linarith
    have hanti := cross3_antiparallel_of_dihTri_pi hc10 hc13 (by rw [dihTri_sym, hdih_pi])
    rw [hanti, dot3_smul_right]
    have hobt := hobtuse_dot hpi1
    have hr : 0 < ‖cross3 (v (k + 1)) (v (k + 3))‖ / ‖cross3 (v (k + 1)) (v k)‖ := div_pos hc13 hc10
    exact mul_pos_of_neg_of_neg (by linarith) hobt
  · -- (k+2, k+3)
    have hc01 := hcr (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0))
    have hc02 := hcr (fin5_ne_add k (by decide : (2 : Fin 5) ≠ 0))
    have hc03 := hcr (fin5_ne_add k (by decide : (3 : Fin 5) ≠ 0))
    have hc04 := hcr (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0))
    have hc23 : 0 < ‖cross3 (v (k + 2)) (v (k + 3))‖ := by
      have := hcr (fin5_ne_add (k + 2) (by decide : (1 : Fin 5) ≠ 0)); rwa [f5_21] at this
    have hpar : ∃ μ : ℝ, μ ≠ 0 ∧ cross3 (v (k + 2)) (v (k + 3)) = μ • cross3 (v k) (v (k + 2)) := by
      have hcc0 : cross3 (cross3 (v k) (v (k + 2))) (cross3 (v (k + 2)) (v (k + 3))) = 0 := by
        rw [cross3_cross3]
        have h1 : dot3 (cross3 (v k) (v (k + 2))) (v (k + 3)) = 0 := by
          rw [dot3_comm]; change det3 (v (k + 3)) (v k) (v (k + 2)) = 0
          rw [det3_cyclic]; exact hzero
        have h2 : dot3 (cross3 (v k) (v (k + 2))) (v (k + 2)) = 0 := by
          rw [dot3_comm]; exact dot3_cross3_right (v k) (v (k + 2))
        rw [h1, h2]; simp
      have hsq : dot3 (cross3 (v k) (v (k + 2))) (cross3 (v (k + 2)) (v (k + 3))) ^ 2 =
          ‖cross3 (v k) (v (k + 2))‖ ^ 2 * ‖cross3 (v (k + 2)) (v (k + 3))‖ ^ 2 := by
        have hlag := dot3_cross3_cross3 (cross3 (v k) (v (k + 2))) (cross3 (v (k + 2)) (v (k + 3)))
          (cross3 (v k) (v (k + 2))) (cross3 (v (k + 2)) (v (k + 3)))
        rw [hcc0, dot3_self, norm_zero, zero_pow (by norm_num), dot3_self, dot3_self, dot3_comm (cross3 (v (k + 2)) (v (k + 3)))] at hlag
        linarith
      set μ := dot3 (cross3 (v k) (v (k + 2))) (cross3 (v (k + 2)) (v (k + 3))) / ‖cross3 (v k) (v (k + 2))‖ ^ 2
      have hμ_ne : μ ≠ 0 := by
        intro h0
        have hdot0 := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hc02.ne')
        rw [hdot0, zero_pow (by norm_num)] at hsq
        have : 0 < ‖cross3 (v k) (v (k + 2))‖ ^ 2 * ‖cross3 (v (k + 2)) (v (k + 3))‖ ^ 2 := by positivity
        linarith
      refine ⟨μ, hμ_ne, ?_⟩
      have hdiff0 : ‖cross3 (v (k + 2)) (v (k + 3)) - μ • cross3 (v k) (v (k + 2))‖ ^ 2 = 0 := by
        rw [← dot3_self, dot3_sub_left, dot3_sub_right, dot3_sub_right,
            dot3_smul_left, dot3_smul_left, dot3_smul_right, dot3_smul_right,
            dot3_self, dot3_self]
        have hcomm : dot3 (cross3 (v (k + 2)) (v (k + 3))) (cross3 (v k) (v (k + 2))) =
            dot3 (cross3 (v k) (v (k + 2))) (cross3 (v (k + 2)) (v (k + 3))) := dot3_comm _ _
        rw [hcomm]; dsimp only [μ]; field_simp [hc02.ne']; nlinarith [hsq]
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))
    obtain ⟨μ, hμ_ne, hμ_eq⟩ := hpar
    rcases lt_or_gt_of_ne hμ_ne with hμ_neg | hμ_pos
    · have hd_024_nn : 0 ≤ det3 (v k) (v (k + 2)) (v (k + 4)) :=
        hv.2.2.2.1 _ _ _ (isCyclic5_shift k 2 4 (by decide))
      have hd_234_nn : 0 ≤ det3 (v (k + 2)) (v (k + 3)) (v (k + 4)) := by
        have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 2) 1 2 (by decide))
        rwa [f5_21, f5_22] at this
      have hd_eq : det3 (v (k + 2)) (v (k + 3)) (v (k + 4)) = μ * det3 (v k) (v (k + 2)) (v (k + 4)) := by
        rw [det3_cyclic, det3_cyclic, det3_cyclic (v k), det3_cyclic (v (k + 2))]
        unfold det3; rw [hμ_eq, dot3_smul_right]
      have hd_024_zero : det3 (v k) (v (k + 2)) (v (k + 4)) = 0 := by nlinarith
      have hadd_234 : dihTri (v k) (v (k + 2)) (v (k + 4)) =
          dihTri (v k) (v (k + 2)) (v (k + 3)) + dihTri (v k) (v (k + 3)) (v (k + 4)) := by
        have h12_nn : 0 ≤ dihTri (v k) (v (k + 1)) (v (k + 2)) := by rw [dihTri_eq_arccos hc01 hc02]; exact Real.arccos_nonneg _
        exact dihTri_add_of_det3_nonneg (hnorm_pos k) hc02 hc03 hc04
          (hv.2.2.2.1 _ _ _ (isCyclic5_shift k 2 3 (by decide)))
          (hv.2.2.2.1 _ _ _ (isCyclic5_shift k 3 4 (by decide)))
          (by unfold poly5Angle at hk_lt; linarith)
      have hlt_24 : dihTri (v k) (v (k + 2)) (v (k + 4)) < Real.pi := by
        have h12_nn : 0 ≤ dihTri (v k) (v (k + 1)) (v (k + 2)) := by rw [dihTri_eq_arccos hc01 hc02]; exact Real.arccos_nonneg _
        unfold poly5Angle at hk_lt; linarith
      have hdih_024_zero : dihTri (v k) (v (k + 2)) (v (k + 4)) = 0 := by
        by_contra hne0
        have hnn : 0 ≤ dihTri (v k) (v (k + 2)) (v (k + 4)) := by rw [dihTri_eq_arccos hc02 hc04]; exact Real.arccos_nonneg _
        have hdet_p := det3_pos_of_dihTri_lt_pi (hnorm_pos k) hc02 hc04 hd_024_nn (lt_of_le_of_ne hnn (Ne.symm hne0)) hlt_24
        linarith
      have hcos1 : Real.cos (dihTri (v k) (v (k + 2)) (v (k + 4))) = 1 := by rw [hdih_024_zero, Real.cos_zero]
      have hdot_pos : 0 < dot3 (cross3 (v k) (v (k + 2))) (cross3 (v k) (v (k + 4))) := by
        rw [(cos_sin_dihTri (hnorm_pos k) hc02 hc04 hd_024_nn).1] at hcos1
        have hden := mul_pos hc02 hc04
        have := (div_eq_iff hden.ne').mp hcos1; linarith
      rw [hμ_eq, dot3_smul_right, cross3_anticomm (v k) (v (k + 4))]
      have hneg_dot : dot3 (-(cross3 (v k) (v (k + 4)))) (cross3 (v k) (v (k + 2))) =
          -(dot3 (cross3 (v k) (v (k + 2))) (cross3 (v k) (v (k + 4)))) := by
        rw [dot3_comm]; unfold dot3; simp; ring
      rw [hneg_dot]
      exact mul_pos_of_neg_of_neg hμ_neg (by linarith)
    · have hd_012_nn : 0 ≤ det3 (v k) (v (k + 1)) (v (k + 2)) :=
        hv.2.2.2.1 _ _ _ (isCyclic5_shift k 1 2 (by decide))
      have hd_123_nn : 0 ≤ det3 (v (k + 1)) (v (k + 2)) (v (k + 3)) := by
        have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 1) 1 2 (by decide))
        rwa [f5_11, f5_12] at this
      have hd_eq : det3 (v (k + 1)) (v (k + 2)) (v (k + 3)) = -(μ * det3 (v k) (v (k + 1)) (v (k + 2))) := by
        have h1 : det3 (v (k + 1)) (v (k + 2)) (v (k + 3)) = μ * det3 (v (k + 1)) (v k) (v (k + 2)) := by
          unfold det3; rw [hμ_eq, dot3_smul_right]
        rw [h1, det3_cyclic (v (k + 1)), det3_swap (v k)]; ring
      have hd_012_zero : det3 (v k) (v (k + 1)) (v (k + 2)) = 0 := by nlinarith
      have hlt_12 : dihTri (v k) (v (k + 1)) (v (k + 2)) < Real.pi := by
        have h23_nn : 0 ≤ dihTri (v k) (v (k + 2)) (v (k + 3)) := by rw [dihTri_eq_arccos hc02 hc03]; exact Real.arccos_nonneg _
        have h34_nn : 0 ≤ dihTri (v k) (v (k + 3)) (v (k + 4)) := by rw [dihTri_eq_arccos hc03 hc04]; exact Real.arccos_nonneg _
        unfold poly5Angle at hk_lt; linarith
      have hdih_012_zero : dihTri (v k) (v (k + 1)) (v (k + 2)) = 0 := by
        by_contra hne0
        have hnn : 0 ≤ dihTri (v k) (v (k + 1)) (v (k + 2)) := by rw [dihTri_eq_arccos hc01 hc02]; exact Real.arccos_nonneg _
        have hdet_p := det3_pos_of_dihTri_lt_pi (hnorm_pos k) hc01 hc02 hd_012_nn (lt_of_le_of_ne hnn (Ne.symm hne0)) hlt_12
        linarith
      have hpar012 : cross3 (v k) (v (k + 2)) = (‖cross3 (v k) (v (k + 2))‖ / ‖cross3 (v k) (v (k + 1))‖) • cross3 (v k) (v (k + 1)) := by
        have hcos1 : Real.cos (dihTri (v k) (v (k + 1)) (v (k + 2))) = 1 := by rw [hdih_012_zero, Real.cos_zero]
        rw [(cos_sin_dihTri (hnorm_pos k) hc01 hc02 hd_012_nn).1] at hcos1
        have hden := mul_pos hc01 hc02
        have hdot : dot3 (cross3 (v k) (v (k + 1))) (cross3 (v k) (v (k + 2))) = ‖cross3 (v k) (v (k + 1))‖ * ‖cross3 (v k) (v (k + 2))‖ := by
          have := (div_eq_iff hden.ne').mp hcos1; linarith
        set r := ‖cross3 (v k) (v (k + 2))‖ / ‖cross3 (v k) (v (k + 1))‖
        have hsq : ‖cross3 (v k) (v (k + 2)) - r • cross3 (v k) (v (k + 1))‖ ^ 2 = 0 := by
          rw [← dot3_self, dot3_sub_left, dot3_sub_right, dot3_sub_right,
              dot3_smul_left, dot3_smul_left, dot3_smul_right, dot3_smul_right,
              dot3_self, dot3_self]
          have hcomm : dot3 (cross3 (v k) (v (k + 2))) (cross3 (v k) (v (k + 1))) =
              dot3 (cross3 (v k) (v (k + 1))) (cross3 (v k) (v (k + 2))) := dot3_comm _ _
          rw [hcomm, hdot]; dsimp only [r]; field_simp [hc01.ne']; ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      have hpi1 := hpi1_of_det012 hd_012_zero
      rw [hμ_eq, hpar012, dot3_smul_right, dot3_smul_right, cross3_anticomm (v (k + 1)) (v k)]
      have hobt := hobtuse_dot hpi1
      have hneg_dot : dot3 (cross3 (v (k + 4)) (v k)) (-(cross3 (v (k + 1)) (v k))) =
          -(dot3 (cross3 (v (k + 4)) (v k)) (cross3 (v (k + 1)) (v k))) := by
        unfold dot3; simp; ring
      rw [hneg_dot]
      have hr : 0 < ‖cross3 (v k) (v (k + 2))‖ / ‖cross3 (v k) (v (k + 1))‖ := div_pos hc02 hc01
      have hpos_dot : 0 < -(dot3 (cross3 (v (k + 4)) (v k)) (cross3 (v (k + 1)) (v k))) := by linarith
      rw [norm_neg]; exact mul_pos hμ_pos (mul_pos (div_pos hc02 hc10) hpos_dot)

/-- **Move 3 (1-Vertex Rodrigues Rotation)**:
If `v` minimizes `tau5` on `Poly5 d_min`, all diagonals are `> 3.01`, `poly5Angle v k < π`,
AND (`poly5Angle v (k+1) < π` OR `π / 2 < poly5Angle v k`), then **`dist (v k) (v (k+1)) = 2`**! -/
theorem rodrigues_shrink_edge_eq_two {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01)
    (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    (h_mono : TaumMonoY5)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (hmin : ∀ w ∈ Poly5G e0_hi d_min, tau5 v ≤ tau5 w)
    (hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i + 2)))
    (k : Fin 5)
    (hk_lt : poly5Angle v k < Real.pi)
    (h_next_or_obtuse : poly5Angle v (k + 1) < Real.pi ∨ Real.pi / 2 < poly5Angle v k) :
    dist (v k) (v (k + 1)) = 2 := by
  by_contra hne
  have he_gt2 : 2 < dist (v k) (v (k + 1)) := lt_of_le_of_ne (hv.2.1 k).1 (Ne.symm hne)
  have hcr := fun {x y : Fin 5} (hxy : x ≠ y) => poly5G_cross3_pos he_hi hd_lo hv hxy
  have hnorm_pos : ∀ i : Fin 5, 0 < ‖v i‖ := fun i => by linarith [(hv.1 i).1]
  have hu_ne : v (k + 4) ≠ 0 := norm_pos_iff.mp (hnorm_pos (k + 4))
  have hk_pos : 0 < poly5Angle v k := by
    rw [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv k]; unfold dihTri
    have h301 : 3.01 ≤ dist (v (k + 1)) (v (k + 4)) := by
      have h := (hdiag (k + 4)).le; rw [f5_42, dist_comm] at h; exact h
    have he4_lo : 2 ≤ dist (v k) (v (k + 4)) := by
      have h := (hv.2.1 (k + 4)).1; rw [f5_41, dist_comm] at h; exact h
    exact dihY_pos_of_diag_ge_301_pro (hv.1 k).1 (hv.1 k).2 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2
      (hv.1 (k + 4)).1 (hv.1 (k + 4)).2 h301 he4_lo (hv.2.1 k).1 (poly5G_adj_edges_pro he_hi hv k)
  have hdet_ear_pos : 0 < det3 (v (k + 4)) (v k) (v (k + 1)) := by
    rw [det3_cyclic]
    have h_eq := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv k
    rw [h_eq] at hk_pos hk_lt
    exact det3_pos_of_dihTri_lt_pi (hnorm_pos k) (hcr (fin5_ne_add k (by decide)))
      (hcr (fin5_ne_add k (by decide))) (hv.2.2.2.1 _ _ _ (isCyclic5_shift k 1 4 (by decide)))
      hk_pos hk_lt
  have hobtuse_dot : poly5Angle v (k + 1) = Real.pi →
      dot3 (cross3 (v (k + 4)) (v k)) (cross3 (v (k + 1)) (v k)) < 0 := by
    intro hpi1
    have hobt : Real.pi / 2 < poly5Angle v k := by
      rcases h_next_or_obtuse with hlt1 | hobt
      · linarith
      · exact hobt
    rw [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv k] at hobt
    have hcos_neg : Real.cos (dihTri (v k) (v (k + 1)) (v (k + 4))) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hobt (by linarith [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv k])
    have hc1 := hcr (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0))
    have hc4 := hcr (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0))
    have hc_eq := (cos_sin_dihTri (hnorm_pos k) hc1 hc4
      (hv.2.2.2.1 _ _ _ (isCyclic5_shift k 1 4 (by decide)))).1
    rw [hc_eq] at hcos_neg
    have hdot_neg : dot3 (cross3 (v k) (v (k + 1))) (cross3 (v k) (v (k + 4))) < 0 := by
      have hden := mul_pos hc1 hc4
      have := (div_lt_iff₀ hden).mp hcos_neg; linarith
    rw [cross3_anticomm (v k) (v (k + 4)), cross3_anticomm (v k) (v (k + 1)), dot3_comm]
    have hneg2 : ∀ x y : V3, dot3 (-x) (-y) = dot3 x y := fun x y => by unfold dot3; simp
    rw [hneg2]; exact hdot_neg
  let v' : ℝ → Fin 5 → V3 := fun θ => Function.update v k (rodrigues (v (k + 4)) θ (v k))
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
      dist (rodrigues (v (k + 4)) θ (v k)) (v (k + 1)) < dist (v k) (v (k + 1)) := by
    have hd := hasDerivAt_dist_sq_rodrigues hu_ne (v k) (v (k + 1))
    have hd_neg : -2 * (‖v (k + 4)‖⁻¹ * det3 (v (k + 4)) (v k) (v (k + 1))) < 0 := by
      have hinv : 0 < ‖v (k + 4)‖⁻¹ := inv_pos.mpr (hnorm_pos (k + 4))
      nlinarith
    have hev := eventually_lt_of_hasDerivAt_neg hd hd_neg
    filter_upwards [hev] with θ hθ
    rw [rodrigues_zero] at hθ
    nlinarith [dist_nonneg (x := rodrigues (v (k + 4)) θ (v k)) (y := v (k + 1)),
               dist_nonneg (x := v k) (y := v (k + 1))]
  have hev_e_gt2 : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      2 < dist (rodrigues (v (k + 4)) θ (v k)) (v (k + 1)) := by
    have hc : Continuous (fun θ => dist (rodrigues (v (k + 4)) θ (v k)) (v (k + 1))) :=
      (continuous_rodrigues _ _).dist continuous_const
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa [rodrigues_zero] using he_gt2))).filter_mono nhdsWithin_le_nhds
  have hev_diag : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 5, 3.01 < dist (v' θ i) (v' θ (i + 2)) := by
    rw [Filter.eventually_all]; intro i
    have hc : Continuous (fun θ => dist (v' θ i) (v' θ (i + 2))) :=
      ((continuous_apply i).comp hv'_cont).dist ((continuous_apply (i + 2)).comp hv'_cont)
    exact (hc.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [hv'0]; exact hdiag i))).filter_mono nhdsWithin_le_nhds
  have hev_ang : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i : Fin 5, poly5Angle (v' θ) i < 2 * Real.pi := by
    rw [Filter.eventually_all]; intro i
    have hc : ContinuousAt (fun θ => poly5Angle (v' θ) i) 0 :=
      (hv'0 ▸ continuousAt_poly5Angle_G he_hi hd_lo hv i).comp (hv'_cont.continuousAt (x := (0 : ℝ)))
    exact (hc.eventually (gt_mem_nhds (by dsimp only; rw [hv'0]; linarith [hv.2.2.2.2 i, Real.pi_pos]))).filter_mono nhdsWithin_le_nhds
  have hev_det : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ p q : Fin 5, IsCyclic5 k p q → 0 ≤ det3 (rodrigues (v (k + 4)) θ (v k)) (v p) (v q) := by
    rw [Filter.eventually_all]; intro p
    rw [Filter.eventually_all]; intro q
    rw [Filter.eventually_all]; intro hkpq
    by_cases hpos : 0 < det3 (v k) (v p) (v q)
    · have hc : Continuous (fun θ => det3 (rodrigues (v (k + 4)) θ (v k)) (v p) (v q)) :=
        show Continuous ((fun x : V3 × V3 × V3 => det3 x.1 x.2.1 x.2.2) ∘
          fun θ => (rodrigues (v (k + 4)) θ (v k), v p, v q)) from
          continuous_det3.comp ((continuous_rodrigues _ _).prodMk continuous_const)
      have hpos0 : 0 < det3 (rodrigues (v (k + 4)) 0 (v k)) (v p) (v q) := by rwa [rodrigues_zero]
      have hev : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < det3 (rodrigues (v (k + 4)) θ (v k)) (v p) (v q) :=
        (hc.continuousAt.eventually (lt_mem_nhds hpos0)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev] with θ hθ; exact hθ.le
    · have hzero : det3 (v k) (v p) (v q) = 0 := le_antisymm (le_of_not_gt hpos) (hv.2.2.2.1 _ _ _ hkpq)
      have hderiv_pos : 0 < ‖v (k + 4)‖⁻¹ * dot3 (cross3 (v (k + 4)) (v k)) (cross3 (v p) (v q)) :=
        mul_pos (inv_pos.mpr (hnorm_pos (k + 4)))
          (rodrigues_det3_deriv_pos he_hi hd_lo hv k hk_lt hdet_ear_pos hobtuse_dot hkpq hzero)
      have hev := eventually_gt_of_hasDerivAt_pos (hasDerivAt_det3_rodrigues (v (k + 4)) (v k) (v p) (v q)) hderiv_pos
      filter_upwards [hev] with θ hθ
      rw [rodrigues_zero, hzero] at hθ
      exact hθ.le
  obtain ⟨θ, _hθ_pos, he_lt, he_gt2', htdiag, htang, htdet⟩ :=
    exists_pos_of_eventually_nhdsWithin (hev_e_lt.and (hev_e_gt2.and (hev_diag.and (hev_ang.and hev_det))))
  have hnorm' : ∀ i : Fin 5, 2 ≤ ‖v' θ i‖ ∧ ‖v' θ i‖ ≤ 2.52 := by
    intro i; by_cases hik : i = k
    · rw [hik]; simp only [v', Function.update_self, norm_rodrigues hu_ne]; exact hv.1 k
    · simp only [v', Function.update_of_ne hik]; exact hv.1 i
  have hedge' : ∀ i : Fin 5, 2 ≤ dist (v' θ i) (v' θ (i + 1)) ∧ dist (v' θ i) (v' θ (i + 1)) ≤ edgeHi5 e0_hi i := by
    intro i
    by_cases hi1 : i = k
    · rw [hi1]
      have hne1 : k + 1 ≠ k := (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0)).symm
      simp only [v', Function.update_self, Function.update_of_ne hne1]
      exact ⟨he_gt2'.le, le_trans he_lt.le (hv.2.1 k).2⟩
    · by_cases hi4 : i = k + 4
      · rw [hi4, f5_41]
        have hne4 : k + 4 ≠ k := (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0)).symm
        simp only [v', Function.update_self, Function.update_of_ne hne4, dist_rodrigues_axis hu_ne]
        have h := hv.2.1 (k + 4); rwa [f5_41] at h
      · have hi1' : i + 1 ≠ k := f5_succ_ne i k hi4
        simp only [v', Function.update_of_ne hi1, Function.update_of_ne hi1']; exact hv.2.1 i
  have hdiag' : ∀ i : Fin 5, d_min ≤ dist (v' θ i) (v' θ (i + 2)) :=
    fun i => le_trans hd_hi (htdiag i).le
  have hdet' : ∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (v' θ a) (v' θ b) (v' θ c) := by
    intro a b c hcyc
    have hdist_abc := f5_cyc_ne a b c hcyc
    by_cases ha : a = k
    · rw [ha]
      simp only [v', Function.update_self, Function.update_of_ne (ha ▸ hdist_abc.1.symm),
                 Function.update_of_ne (ha ▸ hdist_abc.2.2)]
      exact htdet b c (ha ▸ hcyc)
    · by_cases hb : b = k
      · rw [hb]
        simp only [v', Function.update_self, Function.update_of_ne ha,
                   Function.update_of_ne (hb ▸ hdist_abc.2.1.symm)]
        rw [det3_cyclic]; exact htdet c a (f5_cyc_rot _ _ _ (hb ▸ hcyc))
      · by_cases hc : c = k
        · rw [hc]
          simp only [v', Function.update_self, Function.update_of_ne ha, Function.update_of_ne hb]
          rw [det3_cyclic, det3_cyclic]; exact htdet a b (f5_cyc_rot _ _ _ (f5_cyc_rot _ _ _ (hc ▸ hcyc)))
        · simp only [v', Function.update_of_ne ha, Function.update_of_ne hb, Function.update_of_ne hc]
          exact hv.2.2.2.1 a b c hcyc
  have hmem : v' θ ∈ Poly5G e0_hi d_min := by
    refine ⟨hnorm', hedge', hdiag', hdet', fun i => ?_⟩
    have hcr' := fun {x y : Fin 5} (hxy : x ≠ y) => cross3_pos_of_bounds_G he_hi hd_lo hnorm' hedge' hdiag' hxy
    exact angle_sum3_le_pi_of_lt_two_pi (by linarith [(hnorm' i).1])
      (hcr' (fin5_ne_add i (by decide))) (hcr' (fin5_ne_add i (by decide)))
      (hcr' (fin5_ne_add i (by decide))) (hcr' (fin5_ne_add i (by decide)))
      (hdet' _ _ _ (isCyclic5_shift i 1 2 (by decide)))
      (hdet' _ _ _ (isCyclic5_shift i 2 3 (by decide)))
      (hdet' _ _ _ (isCyclic5_shift i 3 4 (by decide)))
      (hdet' _ _ _ (isCyclic5_shift i 1 4 (by decide)))
      (htang i)
  have htau_lt : tau5 (v' θ) < tau5 v := by
    rw [tau5_eq_ear_add_rest_G he_hi hd_lo hmem k, tau5_eq_ear_add_rest_G he_hi hd_lo hv k]
    have hne1 : k + 1 ≠ k := (fin5_ne_add k (by decide : (1 : Fin 5) ≠ 0)).symm
    have hne2 : k + 2 ≠ k := (fin5_ne_add k (by decide : (2 : Fin 5) ≠ 0)).symm
    have hne3 : k + 3 ≠ k := (fin5_ne_add k (by decide : (3 : Fin 5) ≠ 0)).symm
    have hne4 : k + 4 ≠ k := (fin5_ne_add k (by decide : (4 : Fin 5) ≠ 0)).symm
    simp only [v', Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2,
               Function.update_of_ne hne3, Function.update_of_ne hne4]
    have htau_swap : ∀ a b c : V3, tauTri a b c = tauTri a c b := by
      intro a b c
      rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum, dihTri_sym a b c, dihTri_sym b c a, dihTri_sym c a b]
      ring
    suffices hlt : tauTri (rodrigues (v (k + 4)) θ (v k)) (v (k + 4)) (v (k + 1)) <
        tauTri (v k) (v (k + 4)) (v (k + 1)) by
      rw [htau_swap (rodrigues _ _ _), htau_swap (v k)]; linarith
    unfold tauTri
    rw [norm_rodrigues hu_ne, dist_comm (rodrigues (v (k + 4)) θ (v k)) (v (k + 4)),
        dist_rodrigues_axis hu_ne, dist_comm (v (k + 4)) (v k)]
    have h301 : 3.01 ≤ dist (v (k + 4)) (v (k + 1)) := by
      have h := (hdiag (k + 4)).le; rwa [f5_42] at h
    have he4 : 2 ≤ dist (v k) (v (k + 4)) ∧ dist (v k) (v (k + 4)) ≤ 3.01 := by
      have h := hv.2.1 (k + 4); rw [f5_41, dist_comm] at h
      exact ⟨h.1, le_trans h.2 (edgeHi5_le he_hi (k + 4))⟩
    have hdel1 : 0 ≤ deltaY ‖v k‖ ‖v (k + 4)‖ ‖v (k + 1)‖ (dist (v (k + 4)) (v (k + 1)))
        (dist (rodrigues (v (k + 4)) θ (v k)) (v (k + 1))) (dist (v k) (v (k + 4))) := by
      unfold deltaY
      have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
      simp only [hsq]
      rw [← norm_rodrigues hu_ne θ (v k), dist_comm (v k) (v (k + 4)),
          ← dist_rodrigues_axis hu_ne θ (v k), dist_comm (v (k + 4)) (rodrigues (v (k + 4)) θ (v k)),
          ← four_det3_sq_eq_deltaX]
      positivity
    have hdel2 : 0 ≤ deltaY ‖v k‖ ‖v (k + 4)‖ ‖v (k + 1)‖ (dist (v (k + 4)) (v (k + 1)))
        (dist (v k) (v (k + 1))) (dist (v k) (v (k + 4))) := by
      unfold deltaY
      have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
      simp only [hsq, ← four_det3_sq_eq_deltaX]
      positivity
    exact h_mono ‖v k‖ ‖v (k + 4)‖ ‖v (k + 1)‖ (dist (v (k + 4)) (v (k + 1)))
      (dist (v k) (v (k + 1))) (dist (rodrigues (v (k + 4)) θ (v k)) (v (k + 1)))
      (dist (v k) (v (k + 4)))
      (hv.1 k).1 (hv.1 k).2 (hv.1 (k + 4)).1 (hv.1 (k + 4)).2 (hv.1 (k + 1)).1 (hv.1 (k + 1)).2
      h301 he_gt2'.le he_lt (le_trans (hv.2.1 k).2 (edgeHi5_le he_hi k)) he4.1 he4.2
      (by rcases poly5G_adj_edges_pro he_hi hv k with ⟨_, h1⟩ | ⟨h4, _⟩; exact Or.inl h1; exact Or.inr h4)
      hdel1 hdel2
  linarith [hmin (v' θ) hmem]

/-! ## 5. MASTER VARIATIONAL DICHOTOMY THEOREM (`poly5G_lexMin_dichotomy`) -/

/-- Forward propagation step on `Poly5G e0_hi d_min`: for any `m ≠ 0` (so edge `m` is `≤ 2.52`),
if `dist (v (m + 4)) (v m) = 2`, then `dist (v m) (v (m + 1)) = 2`! -/
private lemma poly5G_forward_step {e0_hi d_min : ℝ} (he_lo : 2.52 ≤ e0_hi) (he_hi : e0_hi ≤ 3.01)
    (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    (h_mono : TaumMonoY5)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (hmin : ∀ w ∈ Poly5G e0_hi d_min, tau5 v ≤ tau5 w)
    (hlex : ∀ w ∈ Poly5G e0_hi d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w)
    (hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i + 2)))
    (m : Fin 5) (hm0 : m ≠ 0) (hm4 : dist (v (m + 4)) (v m) = 2) :
    dist (v m) (v (m + 1)) = 2 := by
  by_contra hne1
  have hm1_gt : 2 < dist (v m) (v (m + 1)) := lt_of_le_of_ne (hv.2.1 m).1 (Ne.symm hne1)
  have hm_ub : dist (v m) (v (m + 1)) ≤ 2.52 := by
    have h := (hv.2.1 m).2; unfold edgeHi5 at h; simpa [hm0] using h
  have hm_lt : poly5Angle v m < Real.pi := by
    apply lt_of_le_of_ne (hv.2.2.2.2 m)
    intro hflat
    exact hne1 ((flat_vertex_edges_eq_or_gt he_lo he_hi hd_lo hd_hi hv hlex hdiag m hflat).mp hm4)
  by_cases hm1_flat : poly5Angle v (m + 1) = Real.pi
  · have hm1_next_gt : 2 < dist (v (m + 1)) (v (m + 1 + 1)) := by
      apply lt_of_le_of_ne (hv.2.1 (m + 1)).1
      intro heq
      have := (flat_vertex_edges_eq_or_gt he_lo he_hi hd_lo hd_hi hv hlex hdiag (m + 1) hm1_flat).mpr heq.symm
      rw [f5_14] at this; exact hne1 this
    have hnorm_m1 : ‖v (m + 1)‖ = 2 :=
      norm_eq_two_of_both_edges_gt_two he_hi hd_lo hd_hi hv hmin hdiag (m + 1) hm1_next_gt
        (by rw [f5_14]; exact hm1_gt)
    have hm_obt : Real.pi / 2 < poly5Angle v m := by
      rw [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv m]; unfold dihTri
      have h301 : 3.01 ≤ dist (v (m + 1)) (v (m + 4)) := by
        have h := (hdiag (m + 4)).le; rw [f5_42, dist_comm] at h; exact h
      exact dihY_gt_pi_div_two_of_deltaX4_neg
        (deltaX4_neg_of_y2_y5_eq2 (hv.1 m).1 (hv.1 m).2 hnorm_m1 (hv.1 (m + 4)).1 (hv.1 (m + 4)).2
          h301 (by rw [dist_comm]; exact hm4) (hv.2.1 m).1 hm_ub)
    exact hne1 (rodrigues_shrink_edge_eq_two he_hi hd_lo hd_hi h_mono hv hmin hdiag m hm_lt (Or.inr hm_obt))
  · have hm1_lt : poly5Angle v (m + 1) < Real.pi := lt_of_le_of_ne (hv.2.2.2.2 (m + 1)) hm1_flat
    exact hne1 (rodrigues_shrink_edge_eq_two he_hi hd_lo hd_hi h_mono hv hmin hdiag m hm_lt (Or.inl hm1_lt))

/-- **MASTER VARIATIONAL REDUCTION FOR `Poly5G e0_hi d_min`** (`2.52 ≤ e0_hi ≤ 3.01`, `2 ≤ d_min ≤ 3.01`):
Closes ALL THREE 5-gon contracts (`std5`, `pent_diag`, AND `pent_pro`!) with ONE unified `5T1` reduction!
Any lex-minimizer `v` with `tau5 v < 1.40` either has some diagonal `≤ 3.01` OR has ALL 5 perimeter
edges `= 2` AND all 5 diagonals `> 3.01`! -/
theorem poly5G_lexMin_dichotomy {e0_hi d_min : ℝ} (he_lo : 2.52 ≤ e0_hi) (he_hi : e0_hi ≤ 3.01)
    (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    (h_mono : TaumMonoY5)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (hmin : ∀ w ∈ Poly5G e0_hi d_min, tau5 v ≤ tau5 w)
    (hlex : ∀ w ∈ Poly5G e0_hi d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w)
    (htau : tau5 v < 1.40) :
    (∃ i : Fin 5, dist (v i) (v (i + 2)) ≤ 3.01) ∨
    (∀ i : Fin 5, dist (v i) (v (i + 1)) = 2 ∧ 3.01 < dist (v i) (v (i + 2))) := by
  by_cases hex_diag : ∃ i : Fin 5, dist (v i) (v (i + 2)) ≤ 3.01
  · exact Or.inl hex_diag
  · right
    have hdiag : ∀ i : Fin 5, 3.01 < dist (v i) (v (i + 2)) :=
      fun i => lt_of_not_ge (fun h => hex_diag ⟨i, h⟩)
    -- Step 1 (`JCYFMRP`): at least one perimeter edge equals 2!
    have hex_eq2 : ∃ i : Fin 5, dist (v i) (v (i + 1)) = 2 := by
      by_contra hnone
      have hall_gt : ∀ i : Fin 5, 2 < dist (v i) (v (i + 1)) :=
        fun i => lt_of_le_of_ne (hv.2.1 i).1 (fun h => hnone ⟨i, h.symm⟩)
      have hall_norm2 : ∀ i : Fin 5, ‖v i‖ = 2 := fun i =>
        norm_eq_two_of_both_edges_gt_two he_hi hd_lo hd_hi hv hmin hdiag i (hall_gt i)
          (by have h := hall_gt (i + 4); rwa [f5_41] at h)
      obtain ⟨k, hk_lt⟩ := exists_angle_lt_pi he_hi hd_lo hv htau
      have hk_obt : Real.pi / 2 < poly5Angle v k := by
        rw [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv k]; unfold dihTri
        have h301 : 3.01 ≤ dist (v (k + 1)) (v (k + 4)) := by
          have h := (hdiag (k + 4)).le; rw [f5_42, dist_comm] at h; exact h
        have he4_lo : 2 ≤ dist (v k) (v (k + 4)) := by
          have h := (hv.2.1 (k + 4)).1; rw [f5_41, dist_comm] at h; exact h
        rcases poly5G_adj_edges_pro he_hi hv k with ⟨h4_ub, h1_ub⟩ | ⟨h4_ub, h1_ub⟩
        · exact dihY_gt_pi_div_two_of_deltaX4_neg
            (deltaX4_neg_of_y2_y3_eq2_pro (hv.1 k).1 (hv.1 k).2 (hall_norm2 (k + 1)) (hall_norm2 (k + 4))
              h301 he4_lo h4_ub (hv.2.1 k).1 h1_ub)
        · exact dihY_gt_pi_div_two_of_deltaX4_neg
            (deltaX4_neg_of_y2_y3_eq2_pro_sym (hv.1 k).1 (hv.1 k).2 (hall_norm2 (k + 1)) (hall_norm2 (k + 4))
              h301 he4_lo h4_ub (hv.2.1 k).1 h1_ub)
      have heq := rodrigues_shrink_edge_eq_two he_hi hd_lo hd_hi h_mono hv hmin hdiag k hk_lt (Or.inr hk_obt)
      linarith [hall_gt k]
    -- Step 2: Forward propagation (`e_{m-1} = 2 → e_m = 2` for `m ∈ {1,2,3,4}`)
    -- AND backward propagation via `revPoly5` (`e_{m+1} = 2 → e_m = 2` for `m ∈ {1,2,3,4}`)!
    have hfwd : ∀ m : Fin 5, m ≠ 0 → dist (v (m + 4)) (v m) = 2 → dist (v m) (v (m + 1)) = 2 :=
      fun m hm0 hm4 => poly5G_forward_step he_lo he_hi hd_lo hd_hi h_mono hv hmin hlex hdiag m hm0 hm4
    have hbwd : ∀ m : Fin 5, m ≠ 0 → dist (v (m + 1)) (v (m + 2)) = 2 → dist (v m) (v (m + 1)) = 2 := by
      intro m hm0 hnext
      have hvr := revPoly5_mem hv
      have hmin_r : ∀ w ∈ Poly5G e0_hi d_min, tau5 (revPoly5 v) ≤ tau5 w := fun w hw => by
        rw [revPoly5_tau5]; exact hmin w hw
      have hlex_r : ∀ w ∈ Poly5G e0_hi d_min, tau5 w = tau5 (revPoly5 v) →
          bbIndex5 (revPoly5 v) ≤ bbIndex5 w := fun w hw hweq => by
        rw [revPoly5_tau5] at hweq; rw [revPoly5_bbIndex5]; exact hlex w hw hweq
      have hdiag_r : ∀ i : Fin 5, 3.01 < dist (revPoly5 v i) (revPoly5 v (i + 2)) := fun i => by
        unfold revPoly5; rw [dist_reflectZ, dist_comm]
        have h2 : (1 : Fin 5) - (i + 2) + 2 = 1 - i := by fin_cases i <;> decide
        have := hdiag ((1 : Fin 5) - (i + 2)); rwa [h2] at this
      let r : Fin 5 := 1 - (m + 1)
      have hr0 : r ≠ 0 := by revert hm0; dsimp only [r]; fin_cases m <;> decide
      have hr4 : dist (revPoly5 v (r + 4)) (revPoly5 v r) = 2 := by
        unfold revPoly5; rw [dist_reflectZ, dist_comm]
        have h1 : (1 : Fin 5) - r = m + 1 := by dsimp only [r]; fin_cases m <;> decide
        have h2 : (1 : Fin 5) - (r + 4) = m + 2 := by dsimp only [r]; fin_cases m <;> decide
        rw [h1, h2]; exact hnext
      have hres := poly5G_forward_step he_lo he_hi hd_lo hd_hi h_mono hvr hmin_r hlex_r hdiag_r r hr0 hr4
      unfold revPoly5 at hres; rw [dist_reflectZ, dist_comm] at hres
      have h1 : (1 : Fin 5) - (r + 1) = m := by dsimp only [r]; fin_cases m <;> decide
      have h2 : (1 : Fin 5) - r = m + 1 := by dsimp only [r]; fin_cases m <;> decide
      rwa [h1, h2] at hres
    -- First deduce `e1 = e2 = e3 = e4 = 2` from any `j` with `e_j = 2`:
    have h1234 : dist (v 1) (v 2) = 2 ∧ dist (v 2) (v 3) = 2 ∧ dist (v 3) (v 4) = 2 ∧ dist (v 4) (v 0) = 2 := by
      obtain ⟨j, hj⟩ := hex_eq2
      fin_cases j
      · have h1 : dist (v 1) (v 2) = 2 := hfwd 1 (by decide) hj
        have h2 : dist (v 2) (v 3) = 2 := hfwd 2 (by decide) h1
        have h3 : dist (v 3) (v 4) = 2 := hfwd 3 (by decide) h2
        have h4 : dist (v 4) (v 0) = 2 := hfwd 4 (by decide) h3
        exact ⟨h1, h2, h3, h4⟩
      · have h2 : dist (v 2) (v 3) = 2 := hfwd 2 (by decide) hj
        have h3 : dist (v 3) (v 4) = 2 := hfwd 3 (by decide) h2
        have h4 : dist (v 4) (v 0) = 2 := hfwd 4 (by decide) h3
        exact ⟨hj, h2, h3, h4⟩
      · have h3 : dist (v 3) (v 4) = 2 := hfwd 3 (by decide) hj
        have h4 : dist (v 4) (v 0) = 2 := hfwd 4 (by decide) h3
        have h1 : dist (v 1) (v 2) = 2 := hbwd 1 (by decide) hj
        exact ⟨h1, hj, h3, h4⟩
      · have h4 : dist (v 4) (v 0) = 2 := hfwd 4 (by decide) hj
        have h2 : dist (v 2) (v 3) = 2 := hbwd 2 (by decide) hj
        have h1 : dist (v 1) (v 2) = 2 := hbwd 1 (by decide) h2
        exact ⟨h1, h2, hj, h4⟩
      · have h3 : dist (v 3) (v 4) = 2 := hbwd 3 (by decide) hj
        have h2 : dist (v 2) (v 3) = 2 := hbwd 2 (by decide) h3
        have h1 : dist (v 1) (v 2) = 2 := hbwd 1 (by decide) h2
        exact ⟨h1, h2, h3, hj⟩
    -- Finally force `e0 = 2`: both endpoints `v 0` (`e4 = 2`) and `v 1` (`e1 = 2`) are non-flat!
    have he0 : dist (v 0) (v 1) = 2 := by
      by_contra hne0
      have h0_lt : poly5Angle v 0 < Real.pi := by
        apply lt_of_le_of_ne (hv.2.2.2.2 0)
        intro hflat
        exact hne0 ((flat_vertex_edges_eq_or_gt he_lo he_hi hd_lo hd_hi hv hlex hdiag 0 hflat).mp h1234.2.2.2)
      have h1_lt : poly5Angle v 1 < Real.pi := by
        apply lt_of_le_of_ne (hv.2.2.2.2 1)
        intro hflat
        exact hne0 ((flat_vertex_edges_eq_or_gt he_lo he_hi hd_lo hd_hi hv hlex hdiag 1 hflat).mpr h1234.1)
      exact hne0 (rodrigues_shrink_edge_eq_two he_hi hd_lo hd_hi h_mono hv hmin hdiag 0 h0_lt (Or.inl h1_lt))
    intro i
    refine ⟨?_, hdiag i⟩
    fin_cases i
    · exact he0
    · exact h1234.1
    · exact h1234.2.1
    · exact h1234.2.2.1
    · exact h1234.2.2.2

/-- Standard 5-gon dichotomy (`e0_hi = 2.52`), 1-line corollary of `poly5G_lexMin_dichotomy`. -/
theorem poly5_lexMin_dichotomy {d_min : ℝ} (hd_lo : 2 ≤ d_min) (hd_hi : d_min ≤ 3.01)
    (h_mono : TaumMonoY5)
    {v : Fin 5 → V3} (hv : v ∈ Poly5 d_min)
    (hmin : ∀ w ∈ Poly5 d_min, tau5 v ≤ tau5 w)
    (hlex : ∀ w ∈ Poly5 d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w)
    (htau : tau5 v < 1.40) :
    (∃ i : Fin 5, dist (v i) (v (i + 2)) ≤ 3.01) ∨
    (∀ i : Fin 5, dist (v i) (v (i + 1)) = 2 ∧ 3.01 < dist (v i) (v (i + 2))) :=
  poly5G_lexMin_dichotomy (le_refl 2.52) (by norm_num) hd_lo hd_hi h_mono hv hmin hlex htau

end Kepler.Text.Local.PentHexDirect
