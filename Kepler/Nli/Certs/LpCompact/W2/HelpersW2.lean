/-
Kepler.Nli.LpCompact.W2.HelpersW2 — Self-contained Analytic, Symmetry, Tag-Gated EulerTaum,
Multi-DAG, CosElim, RhazimCos, SolTan, and Fermat-1D/2D Helpers for Wave W2 (`18` theorems).

100% self-contained & orthogonal to W1/W3.
Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/
module

public import Kepler.Nli.Certs.Slim.DeltaXCorners
public import Kepler.Nli.Engines.LpCompact.BridgesL2Plus
public import Kepler.Nli.Engines.OxCompact.ShapeBank
public import Kepler.Nli.Certs.LpCompact.Flat56Bridge
public import Kepler.Nli.Kernels.TextBridges.IneqClosureDefs

@[expose] public section

namespace Kepler.Nli.LpCompact.W2

open OxI hiding idxGetG nthOptG
open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Slim.DeltaXCorners
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain sumX deltaXY euler_deltaX_eq
  vec6 mk2 mkc mks mk7)
open Kepler.Nli.Engines.OxCompact (arctan_shift_lo dX4_S_eq)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Filter
open scoped Topology BigOperators

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 800000

/-! ## 1. Elementary Box, `upsX`, `deltaY`, `twoEulerAY`, `sqrt8`, and `rho` Helpers -/

theorem upsX_pos_tri {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < a + c) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by unfold upsX; ring
  rw [hfac]
  have p0 : 0 < a + b + c := by linarith
  have p1 : 0 < a + b - c := by linarith
  have p2 : 0 < a - b + c := by linarith
  have p3 : 0 < -a + b + c := by linarith
  positivity

theorem sqrt8_le_hi : sqrt8 ≤ (2828427124747 : ℝ) / 1000000000000 := by
  unfold sqrt8; rw [Real.sqrt_le_iff]; constructor <;> norm_num

theorem lo_le_sqrt8 : (2828427124746 : ℝ) / 1000000000000 ≤ sqrt8 := by
  unfold sqrt8; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

theorem lo5_le_sqrt8 : (1414213562373 : ℝ) / 500000000000 ≤ sqrt8 := by
  have h := lo_le_sqrt8; linarith

theorem sqrt8_pos : (0 : ℝ) < sqrt8 := Real.sqrt_pos.mpr (by norm_num)

/-- `deltaY > 0` on `[2, 2.52]^3 × [2, 3] × [2, 2.52]^2`. -/
theorem deltaY_pos_252_30_4 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 40000 90000 40000 63504 40000 63504
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals constructor <;> (try norm_num) <;> nlinarith

/-- `deltaY > 0` on `[2, 2.52]^4 × [2, 2828427124747/10^12]^2`. -/
theorem deltaY_pos_252_s8_56 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 40000 63504 40000 80001 40000 80001
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals constructor <;> (try norm_num) <;> nlinarith

theorem twoEulerAY_pos_wide {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 := by
  unfold twoEulerAY
  have h23 : 4 ≤ y2 * y3 := by nlinarith
  have h123 : 8 ≤ y1 * (y2 * y3) := by nlinarith
  have ha1 : -1 ≤ y2 * y2 + y3 * y3 - y4 * y4 := by nlinarith
  have ha2 : -(1 / 1000 : ℝ) ≤ y1 * y1 + y3 * y3 - y5 * y5 := by nlinarith
  have ha3 : -(1 / 1000 : ℝ) ≤ y1 * y1 + y2 * y2 - y6 * y6 := by nlinarith
  nlinarith

theorem rhoICD_eq_rho (y : ℝ) : rhoICD y = rho y := by
  rw [rho_eq]
  unfold rhoICD ly
  have h52 : (2.52 : ℝ) = 63 / 25 := by norm_num
  rw [h52]
  ring

theorem const1_bounds : (175479 / 1000000 : ℝ) ≤ const1 ∧ const1 ≤ (175480 / 1000000 : ℝ) := by
  have hsm := Kepler.Nli.Engines.OxCompact.sol0_bounds_real
  push_cast at hsm
  have hp1 : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hp2 : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hc1_eq : const1 = sol0 / Real.pi :=
    eq_div_of_mul_eq (ne_of_gt hpi_pos) (by linarith [Kepler.Nli.Kc.pi_mul_const1])
  rw [hc1_eq]
  constructor
  · rw [le_div_iff₀ hpi_pos]; nlinarith [hsm.1, hp2]
  · rw [div_le_iff₀ hpi_pos]; nlinarith [hsm.2, hp1]

theorem rho_pos_of_ge2 {y : ℝ} (hy : 2 ≤ y) : 0 < rho y := by
  rw [rho_eq]
  obtain ⟨hc1, _⟩ := const1_bounds
  nlinarith

/-! ## 2. Exact Corner Checker for `0 < deltaX4` (justifies `shift_lo` on all W2 boxes) -/

private theorem min_concave_quad {a b x B C : ℝ} (h1 : a ≤ x) (h2 : x ≤ b)
    (ha : 0 < -(a * a) + B * a + C) (hb : 0 < -(b * b) + B * b + C) :
    0 < -(x * x) + B * x + C := by
  by_cases hba : a = b
  · subst hba; have : x = a := le_antisymm h2 h1; subst this; exact ha
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (le_trans h1 h2) hba)
    have hmul : 0 ≤ (b - x) * (x - a) := mul_nonneg (by linarith) (by linarith)
    have hlin : 0 < (b - x) * (-(a * a) + B * a + C) + (x - a) * (-(b * b) + B * b + C) := by
      by_cases hxa : x = a
      · subst hxa; nlinarith
      · have : 0 < x - a := sub_pos.mpr (lt_of_le_of_ne h1 (Ne.symm hxa)); nlinarith
    have hid : (b - a) * (-(x * x) + B * x + C) =
        (b - x) * (-(a * a) + B * a + C) + (x - a) * (-(b * b) + B * b + C) + (b - a) * ((b - x) * (x - a)) := by
      ring
    nlinarith

private theorem min_affine {a b x K C : ℝ} (h1 : a ≤ x) (h2 : x ≤ b)
    (ha : 0 < K * a + C) (hb : 0 < K * b + C) :
    0 < K * x + C := by
  by_cases hK : 0 ≤ K <;> nlinarith

def d4CornerZ (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  x1 * (-x1 + x2 + x3 - 2 * x4 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6

def allCornersD4PosZ (l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 : Int) : Bool :=
  ([l1, u1].all fun x1 =>
   [l2, u2].all fun x2 =>
   [l3, u3].all fun x3 =>
   [l4, u4].all fun x4 =>
   [l5, u5].all fun x5 =>
   [l6, u6].all fun x6 =>
     decide (0 < d4CornerZ x1 x2 x3 x4 x5 x6))

theorem deltaX4_pos_of_cornersZ (S : Int) (hS : 0 < (S : ℝ))
    (l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 : Int)
    (hok : allCornersD4PosZ l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : (l1 : ℝ) / S ≤ x1 ∧ x1 ≤ (u1 : ℝ) / S)
    (hx2 : (l2 : ℝ) / S ≤ x2 ∧ x2 ≤ (u2 : ℝ) / S)
    (hx3 : (l3 : ℝ) / S ≤ x3 ∧ x3 ≤ (u3 : ℝ) / S)
    (hx4 : (l4 : ℝ) / S ≤ x4 ∧ x4 ≤ (u4 : ℝ) / S)
    (hx5 : (l5 : ℝ) / S ≤ x5 ∧ x5 ≤ (u5 : ℝ) / S)
    (hx6 : (l6 : ℝ) / S ≤ x6 ∧ x6 ≤ (u6 : ℝ) / S) :
    0 < deltaX4 x1 x2 x3 x4 x5 x6 := by
  have hS2 : (0 : ℝ) < (S : ℝ) * (S : ℝ) := mul_pos hS hS
  have hc : ∀ a1 ∈ [l1, u1], ∀ a2 ∈ [l2, u2], ∀ a3 ∈ [l3, u3],
      ∀ a4 ∈ [l4, u4], ∀ a5 ∈ [l5, u5], ∀ a6 ∈ [l6, u6],
      0 < deltaX4 ((a1 : ℝ) / S) ((a2 : ℝ) / S) ((a3 : ℝ) / S) ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S) := by
    intro a1 h1 a2 h2 a3 h3 a4 h4 a5 h5 a6 h6
    unfold allCornersD4PosZ at hok
    simp only [List.all_eq_true, decide_eq_true_eq] at hok
    have hz : (0 : Int) < d4CornerZ a1 a2 a3 a4 a5 a6 := hok a1 h1 a2 h2 a3 h3 a4 h4 a5 h5 a6 h6
    have hr : (0 : ℝ) < (d4CornerZ a1 a2 a3 a4 a5 a6 : ℝ) := by exact_mod_cast hz
    have heq : deltaX4 ((a1 : ℝ) / S) ((a2 : ℝ) / S) ((a3 : ℝ) / S) ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S) =
        (d4CornerZ a1 a2 a3 a4 a5 a6 : ℝ) / ((S : ℝ) * (S : ℝ)) := by
      unfold deltaX4 d4CornerZ; push_cast; field_simp [ne_of_gt hS]; ring
    rw [heq]; exact div_pos hr hS2
  have hstep1 : ∀ a2 ∈ [l2, u2], ∀ a3 ∈ [l3, u3], ∀ a4 ∈ [l4, u4], ∀ a5 ∈ [l5, u5], ∀ a6 ∈ [l6, u6],
      0 < deltaX4 x1 ((a2 : ℝ) / S) ((a3 : ℝ) / S) ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S) := by
    intro a2 h2 a3 h3 a4 h4 a5 h5 a6 h6
    have ha := hc l1 (by simp) a2 h2 a3 h3 a4 h4 a5 h5 a6 h6
    have hb := hc u1 (by simp) a2 h2 a3 h3 a4 h4 a5 h5 a6 h6
    have hform : ∀ t : ℝ, deltaX4 t ((a2 : ℝ) / S) ((a3 : ℝ) / S) ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S) =
        -(t * t) + ((a2 : ℝ) / S + (a3 : ℝ) / S - 2 * ((a4 : ℝ) / S) + (a5 : ℝ) / S + (a6 : ℝ) / S) * t +
          (((a2 : ℝ) / S) * ((a5 : ℝ) / S) + ((a3 : ℝ) / S) * ((a6 : ℝ) / S) -
           ((a2 : ℝ) / S) * ((a3 : ℝ) / S) - ((a5 : ℝ) / S) * ((a6 : ℝ) / S)) := fun t => by unfold deltaX4; ring
    rw [hform] at ha hb ⊢
    exact min_concave_quad hx1.1 hx1.2 ha hb
  have hstep2 : ∀ a3 ∈ [l3, u3], ∀ a4 ∈ [l4, u4], ∀ a5 ∈ [l5, u5], ∀ a6 ∈ [l6, u6],
      0 < deltaX4 x1 x2 ((a3 : ℝ) / S) ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S) := by
    intro a3 h3 a4 h4 a5 h5 a6 h6
    have ha := hstep1 l2 (by simp) a3 h3 a4 h4 a5 h5 a6 h6
    have hb := hstep1 u2 (by simp) a3 h3 a4 h4 a5 h5 a6 h6
    have hform : ∀ t : ℝ, deltaX4 x1 t ((a3 : ℝ) / S) ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S) =
        (x1 + (a5 : ℝ) / S - (a3 : ℝ) / S) * t +
          (x1 * (-x1 + (a3 : ℝ) / S - 2 * ((a4 : ℝ) / S) + (a5 : ℝ) / S + (a6 : ℝ) / S) +
           ((a3 : ℝ) / S) * ((a6 : ℝ) / S) - ((a5 : ℝ) / S) * ((a6 : ℝ) / S)) := fun t => by unfold deltaX4; ring
    rw [hform] at ha hb ⊢; exact min_affine hx2.1 hx2.2 ha hb
  have hstep3 : ∀ a4 ∈ [l4, u4], ∀ a5 ∈ [l5, u5], ∀ a6 ∈ [l6, u6],
      0 < deltaX4 x1 x2 x3 ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S) := by
    intro a4 h4 a5 h5 a6 h6
    have ha := hstep2 l3 (by simp) a4 h4 a5 h5 a6 h6
    have hb := hstep2 u3 (by simp) a4 h4 a5 h5 a6 h6
    have hform : ∀ t : ℝ, deltaX4 x1 x2 t ((a4 : ℝ) / S) ((a5 : ℝ) / S) ((a6 : ℝ) / S) =
        (x1 + (a6 : ℝ) / S - x2) * t +
          (x1 * (-x1 + x2 - 2 * ((a4 : ℝ) / S) + (a5 : ℝ) / S + (a6 : ℝ) / S) +
           x2 * ((a5 : ℝ) / S) - ((a5 : ℝ) / S) * ((a6 : ℝ) / S)) := fun t => by unfold deltaX4; ring
    rw [hform] at ha hb ⊢; exact min_affine hx3.1 hx3.2 ha hb
  have hstep4 : ∀ a5 ∈ [l5, u5], ∀ a6 ∈ [l6, u6],
      0 < deltaX4 x1 x2 x3 x4 ((a5 : ℝ) / S) ((a6 : ℝ) / S) := by
    intro a5 h5 a6 h6
    have ha := hstep3 l4 (by simp) a5 h5 a6 h6
    have hb := hstep3 u4 (by simp) a5 h5 a6 h6
    have hform : ∀ t : ℝ, deltaX4 x1 x2 x3 t ((a5 : ℝ) / S) ((a6 : ℝ) / S) =
        (-2 * x1) * t +
          (x1 * (-x1 + x2 + x3 + (a5 : ℝ) / S + (a6 : ℝ) / S) +
           x2 * ((a5 : ℝ) / S) + x3 * ((a6 : ℝ) / S) - x2 * x3 - ((a5 : ℝ) / S) * ((a6 : ℝ) / S)) :=
      fun t => by unfold deltaX4; ring
    rw [hform] at ha hb ⊢; exact min_affine hx4.1 hx4.2 ha hb
  have hstep5 : ∀ a6 ∈ [l6, u6], 0 < deltaX4 x1 x2 x3 x4 x5 ((a6 : ℝ) / S) := by
    intro a6 h6
    have ha := hstep4 l5 (by simp) a6 h6
    have hb := hstep4 u5 (by simp) a6 h6
    have hform : ∀ t : ℝ, deltaX4 x1 x2 x3 x4 t ((a6 : ℝ) / S) =
        (x1 + x2 - (a6 : ℝ) / S) * t +
          (x1 * (-x1 + x2 + x3 - 2 * x4 + (a6 : ℝ) / S) + x3 * ((a6 : ℝ) / S) - x2 * x3) :=
      fun t => by unfold deltaX4; ring
    rw [hform] at ha hb ⊢; exact min_affine hx5.1 hx5.2 ha hb
  have ha := hstep5 l6 (by simp)
  have hb := hstep5 u6 (by simp)
  have hform : ∀ t : ℝ, deltaX4 x1 x2 x3 x4 x5 t =
      (x1 + x3 - x5) * t + (x1 * (-x1 + x2 + x3 - 2 * x4 + x5) + x2 * x5 - x2 * x3) :=
    fun t => by unfold deltaX4; ring
  rw [hform] at ha hb ⊢; exact min_affine hx6.1 hx6.2 ha hb

theorem t_lt_one_of_d4_pos {d4 y D : ℝ} (hy : 0 < y) (hD : 0 < D) (hd4 : 0 < d4) :
    -d4 * (y * (Real.sqrt D * 2))⁻¹ < 1 := by
  have hden : 0 < y * (Real.sqrt D * 2) := by have := Real.sqrt_pos.mpr hD; positivity
  have hneg : -d4 * (y * (Real.sqrt D * 2))⁻¹ < 0 := mul_neg_of_neg_of_pos (by linarith) (inv_pos.mpr hden)
  linarith

theorem deltaX4_pos_7931_k0 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) :
    0 < deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  refine deltaX4_pos_of_cornersZ 10000 (by norm_num)
    40000 63504 40000 63504 40000 63504 40000 63504 63504 80001 63504 80001
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals constructor <;> (try norm_num) <;> nlinarith

theorem deltaX4_pos_8248_k1 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h5 : y5 = 2) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) := by
  subst h5
  refine deltaX4_pos_of_cornersZ 10000 (by norm_num)
    40000 63504 40000 63504 40000 63504 40000 40000 40000 63504 63504 80001
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals constructor <;> (try norm_num) <;> nlinarith

theorem deltaX4_pos_8248_k2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 2828427124747 / 1000000000000)
    (h5 : y5 = 2) (h6 : y6 = 2) :
    0 < deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) := by
  subst h5; subst h6
  refine deltaX4_pos_of_cornersZ 10000 (by norm_num)
    40000 63504 40000 63504 40000 63504 40000 40000 63504 80001 40000 40000
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals constructor <;> (try norm_num) <;> nlinarith

/-! ## 3. Symmetries (`dihY`, `rhazim`, `solY`, `taum`) -/

theorem dihY_sym_wing (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y2 y3 y4 y5 y6 = dihY y1 y3 y2 y4 y6 y5 :=
  dihY_swap23 y1 y2 y3 y4 y5 y6

theorem dihY_sym_fb (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y2 y3 y4 y5 y6 = dihY y1 y6 y5 y4 y3 y2 := by
  have hd : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      deltaX (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) := by unfold deltaX; ring
  have hd4 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      deltaX4 (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) := by unfold deltaX4; ring
  unfold dihY dihXf; rw [hd, hd4]

theorem rhazim_sym_wing (y1 y2 y3 y4 y5 y6 : ℝ) :
    rhazim y1 y2 y3 y4 y5 y6 = rhazim y1 y3 y2 y4 y6 y5 := by
  unfold rhazim; rw [dihY_sym_wing]

theorem rhazim_sym_fb (y1 y2 y3 y4 y5 y6 : ℝ) :
    rhazim y1 y2 y3 y4 y5 y6 = rhazim y1 y6 y5 y4 y3 y2 := by
  unfold rhazim; rw [dihY_sym_fb]

theorem v4_min_dihY {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (hsym_wing : ∀ y1 y2 y3 y4 y5 y6, P y1 y3 y2 y4 y6 y5 → P y1 y2 y3 y4 y5 y6)
    (hsym_fb : ∀ y1 y2 y3 y4 y5 y6, P y1 y6 y5 y4 y3 y2 → P y1 y2 y3 y4 y5 y6)
    (hord : ∀ y1 y2 y3 y4 y5 y6, y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6
  by_cases h23 : y2 ≤ y3
  · by_cases h25 : y2 ≤ y5
    · by_cases h26 : y2 ≤ y6
      · exact hord y1 y2 y3 y4 y5 y6 h23 h25 h26
      · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))
    · by_cases h56 : y5 ≤ y6
      · exact hsym_wing _ _ _ _ _ _ (hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ h56 (by linarith) (by linarith)))
      · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))
  · by_cases h35 : y3 ≤ y5
    · by_cases h36 : y3 ≤ y6
      · exact hsym_wing _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) h36 h35)
      · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))
    · by_cases h56 : y5 ≤ y6
      · exact hsym_wing _ _ _ _ _ _ (hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ h56 (by linarith) (by linarith)))
      · exact hsym_fb _ _ _ _ _ _ (hord _ _ _ _ _ _ (by linarith) (by linarith) (by linarith))

theorem solY_swap12 (y1 y2 y3 y4 y5 y6 : ℝ) :
    solY y1 y2 y3 y4 y5 y6 = solY y2 y1 y3 y5 y4 y6 := by
  have hdef : ∀ a b c d e f : ℝ,
      solY a b c d e f = dihY a b c d e f + dihY b c a e f d + dihY c a b f d e - Real.pi :=
    fun _ _ _ _ _ _ => rfl
  rw [hdef, hdef, dihY_sym_wing y2 y1 y3 y5 y4 y6, dihY_sym_wing y1 y3 y2 y4 y6 y5,
      dihY_sym_wing y3 y2 y1 y6 y5 y4]
  ring

theorem solY_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    solY y1 y2 y3 y4 y5 y6 = solY y1 y3 y2 y4 y6 y5 := by
  have hdef : ∀ a b c d e f : ℝ,
      solY a b c d e f = dihY a b c d e f + dihY b c a e f d + dihY c a b f d e - Real.pi :=
    fun _ _ _ _ _ _ => rfl
  rw [hdef, hdef, dihY_sym_wing y1 y3 y2 y4 y6 y5, dihY_sym_wing y3 y2 y1 y6 y5 y4,
      dihY_sym_wing y2 y1 y3 y5 y4 y6]
  ring

theorem s3_sort_6 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (hs12 : ∀ y1 y2 y3 y4 y5 y6, P y2 y1 y3 y5 y4 y6 → P y1 y2 y3 y4 y5 y6)
    (hs23 : ∀ y1 y2 y3 y4 y5 y6, P y1 y3 y2 y4 y6 y5 → P y1 y2 y3 y4 y5 y6)
    (hord : ∀ y1 y2 y3 y4 y5 y6, y1 ≤ y2 → y2 ≤ y3 → P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6, P y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6
  by_cases h12 : y1 ≤ y2
  · by_cases h23 : y2 ≤ y3
    · exact hord y1 y2 y3 y4 y5 y6 h12 h23
    · by_cases h13 : y1 ≤ y3
      · exact hs23 _ _ _ _ _ _ (hord _ _ _ _ _ _ h13 (le_of_not_ge h23))
      · exact hs23 _ _ _ _ _ _ (hs12 _ _ _ _ _ _ (hord _ _ _ _ _ _ (le_of_not_ge h13) h12))
  · by_cases h13 : y1 ≤ y3
    · exact hs12 _ _ _ _ _ _ (hord _ _ _ _ _ _ (le_of_not_ge h12) h13)
    · by_cases h23 : y2 ≤ y3
      · exact hs12 _ _ _ _ _ _ (hs23 _ _ _ _ _ _ (hord _ _ _ _ _ _ h23 (le_of_not_ge h13)))
      · exact hs12 _ _ _ _ _ _ (hs23 _ _ _ _ _ _ (hs12 _ _ _ _ _ _ (hord _ _ _ _ _ _ (le_of_not_ge h23) (le_of_not_ge h12))))

theorem taum_swap12 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y2 y1 y3 y5 y4 y6 := (taum_sym2 y1 y2 y3 y4 y5 y6).1

theorem taum_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y1 y3 y2 y4 y6 y5 := (taum_sym2 y1 y2 y3 y4 y5 y6).2

theorem taum_cyc (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y2 y3 y1 y5 y6 y4 := by
  rw [taum_swap12, taum_swap23]

theorem taum_cyc2 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y3 y1 y2 y6 y4 y5 := by
  rw [taum_cyc, taum_cyc]

/-! ## 4. CosElim, RhazimCos, and SolTan Box Wrappers -/

theorem dihSlot_of_cosElim {y1 y2 y3 y4 y5 y6 Lc0 rem : ℝ} {Ly : Fin 6 → ℝ}
    (slot : Fin 3) (negSign : Bool)
    (h1 : 0 < y1) (h2 : 0 < y2) (h3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hu3 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hL_lo : 0 < Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i)
    (hL_hi : Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i < Real.pi)
    (hrem : |Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i - Real.pi / 2| ^ 13 / 6227020800 ≤ rem)
    (hpos : 0 < cosElimTarget slot negSign Lc0 Ly rem (vec6 y1 y2 y3 y4 y5 y6)) :
    let L := Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i
    let d := match slot.val with
      | 0 => dihY y1 y2 y3 y4 y5 y6
      | 1 => dih2Y y1 y2 y3 y4 y5 y6
      | _ => dih3Y y1 y2 y3 y4 y5 y6
    if negSign then d < L else L < d := by
  set x := vec6 y1 y2 y3 y4 y5 y6
  set L := Lc0 + ∑ i : Fin 6, x i * Ly i
  have hd2 : 0 < deltaY y2 y3 y1 y5 y6 y4 := by
    have : deltaY y2 y3 y1 y5 y6 y4 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rwa [this]
  have hd3 : 0 < deltaY y3 y1 y2 y6 y4 y5 := by
    have : deltaY y3 y1 y2 y6 y4 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rwa [this]
  have hu216 : 0 < upsX (y2 * y2) (y1 * y1) (y6 * y6) := by
    have : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by unfold upsX; ring
    rwa [this]
  have hu315 : 0 < upsX (y3 * y3) (y1 * y1) (y5 * y5) := by
    have : upsX (y3 * y3) (y1 * y1) (y5 * y5) = upsX (y1 * y1) (y3 * y3) (y5 * y5) := by unfold upsX; ring
    rwa [this]
  have hu324 : 0 < upsX (y3 * y3) (y2 * y2) (y4 * y4) := by
    have : upsX (y3 * y3) (y2 * y2) (y4 * y4) = upsX (y2 * y2) (y3 * y3) (y4 * y4) := by unfold upsX; ring
    rwa [this]
  fin_cases slot <;> cases negSign
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine dihY_gt_of_cosElim h1 hd hu1 hu2 (le_of_lt hL_lo) (le_of_lt hL_hi) hrem ?_
    simpa [cosElimTarget, x, vec6, L] using hpos
  · simp only [↓reduceIte]
    refine dihY_lt_of_cosElim h1 hd hu1 hu2 (le_of_lt hL_lo) (le_of_lt hL_hi) hrem ?_
    simpa [cosElimTarget, x, vec6, L] using hpos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hd2' : 0 < deltaY y2 y1 y3 y5 y4 y6 := by
      have : deltaY y2 y1 y3 y5 y4 y6 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
      rwa [this]
    unfold dih2Y
    refine dihY_gt_of_cosElim h2 hd2' hu216 hu3 (le_of_lt hL_lo) (le_of_lt hL_hi) hrem ?_
    simpa [cosElimTarget, x, vec6, L] using hpos
  · simp only [↓reduceIte]
    have hd2' : 0 < deltaY y2 y1 y3 y5 y4 y6 := by
      have : deltaY y2 y1 y3 y5 y4 y6 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
      rwa [this]
    unfold dih2Y
    refine dihY_lt_of_cosElim h2 hd2' hu216 hu3 (le_of_lt hL_lo) (le_of_lt hL_hi) hrem ?_
    simpa [cosElimTarget, x, vec6, L] using hpos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine dihY_gt_of_cosElim h3 hd3 hu315 hu324 (le_of_lt hL_lo) (le_of_lt hL_hi) hrem ?_
    simpa [cosElimTarget, x, vec6, L] using hpos
  · simp only [↓reduceIte]
    refine dihY_lt_of_cosElim h3 hd3 hu315 hu324 (le_of_lt hL_lo) (le_of_lt hL_hi) hrem ?_
    simpa [cosElimTarget, x, vec6, L] using hpos

theorem dihSlot_of_cosElim_box {y1 y2 y3 y4 y5 y6 Lc0 rem M_up : ℝ} {Ly : Fin 6 → ℝ}
    (slot : Fin 3) (neg : Bool)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 3) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hL_lo : 0 < Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5))
    (hL_hi : Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) < 3141592 / 1000000)
    (hM_lo : 3141593 / 2000000 - M_up ≤ Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5))
    (hM_hi : Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) ≤ 3141592 / 2000000 + M_up)
    (hrem : M_up ^ 13 / 6227020800 ≤ rem)
    (hpos : 0 < cosElimTarget slot neg Lc0 Ly rem (vec6 y1 y2 y3 y4 y5 y6)) :
    if neg then
      (match slot.val with | 0 => dihY y1 y2 y3 y4 y5 y6 | 1 => dih2Y y1 y2 y3 y4 y5 y6 | _ => dih3Y y1 y2 y3 y4 y5 y6) <
        Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5)
    else
      Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) <
        (match slot.val with | 0 => dihY y1 y2 y3 y4 y5 y6 | 1 => dih2Y y1 y2 y3 y4 y5 y6 | _ => dih3Y y1 y2 y3 y4 y5 y6) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have hsum : ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i =
      y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5 := by simp only [Fin.sum_univ_six, vec6]
  have hL_abs : |Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i - Real.pi / 2| ≤ M_up := by
    rw [hsum, abs_le]; constructor <;> linarith
  have hrem_ok : |Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i - Real.pi / 2| ^ 13 / 6227020800 ≤ rem := by
    have := pow_le_pow_left₀ (abs_nonneg _) hL_abs 13; linarith
  have hres := dihSlot_of_cosElim (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6) slot neg
    (by linarith) (by linarith) (by linarith) (deltaY_pos_252_30_4 h1 h2 h3 h4 h5 h6)
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (by rw [hsum]; linarith) (by rw [hsum]; linarith) hrem_ok hpos
  rwa [hsum] at hres

/-- Box wrapper for `rhazim` (`slot = 0`) and `rhazim2` (`slot = 1`) with `negSign = false`. -/
theorem rhazimSlot_gt_of_rhazimCos_box {y1 y2 y3 y4 y5 y6 Lc0 rem M_up : ℝ} {Ly : Fin 6 → ℝ}
    (slot : Fin 2)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hu3 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hL_lo : 0 ≤ Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5))
    (hL_hi : Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) ≤
        (3141592 / 1000000 : ℝ) * rho (if slot.val = 0 then y1 else y2))
    (hM_lo : (3141593 / 2000000 - M_up) * rho (if slot.val = 0 then y1 else y2) ≤
        Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5))
    (hM_hi : Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) ≤
        (3141592 / 2000000 + M_up) * rho (if slot.val = 0 then y1 else y2))
    (hrem : M_up ^ 13 / 6227020800 ≤ rem)
    (hpos : 0 < rhazimCosTarget ⟨slot.val, by omega⟩ false Lc0 Ly rem (vec6 y1 y2 y3 y4 y5 y6)) :
    Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) <
      (if slot.val = 0 then rhazim y1 y2 y3 y4 y5 y6 else rhazim2 y1 y2 y3 y4 y5 y6) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  set L := Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5)
  have hsum : ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i =
      y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5 := by simp only [Fin.sum_univ_six, vec6]
  have hq_bounds : ∀ r : ℝ, 0 < r → L ≤ (3141592 / 1000000) * r →
      (3141593 / 2000000 - M_up) * r ≤ L → L ≤ (3141592 / 2000000 + M_up) * r →
      0 ≤ L * r⁻¹ ∧ L * r⁻¹ ≤ Real.pi ∧ |L * r⁻¹ - Real.pi / 2| ^ 13 / 6227020800 ≤ rem := by
    intro r hr h1r h2r h3r
    have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
    have hmul_inv : r * r⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr)
    have hq_lo : 0 ≤ L * r⁻¹ := mul_nonneg hL_lo (le_of_lt hr_inv)
    have hq_hi : L * r⁻¹ ≤ 3141592 / 1000000 := by
      have := mul_le_mul_of_nonneg_right h1r (le_of_lt hr_inv); rwa [mul_assoc, hmul_inv, mul_one] at this
    have hq_mlo : 3141593 / 2000000 - M_up ≤ L * r⁻¹ := by
      have := mul_le_mul_of_nonneg_right h2r (le_of_lt hr_inv); rwa [mul_assoc, hmul_inv, mul_one] at this
    have hq_mhi : L * r⁻¹ ≤ 3141592 / 2000000 + M_up := by
      have := mul_le_mul_of_nonneg_right h3r (le_of_lt hr_inv); rwa [mul_assoc, hmul_inv, mul_one] at this
    have habs : |L * r⁻¹ - Real.pi / 2| ≤ M_up := by rw [abs_le]; constructor <;> linarith
    have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 13
    exact ⟨hq_lo, by linarith, by linarith⟩
  fin_cases slot
  · simp only [Fin.zero_eta, Fin.val_zero, ↓reduceIte] at hL_hi hM_lo hM_hi ⊢
    have hrho1 : 0 < rho y1 := rho_pos_of_ge2 h1.1
    obtain ⟨hq0, hqpi, hqrem⟩ := hq_bounds (rho y1) hrho1 hL_hi hM_lo hM_hi
    have hres := rhazim_gt_of_rhazimCos (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6)
      (L := L) (rem := rem) (by linarith) hrho1 hd hu1 hu2 hq0 hqpi hqrem (by
        simpa [rhazimCosTarget, Fin.sum_univ_six, vec6, hsum, L] using hpos)
    unfold rhazim; rwa [rhoICD_eq_rho]
  · simp only [Fin.mk_one, Fin.val_one, one_ne_zero, ↓reduceIte] at hL_hi hM_lo hM_hi ⊢
    have hrho2 : 0 < rho y2 := rho_pos_of_ge2 h2.1
    obtain ⟨hq0, hqpi, hqrem⟩ := hq_bounds (rho y2) hrho2 hL_hi hM_lo hM_hi
    have hd2 : 0 < deltaY y2 y3 y1 y5 y6 y4 := by
      have : deltaY y2 y3 y1 y5 y6 y4 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
      rwa [this]
    have hu216 : 0 < upsX (y2 * y2) (y1 * y1) (y6 * y6) := by
      have : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by unfold upsX; ring
      rwa [this]
    have hres := rhazim_gt_of_rhazimCos (y1 := y2) (y2 := y3) (y3 := y1) (y4 := y5) (y5 := y6) (y6 := y4)
      (L := L) (rem := rem) (by linarith) hrho2 hd2 hu3 hu216 hq0 hqpi hqrem (by
        simpa [rhazimCosTarget, Fin.sum_univ_six, vec6, hsum, L] using hpos)
    have hr2 : rhazim2 y1 y2 y3 y4 y5 y6 = rho y2 * dihY y2 y3 y1 y5 y6 y4 := by
      change rhazim y2 y3 y1 y5 y6 y4 = _; unfold rhazim; rw [rhoICD_eq_rho]
    rwa [hr2]

/-- Elementary lower bound `cosPoly10 u ≥ 1/2` for `|u| ≤ 1`. -/
theorem cosPoly10_ge_half {u : ℝ} (hu : |u| ≤ 1) : (1 / 2 : ℝ) ≤ cosPoly10 u := by
  have hu2 : u ^ 2 ≤ 1 := by
    have := abs_le.mp hu; nlinarith
  have h1 : 0 ≤ 1 - u ^ 2 / 30 := by linarith
  have h2 : 0 ≤ 1 - u ^ 2 / 90 := by linarith
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hu8 : 0 ≤ u ^ 8 := by positivity
  have hid : cosPoly10 u = (1 - u ^ 2 / 2) + (u ^ 4 / 24) * (1 - u ^ 2 / 30) +
      (u ^ 8 / 40320) * (1 - u ^ 2 / 90) := by
    unfold cosPoly10; ring
  rw [hid]; nlinarith

/-- Elementary lower bound `sinPoly9 u ≥ 1/12` for `1/10 ≤ u ≤ 1`. -/
theorem sinPoly9_ge_twelfth {u : ℝ} (hlo : 1 / 10 ≤ u) (hhi : u ≤ 1) : (1 / 12 : ℝ) ≤ sinPoly9 u := by
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have h1 : 5 / 6 ≤ 1 - u ^ 2 / 6 := by linarith
  have h2 : 0 ≤ 1 - u ^ 2 / 42 := by linarith
  have hu5 : 0 ≤ u ^ 5 := by positivity
  have hu9 : 0 ≤ u ^ 9 := by positivity
  have hid : sinPoly9 u = u * (1 - u ^ 2 / 6) + (u ^ 5 / 120) * (1 - u ^ 2 / 42) + u ^ 9 / 362880 := by
    unfold sinPoly9; ring
  rw [hid]; nlinarith

/-- Unified box wrapper for ALL 4 `SolTan` combinations (`negSign × useSq`) on `[2, 2.52]^6`. -/
theorem solY_of_solTan_box {y1 y2 y3 y4 y5 y6 uc0 rem U_up : ℝ} {uy : Fin 6 → ℝ}
    (negSign useSq : Bool)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hU_lo : -U_up ≤ uc0 + (y1 * uy 0 + y2 * uy 1 + y3 * uy 2 + y4 * uy 3 + y5 * uy 4 + y6 * uy 5))
    (hU_hi : uc0 + (y1 * uy 0 + y2 * uy 1 + y3 * uy 2 + y4 * uy 3 + y5 * uy 4 + y6 * uy 5) ≤ U_up)
    (hU_lt : U_up ≤ 1)
    (hrem12 : U_up ^ 12 / 479001600 ≤ rem)
    (hrem11 : U_up ^ 11 / 39916800 ≤ rem)
    (hsq_ok : useSq = true →
      (negSign = false → rem ≤ 1 / 2) ∧
      (negSign = true → 1 / 10 ≤ uc0 + (y1 * uy 0 + y2 * uy 1 + y3 * uy 2 + y4 * uy 3 + y5 * uy 4 + y6 * uy 5) ∧ rem ≤ 1 / 12))
    (hpos : 0 < solTanTarget negSign useSq uc0 uy rem (vec6 y1 y2 y3 y4 y5 y6)) :
    let u := uc0 + (y1 * uy 0 + y2 * uy 1 + y3 * uy 2 + y4 * uy 3 + y5 * uy 4 + y6 * uy 5)
    if negSign then solY y1 y2 y3 y4 y5 y6 < 2 * u else 2 * u < solY y1 y2 y3 y4 y5 y6 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  set u := uc0 + (y1 * uy 0 + y2 * uy 1 + y3 * uy 2 + y4 * uy 3 + y5 * uy 4 + y6 * uy 5)
  have hsum : ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * uy i =
      y1 * uy 0 + y2 * uy 1 + y3 * uy 2 + y4 * uy 3 + y5 * uy 4 + y6 * uy 5 := by simp only [Fin.sum_univ_six, vec6]
  have habs : |u| ≤ U_up := by rw [abs_le]; exact ⟨hU_lo, hU_hi⟩
  have hU_nn : 0 ≤ U_up := le_trans (abs_nonneg u) habs
  have hu_lo : -(Real.pi / 2) < u := by linarith
  have hu_hi : u < Real.pi / 2 := by linarith
  have hr12 : |u| ^ 12 / 479001600 ≤ rem := by
    have := pow_le_pow_left₀ (abs_nonneg _) habs 12; linarith
  have hr11 : |u| ^ 11 / 39916800 ≤ rem := by
    have := pow_le_pow_left₀ (abs_nonneg _) habs 11; linarith
  have hd : 0 < deltaY y1 y2 y3 y4 y5 y6 := deltaY_pos_252_30_4 h1 h2 h3 ⟨h4.1, by linarith⟩ h5 h6
  have hea : 0 < twoEulerAY y1 y2 y3 y4 y5 y6 := twoEulerAY_pos_wide h1 h2 h3 ⟨h4.1, by linarith⟩ ⟨h5.1, by linarith⟩ ⟨h6.1, by linarith⟩
  have hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) := upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hu2 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) := upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hu3 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) := upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  cases useSq <;> cases negSign
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact solY_gt_of_solTan_sqrt (by linarith) (by linarith) (by linarith) hu1 hu2 hu3 hea hd hu_lo hu_hi hr12 hr11
      (by simpa [solTanTarget, Fin.sum_univ_six, vec6, hsum, u] using hpos)
  · simp only [↓reduceIte]
    exact solY_lt_of_solTan_sqrt (by linarith) (by linarith) (by linarith) hu1 hu2 hu3 hea hd hu_lo hu_hi hr12 hr11
      (by simpa [solTanTarget, Fin.sum_univ_six, vec6, hsum, u] using hpos)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcl : 0 ≤ cosPoly10 u - rem := by
      have hc := cosPoly10_ge_half (le_trans habs hU_lt)
      have hrm := (hsq_ok rfl).1 rfl
      linarith
    exact solY_gt_of_solTan_sq (by linarith) (by linarith) (by linarith) hu1 hu2 hu3 hea hd hu_lo hu_hi hcl hr12 hr11
      (by simpa [solTanTarget, Fin.sum_univ_six, vec6, hsum, u] using hpos)
  · simp only [↓reduceIte]
    have hsl : 0 ≤ sinPoly9 u - rem := by
      obtain ⟨hulo, hrm⟩ := (hsq_ok rfl).2 rfl
      have hs := sinPoly9_ge_twelfth hulo (le_trans hU_hi hU_lt)
      linarith
    exact solY_lt_of_solTan_sq (by linarith) (by linarith) (by linarith) hu1 hu2 hu3 hea hd hu_lo hu_hi hsl hr12 hr11
      (by simpa [solTanTarget, Fin.sum_univ_six, vec6, hsum, u] using hpos)

/-! ## 5. Tag-Gated `eulerTaum` Soundness & Reusable Adapter Specs -/

noncomputable def gatedAdapter (ok : Nat → Bool) (mk : Nat → List QR → List (NNode 6)) :
    Nat → List QR → List (NNode 6) :=
  fun tags sqrts => if ok tags then mk tags sqrts else []

def treeTagsOkAt (targetDag : Nat) (ok : Nat → Bool) : LpTreeL2Plus → Bool
  | .k2t t _ => if targetDag = 0 then ok t else true
  | .quad t _ => if targetDag = 0 then ok t else true
  | .dualChol t _ _ => if targetDag = 0 then ok t else true
  | .disj d c =>
      if d = targetDag then
        match c with
        | .k2t t _ | .quad t _ | .dualChol t _ _ => ok t
        | _ => true
      else true
  | .symPrune _ _ => true
  | .guardPrune => true
  | .monoPin _ _ t _ ch => (if targetDag = 0 then ok t else true) && treeTagsOkAt targetDag ok ch
  | .concaveSplit _ t _ lo hi => (if targetDag = 0 then ok t else true) && treeTagsOkAt targetDag ok lo && treeTagsOkAt targetDag ok hi
  | .bisect _ _ l r => treeTagsOkAt targetDag ok l && treeTagsOkAt targetDag ok r

private theorem checkLpLeafFlat56_gate_eq (ok : Nat → Bool)
    (mk : Nat → List QR → List (NNode 6)) (cur : CBox6) (leaf : LpTreeL2Plus)
    (ht : match leaf with
          | .k2t t _ => ok t = true
          | .quad t _ => ok t = true
          | .dualChol t _ _ => ok t = true
          | _ => True) :
    checkLpLeafFlat56 (gatedAdapter ok mk) cur leaf = checkLpLeafFlat56 mk cur leaf := by
  cases leaf with
  | k2t t s => simp only at ht; simp [checkLpLeafFlat56, gatedAdapter, ht]
  | quad t s => simp only at ht; simp [checkLpLeafFlat56, gatedAdapter, ht]
  | dualChol t s lam => simp only at ht; simp [checkLpLeafFlat56, gatedAdapter, ht]
  | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ | guardPrune =>
    simp [checkLpLeafFlat56]

theorem checkLpTreeFlat56_gate_list_eq (targetDag : Nat) (ok : Nat → Bool)
    (mkDags : List (Nat → List QR → List (NNode 6))) (guard : Option LpGuard) :
    ∀ (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      treeTagsOkAt targetDag ok tree = true →
      checkLpTreeFlat56 (mkDags.mapIdx fun i mk => if i = targetDag then gatedAdapter ok mk else mk) guard symPairs cur tree =
        checkLpTreeFlat56 mkDags guard symPairs cur tree := by
  set mkG := mkDags.mapIdx fun i mk => if i = targetDag then gatedAdapter ok mk else mk
  have hget : ∀ i, mkG[i]? = (mkDags[i]?).map (fun mk => if i = targetDag then gatedAdapter ok mk else mk) := by
    intro i; simp [mkG]
  intro tree
  induction tree with
  | k2t t s =>
    intro sp cur ht
    simp only [checkLpTreeFlat56, hget 0]
    cases h0 : mkDags[0]? with
    | none => rfl
    | some mk =>
      simp only [Option.map_some]
      by_cases hz : 0 = targetDag
      · subst hz; simp only [↓reduceIte]; simp only [treeTagsOkAt, ↓reduceIte] at ht
        exact checkLpLeafFlat56_gate_eq ok mk cur (.k2t t s) ht
      · simp [hz]
  | quad t s =>
    intro sp cur ht
    simp only [checkLpTreeFlat56, hget 0]
    cases h0 : mkDags[0]? with
    | none => rfl
    | some mk =>
      simp only [Option.map_some]
      by_cases hz : 0 = targetDag
      · subst hz; simp only [↓reduceIte]; simp only [treeTagsOkAt, ↓reduceIte] at ht
        exact checkLpLeafFlat56_gate_eq ok mk cur (.quad t s) ht
      · simp [hz]
  | dualChol t s lam =>
    intro sp cur ht
    simp only [checkLpTreeFlat56, hget 0]
    cases h0 : mkDags[0]? with
    | none => rfl
    | some mk =>
      simp only [Option.map_some]
      by_cases hz : 0 = targetDag
      · subst hz; simp only [↓reduceIte]; simp only [treeTagsOkAt, ↓reduceIte] at ht
        exact checkLpLeafFlat56_gate_eq ok mk cur (.dualChol t s lam) ht
      · simp [hz]
  | disj d c _ =>
    intro sp cur ht
    simp only [checkLpTreeFlat56, hget d]
    cases hd : mkDags[d]? with
    | none => rfl
    | some mk =>
      simp only [Option.map_some]
      by_cases heq : d = targetDag
      · subst heq; simp only [↓reduceIte]; simp only [treeTagsOkAt, ↓reduceIte] at ht
        refine checkLpLeafFlat56_gate_eq ok mk cur c ?_
        cases c <;> simp_all
      · simp [heq]
  | symPrune a b => intro sp cur _; rfl
  | guardPrune => intro sp cur _; rfl
  | bisect dim cut l r ihl ihr =>
    intro sp cur ht
    simp only [treeTagsOkAt, Bool.and_eq_true] at ht
    simp only [checkLpTreeFlat56, ihl _ _ ht.1, ihr _ _ ht.2]
  | monoPin dim toHi t s ch ih =>
    intro sp cur ht
    simp only [treeTagsOkAt, Bool.and_eq_true] at ht
    cases mkDags with
    | nil => rfl
    | cons mk rest =>
      cases rest with
      | nil =>
        have hmg : mkG = [if 0 = targetDag then gatedAdapter ok mk else mk] := rfl
        simp only [checkLpTreeFlat56, hmg]
        by_cases hz : 0 = targetDag
        · subst hz; simp only [↓reduceIte] at ht ⊢
          have hch := ih (sp.filter fun p => if toHi then p.1 != dim else p.2 != dim) (boxPinFace cur dim toHi) ht.2
          rw [hmg] at hch; simp only [↓reduceIte] at hch
          simp [checkMonoStepFlat56, gatedAdapter, ht.1, hch]
        · simp only [hz, ↓reduceIte]
      | cons mk2 rest2 =>
        have hmg : mkG.length = (mk :: mk2 :: rest2).length := by simp [mkG]
        cases hmk : mkG with
        | nil => simp [hmk] at hmg
        | cons a tl =>
          cases tl with
          | nil => simp [hmk] at hmg
          | cons b tl2 => rfl
  | concaveSplit dim t s lo hi ihlo ihhi =>
    intro sp cur ht
    simp only [treeTagsOkAt, Bool.and_eq_true] at ht
    cases mkDags with
    | nil => rfl
    | cons mk rest =>
      cases rest with
      | nil =>
        have hmg : mkG = [if 0 = targetDag then gatedAdapter ok mk else mk] := rfl
        simp only [checkLpTreeFlat56, hmg]
        by_cases hz : 0 = targetDag
        · subst hz; simp only [↓reduceIte] at ht ⊢
          have hlo := ihlo (sp.filter fun p => p.2 != dim) (boxPinFace cur dim false) ht.1.2
          have hhi := ihhi (sp.filter fun p => p.1 != dim) (boxPinFace cur dim true) ht.2
          rw [hmg] at hlo hhi; simp only [↓reduceIte] at hlo hhi
          simp [checkConcaveStepFlat56, gatedAdapter, ht.1.1, hlo, hhi]
        · simp only [hz, ↓reduceIte]
      | cons mk2 rest2 =>
        have hmg : mkG.length = (mk :: mk2 :: rest2).length := by simp [mkG]
        cases hmk : mkG with
        | nil => simp [hmk] at hmg
        | cons a tl =>
          cases tl with
          | nil => simp [hmk] at hmg
          | cons b tl2 => rfl

theorem checkLpTreeOK_gate_list_of (targetDag : Nat) (ok : Nat → Bool)
    (mkDags : List (Nat → List QR → List (NNode 6))) (guard : Option LpGuard)
    (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6)
    (ht : treeTagsOkAt targetDag ok tree = true)
    (hchk : CheckLpTreeOK mkDags guard symPairs cur tree) :
    CheckLpTreeOK (mkDags.mapIdx fun i mk => if i = targetDag then gatedAdapter ok mk else mk) guard symPairs cur tree :=
  (checkLpTreeFlat56_gate_list_eq targetDag ok mkDags guard tree symPairs cur ht).trans hchk

structure LpDeltaTagCond (root : CBox6) (allowLo allowHi : Fin 3 → Prop) : Prop where
  coord_pos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i
  delta_pos : ∀ x, (tBox root).mem x → 0 < deltaXY x
  shift_lo_ok : ∀ (k : Fin 3), allowLo k → ∀ x, (tBox root).mem x →
    (let (i1, i2, i3, i4, i5, i6) := cycPerm k.val;
     let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
     -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
       (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
  shift_hi_ok : ∀ (k : Fin 3), allowHi k → ∀ x, (tBox root).mem x →
    (let (i1, i2, i3, i4, i5, i6) := cycPerm k.val;
     let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
     -1 < -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
       (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹)

private theorem sqrt_4_mul_sq_mul_w2 {y d : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  rw [show 4 * (y * y) * d = (2 * y) ^ 2 * d by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

private theorem cycPerm_lt_w2 (k : Nat) (hk : k < 3) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    i1 < 6 ∧ i2 < 6 ∧ i3 < 6 ∧ i4 < 6 ∧ i5 < 6 ∧ i6 < 6 := by
  match k with | 0 | 1 | 2 => simp [cycPerm] | _ + 3 => omega

private theorem cycPerm_sumX_w2 (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    p i1 * p i1 + p i2 * p i2 + p i3 * p i3 + p i4 * p i4 + p i5 * p i5 + p i6 * p i6 = sumX x := by
  match k with
  | 0 | 1 | 2 => dsimp [cycPerm, sumX]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; try ring
  | _ + 3 => omega

private theorem cycPerm_deltaX_w2 (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    deltaX (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6) = deltaXY x := by
  match k with
  | 0 | 1 | 2 => dsimp [cycPerm, deltaXY]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; try (unfold deltaX; ring)
  | _ + 3 => omega

private theorem cycDihY_eq_w2 (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    dihY (p i1) (p i2) (p i3) (p i4) (p i5) (p i6) = cycDihY k x := by
  match k with | 0 | 1 | 2 => rfl | _ + 3 => omega

theorem fold_lpDihBlock_tagged {root : CBox6} {allowLo allowHi : Fin 3 → Prop}
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (k : Nat) (hk : k < 3) (tag : Nat)
    (htagLo : tag = 1 → allowLo ⟨k, hk⟩)
    (htagHi : tag ≠ 0 ∧ tag ≠ 1 → allowHi ⟨k, hk⟩)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpDeltaInv acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lpDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lpDihBlock k tag acc.length).length ∧
      (∀ x, (tBox root).mem x → f_dih x = cycDihY k x) := by
  have hlt := cycPerm_lt_w2 k hk
  unfold lpDihBlock
  generalize hperm : cycPerm k = tup at hlt ⊢
  rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩
  rcases hlt with ⟨h1, h2, h3, h4, h5, h6⟩
  set base := acc.length
  have hbase : 51 ≤ base := hinv.hlen51
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat) (hj : j < 6),
      idxGetG (m ++ acc) j = some (fun x => x ⟨j, hj⟩) := fun m j hj => by
    rw [idxGetG_append m acc j (by omega)]; exact hinv.hy ⟨j, hj⟩
  have get_x : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat) (hj : j < 6),
      idxGetG (m ++ acc) (6 + j) = some (fun x => x ⟨j, hj⟩ * x ⟨j, hj⟩) := fun m j hj => by
    rw [idxGetG_append m acc (6 + j) (by omega)]; exact hinv.hx ⟨j, hj⟩
  have get_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 51 →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx (by omega)
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * x ⟨i1, h1⟩
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i2, h2⟩ * x ⟨i2, h2⟩
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i3, h3⟩ * x ⟨i3, h3⟩
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i4, h4⟩ * x ⟨i4, h4⟩
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i5, h5⟩ * x ⟨i5, h5⟩
  set X6 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i6, h6⟩ * x ⟨i6, h6⟩
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => X5 x - X3 x
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => X2 x - X6 x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => X4 x * 3
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * 2
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => sumX x - n4 x
  set n6 : (Fin 6 → ℝ) → ℝ := fun x => n5 x - n3 x
  set n7 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * n6 x
  set n8 : (Fin 6 → ℝ) → ℝ := fun x => n2 x + n7 x
  set n9 : (Fin 6 → ℝ) → ℝ := fun x => 0 - n8 x
  set n10 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2)
  set n11 : (Fin 6 → ℝ) → ℝ := fun x => (n10 x)⁻¹
  set n12 : (Fin 6 → ℝ) → ℝ := fun x => n9 x * n11 x
  set coreOut : List ((Fin 6 → ℝ) → ℝ) := [n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
  have hcore : FoldI evalLpFunI
      [mk2 3 (6 + i5) (6 + i3), mk2 3 (6 + i2) (6 + i6), mk2 4 base (base + 1),
       mk2 4 (6 + i4) 15, mk2 4 (6 + i1) 14, mk2 3 49 (base + 4), mk2 3 (base + 5) (base + 3),
       mk2 4 (6 + i1) (base + 6), mk2 2 (base + 2) (base + 7), mk2 3 12 (base + 8),
       mk2 4 i1 50, mk2 5 (base + 10) 0, mk2 4 (base + 9) (base + 11)] acc
      = some (coreOut ++ acc) := by
    have s0 : evalLpFunI acc (mk2 3 (6 + i5) (6 + i3)) = some n0 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hx ⟨i5, h5⟩, hinv.hx ⟨i3, h3⟩]; try rfl
    have s1 : evalLpFunI ([n0] ++ acc) (mk2 3 (6 + i2) (6 + i6)) = some n1 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x [n0] i2 h2, get_x [n0] i6 h6]; try rfl
    have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc,
          show base = acc.length + [].length from by simp [base], get_in_m_lp [n1] [] acc n0]; try rfl
    have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (6 + i4) 15) = some n3 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x _ i4 h4, get_old _ 15 (by omega), hinv.hc3]; try rfl
    have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) 14) = some n4 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x _ i1 h1, get_old _ 14 (by omega), hinv.hc2]; try rfl
    have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 49 (base + 4)) = some n5 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_old _ 49 (by omega), hinv.hS, show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base],
          get_head_lp n4 [n3, n2, n1, n0] acc]; try rfl
    have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 5) (base + 3)) = some n6 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n5 _ acc,
          show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_in_m_lp [n5, n4] [n2, n1, n0] acc n3]; try rfl
    have s7 : evalLpFunI ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) (base + 6)) = some n7 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_x _ i1 h1, show base + 6 = acc.length + [n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n6 _ acc]; try rfl
    have s8 : evalLpFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 2) (base + 7)) = some n8 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_in_m_lp [n7, n6, n5, n4, n3] [n1, n0] acc n2,
          show base + 7 = acc.length + [n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n7 _ acc]; try rfl
    have s9 : evalLpFunI ([n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 12 (base + 8)) = some n9 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_old _ 12 (by omega), hinv.hc0,
          show base + 8 = acc.length + [n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n8 _ acc]; try rfl
    have s10 : evalLpFunI ([n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 i1 50) = some n10 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_y _ i1 h1, get_old _ 50 (by omega), hinv.h2SqrtD]; try rfl
    have s11 : evalLpFunI ([n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 5 (base + 10) 0) = some n11 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 10 = acc.length + [n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n10 _ acc]; try rfl
    have s12 : evalLpFunI ([n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (base + 9) (base + 11)) = some n12 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 9 = acc.length + [n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base],
          get_in_m_lp [n11, n10] [n8, n7, n6, n5, n4, n3, n2, n1, n0] acc n9,
          show base + 11 = acc.length + [n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base],
          get_head_lp n11 _ acc]; try rfl
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
      (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7
      (fold_cons_eq s8 (fold_cons_eq s9 (fold_cons_eq s10 (fold_cons_eq s11
      (fold_cons_eq s12 rfl))))))))))))
  have hn8_eq : ∀ x, n8 x = deltaX4 (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x) := by
    intro x
    have hS := cycPerm_sumX_w2 k hk x; rw [hperm] at hS; dsimp only at hS
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hS
    simp only [n8, n2, n0, n1, n7, n6, n5, n4, n3]; rw [← hS]; exact dX4_S_eq _ _ _ _ _ _
  have hplain_eq : ∀ x, (tBox root).mem x → Real.pi / 2 + Real.arctan (n12 x) = cycDihY k x := by
    intro x hx
    have hDpos := hcond.delta_pos x hx
    have hypos := hcond.coord_pos x hx ⟨i1, h1⟩
    have hsym := cycPerm_deltaX_w2 k hk x; rw [hperm] at hsym; dsimp only at hsym
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsym
    have hdy := cycDihY_eq_w2 k hk x; rw [hperm] at hdy; dsimp only at hdy
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hdy
    rw [← hdy, Kepler.Nli.Engines.OxCompact.dihY_eq_atn hypos (by rw [hsym]; exact hDpos), hsym]
    have hsq : x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) * deltaXY x) := by
      rw [sqrt_4_mul_sq_mul_w2 hypos]; ring
    simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; rw [hsq]
  have get_n12 : idxGetG (coreOut ++ acc) (base + 12) = some n12 := by
    rw [show base + 12 = acc.length + [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base]]
    exact get_head_lp n12 _ acc
  by_cases ht0 : (tag == 0) = true
  · simp only [ht0, ↓reduceIte, fold_append, hcore, Option.bind_some]
    set n13 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n12 x)
    set n14 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 2 + n13 x
    have s13 : evalLpFunI (coreOut ++ acc) (mk2 11 (base + 12) 0) = some n13 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [get_n12]; try rfl
    have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 17 (base + 13)) = some n14 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_old _ 17 (by omega), hinv.hPi2,
          show base + 13 = acc.length + coreOut.length from by simp [base, coreOut], get_head_lp n13 coreOut acc]; try rfl
    exact ⟨n14, n13 :: coreOut, fold_cons_eq s13 (fold_cons_eq s14 rfl), rfl, hplain_eq⟩
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
    by_cases ht1 : (tag == 1) = true
    · simp only [ht1, ↓reduceIte, fold_append, hcore, Option.bind_some]
      set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
      set n14 : (Fin 6 → ℝ) → ℝ := fun x => 1 - n12 x
      set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
      set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
      set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
      set n18 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 4 + n17 x
      have s13 : evalLpFunI (coreOut ++ acc) (mk2 2 (base + 12) 13) = some n13 := by
        simp only [evalLpFunI, evalLpFun, mk2]; rw [get_n12, get_old _ 13 (by omega), hinv.hc1]; try rfl
      have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 3 13 (base + 12)) = some n14 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [get_old _ 13 (by omega), hinv.hc1, List.cons_append,
            idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n12]; try rfl
      have s15 : evalLpFunI (([n14, n13] ++ coreOut) ++ acc) (mk2 5 (base + 14) 0) = some n15 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 14 = acc.length + (n13 :: coreOut).length from by simp [base, coreOut],
            get_head_lp n14 (n13 :: coreOut) acc]; try rfl
      have s16 : evalLpFunI (([n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 (base + 13) (base + 15)) = some n16 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 13 = acc.length + coreOut.length from by simp [base, coreOut],
            get_in_m_lp [n15, n14] coreOut acc n13,
            show base + 15 = acc.length + ([n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n15 ([n14, n13] ++ coreOut) acc]; try rfl
      have s17 : evalLpFunI (([n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 11 (base + 16) 0) = some n17 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 16 = acc.length + ([n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n16 ([n15, n14, n13] ++ coreOut) acc]; try rfl
      have s18 : evalLpFunI (([n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 2 18 (base + 17)) = some n18 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [get_old _ 18 (by omega), hinv.hPi4,
            show base + 17 = acc.length + ([n16, n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n17 ([n16, n15, n14, n13] ++ coreOut) acc]; try rfl
      refine ⟨n18, [n17, n16, n15, n14, n13] ++ coreOut,
        fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 rfl))))),
        rfl, fun x hx => ?_⟩
      have hsh := hcond.shift_lo_ok ⟨k, hk⟩ (htagLo (by simp only [beq_iff_eq] at ht1; omega)) x hx; rw [hperm] at hsh; dsimp only at hsh
      simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsh
      have htlt : n12 x < 1 := by simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; exact hsh
      simp only [n18, n17, n16, n15, n14, n13]
      rw [arctan_shift_lo htlt]; exact hplain_eq x hx
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte, fold_append, hcore, Option.bind_some]
      set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x - 1
      set n14 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
      set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
      set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
      set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
      set n18 : (Fin 6 → ℝ) → ℝ := fun _ => (Real.pi / 4) * 3
      set n19 : (Fin 6 → ℝ) → ℝ := fun x => n18 x + n17 x
      have s13 : evalLpFunI (coreOut ++ acc) (mk2 3 (base + 12) 13) = some n13 := by
        simp only [evalLpFunI, evalLpFun, mk2]; rw [get_n12, get_old _ 13 (by omega), hinv.hc1]; try rfl
      have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 (base + 12) 13) = some n14 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [List.cons_append, idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n12,
            ← List.cons_append, get_old _ 13 (by omega), hinv.hc1]; try rfl
      have s15 : evalLpFunI (([n14, n13] ++ coreOut) ++ acc) (mk2 5 (base + 14) 0) = some n15 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 14 = acc.length + (n13 :: coreOut).length from by simp [base, coreOut],
            get_head_lp n14 (n13 :: coreOut) acc]; try rfl
      have s16 : evalLpFunI (([n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 (base + 13) (base + 15)) = some n16 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 13 = acc.length + coreOut.length from by simp [base, coreOut],
            get_in_m_lp [n15, n14] coreOut acc n13,
            show base + 15 = acc.length + ([n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n15 ([n14, n13] ++ coreOut) acc]; try rfl
      have s17 : evalLpFunI (([n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 11 (base + 16) 0) = some n17 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 16 = acc.length + ([n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n16 ([n15, n14, n13] ++ coreOut) acc]; try rfl
      have s18 : evalLpFunI (([n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 18 15) = some n18 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [get_old _ 18 (by omega), hinv.hPi4, get_old _ 15 (by omega), hinv.hc3]; try rfl
      have s19 : evalLpFunI (([n18, n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 2 (base + 18) (base + 17)) = some n19 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 18 = acc.length + ([n17, n16, n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n18 ([n17, n16, n15, n14, n13] ++ coreOut) acc,
            show base + 17 = acc.length + ([n16, n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_in_m_lp [n18] ([n16, n15, n14, n13] ++ coreOut) acc n17]; try rfl
      refine ⟨n19, [n18, n17, n16, n15, n14, n13] ++ coreOut,
        fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19 rfl)))))),
        rfl, fun x hx => ?_⟩
      have hsh := hcond.shift_hi_ok ⟨k, hk⟩ (htagHi (by simp only [beq_iff_eq] at ht0 ht1; omega)) x hx; rw [hperm] at hsh; dsimp only at hsh
      simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsh
      have htgt : -1 < n12 x := by simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; exact hsh
      simp only [n19, n18, n17, n16, n15, n14, n13]
      rw [arctan_shift_hi htgt]; exact hplain_eq x hx

theorem fold_mkEulerTaumNodes_tagged {root : CBox6} {allowLo allowHi : Fin 3 → Prop}
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (aDih c0 : QR) (cy : Fin 6 → QR) (sig : Nat) (s0 s1 s2 s3 : QR)
    (h0Lo : sig % 4 = 1 → allowLo 0) (h0Hi : sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → allowHi 0)
    (h1Lo : (sig / 4) % 4 = 1 → allowLo 1) (h1Hi : (sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → allowHi 1)
    (h2Lo : (sig / 16) % 4 = 1 → allowLo 2) (h2Hi : (sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 → allowHi 2) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  obtain ⟨n51, h_n51⟩ := opaque_fn (fun x => x 1 * x 2)
  obtain ⟨n52, h_n52⟩ := opaque_fn (fun x => x 0 * n51 x)
  obtain ⟨n53, h_n53⟩ := opaque_fn (fun x => n52 x * 2)
  obtain ⟨n54, h_n54⟩ := opaque_fn (fun x => x 0 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3))
  obtain ⟨n55, h_n55⟩ := opaque_fn (fun x => x 1 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4))
  obtain ⟨n56, h_n56⟩ := opaque_fn (fun x => n54 x + n55 x)
  obtain ⟨n57, h_n57⟩ := opaque_fn (fun x => x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
  obtain ⟨n58, h_n58⟩ := opaque_fn (fun x => n56 x + n57 x)
  obtain ⟨n59, h_n59⟩ := opaque_fn (fun x => n53 x + n58 x)
  obtain ⟨n60, h_n60⟩ := opaque_fn (fun x => (n59 x)⁻¹)
  obtain ⟨n61, h_n61⟩ := opaque_fn (fun x => Real.sqrt (deltaXY x) * n60 x)
  obtain ⟨n62, h_n62⟩ := opaque_fn (fun x => Real.arctan (n61 x))
  obtain ⟨n63, h_n63⟩ := opaque_fn (fun x => n62 x * 2)
  set mSol : List ((Fin 6 → ℝ) → ℝ) := [n63, n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51]
  have hfoldSol : FoldI evalLpFunI
      [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2 4 2 33,
       mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14] acc0 =
      some (mSol ++ acc0) := by
    have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 51 →
        idxGetG (m ++ acc0) idx = idxGetG acc0 idx := fun m idx hi => idxGetG_append m acc0 idx (by rw [hlen0]; exact hi)
    have hd0 : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) →
        idxGetG (m ++ acc0) (51 + q.length) = some f := fun f q _ hm => by rw [← hlen0]; exact get_head_lp f q acc0 hm
    have st0 : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) →
        idxGetG (m ++ acc0) (51 + q.length) = some f := fun f p q _ hm => by rw [← hlen0]; exact get_in_m_lp p q acc0 f hm
    have hy0 : idxGetG acc0 0 = some (fun x => x 0) := hinv0.hy 0
    have hy1 : idxGetG acc0 1 = some (fun x => x 1) := hinv0.hy 1
    have hy2 : idxGetG acc0 2 = some (fun x => x 2) := hinv0.hy 2
    have s0 : evalLpFunI acc0 (mk2 4 1 2) = some n51 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hy1, hy2]; rw [h_n51]
    have s1 : evalLpFunI ([n51] ++ acc0) (mk2 4 0 51) = some n52 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), hy0, show (51 : Nat) = 51 + [].length from rfl, hd0 n51 []]; rw [h_n52]
    have s2 : evalLpFunI ([n52, n51] ++ acc0) (mk2 4 52 14) = some n53 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (52 : Nat) = 51 + [n51].length from rfl, hd0 n52 _, go0 _ 14 (by omega), hinv0.hc2]; rw [h_n53]
    have s3 : evalLpFunI ([n53, n52, n51] ++ acc0) (mk2 4 0 25) = some n54 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), hy0, go0 _ 25 (by omega), hinv0.ha1]; rw [h_n54]
    have s4 : evalLpFunI ([n54, n53, n52, n51] ++ acc0) (mk2 4 1 29) = some n55 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 1 (by omega), hy1, go0 _ 29 (by omega), hinv0.ha2]; rw [h_n55]
    have s5 : evalLpFunI ([n55, n54, n53, n52, n51] ++ acc0) (mk2 2 54 55) = some n56 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (54 : Nat) = 51 + [n53, n52, n51].length from rfl, st0 n54 [n55] _, show (55 : Nat) = 51 + [n54, n53, n52, n51].length from rfl, hd0 n55 _]; rw [h_n56]
    have s6 : evalLpFunI ([n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 2 33) = some n57 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 2 (by omega), hy2, go0 _ 33 (by omega), hinv0.ha3]; rw [h_n57]
    have s7 : evalLpFunI ([n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 56 57) = some n58 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (56 : Nat) = 51 + [n55, n54, n53, n52, n51].length from rfl, st0 n56 [n57] _, show (57 : Nat) = 51 + [n56, n55, n54, n53, n52, n51].length from rfl, hd0 n57 _]; rw [h_n58]
    have s8 : evalLpFunI ([n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 53 58) = some n59 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (53 : Nat) = 51 + [n52, n51].length from rfl, st0 n53 [n58, n57, n56, n55, n54] _, show (58 : Nat) = 51 + [n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n58 _]; rw [h_n59]
    have s9 : evalLpFunI ([n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 5 59 0) = some n60 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (59 : Nat) = 51 + [n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n59 _]; rw [h_n60]
    have s10 : evalLpFunI ([n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 45 60) = some n61 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 45 (by omega), hinv0.hsqrtD, show (60 : Nat) = 51 + [n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n60 _]; rw [h_n61]
    have s11 : evalLpFunI ([n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 11 61 0) = some n62 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (61 : Nat) = 51 + [n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n61 _]; rw [h_n62]
    have s12 : evalLpFunI ([n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 62 14) = some n63 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (62 : Nat) = 51 + [n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n62 _, go0 _ 14 (by omega), hinv0.hc2]; rw [h_n63]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
      (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 rfl))))))))))))
  set accS := mSol ++ acc0
  have hinvS : LpDeltaInv accS := hinv0.append mSol
  have hlenS : accS.length = 64 := by simp [accS, mSol, hlen0]
  have hget63 : idxGetG accS 63 = some n63 := by
    rw [show (63 : Nat) = acc0.length + [n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from by rw [hlen0]; try rfl]
    exact get_head_lp n63 _ acc0
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64
  set b1 := b0 + (lpDihBlock 0 t0 b0).length
  set b2 := b1 + (lpDihBlock 1 t1 b1).length
  set b := b2 + (lpDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lpDihBlock_tagged hcond 0 (by omega) t0 h0Lo h0Hi accS hinvS
  rw [hlenS] at hfd0 hld0
  set accD0 := (fd0 :: md0) ++ accS
  have hinvD0 : LpDeltaInv accD0 := hinvS.append (fd0 :: md0)
  have hlenD0 : accD0.length = b1 := by simp only [accD0, List.length_append, hld0, hlenS, b1, b0]; omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lpDihBlock_tagged hcond 1 (by omega) t1 h1Lo h1Hi accD0 hinvD0
  rw [hlenD0] at hfd1 hld1
  set accD1 := (fd1 :: md1) ++ accD0
  have hinvD1 : LpDeltaInv accD1 := hinvD0.append (fd1 :: md1)
  have hlenD1 : accD1.length = b2 := by simp only [accD1, List.length_append, hld1, hlenD0, b2]; omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lpDihBlock_tagged hcond 2 (by omega) t2 h2Lo h2Hi accD1 hinvD1
  rw [hlenD1] at hfd2 hld2
  set accD2 := (fd2 :: md2) ++ accD1
  have hinvD2 : LpDeltaInv accD2 := hinvD1.append (fd2 :: md2)
  have hlenD2 : accD2.length = b := by simp only [accD2, List.length_append, hld2, hlenD1, b]; omega
  have hget_63 : idxGetG accD2 63 = some n63 := by
    have hm : accD2 = ((fd2 :: md2) ++ (fd1 :: md1) ++ (fd0 :: md0)) ++ accS := by
      simp [accD2, accD1, accD0, List.append_assoc]
    rw [hm, idxGetG_append _ accS 63 (by rw [hlenS]; omega), hget63]
  have hget_d0 : idxGetG accD2 (b0 + (lpDihBlock 0 t0 b0).length - 1) = some fd0 := by
    have hm : accD2 = ((fd2 :: md2) ++ (fd1 :: md1)) ++ accD0 := by simp [accD2, accD1, List.append_assoc]
    rw [hm, idxGetG_append _ accD0 _ (by rw [hlenD0]; simp only [List.length_cons] at hld0; omega)]
    have heq : b0 + (lpDihBlock 0 t0 b0).length - 1 = accS.length + md0.length := by
      rw [hlenS]; simp only [List.length_cons] at hld0; omega
    rw [heq]; exact get_head_lp fd0 md0 accS
  have hget_d1 : idxGetG accD2 (b1 + (lpDihBlock 1 t1 b1).length - 1) = some fd1 := by
    rw [show accD2 = (fd2 :: md2) ++ accD1 from rfl,
        idxGetG_append _ accD1 _ (by rw [hlenD1]; simp only [List.length_cons] at hld1; omega)]
    have heq : b1 + (lpDihBlock 1 t1 b1).length - 1 = accD0.length + md1.length := by
      rw [hlenD0]; simp only [List.length_cons] at hld1; omega
    rw [heq]; exact get_head_lp fd1 md1 accD0
  have hget_d2 : idxGetG accD2 (b2 + (lpDihBlock 2 t2 b2).length - 1) = some fd2 := by
    have heq : b2 + (lpDihBlock 2 t2 b2).length - 1 = accD1.length + md2.length := by
      rw [hlenD1]; simp only [List.length_cons] at hld2; omega
    rw [heq]; exact get_head_lp fd2 md2 accD1
  set u0 : (Fin 6 → ℝ) → ℝ := fun x => x 0 - 2
  set u1 : (Fin 6 → ℝ) → ℝ := fun x => u0 x * ((25 / 13 : ℝ) * const1)
  set u2 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ aDih : ℝ)
  set u3 : (Fin 6 → ℝ) → ℝ := fun x => u1 x + u2 x
  set u4 : (Fin 6 → ℝ) → ℝ := fun x => x 1 - 2
  set u5 : (Fin 6 → ℝ) → ℝ := fun x => u4 x * ((25 / 13 : ℝ) * const1)
  set u6 : (Fin 6 → ℝ) → ℝ := fun x => x 2 - 2
  set u7 : (Fin 6 → ℝ) → ℝ := fun x => u6 x * ((25 / 13 : ℝ) * const1)
  set u8 : (Fin 6 → ℝ) → ℝ := fun x => fd0 x * u3 x
  set u9 : (Fin 6 → ℝ) → ℝ := fun x => fd1 x * u5 x
  set u10 : (Fin 6 → ℝ) → ℝ := fun x => u8 x + u9 x
  set u11 : (Fin 6 → ℝ) → ℝ := fun x => fd2 x * u7 x
  set u12 : (Fin 6 → ℝ) → ℝ := fun x => u10 x + u11 x
  set u13 : (Fin 6 → ℝ) → ℝ := fun x => n63 x + u12 x
  set u14 : (Fin 6 → ℝ) → ℝ := fun x => u13 x - sol0
  set u15 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ c0 : ℝ)
  set u16 : (Fin 6 → ℝ) → ℝ := fun x => u14 x + u15 x
  set mTail : List ((Fin 6 → ℝ) → ℝ) := [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0]
  have hfTail : FoldI evalLpFunI
      [mk2 3 0 14, mk2 4 b 22, mkc aDih, mk2 2 (b+1) (b+2), mk2 3 1 14, mk2 4 (b+4) 22,
       mk2 3 2 14, mk2 4 (b+6) 22, mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+3),
       mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+5), mk2 2 (b+8) (b+9),
       mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+7), mk2 2 (b+10) (b+11),
       mk2 2 63 (b+12), mk2 3 (b+13) 20, mkc c0, mk2 2 (b+14) (b+15)] accD2 =
      some (mTail ++ accD2) := by
    have goD : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < b →
        idxGetG (m ++ accD2) idx = idxGetG accD2 idx := fun m idx hi => idxGetG_append m accD2 idx (by rw [hlenD2]; exact hi)
    have hdD : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) →
        idxGetG (m ++ accD2) (b + q.length) = some f := fun f q _ hm => by rw [← hlenD2]; exact get_head_lp f q accD2 hm
    have stD : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) →
        idxGetG (m ++ accD2) (b + q.length) = some f := fun f p q _ hm => by rw [← hlenD2]; exact get_in_m_lp p q accD2 f hm
    have hyD0 : idxGetG accD2 0 = some (fun x => x 0) := hinvD2.hy 0
    have hyD1 : idxGetG accD2 1 = some (fun x => x 1) := hinvD2.hy 1
    have hyD2 : idxGetG accD2 2 = some (fun x => x 2) := hinvD2.hy 2
    have h64b : 64 ≤ b := by simp [b, b2, b1, b0]; omega
    have r0 : evalLpFunI accD2 (mk2 3 0 14) = some u0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hyD0, hinvD2.hc2]; try rfl
    have r1 : evalLpFunI ([u0] ++ accD2) (mk2 4 b 22) = some u1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b = b + [].length from rfl, hdD u0 [], goD _ 22 (by omega), hinvD2.hRhoSlope]; try rfl
    have r2 : evalLpFunI ([u1, u0] ++ accD2) (mkc aDih) = some u2 := rfl
    have r3 : evalLpFunI ([u2, u1, u0] ++ accD2) (mk2 2 (b+1) (b+2)) = some u3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+1 = b + [u0].length from rfl, stD u1 [u2] _, show b+2 = b + [u1, u0].length from rfl, hdD u2 _]; try rfl
    have r4 : evalLpFunI ([u3, u2, u1, u0] ++ accD2) (mk2 3 1 14) = some u4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 1 (by omega), hyD1, goD _ 14 (by omega), hinvD2.hc2]; try rfl
    have r5 : evalLpFunI ([u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+4) 22) = some u5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+4 = b + [u3, u2, u1, u0].length from rfl, hdD u4 _, goD _ 22 (by omega), hinvD2.hRhoSlope]; try rfl
    have r6 : evalLpFunI ([u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 2 14) = some u6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 2 (by omega), hyD2, goD _ 14 (by omega), hinvD2.hc2]; try rfl
    have r7 : evalLpFunI ([u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+6) 22) = some u7 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+6 = b + [u5, u4, u3, u2, u1, u0].length from rfl, hdD u6 _, goD _ 22 (by omega), hinvD2.hRhoSlope]; try rfl
    have hd0_lt : b0 + (lpDihBlock 0 t0 b0).length - 1 < b := by
      simp only [List.length_cons] at hld0; simp [b, b2, b1, b0]; omega
    have hd1_lt : b1 + (lpDihBlock 1 t1 b1).length - 1 < b := by
      simp only [List.length_cons] at hld1; simp [b, b2, b1, b0]; omega
    have hd2_lt : b2 + (lpDihBlock 2 t2 b2).length - 1 < b := by
      simp only [List.length_cons] at hld2; omega
    have r8 : evalLpFunI ([u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+3)) = some u8 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hd0_lt, hget_d0, show b+3 = b + [u2, u1, u0].length from rfl, stD u3 [u7, u6, u5, u4] _]; try rfl
    have r9 : evalLpFunI ([u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+5)) = some u9 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hd1_lt, hget_d1, show b+5 = b + [u4, u3, u2, u1, u0].length from rfl, stD u5 [u8, u7, u6] _]; try rfl
    have r10 : evalLpFunI ([u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+8) (b+9)) = some u10 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+8 = b + [u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u8 [u9] _, show b+9 = b + [u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u9 _]; try rfl
    have r11 : evalLpFunI ([u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+7)) = some u11 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hd2_lt, hget_d2, show b+7 = b + [u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u7 [u10, u9, u8] _]; try rfl
    have r12 : evalLpFunI ([u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+10) (b+11)) = some u12 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+10 = b + [u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u10 [u11] _, show b+11 = b + [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u11 _]; try rfl
    have r13 : evalLpFunI ([u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 63 (b+12)) = some u13 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 63 (by omega), hget_63, show b+12 = b + [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u12 _]; try rfl
    have r14 : evalLpFunI ([u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 (b+13) 20) = some u14 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+13 = b + [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u13 _, goD _ 20 (by omega), hinvD2.hSol0]; try rfl
    have r15 : evalLpFunI ([u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mkc c0) = some u15 := rfl
    have r16 : evalLpFunI ([u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+14) (b+15)) = some u16 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+14 = b + [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u14 [u15] _, show b+15 = b + [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u15 _]; try rfl
    exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4
      (fold_cons_eq r5 (fold_cons_eq r6 (fold_cons_eq r7 (fold_cons_eq r8 (fold_cons_eq r9
      (fold_cons_eq r10 (fold_cons_eq r11 (fold_cons_eq r12 (fold_cons_eq r13 (fold_cons_eq r14
      (fold_cons_eq r15 (fold_cons_eq r16 rfl))))))))))))))))
  set accT := mTail ++ accD2
  have hinvT : LpPreludeInv accT := (hinvD2.append mTail).toLpPreludeInv
  have hlenT : accT.length = b + 17 := by simp [accT, mTail, hlenD2]
  have htopT : idxGetG accT (accT.length - 1) = some u16 := by
    simp only [accT, mTail, List.cons_append, List.length_cons, Nat.add_sub_cancel]
    exact idxGetG_cons_top u16 _
  obtain ⟨fOut, mOut, hfAff, _, hfOut_eq⟩ := fold_appendAffineTerms cy 0 accT u16 hinvT htopT
  rw [hlenT, show b + 17 - 1 = b + 16 from by omega] at hfAff
  refine ⟨fOut, mOut, ?_, fun x hx => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain hfold0 hfoldSol) hfd0) hfd1) hfd2) hfTail) hfAff
    unfold mkEulerTaumNodes; dsimp only
    simp only [List.append_assoc] at hall ⊢
    exact hall
  · rw [hfOut_eq x]
    have hsum0 : (∑ i : Fin 6, if 0 ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) =
        ∑ i : Fin 6, x i * (qrToQ (cy i) : ℝ) := Finset.sum_congr rfl fun i _ => by simp
    rw [hsum0]
    have ht_eq := taumCombo_eq_eulerTaum (qrToQ aDih : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hcond.coord_pos x hx 0) (hcond.coord_pos x hx 1) (hcond.coord_pos x hx 2)
      (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hcond.delta_pos x hx)
    have hn59 : n59 x = twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      unfold twoEulerAY; simp only [h_n59, h_n58, h_n57, h_n56, h_n55, h_n54, h_n53, h_n52, h_n51]; try ring
    have hdxy : deltaXY x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := rfl
    simp only [eulerTaumTarget, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0,
      h_n63, h_n62, h_n61, h_n60, hn59, hdxy, hfd0_eq x hx, hfd1_eq x hx, hfd2_eq x hx, cycDihY]
    linarith

theorem spec_eulerTaum_tagged (aDih c0 : QR) (cy : Fin 6 → QR)
    (ok : Nat → Bool) (allowLo allowHi : Fin 3 → Prop) (root : CBox6)
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hok : ∀ sig, ok sig = true →
      (sig % 4 = 1 → allowLo 0) ∧ (sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → allowHi 0) ∧
      ((sig / 4) % 4 = 1 → allowLo 1) ∧ ((sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → allowHi 1) ∧
      ((sig / 16) % 4 = 1 → allowLo 2) ∧ ((sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 → allowHi 2))
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    (∀ tags sqrts nd, nd ∈ gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy) tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy) tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy) tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x)) := by
  refine ⟨?_, ?_⟩
  · intro sig sqrts nd h
    unfold gatedAdapter at h
    split_ifs at h with hs
    · unfold mkEulerTaumAdapter at h
      match sqrts with
      | [s0, s1, s2, s3] =>
        unfold mkEulerTaumNodes at h
        repeat' (first | rcases List.mem_append.mp h with h | h)
        · exact vocab_lpPrelude nd h
        · exact vocab_lpDelta s0 s1 s2 s3 24 nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
          repeat' (rcases h with rfl | h; simp)
        · exact vocab_lpDih _ _ _ nd h
        · exact vocab_lpDih _ _ _ nd h
        · exact vocab_lpDih _ _ _ nd h
        · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
          repeat' (rcases h with rfl | h; simp)
        · exact vocab_appendAffine cy 6 0 _ _ rfl nd h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    · simp at h
  · intro sig sqrts hne
    unfold gatedAdapter at hne ⊢
    split_ifs at hne ⊢ with hs
    · obtain ⟨h0l, h0h, h1l, h1h, h2l, h2h⟩ := hok sig hs
      match sqrts with
      | [s0, s1, s2, s3] =>
        exact fold_mkEulerTaumNodes_tagged hcond hu1 hu2 hu3 hea aDih c0 cy sig s0 s1 s2 s3 h0l h0h h1l h1h h2l h2h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [mkEulerTaumAdapter] at hne
    · exact absurd rfl hne

theorem eulerTaum_pos_of_treeL2Plus_tagged (aDih c0 : QR) (cy : Fin 6 → QR)
    (ok : Nat → Bool) (allowLo allowHi : Fin 3 → Prop)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hok : ∀ sig, ok sig = true →
      (sig % 4 = 1 → allowLo 0) ∧ (sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → allowHi 0) ∧
      ((sig / 4) % 4 = 1 → allowLo 1) ∧ ((sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → allowHi 1) ∧
      ((sig / 16) % 4 = 1 → allowLo 2) ∧ ((sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 → allowHi 2))
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (htags : treeTagsOkAt 0 ok tree = true)
    (hchk : CheckLpTreeOK [mkEulerTaumAdapter aDih c0 cy] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  have hchk' : CheckLpTreeOK [gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy)] guard symPairs root tree := by
    have hg := checkLpTreeOK_gate_list_of 0 ok [mkEulerTaumAdapter aDih c0 cy] guard tree symPairs root htags hchk
    dsimp only [List.mapIdx, List.mapIdx.go] at hg; exact hg
  obtain ⟨hvoc, hev⟩ := spec_eulerTaum_tagged aDih c0 cy ok allowLo allowHi root hcond hok hu1 hu2 hu3 hea
  exact checkLpTreeOK_single_sound (gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy)) _ guard root hvoc hev symPairs tree hchk'

theorem spec_cleanDerivLin (slot : Fin 3) (negate : Bool) (cLin aDih : QR) (hcne : cLin.n ≠ 0) (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkCleanDerivLinAdapter slot negate cLin aDih tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkCleanDerivLinAdapter slot negate cLin aDih tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkCleanDerivLinAdapter slot negate cLin aDih tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = cleanDerivLinTarget slot negate (qrToQ cLin : ℝ) (qrToQ aDih : ℝ) x)) := by
  have hnz : (cLin.n == 0) = false := by simp [hcne]
  have hne0 : (cLin.n != 0) = true := by simp [bne, hcne]
  refine ⟨?_, ?_⟩
  · intro _ sqrts nd h; unfold mkCleanDerivLinAdapter at h
    match sqrts with
    | [] => simp [hnz] at h
    | [s0, s1, s2, s3] =>
      simp only [hne0, ↓reduceIte] at h
      unfold mkCleanDerivLinNodes at h; dsimp only at h
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with ((((((h | h) | h) | h) | h) | h) | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_mMpBlock slot aDih nd h
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · simp only [mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_scaleBlock _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
      · cases negate
        · simp at h
        · simp only [↓reduceIte, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkCleanDerivLinAdapter at hne ⊢
    match sqrts with
    | [] => simp [hnz] at hne
    | [s0, s1, s2, s3] =>
      simp only [hne0, ↓reduceIte]
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkCleanDerivLinNodes slot negate cLin aDih s0 s1 s2 s3 hcne
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl hne

theorem spec_mu (slot : Fin 3) (cLin : QR) (hcne : cLin.n ≠ 0) (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkMuAdapter slot cLin tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkMuAdapter slot cLin tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkMuAdapter slot cLin tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = muTarget slot (qrToQ cLin : ℝ) x)) := by
  have hnz : (cLin.n == 0) = false := by simp [hcne]
  have hne0 : (cLin.n != 0) = true := by simp [bne, hcne]
  refine ⟨?_, ?_⟩
  · intro _ sqrts nd h; unfold mkMuAdapter at h
    simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at h
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold mkMuNodes at h; dsimp only at h
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with ((((((h | h) | h) | h) | h) | h) | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl <;> simp
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · simp only [mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_scaleBlock _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkMuAdapter at hne ⊢
    simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    match sqrts with
    | [s0, s1, s2, s3] =>
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkMuNodes slot cLin s0 s1 s2 s3
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne

theorem spec_uy2 (slot : Fin 3) (cLin : QR) (hcne : cLin.n ≠ 0) (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkUy2Adapter slot cLin tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkUy2Adapter slot cLin tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkUy2Adapter slot cLin tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → ff x = uy2Target slot (qrToQ cLin : ℝ) x)) := by
  have hnz : (cLin.n == 0) = false := by simp [hcne]
  have hne0 : (cLin.n != 0) = true := by simp [bne, hcne]
  refine ⟨?_, ?_⟩
  · intro _ sqrts nd h; unfold mkUy2Adapter at h
    simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at h
    match sqrts with
    | [s0, s1, s2, s3] =>
      unfold mkUy2Nodes at h; dsimp only at h
      simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.mem_append] at h
      rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_mMpBlock slot ⟨0, 0⟩ nd h
      · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      · simp only [mk2, mks, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_scaleBlock _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkUy2Adapter at hne ⊢
    simp only [hnz, hne0, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    match sqrts with
    | [s0, s1, s2, s3] =>
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkUy2Nodes slot cLin s0 s1 s2 s3
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne

/-! ## 6. 1D & 2D Fermat-Disjunction Bridges for `taum + affine` -/

/-- One-slot 4-way Fermat discharge for `g(q) = taum y1 y2 y3 q y5 y6 + cLin * q + const`:
from `cleanDerivLin(F) > 0 ∨ cleanDerivLin(T) > 0 ∨ mu > 0 ∨ uy2 > 0`, produces the exact
4-branch disjunction required by `pos_of_fermat_disj_1D` / `pos_of_fermat_disj_2D`. -/
theorem fermat_slot_branch {cLin y1 y2 y3 y4 y5 y6 : ℝ} (hcne : cLin ≠ 0)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hu : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hdisj : 0 < cleanDerivLinCore cLin (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 ∨
             0 < -cleanDerivLinCore cLin (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 ∨
             0 < muCore cLin y1 y2 y3 y4 y5 y6 ∨
             0 < uy2Core cLin y1 y2 y3 y4 y5 y6) :
    let g' : ℝ → ℝ := fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
        (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + cLin
    0 < g' y4 ∨ g' y4 < 0 ∨
      ∃ (W : ℝ → ℝ) (h' : ℝ), (∀ᶠ s in 𝓝 y4, 0 < W s) ∧ HasDerivAt (fun s => W s * g' s) h' y4 ∧ h' < 0 := by
  intro g'
  have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr hd
  have hden : 0 < y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := by positivity
  have hg'_eq : g' y4 * (y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) =
      cleanDerivLinCore cLin (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 := by
    simp only [g', cleanDerivLinCore, hcne, ↓reduceIte]
    have h1 : y2 * y3 * upsX (y2 * y2) (y3 * y3) (y4 * y4) * √(deltaY y1 y2 y3 y4 y5 y6) ≠ 0 := ne_of_gt hden
    rw [add_mul, div_mul_cancel₀ _ h1]
  rcases hdisj with hp | hn | hmu | huy
  · left; rw [← hg'_eq] at hp; nlinarith
  · right; left; rw [← hg'_eq] at hn; nlinarith
  · right; right
    refine ⟨fun q => y2 * y3 * Real.sqrt (deltaY y1 y2 y3 q y5 y6) / q,
            -(y4 / upsX (y2 * y2) (y3 * y3) (y4 * y4)) * muCore cLin y1 y2 y3 y4 y5 y6, ?_, ?_, ?_⟩
    · have h1 : ∀ᶠ s in 𝓝 y4, (0 : ℝ) < s := continuousAt_id.eventually (Ioi_mem_nhds hy4)
      have h2 : ∀ᶠ s in 𝓝 y4, (0 : ℝ) < deltaY y1 y2 y3 s y5 y6 :=
        (hasDerivAt_deltaY_y4 y1 y2 y3 y4 y5 y6).continuousAt.eventually (Ioi_mem_nhds hd)
      filter_upwards [h1, h2] with s hs1 hs2
      have := Real.sqrt_pos.mpr hs2; positivity
    · have h := taum_weighted_deriv_mu (cLin := cLin) hy1 hy2 hy3 hy4 hd hu
      simpa [hcne, g'] using h
    · have : 0 < y4 / upsX (y2 * y2) (y3 * y3) (y4 * y4) := div_pos hy4 hu
      nlinarith
  · right; right
    refine ⟨fun q => y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) / (q * q),
            -(1 / (y4 * y4 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) * uy2Core cLin y1 y2 y3 y4 y5 y6, ?_, ?_, ?_⟩
    · have h1 : ∀ᶠ s in 𝓝 y4, (0 : ℝ) < s := continuousAt_id.eventually (Ioi_mem_nhds hy4)
      have h2 : ∀ᶠ s in 𝓝 y4, (0 : ℝ) < upsX (y2 * y2) (y3 * y3) (s * s) :=
        (hasDerivAt_upsX_y4 y2 y3 y4).continuousAt.eventually (Ioi_mem_nhds hu)
      filter_upwards [h1, h2] with s hs1 hs2
      positivity
    · exact taum_weighted_deriv_uy2 (cLin := cLin) hy1 hy2 hy3 hy4 hd hu
    · have : 0 < 1 / (y4 * y4 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) := by positivity
      nlinarith

/-- Continuity of `fun p : ℝ × ℝ => taum y1 y2 y3 y4 p.1 p.2 + c5 * p.1 + c6 * p.2 + C`
on any rectangle where `0 < y1, y2, y3` and `0 < deltaY`. -/
theorem continuousOn_taum_y56 {y1 y2 y3 y4 c5 c6 C a5 b5 a6 b6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : ∀ p ∈ Set.Icc a5 b5 ×ˢ Set.Icc a6 b6, 0 < deltaY y1 y2 y3 y4 p.1 p.2) :
    ContinuousOn (fun p : ℝ × ℝ => taum y1 y2 y3 y4 p.1 p.2 + c5 * p.1 + c6 * p.2 + C)
      (Set.Icc a5 b5 ×ˢ Set.Icc a6 b6) := by
  have hd_cont : Continuous (fun p : ℝ × ℝ => deltaY y1 y2 y3 y4 p.1 p.2) := by
    unfold deltaY deltaX; fun_prop
  have hdih : ∀ (cA : ℝ) (hcA : 0 < cA) (f4 : ℝ × ℝ → ℝ) (hf4 : Continuous f4)
      (fD : ℝ × ℝ → ℝ) (hfD : Continuous fD) (hDpos : ∀ p ∈ Set.Icc a5 b5 ×ˢ Set.Icc a6 b6, 0 < fD p),
      ContinuousOn (fun p : ℝ × ℝ => Real.pi / 2 + Real.arctan (-(f4 p) / Real.sqrt (4 * (cA * cA) * fD p)))
        (Set.Icc a5 b5 ×ˢ Set.Icc a6 b6) := by
    intro cA hcA f4 hf4 fD hfD hDpos
    have hnum : ContinuousOn (fun p : ℝ × ℝ => -(f4 p)) (Set.Icc a5 b5 ×ˢ Set.Icc a6 b6) := hf4.neg.continuousOn
    have hden : ContinuousOn (fun p : ℝ × ℝ => Real.sqrt (4 * (cA * cA) * fD p)) (Set.Icc a5 b5 ×ˢ Set.Icc a6 b6) :=
      ((continuous_const.mul hfD).sqrt).continuousOn
    have hne : ∀ p ∈ Set.Icc a5 b5 ×ˢ Set.Icc a6 b6, Real.sqrt (4 * (cA * cA) * fD p) ≠ 0 := by
      intro p hp; exact ne_of_gt (Real.sqrt_pos.mpr (mul_pos (by positivity) (hDpos p hp)))
    exact continuousOn_const.add (Real.continuous_arctan.comp_continuousOn (hnum.div hden hne))
  have heq : Set.EqOn
      (fun p : ℝ × ℝ => taum y1 y2 y3 y4 p.1 p.2 + c5 * p.1 + c6 * p.2 + C)
      (fun p : ℝ × ℝ =>
        rho y1 * (Real.pi / 2 + Real.arctan (-(deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (p.1*p.1) (p.2*p.2)) /
            Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 p.1 p.2))) +
        rho y2 * (Real.pi / 2 + Real.arctan (-(deltaX4 (y2*y2) (y3*y3) (y1*y1) (p.1*p.1) (p.2*p.2) (y4*y4)) /
            Real.sqrt (4 * (y2 * y2) * deltaY y1 y2 y3 y4 p.1 p.2))) +
        rho y3 * (Real.pi / 2 + Real.arctan (-(deltaX4 (y3*y3) (y1*y1) (y2*y2) (p.2*p.2) (y4*y4) (p.1*p.1)) /
            Real.sqrt (4 * (y3 * y3) * deltaY y1 y2 y3 y4 p.1 p.2))) -
        (Real.pi + sol0) + c5 * p.1 + c6 * p.2 + C)
      (Set.Icc a5 b5 ×ˢ Set.Icc a6 b6) := by
    intro p hp
    have hDp := hd p hp
    have hD2 : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (p.1 * p.1) (p.2 * p.2) (y4 * y4) =
        deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (p.1 * p.1) (p.2 * p.2) := by unfold deltaX; ring
    have hD3 : deltaX (y3 * y3) (y1 * y1) (y2 * y2) (p.2 * p.2) (y4 * y4) (p.1 * p.1) =
        deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (p.1 * p.1) (p.2 * p.2) := by unfold deltaX; ring
    dsimp only
    unfold deltaY at hDp ⊢
    rw [taum_eq_rhoDih,
        Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1 hDp,
        Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy2 (by rw [hD2]; exact hDp),
        Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy3 (by rw [hD3]; exact hDp),
        hD2, hD3]
    simp only [div_eq_mul_inv]
  refine ContinuousOn.congr ?_ heq
  have hc1 := hdih y1 hy1 (fun p => deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (p.1*p.1) (p.2*p.2)) (by unfold deltaX4; fun_prop) _ hd_cont hd
  have hc2 := hdih y2 hy2 (fun p => deltaX4 (y2*y2) (y3*y3) (y1*y1) (p.1*p.1) (p.2*p.2) (y4*y4)) (by unfold deltaX4; fun_prop) _ hd_cont hd
  have hc3 := hdih y3 hy3 (fun p => deltaX4 (y3*y3) (y1*y1) (y2*y2) (p.2*p.2) (y4*y4) (p.1*p.1)) (by unfold deltaX4; fun_prop) _ hd_cont hd
  exact ((((((continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)).add
    (continuousOn_const.mul hc3)).sub continuousOn_const).add
    (continuousOn_const.mul continuous_fst.continuousOn)).add
    (continuousOn_const.mul continuous_snd.continuousOn)).add continuousOn_const

/-- 5-DAG `[cleanDerivLin(0,F), cleanDerivLin(0,T), mu(0), uy2(0), eulerTaum]` soundness helper. -/
theorem fermat5_slot0_disj_of_tree (cLin c0 : QR) (cy : Fin 6 → QR) (hcne : cLin.n ≠ 0)
    (ok : Nat → Bool) (allowLo allowHi : Fin 3 → Prop)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hok : ∀ sig, ok sig = true →
      (sig % 4 = 1 → allowLo 0) ∧ (sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → allowHi 0) ∧
      ((sig / 4) % 4 = 1 → allowLo 1) ∧ ((sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → allowHi 1) ∧
      ((sig / 16) % 4 = 1 → allowLo 2) ∧ ((sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 → allowHi 2))
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (htags : treeTagsOkAt 4 ok tree = true)
    (hchk : CheckLpTreeOK
      [mkCleanDerivLinAdapter 0 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 0 true cLin ⟨0, 0⟩,
       mkMuAdapter 0 cLin,
       mkUy2Adapter 0 cLin,
       mkEulerTaumAdapter ⟨0, 0⟩ c0 cy] none symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < cleanDerivLinTarget 0 false (qrToQ cLin : ℝ) 0 x ∨
      0 < cleanDerivLinTarget 0 true (qrToQ cLin : ℝ) 0 x ∨
      0 < muTarget 0 (qrToQ cLin : ℝ) x ∨
      0 < uy2Target 0 (qrToQ cLin : ℝ) x ∨
      0 < eulerTaumTarget 0 (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  have h0q : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  have hchk' : CheckLpTreeOK
      [mkCleanDerivLinAdapter 0 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 0 true cLin ⟨0, 0⟩,
       mkMuAdapter 0 cLin,
       mkUy2Adapter 0 cLin,
       gatedAdapter ok (mkEulerTaumAdapter ⟨0, 0⟩ c0 cy)] none symPairs root tree := by
    have hg := checkLpTreeOK_gate_list_of 4 ok
      [mkCleanDerivLinAdapter 0 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 0 true cLin ⟨0, 0⟩,
       mkMuAdapter 0 cLin,
       mkUy2Adapter 0 cLin,
       mkEulerTaumAdapter ⟨0, 0⟩ c0 cy] none tree symPairs root htags hchk
    dsimp only [List.mapIdx, List.mapIdx.go] at hg; exact hg
  set Fs : List ((Fin 6 → ℝ) → ℝ) :=
    [cleanDerivLinTarget 0 false (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget 0 true (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget 0 (qrToQ cLin : ℝ),
     uy2Target 0 (qrToQ cLin : ℝ),
     eulerTaumTarget (qrToQ ⟨0, 0⟩ : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))]
  have hres := checkLpTreeOK_sound
    [mkCleanDerivLinAdapter 0 false cLin ⟨0, 0⟩,
     mkCleanDerivLinAdapter 0 true cLin ⟨0, 0⟩,
     mkMuAdapter 0 cLin,
     mkUy2Adapter 0 cLin,
     gatedAdapter ok (mkEulerTaumAdapter ⟨0, 0⟩ c0 cy)]
    Fs none root rfl (by
      intro idx mk F hmk hF
      match idx with
      | 0 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_cleanDerivLin 0 false cLin ⟨0, 0⟩ hcne root
      | 1 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_cleanDerivLin 0 true cLin ⟨0, 0⟩ hcne root
      | 2 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_mu 0 cLin hcne root
      | 3 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_uy2 0 cLin hcne root
      | 4 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_eulerTaum_tagged ⟨0, 0⟩ c0 cy ok allowLo allowHi root hcond hok hu1 hu2 hu3 hea
      | _ + 5 => simp only [List.getElem?_cons_succ, List.getElem?_nil] at hmk; cases hmk)
    tree symPairs root (fun _ h => h) hchk'
  intro x hx hsym
  obtain ⟨F, hFm, hFx⟩ := hres x hx hsym trivial
  simp only [Fs, List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl | rfl | rfl
  · left; rwa [h0q] at hFx
  · right; left; rwa [h0q] at hFx
  · right; right; left; exact hFx
  · right; right; right; left; exact hFx
  · right; right; right; right; rwa [h0q] at hFx

/-- 4-DAG `[cleanDerivLin(slot,F), cleanDerivLin(slot,T), mu(slot), uy2(slot)]` soundness helper. -/
theorem fermat4_slot_disj_of_tree (slot : Fin 3) (cLin : QR) (hcne : cLin.n ≠ 0)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK
      [mkCleanDerivLinAdapter slot false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter slot true cLin ⟨0, 0⟩,
       mkMuAdapter slot cLin,
       mkUy2Adapter slot cLin] none symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < cleanDerivLinTarget slot false (qrToQ cLin : ℝ) 0 x ∨
      0 < cleanDerivLinTarget slot true (qrToQ cLin : ℝ) 0 x ∨
      0 < muTarget slot (qrToQ cLin : ℝ) x ∨
      0 < uy2Target slot (qrToQ cLin : ℝ) x := by
  have h0q : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  set Fs : List ((Fin 6 → ℝ) → ℝ) :=
    [cleanDerivLinTarget slot false (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget slot true (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget slot (qrToQ cLin : ℝ),
     uy2Target slot (qrToQ cLin : ℝ)]
  have hres := checkLpTreeOK_sound
    [mkCleanDerivLinAdapter slot false cLin ⟨0, 0⟩,
     mkCleanDerivLinAdapter slot true cLin ⟨0, 0⟩,
     mkMuAdapter slot cLin,
     mkUy2Adapter slot cLin]
    Fs none root rfl (by
      intro idx mk F hmk hF
      rcases idx with _ | _ | _ | _ | n
      · dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_cleanDerivLin slot false cLin ⟨0, 0⟩ hcne root
      · dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_cleanDerivLin slot true cLin ⟨0, 0⟩ hcne root
      · dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_mu slot cLin hcne root
      · dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_uy2 slot cLin hcne root
      · simp only [List.getElem?_cons_succ, List.getElem?_nil] at hmk; cases hmk)
    tree symPairs root (fun _ h => h) hchk
  intro x hx hsym
  obtain ⟨F, hFm, hFx⟩ := hres x hx hsym trivial
  simp only [Fs, List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl | rfl
  · left; rwa [h0q] at hFx
  · right; left; rwa [h0q] at hFx
  · right; right; left; exact hFx
  · right; right; right; exact hFx

/-- 8-DAG `[cleanDerivLin/mu/uy2 for slot 1 & slot 2]` soundness helper (for `8248508703` `fermat_5d_*`). -/
theorem fermat8_y56_disj_of_tree (cLin : QR) (hcne : cLin.n ≠ 0)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : CheckLpTreeOK
      [mkCleanDerivLinAdapter 1 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 1 true cLin ⟨0, 0⟩,
       mkMuAdapter 1 cLin,
       mkUy2Adapter 1 cLin,
       mkCleanDerivLinAdapter 2 false cLin ⟨0, 0⟩,
       mkCleanDerivLinAdapter 2 true cLin ⟨0, 0⟩,
       mkMuAdapter 2 cLin,
       mkUy2Adapter 2 cLin] none symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      (0 < cleanDerivLinTarget 1 false (qrToQ cLin : ℝ) 0 x ∨
       0 < cleanDerivLinTarget 1 true (qrToQ cLin : ℝ) 0 x ∨
       0 < muTarget 1 (qrToQ cLin : ℝ) x ∨
       0 < uy2Target 1 (qrToQ cLin : ℝ) x) ∨
      (0 < cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) 0 x ∨
       0 < cleanDerivLinTarget 2 true (qrToQ cLin : ℝ) 0 x ∨
       0 < muTarget 2 (qrToQ cLin : ℝ) x ∨
       0 < uy2Target 2 (qrToQ cLin : ℝ) x) := by
  have h0q : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  set Fs : List ((Fin 6 → ℝ) → ℝ) :=
    [cleanDerivLinTarget 1 false (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget 1 true (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget 1 (qrToQ cLin : ℝ),
     uy2Target 1 (qrToQ cLin : ℝ),
     cleanDerivLinTarget 2 false (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     cleanDerivLinTarget 2 true (qrToQ cLin : ℝ) (qrToQ ⟨0, 0⟩ : ℝ),
     muTarget 2 (qrToQ cLin : ℝ),
     uy2Target 2 (qrToQ cLin : ℝ)]
  have hres := checkLpTreeOK_sound
    [mkCleanDerivLinAdapter 1 false cLin ⟨0, 0⟩,
     mkCleanDerivLinAdapter 1 true cLin ⟨0, 0⟩,
     mkMuAdapter 1 cLin,
     mkUy2Adapter 1 cLin,
     mkCleanDerivLinAdapter 2 false cLin ⟨0, 0⟩,
     mkCleanDerivLinAdapter 2 true cLin ⟨0, 0⟩,
     mkMuAdapter 2 cLin,
     mkUy2Adapter 2 cLin]
    Fs none root rfl (by
      intro idx mk F hmk hF
      match idx with
      | 0 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_cleanDerivLin 1 false cLin ⟨0, 0⟩ hcne root
      | 1 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_cleanDerivLin 1 true cLin ⟨0, 0⟩ hcne root
      | 2 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_mu 1 cLin hcne root
      | 3 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_uy2 1 cLin hcne root
      | 4 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_cleanDerivLin 2 false cLin ⟨0, 0⟩ hcne root
      | 5 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_cleanDerivLin 2 true cLin ⟨0, 0⟩ hcne root
      | 6 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_mu 2 cLin hcne root
      | 7 => dsimp only [Fs, List.getElem?_cons_zero, List.getElem?_cons_succ] at hmk hF; injection hmk with hmk; injection hF with hF; subst hmk; subst hF; exact spec_uy2 2 cLin hcne root
      | _ + 8 => simp only [List.getElem?_cons_succ, List.getElem?_nil] at hmk; cases hmk)
    tree symPairs root (fun _ h => h) hchk
  intro x hx hsym
  obtain ⟨F, hFm, hFx⟩ := hres x hx hsym trivial
  simp only [Fs, List.mem_cons, List.not_mem_nil, or_false] at hFm
  rcases hFm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; left; rwa [h0q] at hFx
  · left; right; left; rwa [h0q] at hFx
  · left; right; right; left; exact hFx
  · left; right; right; right; exact hFx
  · right; left; rwa [h0q] at hFx
  · right; right; left; rwa [h0q] at hFx
  · right; right; right; left; exact hFx
  · right; right; right; right; exact hFx

end Kepler.Nli.LpCompact.W2
