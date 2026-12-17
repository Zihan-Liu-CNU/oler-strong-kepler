/-
  Kepler.Text.Local.PentHexDirect.CertSoundAnalytic56

  64-Corner Concavity/Convexity Checkers & Analytic Bridges for `JEJTVGB_std5_concl`!
  Contents:
  1. 64-corner integer checkers (`deltaX > c`, `deltaX4 < B`, `-deltaX4 < B`),
     plus 3-line `upsX > 0` and `twoEulerAY > 0` on 5-gon ear, middle, and 1B quad boxes.
  2. Exact weighted dihedral `y4`-derivative (`num1` polynomial identity), `taum` `S_3` symmetries,
     `taum` monotonicity in `y4/y5/y6`, and the **Exact Parabolic `y4`-Unimodality Collapse**
     (`lagrangeF_ge_of_y4_lo`) upgraded to `y6 ≤ 301/100` (for `1B_Q_cut` and `1B_Q_std`).

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto*` imports.
-/
module

public import Kepler.Nli.Engines.LpCompact.Bridges
public import Kepler.Text.Packing.Gamma4.Gamma4Deriv4

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000

/-! ## 1. 64-Corner Concavity / Convexity Checkers & Elementary Box Preconditions -/

def deltaXZ5 (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

def deltaX4Z5 (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 +
    x1 * (-x1 + x2 + x3 - x4 + x5 + x6)

/-- Tangent upper bound for `deltaX4` replacing `-x1^2` by `-2*m*x1 + m^2` (affine in all 6 coords). -/
def d4TanZ5 (m x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  (-2 * m * x1 + m * m) + x1 * (x2 + x3 - 2 * x4 + x5 + x6) + (x5 - x3) * (x2 - x6)

def allCorners6_5 (p : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool)
    (l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ) : Bool :=
  [false, true].all fun b1 =>
  [false, true].all fun b2 =>
  [false, true].all fun b3 =>
  [false, true].all fun b4 =>
  [false, true].all fun b5 =>
  [false, true].all fun b6 =>
    p (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
      (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6)

private theorem all_bool_true_5 {p : Bool → Bool} (h : [false, true].all p = true) (b : Bool) :
    p b = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private theorem allCorners6_5_spec {p : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    {l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ}
    (h : allCorners6_5 p l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    (b1 b2 b3 b4 b5 b6 : Bool) :
    p (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
      (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) = true :=
  all_bool_true_5 (all_bool_true_5 (all_bool_true_5 (all_bool_true_5
    (all_bool_true_5 (all_bool_true_5 h b1) b2) b3) b4) b5) b6

/-- Concave quadratic (`a ≤ 0`) exceeds `bound` on `[u, v]` if it does at both endpoints. -/
theorem quad_concave_gt_of_endpoints5 {a b c bound u v t : ℝ} (ha : a ≤ 0)
    (hut : u ≤ t) (htv : t ≤ v)
    (hu : bound < a * u ^ 2 + b * u + c) (hv : bound < a * v ^ 2 + b * v + c) :
    bound < a * t ^ 2 + b * t + c := by
  rcases eq_or_lt_of_le (le_trans hut htv) with huv | huv
  · have htu : t = u := by linarith
    rw [htu]; exact hu
  · have hvu : 0 < v - u := sub_pos.mpr huv
    have hid : (v - u) * (a * t ^ 2 + b * t + c - bound) =
        (v - t) * (a * u ^ 2 + b * u + c - bound) +
        (t - u) * (a * v ^ 2 + b * v + c - bound) +
        (-a) * (v - u) * ((t - u) * (v - t)) := by ring
    have hconc : 0 ≤ (-a) * (v - u) * ((t - u) * (v - t)) :=
      mul_nonneg (mul_nonneg (by linarith) hvu.le) (mul_nonneg (by linarith) (by linarith))
    have hlin : 0 < (v - t) * (a * u ^ 2 + b * u + c - bound) +
        (t - u) * (a * v ^ 2 + b * v + c - bound) := by
      rcases eq_or_lt_of_le hut with rfl | hlt
      · nlinarith
      · have h3 : 0 < (t - u) * (a * v ^ 2 + b * v + c - bound) := mul_pos (sub_pos.mpr hlt) (by linarith)
        have h4 : 0 ≤ (v - t) * (a * u ^ 2 + b * u + c - bound) := mul_nonneg (by linarith) (by linarith)
        linarith
    nlinarith

/-- Convex quadratic (`0 ≤ a`) is strictly below `bound` on `[u, v]` if it is at both endpoints. -/
theorem quad_convex_lt_of_endpoints5 {a b c bound u v t : ℝ} (ha : 0 ≤ a)
    (hut : u ≤ t) (htv : t ≤ v)
    (hu : a * u ^ 2 + b * u + c < bound) (hv : a * v ^ 2 + b * v + c < bound) :
    a * t ^ 2 + b * t + c < bound := by
  have h := quad_concave_gt_of_endpoints5 (a := -a) (b := -b) (c := -c) (bound := -bound)
    (by linarith) hut htv (by linarith) (by linarith)
  linarith

/-- Affine function (`a = 0`) is strictly below `bound` on `[u, v]` if at both endpoints. -/
theorem affine_lt_of_endpoints5 {b c bound u v t : ℝ}
    (hut : u ≤ t) (htv : t ≤ v)
    (hu : b * u + c < bound) (hv : b * v + c < bound) :
    b * t + c < bound := by
  have h := quad_convex_lt_of_endpoints5 (a := 0) (b := b) (c := c) (bound := bound)
    le_rfl hut htv (by simpa using hu) (by simpa using hv)
  simpa using h

/-- 64-corner lower bound `bound < deltaX` on any nonnegative real box. -/
theorem deltaX_gt_of_corners6_5 {bound l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 x1 x2 x3 x4 x5 x6 : ℝ}
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5) (hl6 : 0 ≤ l6)
    (hx1 : l1 ≤ x1 ∧ x1 ≤ h1) (hx2 : l2 ≤ x2 ∧ x2 ≤ h2) (hx3 : l3 ≤ x3 ∧ x3 ≤ h3)
    (hx4 : l4 ≤ x4 ∧ x4 ≤ h4) (hx5 : l5 ≤ x5 ∧ x5 ≤ h5) (hx6 : l6 ≤ x6 ∧ x6 ≤ h6)
    (hcorners : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      bound < deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
                     (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6)) :
    bound < deltaX x1 x2 x3 x4 x5 x6 := by
  have hb1 : ∀ b1 : Bool, 0 ≤ cond b1 h1 l1 := fun b1 => by cases b1 <;> simp <;> linarith
  have hb2 : ∀ b2 : Bool, 0 ≤ cond b2 h2 l2 := fun b2 => by cases b2 <;> simp <;> linarith
  have hb3 : ∀ b3 : Bool, 0 ≤ cond b3 h3 l3 := fun b3 => by cases b3 <;> simp <;> linarith
  have hstep6 : ∀ b1 b2 b3 b4 b5 : Bool,
      bound < deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
                     (cond b4 h4 l4) (cond b5 h5 l5) x6 := fun b1 b2 b3 b4 b5 => by
    set a1 := cond b1 h1 l1; set a2 := cond b2 h2 l2; set a3 := cond b3 h3 l3
    set a4 := cond b4 h4 l4; set a5 := cond b5 h5 l5
    have heq : ∀ s : ℝ, deltaX a1 a2 a3 a4 a5 s =
        (-a3) * s ^ 2 +
        (a3 * (a1 + a2 - a3 + a4 + a5) + a1 * a4 + a2 * a5 - a1 * a2 - a4 * a5) * s +
        (a1 * a4 * (-a1 + a2 + a3 - a4 + a5) + a2 * a5 * (a1 - a2 + a3 + a4 - a5) -
          a2 * a3 * a4 - a1 * a3 * a5) := fun s => by unfold deltaX; ring
    rw [heq x6]
    exact quad_concave_gt_of_endpoints5 (by linarith [hb3 b3]) hx6.1 hx6.2
      (by rw [← heq l6]; exact hcorners b1 b2 b3 b4 b5 false)
      (by rw [← heq h6]; exact hcorners b1 b2 b3 b4 b5 true)
  have hstep5 : ∀ b1 b2 b3 b4 : Bool,
      bound < deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
                     (cond b4 h4 l4) x5 x6 := fun b1 b2 b3 b4 => by
    set a1 := cond b1 h1 l1; set a2 := cond b2 h2 l2; set a3 := cond b3 h3 l3; set a4 := cond b4 h4 l4
    have heq : ∀ s : ℝ, deltaX a1 a2 a3 a4 s x6 =
        (-a2) * s ^ 2 +
        (a2 * (a1 - a2 + a3 + a4 + x6) + a1 * a4 + a3 * x6 - a1 * a3 - a4 * x6) * s +
        (a1 * a4 * (-a1 + a2 + a3 - a4 + x6) + a3 * x6 * (a1 + a2 - a3 + a4 - x6) -
          a2 * a3 * a4 - a1 * a2 * x6) := fun s => by unfold deltaX; ring
    rw [heq x5]
    exact quad_concave_gt_of_endpoints5 (by linarith [hb2 b2]) hx5.1 hx5.2
      (by rw [← heq l5]; exact hstep6 b1 b2 b3 b4 false)
      (by rw [← heq h5]; exact hstep6 b1 b2 b3 b4 true)
  have hstep4 : ∀ b1 b2 b3 : Bool,
      bound < deltaX (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3) x4 x5 x6 := fun b1 b2 b3 => by
    set a1 := cond b1 h1 l1; set a2 := cond b2 h2 l2; set a3 := cond b3 h3 l3
    have heq : ∀ s : ℝ, deltaX a1 a2 a3 s x5 x6 =
        (-a1) * s ^ 2 +
        (a1 * (-a1 + a2 + a3 + x5 + x6) + a2 * x5 + a3 * x6 - a2 * a3 - x5 * x6) * s +
        (a2 * x5 * (a1 - a2 + a3 - x5 + x6) + a3 * x6 * (a1 + a2 - a3 + x5 - x6) -
          a1 * a3 * x5 - a1 * a2 * x6) := fun s => by unfold deltaX; ring
    rw [heq x4]
    exact quad_concave_gt_of_endpoints5 (by linarith [hb1 b1]) hx4.1 hx4.2
      (by rw [← heq l4]; exact hstep5 b1 b2 b3 false)
      (by rw [← heq h4]; exact hstep5 b1 b2 b3 true)
  have hstep3 : ∀ b1 b2 : Bool,
      bound < deltaX (cond b1 h1 l1) (cond b2 h2 l2) x3 x4 x5 x6 := fun b1 b2 => by
    set a1 := cond b1 h1 l1; set a2 := cond b2 h2 l2
    have heq : ∀ s : ℝ, deltaX a1 a2 s x4 x5 x6 =
        (-x6) * s ^ 2 +
        (x6 * (a1 + a2 + x4 + x5 - x6) + a1 * x4 + a2 * x5 - a2 * x4 - a1 * x5) * s +
        (a1 * x4 * (-a1 + a2 - x4 + x5 + x6) + a2 * x5 * (a1 - a2 + x4 - x5 + x6) -
          a1 * a2 * x6 - x4 * x5 * x6) := fun s => by unfold deltaX; ring
    rw [heq x3]
    exact quad_concave_gt_of_endpoints5 (by linarith) hx3.1 hx3.2
      (by rw [← heq l3]; exact hstep4 b1 b2 false)
      (by rw [← heq h3]; exact hstep4 b1 b2 true)
  have hstep2 : ∀ b1 : Bool, bound < deltaX (cond b1 h1 l1) x2 x3 x4 x5 x6 := fun b1 => by
    set a1 := cond b1 h1 l1
    have heq : ∀ s : ℝ, deltaX a1 s x3 x4 x5 x6 =
        (-x5) * s ^ 2 +
        (x5 * (a1 + x3 + x4 - x5 + x6) + a1 * x4 + x3 * x6 - x3 * x4 - a1 * x6) * s +
        (a1 * x4 * (-a1 + x3 - x4 + x5 + x6) + x3 * x6 * (a1 - x3 + x4 + x5 - x6) -
          a1 * x3 * x5 - x4 * x5 * x6) := fun s => by unfold deltaX; ring
    rw [heq x2]
    exact quad_concave_gt_of_endpoints5 (by linarith) hx2.1 hx2.2
      (by rw [← heq l2]; exact hstep3 b1 false)
      (by rw [← heq h2]; exact hstep3 b1 true)
  have heq : ∀ s : ℝ, deltaX s x2 x3 x4 x5 x6 =
      (-x4) * s ^ 2 +
      (x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6) * s +
      (x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6) -
        x2 * x3 * x4 - x4 * x5 * x6) := fun s => by unfold deltaX; ring
  rw [heq x1]
  exact quad_concave_gt_of_endpoints5 (by linarith) hx1.1 hx1.2
    (by rw [← heq l1]; exact hstep2 false)
    (by rw [← heq h1]; exact hstep2 true)

/-- Integer-scaled 64-corner lower bound `(c : ℝ) < deltaX x1..x6`. -/
theorem deltaX_gt_of_allCorners5 (D c l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ)
    (hD : 0 < D) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5) (hl6 : 0 ≤ l6)
    (hchk : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (c * D * D * D < deltaXZ5 a1 a2 a3 a4 a5 a6))
      l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : (l1 : ℝ) / D ≤ x1 ∧ x1 ≤ (h1 : ℝ) / D)
    (hx2 : (l2 : ℝ) / D ≤ x2 ∧ x2 ≤ (h2 : ℝ) / D)
    (hx3 : (l3 : ℝ) / D ≤ x3 ∧ x3 ≤ (h3 : ℝ) / D)
    (hx4 : (l4 : ℝ) / D ≤ x4 ∧ x4 ≤ (h4 : ℝ) / D)
    (hx5 : (l5 : ℝ) / D ≤ x5 ∧ x5 ≤ (h5 : ℝ) / D)
    (hx6 : (l6 : ℝ) / D ≤ x6 ∧ x6 ≤ (h6 : ℝ) / D) :
    (c : ℝ) < deltaX x1 x2 x3 x4 x5 x6 := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDr
  have hD3 : (0 : ℝ) < (D : ℝ) ^ 3 := by positivity
  apply deltaX_gt_of_corners6_5
    (div_nonneg (by exact_mod_cast hl1) hDr.le)
    (div_nonneg (by exact_mod_cast hl2) hDr.le)
    (div_nonneg (by exact_mod_cast hl3) hDr.le)
    (div_nonneg (by exact_mod_cast hl4) hDr.le)
    (div_nonneg (by exact_mod_cast hl5) hDr.le)
    (div_nonneg (by exact_mod_cast hl6) hDr.le)
    hx1 hx2 hx3 hx4 hx5 hx6
  intro b1 b2 b3 b4 b5 b6
  have hZ : c * D * D * D < deltaXZ5 (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
      (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) :=
    of_decide_eq_true (allCorners6_5_spec hchk b1 b2 b3 b4 b5 b6)
  have hR : ((c * D * D * D : ℤ) : ℝ) <
      (deltaXZ5 (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
                (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℝ) := by exact_mod_cast hZ
  have hcond : ∀ (b : Bool) (h l : ℤ),
      cond b ((h : ℝ) / (D : ℝ)) ((l : ℝ) / (D : ℝ)) = ((cond b h l : ℤ) : ℝ) / (D : ℝ) := by
    intro b h l; cases b <;> rfl
  simp only [hcond]
  have hhom : deltaX ((cond b1 h1 l1 : ℤ) / (D : ℝ)) ((cond b2 h2 l2 : ℤ) / (D : ℝ))
      ((cond b3 h3 l3 : ℤ) / (D : ℝ)) ((cond b4 h4 l4 : ℤ) / (D : ℝ))
      ((cond b5 h5 l5 : ℤ) / (D : ℝ)) ((cond b6 h6 l6 : ℤ) / (D : ℝ)) =
      (deltaXZ5 (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
                (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℝ) / (D : ℝ) ^ 3 := by
    unfold deltaX deltaXZ5; push_cast; field_simp [hDne]
  rw [hhom, lt_div_iff₀ hD3]
  push_cast at hR
  linarith

/-- Integer-scaled 64-corner upper bound `deltaX4 x1..x6 < (B : ℝ)` via tangent at `m / D`. -/
theorem deltaX4_lt_of_allCorners5 (D m B l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ)
    (hD : 0 < D)
    (hchk : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (d4TanZ5 m a1 a2 a3 a4 a5 a6 < B * D * D))
      l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : (l1 : ℝ) / D ≤ x1 ∧ x1 ≤ (h1 : ℝ) / D)
    (hx2 : (l2 : ℝ) / D ≤ x2 ∧ x2 ≤ (h2 : ℝ) / D)
    (hx3 : (l3 : ℝ) / D ≤ x3 ∧ x3 ≤ (h3 : ℝ) / D)
    (hx4 : (l4 : ℝ) / D ≤ x4 ∧ x4 ≤ (h4 : ℝ) / D)
    (hx5 : (l5 : ℝ) / D ≤ x5 ∧ x5 ≤ (h5 : ℝ) / D)
    (hx6 : (l6 : ℝ) / D ≤ x6 ∧ x6 ≤ (h6 : ℝ) / D) :
    deltaX4 x1 x2 x3 x4 x5 x6 < (B : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDr
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  set mr : ℝ := (m : ℝ) / D
  let F (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ :=
    (-2 * mr * a1 + mr * mr) + a1 * (a2 + a3 - 2 * a4 + a5 + a6) + (a5 - a3) * (a2 - a6)
  have hle : deltaX4 x1 x2 x3 x4 x5 x6 ≤ F x1 x2 x3 x4 x5 x6 := by
    have hsq : 0 ≤ (x1 - mr) ^ 2 := sq_nonneg _
    have hd : F x1 x2 x3 x4 x5 x6 - deltaX4 x1 x2 x3 x4 x5 x6 = (x1 - mr) ^ 2 := by
      dsimp only [F]; unfold deltaX4; ring
    linarith
  suffices hF : F x1 x2 x3 x4 x5 x6 < (B : ℝ) by linarith
  have hcor : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      F (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D))
        (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D))
        (cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D))
        (cond b5 ((h5 : ℝ) / D) ((l5 : ℝ) / D))
        (cond b6 ((h6 : ℝ) / D) ((l6 : ℝ) / D)) < (B : ℝ) := by
    intro b1 b2 b3 b4 b5 b6
    have hZ : d4TanZ5 m (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
        (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) < B * D * D :=
      of_decide_eq_true (allCorners6_5_spec hchk b1 b2 b3 b4 b5 b6)
    have hR : (d4TanZ5 m (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
        (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℝ) < ((B * D * D : ℤ) : ℝ) := by
      exact_mod_cast hZ
    have hcond : ∀ (b : Bool) (h l : ℤ),
        cond b ((h : ℝ) / (D : ℝ)) ((l : ℝ) / (D : ℝ)) = ((cond b h l : ℤ) : ℝ) / (D : ℝ) := by
      intro b h l; cases b <;> rfl
    simp only [hcond]
    have hhom : F ((cond b1 h1 l1 : ℤ) / (D : ℝ)) ((cond b2 h2 l2 : ℤ) / (D : ℝ))
        ((cond b3 h3 l3 : ℤ) / (D : ℝ)) ((cond b4 h4 l4 : ℤ) / (D : ℝ))
        ((cond b5 h5 l5 : ℤ) / (D : ℝ)) ((cond b6 h6 l6 : ℤ) / (D : ℝ)) =
        (d4TanZ5 m (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
          (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℝ) / (D : ℝ) ^ 2 := by
      dsimp only [F, mr]; unfold d4TanZ5; push_cast; field_simp [hDne]
    rw [hhom, div_lt_iff₀ hD2]
    push_cast at hR ⊢; linarith
  have s6 : ∀ b1 b2 b3 b4 b5 : Bool,
      F (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)) (cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D))
        (cond b5 ((h5 : ℝ) / D) ((l5 : ℝ) / D)) x6 < B := fun b1 b2 b3 b4 b5 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    set a3 := cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D); set a4 := cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)
    set a5 := cond b5 ((h5 : ℝ) / D) ((l5 : ℝ) / D)
    have heq : ∀ s, F a1 a2 a3 a4 a5 s = (a1 - (a5 - a3)) * s +
        ((-2 * mr * a1 + mr * mr) + a1 * (a2 + a3 - 2 * a4 + a5) + (a5 - a3) * a2) := fun s => by dsimp only [F]; ring
    rw [heq x6]; exact affine_lt_of_endpoints5 hx6.1 hx6.2 (by rw [← heq]; exact hcor b1 b2 b3 b4 b5 false)
      (by rw [← heq]; exact hcor b1 b2 b3 b4 b5 true)
  have s5 : ∀ b1 b2 b3 b4 : Bool,
      F (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)) (cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)) x5 x6 < B := fun b1 b2 b3 b4 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    set a3 := cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D); set a4 := cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)
    have heq : ∀ s, F a1 a2 a3 a4 s x6 = (a1 + a2 - x6) * s +
        ((-2 * mr * a1 + mr * mr) + a1 * (a2 + a3 - 2 * a4 + x6) - a3 * (a2 - x6)) := fun s => by dsimp only [F]; ring
    rw [heq x5]; exact affine_lt_of_endpoints5 hx5.1 hx5.2 (by rw [← heq]; exact s6 b1 b2 b3 b4 false)
      (by rw [← heq]; exact s6 b1 b2 b3 b4 true)
  have s4 : ∀ b1 b2 b3 : Bool,
      F (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)) x4 x5 x6 < B := fun b1 b2 b3 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    set a3 := cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)
    have heq : ∀ s, F a1 a2 a3 s x5 x6 = (-2 * a1) * s +
        ((-2 * mr * a1 + mr * mr) + a1 * (a2 + a3 + x5 + x6) + (x5 - a3) * (a2 - x6)) := fun s => by dsimp only [F]; ring
    rw [heq x4]; exact affine_lt_of_endpoints5 hx4.1 hx4.2 (by rw [← heq]; exact s5 b1 b2 b3 false)
      (by rw [← heq]; exact s5 b1 b2 b3 true)
  have s3 : ∀ b1 b2 : Bool,
      F (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)) x3 x4 x5 x6 < B := fun b1 b2 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    have heq : ∀ s, F a1 a2 s x4 x5 x6 = (a1 - (a2 - x6)) * s +
        ((-2 * mr * a1 + mr * mr) + a1 * (a2 - 2 * x4 + x5 + x6) + x5 * (a2 - x6)) := fun s => by dsimp only [F]; ring
    rw [heq x3]; exact affine_lt_of_endpoints5 hx3.1 hx3.2 (by rw [← heq]; exact s4 b1 b2 false)
      (by rw [← heq]; exact s4 b1 b2 true)
  have s2 : ∀ b1 : Bool, F (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) x2 x3 x4 x5 x6 < B := fun b1 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)
    have heq : ∀ s, F a1 s x3 x4 x5 x6 = (a1 + x5 - x3) * s +
        ((-2 * mr * a1 + mr * mr) + a1 * (x3 - 2 * x4 + x5 + x6) - (x5 - x3) * x6) := fun s => by dsimp only [F]; ring
    rw [heq x2]; exact affine_lt_of_endpoints5 hx2.1 hx2.2 (by rw [← heq]; exact s3 b1 false)
      (by rw [← heq]; exact s3 b1 true)
  have heq : ∀ s, F s x2 x3 x4 x5 x6 = (-2 * mr + x2 + x3 - 2 * x4 + x5 + x6) * s +
      (mr * mr + (x5 - x3) * (x2 - x6)) := fun s => by dsimp only [F]; ring
  rw [heq x1]; exact affine_lt_of_endpoints5 hx1.1 hx1.2 (by rw [← heq]; exact s2 false)
    (by rw [← heq]; exact s2 true)

/-- Integer-scaled 64-corner upper bound `-deltaX4 x1..x6 < (B : ℝ)` (convex in `x1`, affine in `x2..x6`). -/
theorem negDeltaX4_lt_of_allCorners5 (D B l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ)
    (hD : 0 < D)
    (hchk : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (-deltaX4Z5 a1 a2 a3 a4 a5 a6 < B * D * D))
      l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : (l1 : ℝ) / D ≤ x1 ∧ x1 ≤ (h1 : ℝ) / D)
    (hx2 : (l2 : ℝ) / D ≤ x2 ∧ x2 ≤ (h2 : ℝ) / D)
    (hx3 : (l3 : ℝ) / D ≤ x3 ∧ x3 ≤ (h3 : ℝ) / D)
    (hx4 : (l4 : ℝ) / D ≤ x4 ∧ x4 ≤ (h4 : ℝ) / D)
    (hx5 : (l5 : ℝ) / D ≤ x5 ∧ x5 ≤ (h5 : ℝ) / D)
    (hx6 : (l6 : ℝ) / D ≤ x6 ∧ x6 ≤ (h6 : ℝ) / D) :
    -deltaX4 x1 x2 x3 x4 x5 x6 < (B : ℝ) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDr
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  let G (a1 a2 a3 a4 a5 a6 : ℝ) : ℝ := -deltaX4 a1 a2 a3 a4 a5 a6
  have hcor : ∀ b1 b2 b3 b4 b5 b6 : Bool,
      G (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D))
        (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D))
        (cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D))
        (cond b5 ((h5 : ℝ) / D) ((l5 : ℝ) / D))
        (cond b6 ((h6 : ℝ) / D) ((l6 : ℝ) / D)) < (B : ℝ) := by
    intro b1 b2 b3 b4 b5 b6
    have hZ : -deltaX4Z5 (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
        (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) < B * D * D :=
      of_decide_eq_true (allCorners6_5_spec hchk b1 b2 b3 b4 b5 b6)
    have hR : ((-deltaX4Z5 (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
        (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℤ) : ℝ) < ((B * D * D : ℤ) : ℝ) := by
      exact_mod_cast hZ
    have hcond : ∀ (b : Bool) (h l : ℤ),
        cond b ((h : ℝ) / (D : ℝ)) ((l : ℝ) / (D : ℝ)) = ((cond b h l : ℤ) : ℝ) / (D : ℝ) := by
      intro b h l; cases b <;> rfl
    simp only [hcond]
    have hhom : G ((cond b1 h1 l1 : ℤ) / (D : ℝ)) ((cond b2 h2 l2 : ℤ) / (D : ℝ))
        ((cond b3 h3 l3 : ℤ) / (D : ℝ)) ((cond b4 h4 l4 : ℤ) / (D : ℝ))
        ((cond b5 h5 l5 : ℤ) / (D : ℝ)) ((cond b6 h6 l6 : ℤ) / (D : ℝ)) =
        ((-deltaX4Z5 (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
          (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℤ) : ℝ) / (D : ℝ) ^ 2 := by
      dsimp only [G]; unfold deltaX4 deltaX4Z5; push_cast; field_simp [hDne]
    rw [hhom, div_lt_iff₀ hD2]
    push_cast at hR ⊢; linarith
  have s6 : ∀ b1 b2 b3 b4 b5 : Bool,
      G (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)) (cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D))
        (cond b5 ((h5 : ℝ) / D) ((l5 : ℝ) / D)) x6 < B := fun b1 b2 b3 b4 b5 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    set a3 := cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D); set a4 := cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)
    set a5 := cond b5 ((h5 : ℝ) / D) ((l5 : ℝ) / D)
    have heq : ∀ s, G a1 a2 a3 a4 a5 s = (a5 - a3 - a1) * s +
        (a1 ^ 2 + a1 * (2 * a4 - a2 - a3 - a5) - (a5 - a3) * a2) := fun s => by dsimp only [G]; unfold deltaX4; ring
    rw [heq x6]; exact affine_lt_of_endpoints5 hx6.1 hx6.2 (by rw [← heq]; exact hcor b1 b2 b3 b4 b5 false)
      (by rw [← heq]; exact hcor b1 b2 b3 b4 b5 true)
  have s5 : ∀ b1 b2 b3 b4 : Bool,
      G (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)) (cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)) x5 x6 < B := fun b1 b2 b3 b4 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    set a3 := cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D); set a4 := cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)
    have heq : ∀ s, G a1 a2 a3 a4 s x6 = (x6 - a1 - a2) * s +
        (a1 ^ 2 + a1 * (2 * a4 - a2 - a3 - x6) + a3 * (a2 - x6)) := fun s => by dsimp only [G]; unfold deltaX4; ring
    rw [heq x5]; exact affine_lt_of_endpoints5 hx5.1 hx5.2 (by rw [← heq]; exact s6 b1 b2 b3 b4 false)
      (by rw [← heq]; exact s6 b1 b2 b3 b4 true)
  have s4 : ∀ b1 b2 b3 : Bool,
      G (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)) x4 x5 x6 < B := fun b1 b2 b3 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    set a3 := cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)
    have heq : ∀ s, G a1 a2 a3 s x5 x6 = (2 * a1) * s +
        (a1 ^ 2 - a1 * (a2 + a3 + x5 + x6) - (x5 - a3) * (a2 - x6)) := fun s => by dsimp only [G]; unfold deltaX4; ring
    rw [heq x4]; exact affine_lt_of_endpoints5 hx4.1 hx4.2 (by rw [← heq]; exact s5 b1 b2 b3 false)
      (by rw [← heq]; exact s5 b1 b2 b3 true)
  have s3 : ∀ b1 b2 : Bool,
      G (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)) x3 x4 x5 x6 < B := fun b1 b2 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    have heq : ∀ s, G a1 a2 s x4 x5 x6 = (a2 - x6 - a1) * s +
        (a1 ^ 2 + a1 * (2 * x4 - a2 - x5 - x6) - x5 * (a2 - x6)) := fun s => by dsimp only [G]; unfold deltaX4; ring
    rw [heq x3]; exact affine_lt_of_endpoints5 hx3.1 hx3.2 (by rw [← heq]; exact s4 b1 b2 false)
      (by rw [← heq]; exact s4 b1 b2 true)
  have s2 : ∀ b1 : Bool, G (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) x2 x3 x4 x5 x6 < B := fun b1 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)
    have heq : ∀ s, G a1 s x3 x4 x5 x6 = (x3 - x5 - a1) * s +
        (a1 ^ 2 + a1 * (2 * x4 - x3 - x5 - x6) + (x5 - x3) * x6) := fun s => by dsimp only [G]; unfold deltaX4; ring
    rw [heq x2]; exact affine_lt_of_endpoints5 hx2.1 hx2.2 (by rw [← heq]; exact s3 b1 false)
      (by rw [← heq]; exact s3 b1 true)
  have heq : ∀ s, G s x2 x3 x4 x5 x6 = 1 * s ^ 2 + (2 * x4 - x2 - x3 - x5 - x6) * s +
      (-(x5 - x3) * (x2 - x6)) := fun s => by dsimp only [G]; unfold deltaX4; ring
  change G x1 x2 x3 x4 x5 x6 < B
  rw [heq x1]
  exact quad_convex_lt_of_endpoints5 (by norm_num) hx1.1 hx1.2
    (by rw [← heq]; exact s2 false) (by rw [← heq]; exact s2 true)

/-- 3-line strict positivity of `upsX (a*a) (b*b) (c*c)` on any 5-gon face (`a,b ∈ [2, 63/25], c ∈ [2, 3237/1000]`). -/
theorem upsX_pos_of_pent_face {a b c : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25) (hc : 2 ≤ c ∧ c ≤ 3237 / 1000) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hid : upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) := by
    unfold upsX; ring
  rw [hid]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < a + b - c := by linarith
  have h3 : 0 < a + c - b := by linarith
  have h4 : 0 < b + c - a := by linarith
  positivity

/-- Strict positivity of `twoEulerAY` on any 5/6-gon ear or 1B quad box (`y4 ≤ 3237/1000, y5, y6 ≤ 301/100`). -/
theorem twoEulerAY_pos_of_pent_ear {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 0 ≤ y4 ∧ y4 ≤ 3237 / 1000) (hy5 : 0 ≤ y5 ∧ y5 ≤ 301 / 100) (hy6 : 0 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 := by
  have hid : twoEulerAY y1 y2 y3 y4 y5 y6 =
      y1 * ((y2 + y3) ^ 2 - y4 ^ 2) + y2 * (y1 ^ 2 + y3 ^ 2 - y5 ^ 2) +
      y3 * (y1 ^ 2 + y2 ^ 2 - y6 ^ 2) := by
    unfold twoEulerAY; ring
  rw [hid]
  have h1a : (4 : ℝ) ^ 2 - (3237 / 1000 : ℝ) ^ 2 ≤ (y2 + y3) ^ 2 - y4 ^ 2 := by nlinarith
  have h1 : 2 * (4 ^ 2 - (3237 / 1000 : ℝ) ^ 2) ≤ y1 * ((y2 + y3) ^ 2 - y4 ^ 2) := by nlinarith
  have h2 : (63 / 25 : ℝ) * (2 ^ 2 + 2 ^ 2 - (301 / 100 : ℝ) ^ 2) ≤ y2 * (y1 ^ 2 + y3 ^ 2 - y5 ^ 2) := by
    have h2a : (2 ^ 2 + 2 ^ 2 - (301 / 100 : ℝ) ^ 2) ≤ y1 ^ 2 + y3 ^ 2 - y5 ^ 2 := by nlinarith
    have hneg : (2 ^ 2 + 2 ^ 2 - (301 / 100 : ℝ) ^ 2) ≤ 0 := by norm_num
    nlinarith
  have h3 : (63 / 25 : ℝ) * (2 ^ 2 + 2 ^ 2 - (301 / 100 : ℝ) ^ 2) ≤ y3 * (y1 ^ 2 + y2 ^ 2 - y6 ^ 2) := by
    have h4a : (2 ^ 2 + 2 ^ 2 - (301 / 100 : ℝ) ^ 2) ≤ y1 ^ 2 + y2 ^ 2 - y6 ^ 2 := by nlinarith
    have hneg : (2 ^ 2 + 2 ^ 2 - (301 / 100 : ℝ) ^ 2) ≤ 0 := by norm_num
    nlinarith
  linarith

/-- Strict positivity of `twoEulerAY` on any 5-gon middle triangle box (`y4 ≤ 63/25, y5, y6 ≤ 3237/1000`). -/
theorem twoEulerAY_pos_of_pent_mid {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 0 ≤ y4 ∧ y4 ≤ 63 / 25) (hy5 : 0 ≤ y5 ∧ y5 ≤ 3237 / 1000) (hy6 : 0 ≤ y6 ∧ y6 ≤ 3237 / 1000) :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 := by
  have hid : twoEulerAY y1 y2 y3 y4 y5 y6 =
      y1 * ((y2 + y3) ^ 2 - y4 ^ 2) + y2 * (y1 ^ 2 + y3 ^ 2 - y5 ^ 2) +
      y3 * (y1 ^ 2 + y2 ^ 2 - y6 ^ 2) := by
    unfold twoEulerAY; ring
  rw [hid]
  have h1a : (4 : ℝ) ^ 2 - (63 / 25 : ℝ) ^ 2 ≤ (y2 + y3) ^ 2 - y4 ^ 2 := by nlinarith
  have h1 : 2 * (4 ^ 2 - (63 / 25 : ℝ) ^ 2) ≤ y1 * ((y2 + y3) ^ 2 - y4 ^ 2) := by nlinarith
  have h2 : (63 / 25 : ℝ) * (2 ^ 2 + 2 ^ 2 - (3237 / 1000 : ℝ) ^ 2) ≤ y2 * (y1 ^ 2 + y3 ^ 2 - y5 ^ 2) := by
    have h2a : (2 ^ 2 + 2 ^ 2 - (3237 / 1000 : ℝ) ^ 2) ≤ y1 ^ 2 + y3 ^ 2 - y5 ^ 2 := by nlinarith
    have hneg : (2 ^ 2 + 2 ^ 2 - (3237 / 1000 : ℝ) ^ 2) ≤ 0 := by norm_num
    nlinarith
  have h3 : (63 / 25 : ℝ) * (2 ^ 2 + 2 ^ 2 - (3237 / 1000 : ℝ) ^ 2) ≤ y3 * (y1 ^ 2 + y2 ^ 2 - y6 ^ 2) := by
    have h3a : (2 ^ 2 + 2 ^ 2 - (3237 / 1000 : ℝ) ^ 2) ≤ y1 ^ 2 + y2 ^ 2 - y6 ^ 2 := by nlinarith
    have hneg : (2 ^ 2 + 2 ^ 2 - (3237 / 1000 : ℝ) ^ 2) ≤ 0 := by norm_num
    nlinarith
  linarith

theorem sqrt_4_mul_sq_mul_5 {y d : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  rw [show 4 * (y * y) * d = (2 * y) ^ 2 * d by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- 4-triangle Lagrange functional `0.5*taum + cDih*(dih1 - dih2 - dih3) + r1*(2*y1 - y2 - y3)`. -/
noncomputable def lagrangeFGen5 (cDih r1 : ℝ) (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * taum y1 y2 y3 y4 y5 y6 +
  cDih * (dihY y1 y2 y3 y4 y5 y6 - dihY y2 y3 y1 y5 y6 y4 - dihY y3 y1 y2 y6 y4 y5) +
  r1 * (2 * y1 - y2 - y3)

/-- Concrete `1B` Lagrange functional (`cDih = 11/80`, `r1 = -2/25`). -/
noncomputable def lagrangeF56 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  lagrangeFGen5 (11 / 80) (-2 / 25) y1 y2 y3 y4 y5 y6

/-! ## 2. `taum` Symmetries, Exact Weighted `y4`-Derivative & Parabolic Unimodality Collapse -/

theorem taum_eq_rho_dihY (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 =
      rho y1 * dihY y1 y2 y3 y4 y5 y6 +
      rho y2 * dihY y2 y3 y1 y5 y6 y4 +
      rho y3 * dihY y3 y1 y2 y6 y4 y5 - (Real.pi + sol0) :=
  taum_eq_rhoDih y1 y2 y3 y4 y5 y6

theorem dihY_swap23_5 (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y3 y2 y4 y6 y5 = dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf deltaX deltaX4
  congr 3 <;> ring

theorem taum_swap23_5 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y3 y2 y4 y6 y5 = taum y1 y2 y3 y4 y5 y6 := by
  rw [taum_eq_rho_dihY, taum_eq_rho_dihY]
  rw [dihY_swap23_5 y1 y2 y3 y4 y5 y6, dihY_swap23_5 y3 y1 y2 y6 y4 y5, dihY_swap23_5 y2 y3 y1 y5 y6 y4]
  ring

theorem taum_cyc_5 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y2 y3 y1 y5 y6 y4 = taum y1 y2 y3 y4 y5 y6 := by
  rw [taum_eq_rho_dihY, taum_eq_rho_dihY]; ring

theorem lagrangeF56_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    lagrangeF56 y1 y3 y2 y4 y6 y5 = lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  unfold lagrangeF56 lagrangeFGen5
  rw [taum_swap23_5, dihY_swap23_5 y1 y2 y3 y4 y5 y6, dihY_swap23_5 y3 y1 y2 y6 y4 y5, dihY_swap23_5 y2 y3 y1 y5 y6 y4]
  ring

/-- Exact `y4`-derivative of `e1*dih1 + e2*dih2 + e3*dih3` expressed via `num1`. -/
theorem weightedDih_hasDerivAt_y4_5 (e1 e2 e3 y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hu : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    HasDerivAt
      (fun t => e1 * dihY y1 y2 y3 t y5 y6 + e2 * dihY y2 y3 y1 y5 y6 t + e3 * dihY y3 y1 y2 y6 t y5)
      (2 * y4 * (y1 * y2 ^ 2 * y3 ^ 2 / 64) *
        num1 e1 e2 e3 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) /
        (Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) * upsX (y2 * y2) (y3 * y3) (y4 * y4)))
      y4 := by
  have hd2 : 0 < deltaY y2 y3 y1 y5 y6 y4 := by
    unfold deltaY at hd ⊢; rw [g4d_deltaX_p231564]; exact hd
  have hd3 : 0 < deltaY y3 y1 y2 y6 y4 y5 := by
    unfold deltaY at hd ⊢; rw [g4d_deltaX_p312645]; exact hd
  have h1 := (dihY_hasDerivAt_y4 y1 y2 y3 y4 y5 y6 hy1 hd).const_mul e1
  have h2 := (dihY_hasDerivAt_y6 y2 y3 y1 y5 y6 y4 hy2 hd2).const_mul e2
  have h3 := (dihY_hasDerivAt_y5 y3 y1 y2 y6 y4 y5 hy3 hd3).const_mul e3
  refine ((h1.add h2).add h3).congr_deriv ?_
  set D := deltaY y1 y2 y3 y4 y5 y6
  have hD2 : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) = D :=
    g4d_deltaX_p231564 _ _ _ _ _ _
  have hD3 : deltaX (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) = D :=
    g4d_deltaX_p312645 _ _ _ _ _ _
  have hu3 : upsX (y3 * y3) (y2 * y2) (y4 * y4) = upsX (y2 * y2) (y3 * y3) (y4 * y4) := by
    unfold upsX; ring
  have hs1 : Real.sqrt (4 * (y1 * y1) * D) = 2 * y1 * Real.sqrt D := sqrt_4_mul_sq_mul_5 hy1
  have hs2 : Real.sqrt (4 * (y2 * y2) * D) = 2 * y2 * Real.sqrt D := sqrt_4_mul_sq_mul_5 hy2
  have hs3 : Real.sqrt (4 * (y3 * y3) * D) = 2 * y3 * Real.sqrt D := sqrt_4_mul_sq_mul_5 hy3
  have hsqD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hd
  have hneD : Real.sqrt D ≠ 0 := ne_of_gt hsqD
  have hne1 : y1 ≠ 0 := ne_of_gt hy1
  have hne2 : y2 ≠ 0 := ne_of_gt hy2
  have hne3 : y3 ≠ 0 := ne_of_gt hy3
  simp only [g4dDDihY4, g4dDDihY5, g4dDDihY6, g4dDihX4, g4dDihX5, g4dDihX6, hD2, hD3, hu3]
  set U := upsX (y2 * y2) (y3 * y3) (y4 * y4)
  have hneU' : U ≠ 0 := ne_of_gt hu
  have hmul : Real.sqrt D * U ≠ 0 := mul_ne_zero hneD hneU'
  change e1 * (2 * y4 * (2 * (y1 * y1) / Real.sqrt (4 * (y1 * y1) * D))) +
      e2 * (2 * y4 * (-2 * (y2 * y2) * deltaX5 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) /
        (Real.sqrt (4 * (y2 * y2) * D) * U))) +
      e3 * (2 * y4 * (-2 * (y3 * y3) * g4dDX6 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) /
        (Real.sqrt (4 * (y3 * y3) * D) * U))) =
      2 * y4 * (y1 * y2 ^ 2 * y3 ^ 2 / 64) *
        num1 e1 e2 e3 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) /
        (Real.sqrt D * U)
  rw [hs1, hs2, hs3]
  apply mul_right_cancel₀ hmul
  have hL : (e1 * (2 * y4 * (2 * (y1 * y1) / (2 * y1 * Real.sqrt D))) +
      e2 * (2 * y4 * (-2 * (y2 * y2) * deltaX5 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) /
        (2 * y2 * Real.sqrt D * U))) +
      e3 * (2 * y4 * (-2 * (y3 * y3) * g4dDX6 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5) /
        (2 * y3 * Real.sqrt D * U)))) * (Real.sqrt D * U) =
      2 * y4 * (e1 * y1 * U -
        e2 * y2 * deltaX5 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) -
        e3 * y3 * g4dDX6 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5)) := by
    field_simp [hneD, hneU', hne1, hne2, hne3]; ring
  rw [hL, div_mul_cancel₀ _ hmul]
  unfold U num1 xrr g4dDX6 deltaX5 upsX
  field_simp [hne1, hne2, hne3]
  ring

/-- `taum` monotonicity in `y4` from `0 < num1 (rho y1) (rho y2) (rho y3) u v w`. -/
theorem taum_mono_y4_5 (y1 y2 y3 p q y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 t y5 y6)
    (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y2 * y2) (y3 * y3) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 t) (xrr y1 y3 y5) (xrr y1 y2 y6)) :
    taum y1 y2 y3 p y5 y6 ≤ taum y1 y2 y3 q y5 y6 := by
  let f : ℝ → ℝ := fun t => taum y1 y2 y3 t y5 y6
  have hderiv : ∀ t ∈ Set.Icc p q,
      HasDerivAt f
        (2 * t * (y1 * y2 ^ 2 * y3 ^ 2 / 64) *
          num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 t) (xrr y1 y3 y5) (xrr y1 y2 y6) /
          (Real.sqrt (deltaY y1 y2 y3 t y5 y6) * upsX (y2 * y2) (y3 * y3) (t * t))) t := fun t ht => by
    have h := (weightedDih_hasDerivAt_y4_5 (rho y1) (rho y2) (rho y3) y1 y2 y3 t y5 y6
      hy1 hy2 hy3 (hd t ht) (hu t ht)).sub_const (Real.pi + sol0)
    have hfun : f = fun x =>
        rho y1 * dihY y1 y2 y3 x y5 y6 + rho y2 * dihY y2 y3 y1 y5 y6 x +
        rho y3 * dihY y3 y1 y2 y6 x y5 - (Real.pi + sol0) :=
      funext fun s => taum_eq_rho_dihY y1 y2 y3 s y5 y6
    rw [hfun]; exact h
  have hmono : MonotoneOn f (Set.Icc p q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc p q)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htc : t ∈ Set.Icc p q := interior_subset ht
      rw [(hderiv t htc).deriv]
      have htpos : 0 < t := lt_of_lt_of_le hp htc.1
      have hsq : 0 < Real.sqrt (deltaY y1 y2 y3 t y5 y6) := Real.sqrt_pos.mpr (hd t htc)
      have hu' : 0 < upsX (y2 * y2) (y3 * y3) (t * t) := hu t htc
      have hn' : 0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 t) (xrr y1 y3 y5) (xrr y1 y2 y6) := hnum t htc
      positivity
  exact hmono ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq

theorem taum_mono_y5_5 (y1 y2 y3 y4 p q y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 t y6)
    (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y3 * y3) (y1 * y1) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 t) (xrr y1 y2 y6) (xrr y2 y3 y4)) :
    taum y1 y2 y3 y4 p y6 ≤ taum y1 y2 y3 y4 q y6 := by
  rw [← taum_cyc_5 y1 y2 y3 y4 p y6, ← taum_cyc_5 y1 y2 y3 y4 q y6]
  apply taum_mono_y4_5 y2 y3 y1 p q y6 y4 hy2 hy3 hy1 hp hpq
  · intro t ht; unfold deltaY; rw [g4d_deltaX_p231564]; exact hd t ht
  · exact hu
  · intro t ht
    have hxrr_sym : ∀ a b c : ℝ, xrr b a c = xrr a b c := fun a b c => by unfold xrr; ring
    simpa only [hxrr_sym] using hnum t ht

theorem taum_mono_y6_5 (y1 y2 y3 y4 y5 p q : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 y5 t)
    (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y1 * y1) (y2 * y2) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 (rho y3) (rho y1) (rho y2) (xrr y1 y2 t) (xrr y2 y3 y4) (xrr y1 y3 y5)) :
    taum y1 y2 y3 y4 y5 p ≤ taum y1 y2 y3 y4 y5 q := by
  rw [← taum_cyc_5 y1 y2 y3 y4 y5 p, ← taum_cyc_5 y2 y3 y1 y5 p y4,
      ← taum_cyc_5 y1 y2 y3 y4 y5 q, ← taum_cyc_5 y2 y3 y1 y5 q y4]
  apply taum_mono_y4_5 y3 y1 y2 p q y4 y5 hy3 hy1 hy2 hp hpq
  · intro t ht; unfold deltaY; rw [g4d_deltaX_p312645]; exact hd t ht
  · exact hu
  · intro t ht
    have hxrr_sym : ∀ a b c : ℝ, xrr b a c = xrr a b c := fun a b c => by unfold xrr; ring
    simpa only [hxrr_sym] using hnum t ht

/-! ### Exact Parabolic `y4`-Unimodality Collapse (`6D → 5D`, up to `y6 ≤ 301/100`) -/

theorem dihY_nonneg_5 (y1 y2 y3 y4 y5 y6 : ℝ) : 0 ≤ dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf atn2
  set x := Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
  set y := -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  split_ifs with h1 h2 h3
  · linarith [Real.neg_pi_div_two_lt_arctan (y / x)]
  · linarith [Real.arctan_lt_pi_div_two (x / y), Real.pi_pos]
  · have hle : x / y ≤ 0 := div_nonpos_of_nonneg_of_nonpos hx (le_of_lt h3)
    have harc : Real.arctan (x / y) ≤ 0 := by
      rw [← Real.arctan_zero]; exact Real.arctan_mono hle
    linarith
  · linarith [Real.pi_pos]

private theorem arctan_le_self_of_nonneg5 {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  let g : ℝ → ℝ := fun s => s - Real.arctan s
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (1 - 1 / (1 + s ^ 2)) s := fun s _ =>
    (hasDerivAt_id s).sub (Real.hasDerivAt_arctan s)
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hderiv s (interior_subset hs)).deriv]
      have h1 : (1 : ℝ) ≤ 1 + s ^ 2 := by nlinarith
      have h2 : 1 / (1 + s ^ 2) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
      linarith
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [g, Real.arctan_zero, sub_zero] at h0
  linarith

private theorem dihY_ge_pi_sub_of_neg_d4_5 {y1 y2 y3 y4 y5 y6 eps : ℝ}
    (hneg : 0 < -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (_heps : 0 ≤ eps) (heps1 : eps < 1)
    (hsmall : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ≤
      eps * (-deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) :
    Real.pi - eps ≤ dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf atn2
  set x := Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
  set y := -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hxy : x < |y| := by
    rw [abs_of_pos hneg]
    have hsm : x ≤ eps * y := hsmall
    nlinarith
  have hnot : ¬ (|y| < x) := not_lt.mpr (le_of_lt hxy)
  simp only [hnot, ↓reduceIte, hneg]
  have hdiv : x / y ≤ eps := (div_le_iff₀ hneg).mpr hsmall
  have harc : Real.arctan (x / y) ≤ eps :=
    le_trans (arctan_le_self_of_nonneg5 (div_nonneg hx hneg.le)) hdiv
  linarith

theorem four_delta_add_d4_sq_5 (x1 x2 x3 x4 x5 x6 : ℝ) :
    4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 =
      upsX x1 x2 x6 * upsX x1 x3 x5 := by
  unfold deltaX deltaX4 upsX; ring

theorem upsX_pos_of_deltaY_pos_5 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy2 : 0 < y2) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) := by
  have hid := four_delta_add_d4_sq_5 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4)
  have hD : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) = deltaY y1 y2 y3 y4 y5 y6 :=
    g4d_deltaX_p231564 _ _ _ _ _ _
  have hu_sym : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
    unfold upsX; ring
  rw [hD, hu_sym] at hid
  have hlhs : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) * upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
    have hy2sq : 0 < y2 * y2 := mul_pos hy2 hy2
    nlinarith [sq_nonneg (deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4))]
  exact pos_of_mul_pos_left hlhs hu126.le

private theorem lagrangeF56_ge_flat_floor {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd1 : Real.pi - 1 / 1000 ≤ dihY y1 y2 y3 y4 y5 y6) :
    (155 / 1000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  have hpi := mem_qPi
  have hpi_lo : (31415 / 10000 : ℝ) ≤ Real.pi := by
    have h1 := hpi.1
    simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h1
    norm_num [qPi, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1; linarith
  have hpi_hi : Real.pi ≤ (31416 / 10000 : ℝ) := by
    have h2 := hpi.2
    simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h2
    norm_num [qPi, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2; linarith
  have hsol_hi : sol0 ≤ (5514 / 10000 : ℝ) := by
    have h2 := mem_qSol0.2
    simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h2
    norm_num [qSol0, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2; linarith
  have hc1_lo : (175 / 1000 : ℝ) ≤ const1 := by
    have h1 := mem_qConst1.1
    simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h1
    norm_num [qConst1, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1; linarith
  have hrho1 : 1 + (25 / 13 : ℝ) * (175 / 1000) * (y1 - 2) ≤ rho y1 := by
    rw [rho_eq]; nlinarith
  have hrho2 : 1 ≤ rho y2 := by rw [rho_eq]; nlinarith [const1_pos]
  have hrho3 : 1 ≤ rho y3 := by rw [rho_eq]; nlinarith [const1_pos]
  have he1 : (1 / 2 : ℝ) * (1 + (25 / 13 : ℝ) * (175 / 1000) * (y1 - 2)) + 11 / 80 ≤
      (1 / 2 : ℝ) * rho y1 + 11 / 80 := by linarith
  have he2 : 0 ≤ (1 / 2 : ℝ) * rho y2 - 11 / 80 := by linarith
  have he3 : 0 ≤ (1 / 2 : ℝ) * rho y3 - 11 / 80 := by linarith
  have hd2 := dihY_nonneg_5 y2 y3 y1 y5 y6 y4
  have hd3 := dihY_nonneg_5 y3 y1 y2 y6 y4 y5
  have hF : lagrangeF56 y1 y2 y3 y4 y5 y6 =
      ((1 / 2 : ℝ) * rho y1 + 11 / 80) * dihY y1 y2 y3 y4 y5 y6 +
      ((1 / 2 : ℝ) * rho y2 - 11 / 80) * dihY y2 y3 y1 y5 y6 y4 +
      ((1 / 2 : ℝ) * rho y3 - 11 / 80) * dihY y3 y1 y2 y6 y4 y5 -
      (1 / 2 : ℝ) * (Real.pi + sol0) + (-2 / 25 : ℝ) * (2 * y1 - y2 - y3) := by
    unfold lagrangeF56 lagrangeFGen5; rw [taum_eq_rho_dihY]; ring
  rw [hF]
  have hm1 : ((1 / 2 : ℝ) * (1 + (25 / 13 : ℝ) * (175 / 1000) * (y1 - 2)) + 11 / 80) * (Real.pi - 1 / 1000) ≤
      ((1 / 2 : ℝ) * rho y1 + 11 / 80) * dihY y1 y2 y3 y4 y5 y6 := by
    nlinarith
  have hm2 : 0 ≤ ((1 / 2 : ℝ) * rho y2 - 11 / 80) * dihY y2 y3 y1 y5 y6 y4 := mul_nonneg he2 hd2
  have hm3 : 0 ≤ ((1 / 2 : ℝ) * rho y3 - 11 / 80) * dihY y3 y1 y2 y6 y4 y5 := mul_nonneg he3 hd3
  nlinarith

/-- **Exact Parabolic `y4`-Unimodality Collapse** (`6D → 5D`, upgraded to `cDih = 11/80`, `y5, y6 ≤ 301/100`, `c ≤ 0.155`):
If `deltaY(y4_0) > 0`, `num1(y4_0) > 0`, and `c ≤ lagrangeF56(y4_0)` (with `c ≤ 155/1000`),
then `c ≤ lagrangeF56(y4)` for EVERY `y4 ≥ y4_0` with `0 ≤ deltaY(y4)`! -/
theorem lagrangeF56_ge_of_y4_lo {y1 y2 y3 y4 y5 y6 y4_0 c : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4_0 : 3 ≤ y4_0 ∧ y4_0 ≤ 61 / 20) (hy4 : y4_0 ≤ y4)
    (hy5 : 2 ≤ y5 ∧ y5 ≤ 301 / 100) (hy6 : 2 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hD0 : 0 < deltaY y1 y2 y3 y4_0 y5 y6)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6)
    (hnum0 : 0 < num1 ((1 / 2 : ℝ) * rho y1 + 11 / 80) ((1 / 2 : ℝ) * rho y2 - 11 / 80)
      ((1 / 2 : ℝ) * rho y3 - 11 / 80) (xrr y2 y3 y4_0) (xrr y1 y3 y5) (xrr y1 y2 y6))
    (hF0 : c ≤ lagrangeF56 y1 y2 y3 y4_0 y5 y6)
    (hc : c ≤ 155 / 1000) :
    c ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x5 := y5 * y5; set x6 := y6 * y6
  set e1 := (1 / 2 : ℝ) * rho y1 + 11 / 80
  set e2 := (1 / 2 : ℝ) * rho y2 - 11 / 80
  set e3 := (1 / 2 : ℝ) * rho y3 - 11 / 80
  have hy1p : 0 < y1 := by linarith
  have hy2p : 0 < y2 := by linarith
  have hy3p : 0 < y3 := by linarith
  have he1p : 0 < e1 := by
    have hr : 1 ≤ rho y1 := by rw [rho_eq]; nlinarith [const1_pos]
    dsimp only [e1]; linarith
  have hu126 : 0 < upsX x1 x2 x6 := upsX_pos_of_pent_face hy1 hy2 ⟨hy6.1, by linarith⟩
  have hu135 : 0 < upsX x1 x3 x5 := upsX_pos_of_pent_face hy1 hy3 ⟨hy5.1, by linarith⟩
  have hu_prod : (169 : ℝ) ≤ upsX x1 x2 x6 * upsX x1 x3 x5 := by
    have hlow : ∀ a b d : ℝ, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) →
        (2 ≤ d ∧ d ≤ 301 / 100) → (13 : ℝ) ≤ upsX (a * a) (b * b) (d * d) := by
      intro a b d ha hb hd
      have hid : upsX (a * a) (b * b) (d * d) = (a + b + d) * (a + b - d) * (a + d - b) * (b + d - a) := by
        unfold upsX; ring
      rw [hid]
      have h1 : (6 : ℝ) ≤ a + b + d := by linarith
      have h2 : (99 / 100 : ℝ) ≤ a + b - d := by linarith
      have h3 : (148 / 100 : ℝ) ≤ a + d - b := by linarith
      have h4 : (148 / 100 : ℝ) ≤ b + d - a := by linarith
      have h12 : (6 : ℝ) * (99 / 100) ≤ (a + b + d) * (a + b - d) := by nlinarith
      have h34 : (148 / 100 : ℝ) * (148 / 100) ≤ (a + d - b) * (b + d - a) := by nlinarith
      nlinarith
    have ha := hlow y1 y2 y6 hy1 hy2 hy6
    have hb := hlow y1 y3 y5 hy1 hy3 ⟨hy5.1, by linarith⟩
    nlinarith
  let Dq (s : ℝ) : ℝ := deltaX x1 x2 x3 s x5 x6
  let B := x1 * (-x1 + x2 + x3 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6
  let C := x2 * x5 * (x1 - x2 + x3 - x5 + x6) + x3 * x6 * (x1 + x2 - x3 + x5 - x6) -
      x1 * x3 * x5 - x1 * x2 * x6
  have hDq_eq : ∀ s : ℝ, Dq s = (-x1) * s ^ 2 + B * s + C := fun s => by
    dsimp only [Dq, B, C]; unfold deltaX; ring
  have hDq_diff : ∀ s s0 : ℝ,
      Dq s - Dq s0 = (s - s0) * (deltaX4 x1 x2 x3 s x5 x6 + x1 * (s - s0)) := fun s s0 => by
    dsimp only [Dq]; unfold deltaX deltaX4; ring
  have hD0_q : 0 < Dq (y4_0 * y4_0) := hD0
  set eps : ℝ := min (1 / 1000000 : ℝ) (Dq (y4_0 * y4_0) / 2)
  have heps_pos : 0 < eps := lt_min (by norm_num) (by linarith [hD0_q])
  have heps_le1 : eps ≤ 1 / 1000000 := min_le_left _ _
  have heps_ltD0 : eps < Dq (y4_0 * y4_0) := lt_of_le_of_lt (min_le_right _ _) (by linarith [hD0_q])
  have hfloor : ∀ t : ℝ, y4_0 < t → 0 ≤ Dq (t * t) → Dq (t * t) ≤ eps →
      c ≤ lagrangeF56 y1 y2 y3 t y5 y6 := by
    intro t ht hDt0 hDte
    have hs_lt : y4_0 * y4_0 < t * t := by nlinarith
    have hD_lt : Dq (t * t) < Dq (y4_0 * y4_0) := lt_of_le_of_lt hDte heps_ltD0
    have hdiff := hDq_diff (t * t) (y4_0 * y4_0)
    have hx1p : 0 < x1 := by dsimp only [x1]; positivity
    have hd4_neg : deltaX4 x1 x2 x3 (t * t) x5 x6 < 0 := by
      by_contra hge; push Not at hge
      have hp : 0 < (t * t - y4_0 * y4_0) * (deltaX4 x1 x2 x3 (t * t) x5 x6 + x1 * (t * t - y4_0 * y4_0)) :=
        mul_pos (by linarith) (by nlinarith)
      linarith
    have hid := four_delta_add_d4_sq_5 x1 x2 x3 (t * t) x5 x6
    have hx1_hi : x1 ≤ (63 / 25 : ℝ) ^ 2 := by dsimp only [x1]; nlinarith
    have h4xD : 4 * x1 * Dq (t * t) ≤ 1 / 10000 := by
      have : 4 * x1 * Dq (t * t) ≤ 4 * (63 / 25 : ℝ) ^ 2 * (1 / 1000000) := by nlinarith
      linarith
    have hd4_sq : (100 : ℝ) ≤ (deltaX4 x1 x2 x3 (t * t) x5 x6) ^ 2 := by
      change 4 * x1 * Dq (t * t) + _ = _ at hid
      linarith
    have hd4_ge10 : (10 : ℝ) ≤ -deltaX4 x1 x2 x3 (t * t) x5 x6 := by nlinarith
    have hsqrt_le : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 t y5 y6) ≤
        (1 / 1000 : ℝ) * (-deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6)) := by
      have h1 : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 t y5 y6) ≤ 1 / 100 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by change 4 * x1 * Dq (t * t) ≤ (1 / 100 : ℝ) ^ 2; linarith⟩
      linarith
    have hdih := dihY_ge_pi_sub_of_neg_d4_5 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := t) (y5 := y5) (y6 := y6)
      (by linarith) (by norm_num) (by norm_num) hsqrt_le
    exact le_trans hc (lagrangeF56_ge_flat_floor hy1 hy2 hy3 hdih)
  let N (u : ℝ) : ℝ := num1 e1 e2 e3 u (xrr y1 y3 y5) (xrr y1 y2 y6)
  have hN_quad : ∀ u : ℝ, N u = (-4 * e1) * u ^ 2 +
      (4 * (16 * e1 - (8 - xrr y1 y3 y5) * e2 - (8 - xrr y1 y2 y6) * e3)) * u +
      (-32 * (xrr y1 y3 y5 - xrr y1 y2 y6) * (e2 - e3)) := fun u => by
    dsimp only [N]; unfold num1; ring
  have hF_deriv : ∀ t : ℝ, 0 < deltaY y1 y2 y3 t y5 y6 →
      HasDerivAt (fun s => lagrangeF56 y1 y2 y3 s y5 y6)
        (2 * t * (y1 * y2 ^ 2 * y3 ^ 2 / 64) * N (xrr y2 y3 t) /
          (Real.sqrt (deltaY y1 y2 y3 t y5 y6) * upsX (y2 * y2) (y3 * y3) (t * t))) t := fun t hDt => by
    have hu_t : 0 < upsX (y2 * y2) (y3 * y3) (t * t) := upsX_pos_of_deltaY_pos_5 hy2p hDt hu126
    have h1 := (weightedDih_hasDerivAt_y4_5 e1 e2 e3 y1 y2 y3 t y5 y6 hy1p hy2p hy3p hDt hu_t).add_const
      (-(1 / 2 : ℝ) * (Real.pi + sol0) + (-2 / 25 : ℝ) * (2 * y1 - y2 - y3))
    have hfun : (fun s => lagrangeF56 y1 y2 y3 s y5 y6) =
        fun s => (e1 * dihY y1 y2 y3 s y5 y6 + e2 * dihY y2 y3 y1 y5 y6 s + e3 * dihY y3 y1 y2 y6 s y5) +
          (-(1 / 2 : ℝ) * (Real.pi + sol0) + (-2 / 25 : ℝ) * (2 * y1 - y2 - y3)) := by
      funext s; unfold lagrangeF56 lagrangeFGen5; rw [taum_eq_rho_dihY]; dsimp only [e1, e2, e3]; ring
    rw [hfun]; exact h1
  rcases eq_or_lt_of_le hy4 with rfl | hy4_gt
  · exact hF0
  by_cases hsmall : Dq (y4 * y4) ≤ eps
  · exact hfloor y4 hy4_gt hD hsmall
  push Not at hsmall
  have hDy4_pos : 0 < Dq (y4 * y4) := lt_trans heps_pos hsmall
  have hu_mono : ∀ a b : ℝ, 0 < a → a ≤ b → xrr y2 y3 a ≤ xrr y2 y3 b := fun a b ha hab => by
    unfold xrr
    have h23 : 0 < 2 * y2 * y3 := by positivity
    have hsq : a * a ≤ b * b := by nlinarith
    have hdiv : (y2 * y2 + y3 * y3 - b * b) / (2 * y2 * y3) ≤ (y2 * y2 + y3 * y3 - a * a) / (2 * y2 * y3) :=
      div_le_div_of_nonneg_right (by linarith) h23.le
    linarith
  have hu_strict : ∀ a b : ℝ, 0 < a → a < b → xrr y2 y3 a < xrr y2 y3 b := fun a b ha hab => by
    unfold xrr
    have h23 : 0 < 2 * y2 * y3 := by positivity
    have hsq : a * a < b * b := by nlinarith
    have hdiv : (y2 * y2 + y3 * y3 - b * b) / (2 * y2 * y3) < (y2 * y2 + y3 * y3 - a * a) / (2 * y2 * y3) :=
      div_lt_div_of_pos_right (by linarith) h23
    linarith
  by_cases hNy4 : 0 ≤ N (xrr y2 y3 y4)
  · have hD_on : ∀ t ∈ Set.Icc y4_0 y4, 0 < deltaY y1 y2 y3 t y5 y6 := fun t ht => by
      change 0 < Dq (t * t)
      rw [hDq_eq (t * t)]
      exact quad_concave_gt_of_endpoints5 (u := y4_0 * y4_0) (v := y4 * y4) (t := t * t)
        (by dsimp only [x1]; nlinarith) (by nlinarith [ht.1, hy4_0.1]) (by nlinarith [ht.1, ht.2, hy4_0.1])
        (by rw [← hDq_eq]; exact hD0_q) (by rw [← hDq_eq]; exact hDy4_pos)
    have hN_on : ∀ t ∈ Set.Icc y4_0 y4, 0 ≤ N (xrr y2 y3 t) := fun t ht => by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hNy4
      · have h1 := hu_mono y4_0 t (by linarith) ht.1
        have h2 := hu_mono t y4 (by linarith [ht.1]) ht.2
        have hpos_eps : ∀ δ > 0, -δ < N (xrr y2 y3 t) := fun δ hδ => by
          rw [hN_quad]
          exact quad_concave_gt_of_endpoints5 (by linarith) h1 h2
            (by rw [← hN_quad]; linarith [hnum0]) (by rw [← hN_quad]; linarith)
        by_contra hneg; push Not at hneg
        linarith [hpos_eps (-N (xrr y2 y3 t) / 2) (by linarith)]
    have hmono : MonotoneOn (fun s => lagrangeF56 y1 y2 y3 s y5 y6) (Set.Icc y4_0 y4) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc y4_0 y4)
      · exact fun t ht => (hF_deriv t (hD_on t ht)).continuousAt.continuousWithinAt
      · exact fun t ht => (hF_deriv t (hD_on t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have htc := interior_subset ht
        rw [(hF_deriv t (hD_on t htc)).deriv]
        have htpos : 0 < t := by linarith [htc.1]
        have hsq : 0 < Real.sqrt (deltaY y1 y2 y3 t y5 y6) := Real.sqrt_pos.mpr (hD_on t htc)
        have hu' : 0 < upsX (y2 * y2) (y3 * y3) (t * t) := upsX_pos_of_deltaY_pos_5 hy2p (hD_on t htc) hu126
        have hN' : 0 ≤ N (xrr y2 y3 t) := hN_on t htc
        positivity
    exact le_trans hF0 (hmono ⟨le_rfl, hy4_gt.le⟩ ⟨hy4_gt.le, le_rfl⟩ hy4_gt.le)
  · push Not at hNy4
    have hu_y4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) := upsX_pos_of_deltaY_pos_5 hy2p hDy4_pos hu126
    have hy4_lt_sum : y4 < y2 + y3 := by
      have hid : upsX (y2 * y2) (y3 * y3) (y4 * y4) =
          (y2 + y3 + y4) * (y2 + y3 - y4) * (y2 + y4 - y3) * (y3 + y4 - y2) := by
        unfold upsX; ring
      rw [hid] at hu_y4
      have h1 : 0 < y2 + y3 + y4 := by linarith
      have h3 : 0 < y2 + y4 - y3 := by linarith
      have h4 : 0 < y3 + y4 - y2 := by linarith
      have h134 : 0 < (y2 + y3 + y4) * (y2 + y4 - y3) * (y3 + y4 - y2) := by positivity
      by_contra hge; push Not at hge
      have hle0 : (y2 + y3 + y4) * (y2 + y3 - y4) * (y2 + y4 - y3) * (y3 + y4 - y2) ≤ 0 := by nlinarith
      linarith
    have hD_end : Dq ((y2 + y3) * (y2 + y3)) ≤ 0 := by
      have hid := four_delta_add_d4_sq_5 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) ((y2 + y3) * (y2 + y3))
      have hD' : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) ((y2 + y3) * (y2 + y3)) =
          Dq ((y2 + y3) * (y2 + y3)) := g4d_deltaX_p231564 _ _ _ _ _ _
      have hu0 : upsX (y2 * y2) (y3 * y3) ((y2 + y3) * (y2 + y3)) = 0 := by unfold upsX; ring
      rw [hD', hu0, zero_mul] at hid
      have hy2sq : 0 < y2 * y2 := mul_pos hy2p hy2p
      nlinarith [sq_nonneg (deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) ((y2 + y3) * (y2 + y3)))]
    have hcont : ContinuousOn (fun t : ℝ => Dq (t * t)) (Set.Icc y4 (y2 + y3)) := by
      have : (fun t : ℝ => Dq (t * t)) = fun t => (-x1) * (t * t) ^ 2 + B * (t * t) + C := funext fun t => hDq_eq (t * t)
      rw [this]; fun_prop
    have hivt := intermediate_value_Icc' hy4_lt_sum.le hcont
    have heps_mem : eps ∈ Set.Icc (Dq ((y2 + y3) * (y2 + y3))) (Dq (y4 * y4)) :=
      ⟨by linarith, hsmall.le⟩
    obtain ⟨t_near, ht_mem, ht_eq⟩ := hivt heps_mem
    dsimp only at ht_eq
    have ht_gt_y4 : y4 < t_near := by
      rcases eq_or_lt_of_le ht_mem.1 with rfl | hlt
      · linarith
      · exact hlt
    have hD_on : ∀ t ∈ Set.Icc y4 t_near, 0 < deltaY y1 y2 y3 t y5 y6 := fun t ht => by
      change 0 < Dq (t * t)
      rw [hDq_eq (t * t)]
      exact quad_concave_gt_of_endpoints5 (u := y4 * y4) (v := t_near * t_near) (t := t * t)
        (by dsimp only [x1]; nlinarith) (by nlinarith [ht.1, hy4_0.1, hy4_gt]) (by nlinarith [ht.1, ht.2, hy4_0.1, hy4_gt])
        (by rw [← hDq_eq]; exact hDy4_pos) (by rw [← hDq_eq, ht_eq]; exact heps_pos)
    have hN_on : ∀ t ∈ Set.Icc y4 t_near, N (xrr y2 y3 t) ≤ 0 := fun t ht => by
      by_contra hpos; push Not at hpos
      have hu1 := hu_strict y4_0 y4 (by linarith) hy4_gt
      have hu2 := hu_mono y4 t (by linarith) ht.1
      have hbad : 0 < N (xrr y2 y3 y4) := by
        rw [hN_quad]
        exact quad_concave_gt_of_endpoints5 (by linarith) hu1.le hu2
          (by rw [← hN_quad]; exact hnum0) (by rw [← hN_quad]; exact hpos)
      linarith
    have hanti : AntitoneOn (fun s => lagrangeF56 y1 y2 y3 s y5 y6) (Set.Icc y4 t_near) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc y4 t_near)
      · exact fun t ht => (hF_deriv t (hD_on t ht)).continuousAt.continuousWithinAt
      · exact fun t ht => (hF_deriv t (hD_on t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have htc := interior_subset ht
        rw [(hF_deriv t (hD_on t htc)).deriv]
        have htpos : 0 < t := by linarith [htc.1]
        have hsq : 0 < Real.sqrt (deltaY y1 y2 y3 t y5 y6) := Real.sqrt_pos.mpr (hD_on t htc)
        have hu' : 0 < upsX (y2 * y2) (y3 * y3) (t * t) := upsX_pos_of_deltaY_pos_5 hy2p (hD_on t htc) hu126
        have hN' : N (xrr y2 y3 t) ≤ 0 := hN_on t htc
        have hnum_le : 2 * t * (y1 * y2 ^ 2 * y3 ^ 2 / 64) * N (xrr y2 y3 t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hN'
        exact div_nonpos_of_nonpos_of_nonneg hnum_le (by positivity)
    have hdec : lagrangeF56 y1 y2 y3 t_near y5 y6 ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 :=
      hanti ⟨le_rfl, ht_gt_y4.le⟩ ⟨ht_gt_y4.le, le_rfl⟩ ht_gt_y4.le
    exact le_trans (hfloor t_near (lt_trans hy4_gt ht_gt_y4) (by rw [ht_eq]; exact heps_pos.le) ht_eq.le) hdec

/-! ## 3. Unified 1D Ear Quasiconcavity (`taum(y1, y2, y3, d, 2, 2) + b * (d - 3.01)`) & Flat Floor -/

private theorem xrr_eq_4div56 {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    xrr a b c = 4 * (c * c - (a - b) * (a - b)) / (a * b) := by
  unfold xrr; field_simp [ha, hb]; ring

private theorem ear56_hu_lt16 {y2 y3 t : ℝ}
    (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hu : 0 < upsX (y2 * y2) (y3 * y3) (t * t)) : xrr y2 y3 t < 16 := by
  have hy2_ne : y2 ≠ 0 := by linarith
  have hy3_ne : y3 ≠ 0 := by linarith
  have hid : upsX (y2 * y2) (y3 * y3) (t * t) =
      (y2 * y2 * (y3 * y3) / 16) * xrr y2 y3 t * (16 - xrr y2 y3 t) := by
    unfold upsX xrr; field_simp [hy2_ne, hy3_ne]; ring
  have hupos : 0 < xrr y2 y3 t := by
    rw [xrr_eq_4div56 hy2_ne hy3_ne]; have h23 : 0 < y2 * y3 := by nlinarith
    have hfac : upsX (y2 * y2) (y3 * y3) (t * t) =
        ((y2 + y3) * (y2 + y3) - t * t) * (t * t - (y2 - y3) * (y2 - y3)) := by unfold upsX; ring
    have hsq : 0 < t * t - (y2 - y3) * (y2 - y3) := by
      rw [hfac] at hu; by_contra hle; push Not at hle
      have hsum : 0 ≤ (y2 + y3) * (y2 + y3) - t * t := by nlinarith
      nlinarith
    exact div_pos (by linarith) h23
  rw [hid] at hu
  have hpre : 0 < y2 * y2 * (y3 * y3) / 16 * xrr y2 y3 t := by
    have : 0 < y2 * y2 * (y3 * y3) := mul_pos (by nlinarith) (by nlinarith)
    nlinarith
  by_contra hge; push Not at hge
  have : y2 * y2 * (y3 * y3) / 16 * xrr y2 y3 t * (16 - xrr y2 y3 t) ≤ 0 := by nlinarith
  linarith

/-- Auxiliary decreasing factor `H(u)` in `d/dt [taum(y1, y2, y3, t, 2, 2)]`. -/
noncomputable def ear56Hfun (y1 y2 y3 u : ℝ) : ℝ :=
  let v := xrr y1 y3 2
  let w := xrr y1 y2 2
  let A := (8 - v) * rho y2 + (8 - w) * rho y3
  let B := 8 * (v - w) * (rho y2 - rho y3)
  rho y1 - (A * u + B) / (u * (16 - u))

theorem ear56_hh_anti {y1 y2 y3 u1 u2 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hu1 : (57 / 10 : ℝ) ≤ u1) (h12 : u1 ≤ u2) (hu2 : u2 < 16) :
    ear56Hfun y1 y2 y3 u2 ≤ ear56Hfun y1 y2 y3 u1 := by
  have hc1_hi : const1 ≤ (176 / 1000 : ℝ) := by
    have h := mem_qConst1.2; simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h
    norm_num [qConst1, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h; linarith
  have hy1_ne : y1 ≠ 0 := by linarith
  have hy2_ne : y2 ≠ 0 := by linarith
  have hy3_ne : y3 ≠ 0 := by linarith
  let v := xrr y1 y3 2; let w := xrr y1 y2 2
  let A := (8 - v) * rho y2 + (8 - w) * rho y3
  let B := 8 * (v - w) * (rho y2 - rho y3)
  have hv_b : (251 / 100 : ℝ) ≤ v ∧ v ≤ 4 := by
    dsimp only [v]; rw [xrr_eq_4div56 hy1_ne hy3_ne]
    have h13 : 0 < y1 * y3 := by nlinarith
    exact ⟨(le_div_iff₀ h13).mpr (by nlinarith), (div_le_iff₀ h13).mpr (by nlinarith)⟩
  have hw_b : (251 / 100 : ℝ) ≤ w ∧ w ≤ 4 := by
    dsimp only [w]; rw [xrr_eq_4div56 hy1_ne hy2_ne]
    have h12' : 0 < y1 * y2 := by nlinarith
    exact ⟨(le_div_iff₀ h12').mpr (by nlinarith), (div_le_iff₀ h12').mpr (by nlinarith)⟩
  have hr2_b : 1 ≤ rho y2 ∧ rho y2 ≤ (1185 / 1000 : ℝ) := by rw [rho_eq]; constructor <;> nlinarith [const1_pos]
  have hr3_b : 1 ≤ rho y3 ∧ rho y3 ≤ (1185 / 1000 : ℝ) := by rw [rho_eq]; constructor <;> nlinarith [const1_pos]
  have hA_ge : (8 : ℝ) ≤ A := by dsimp only [A]; nlinarith
  have hB_abs : -(23 / 10 : ℝ) ≤ B ∧ B ≤ (23 / 10 : ℝ) := by
    dsimp only [B]
    have h1' : -(15 / 10 : ℝ) ≤ v - w ∧ v - w ≤ 15 / 10 := by constructor <;> linarith
    have h2' : -(185 / 1000 : ℝ) ≤ rho y2 - rho y3 ∧ rho y2 - rho y3 ≤ 185 / 1000 := by constructor <;> linarith
    constructor <;> nlinarith
  have hne1a : u1 ≠ 0 := by linarith
  have hne1b : 16 - u1 ≠ 0 := by linarith
  have hne2a : u2 ≠ 0 := by linarith
  have hne2b : 16 - u2 ≠ 0 := by linarith
  have hdiff : ear56Hfun y1 y2 y3 u1 - ear56Hfun y1 y2 y3 u2 =
      (u2 - u1) * (A * u1 * u2 + B * (u1 + u2 - 16)) / (u1 * (16 - u1) * (u2 * (16 - u2))) := by
    unfold ear56Hfun; dsimp only [v, w, A, B]; field_simp [hne1a, hne1b, hne2a, hne2b]; ring
  have hnum_pos : 0 < A * u1 * u2 + B * (u1 + u2 - 16) := by
    have h1a : (8 : ℝ) * (57 / 10) ≤ A * u1 := by nlinarith
    have h1' : (8 : ℝ) * (57 / 10) * (57 / 10) ≤ A * u1 * u2 := by nlinarith
    have h2' : -(16 : ℝ) ≤ u1 + u2 - 16 ∧ u1 + u2 - 16 ≤ 16 := by constructor <;> linarith
    nlinarith
  have hden_pos : 0 < u1 * (16 - u1) * (u2 * (16 - u2)) := by
    have p1 : 0 < u1 * (16 - u1) := by nlinarith
    have p2 : 0 < u2 * (16 - u2) := by nlinarith
    positivity
  have hge0 : 0 ≤ ear56Hfun y1 y2 y3 u1 - ear56Hfun y1 y2 y3 u2 := by
    rw [hdiff]; exact div_nonneg (mul_nonneg (by linarith) hnum_pos.le) hden_pos.le
  linarith

/-- On ANY ear `(y1, y2, y3, t, 2, 2)` with `t ≥ 3.01`, `deltaX4 < 0` (so `deltaY` is strictly decreasing in `t`). -/
theorem ear56_deltaX4_neg {y1 y2 y3 t : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (ht : 301 / 100 ≤ t) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (2 * 2) (2 * 2) < 0 := by
  unfold deltaX4
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x4 := t * t
  have hx1a : (4 : ℝ) ≤ x1 := by nlinarith
  have hx1b : x1 ≤ 63504 / 10000 := by nlinarith
  have hx2a : (4 : ℝ) ≤ x2 := by nlinarith
  have hx2b : x2 ≤ 63504 / 10000 := by nlinarith
  have hx3a : (4 : ℝ) ≤ x3 := by nlinarith
  have hx3b : x3 ≤ 63504 / 10000 := by nlinarith
  have hx4a : (90601 / 10000 : ℝ) ≤ x4 := by nlinarith
  have hstep1 : -x2 * x3 - x1 * x4 + x2 * (2 * 2) + x3 * (2 * 2) - 2 * 2 * (2 * 2) +
      x1 * (-x1 + x2 + x3 - x4 + 2 * 2 + 2 * 2) ≤
      -x2 * x3 + 4 * x2 + 4 * x3 - 16 + x1 * (-x1 + x2 + x3 - 101202 / 10000) := by
    nlinarith only [hx1a, hx4a]
  have hstep2 : -x2 * x3 + (x1 + 4) * (x2 + x3) ≤ -(63504 / 10000) * (63504 / 10000) +
      (x1 + 4) * (63504 / 10000 + 63504 / 10000) := by
    have ha := mul_nonneg (show 0 ≤ x1 + 4 - x3 by linarith) (show 0 ≤ 63504 / 10000 - x2 by linarith)
    have hb := mul_nonneg (show 0 ≤ x1 + 4 - 63504 / 10000 by linarith) (show 0 ≤ 63504 / 10000 - x3 by linarith)
    nlinarith only [ha, hb]
  have hsq : 0 ≤ (x1 - 4) ^ 2 := sq_nonneg _
  nlinarith only [hstep1, hstep2, hsq, hx1a, hx1b]

theorem ear56_deltaY_strictAnti {y1 y2 y3 a b : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (ha : 301 / 100 ≤ a) (hab : a < b) :
    deltaY y1 y2 y3 b 2 2 < deltaY y1 y2 y3 a 2 2 := by
  have hdiff : deltaY y1 y2 y3 b 2 2 - deltaY y1 y2 y3 a 2 2 =
      (b * b - a * a) * (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (a * a) (2 * 2) (2 * 2) -
        y1 * y1 * (b * b - a * a)) := by
    unfold deltaY deltaX deltaX4; ring
  have hd4 := ear56_deltaX4_neg h1 h2 h3 ha
  have hba : 0 < b * b - a * a := by nlinarith
  have hy12 : 0 < y1 * y1 := by nlinarith
  nlinarith [mul_neg_of_pos_of_neg hba (show deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (a * a) (2 * 2) (2 * 2) - y1 * y1 * (b * b - a * a) < 0 by nlinarith)]

/-- Exact derivative of `s ↦ taum y1 y2 y3 s 2 2 + b_d * s` on `deltaY > 0`. -/
theorem ear56_lin_hasDerivAt {y1 y2 y3 b_d t : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (ht : 301 / 100 ≤ t) (hDt : 0 < deltaY y1 y2 y3 t 2 2) :
    HasDerivAt (fun s => taum y1 y2 y3 s 2 2 + b_d * s)
      (b_d + 2 * y1 * (t / Real.sqrt (deltaY y1 y2 y3 t 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 t)) t := by
  have hy2_ne : y2 ≠ 0 := by linarith
  have hy3_ne : y3 ≠ 0 := by linarith
  have hu126 : 0 < upsX (y1 * y1) (y2 * y2) (2 * 2) := upsX_pos_of_pent_face h1 h2 ⟨le_rfl, by norm_num⟩
  have hu_t : 0 < upsX (y2 * y2) (y3 * y3) (t * t) := upsX_pos_of_deltaY_pos_5 (by linarith) hDt hu126
  have hd_tau := (weightedDih_hasDerivAt_y4_5 (rho y1) (rho y2) (rho y3) y1 y2 y3 t 2 2
    (by linarith) (by linarith) (by linarith) hDt hu_t).sub_const (Real.pi + sol0)
  have htau_fun : (fun s => taum y1 y2 y3 s 2 2) =
      fun s => (rho y1 * dihY y1 y2 y3 s 2 2 + rho y2 * dihY y2 y3 y1 2 2 s +
        rho y3 * dihY y3 y1 y2 2 s 2) - (Real.pi + sol0) :=
    funext fun s => taum_eq_rho_dihY y1 y2 y3 s 2 2
  rw [← htau_fun] at hd_tau
  have hlin : HasDerivAt (fun s : ℝ => b_d * s) b_d t := by
    simpa using (hasDerivAt_id t).const_mul b_d
  refine (hd_tau.add hlin).congr_deriv ?_
  set u := xrr y2 y3 t
  have hu_ge : (57 / 10 : ℝ) ≤ u := by
    dsimp only [u]; rw [xrr_eq_4div56 hy2_ne hy3_ne]; have h23 : 0 < y2 * y3 := by nlinarith
    rw [le_div_iff₀ h23]; nlinarith
  have hu_pos : 0 < u := by linarith
  have hu_lt : u < 16 := ear56_hu_lt16 h2 h3 hu_t
  have hne_u0 : u ≠ 0 := ne_of_gt hu_pos
  have hne_16u : 16 - u ≠ 0 := by linarith
  have hne_D : Real.sqrt (deltaY y1 y2 y3 t 2 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hDt)
  have hups_eq : upsX (y2 * y2) (y3 * y3) (t * t) = (y2 ^ 2 * y3 ^ 2 / 16) * (u * (16 - u)) := by
    dsimp only [u]; unfold upsX xrr; field_simp [hy2_ne, hy3_ne]; ring
  have hnum_eq : num1 (rho y1) (rho y2) (rho y3) u (xrr y1 y3 2) (xrr y1 y2 2) =
      4 * (rho y1 * (u * (16 - u)) -
        (((8 - xrr y1 y3 2) * rho y2 + (8 - xrr y1 y2 2) * rho y3) * u +
          8 * (xrr y1 y3 2 - xrr y1 y2 2) * (rho y2 - rho y3))) := by
    unfold num1; ring
  rw [hups_eq, hnum_eq]; unfold ear56Hfun; dsimp only
  field_simp [hne_u0, hne_16u, hne_D, hy2_ne, hy3_ne]; ring

/-- **Unified 1D Ear Quasiconcavity Theorem (strict interior `[d_lo, d_hi]`)**:
For ANY `b_d ≥ 0` and ANY `3.01 ≤ d_lo ≤ d ≤ d_hi` with `0 < deltaY(d_hi)` (so `deltaY > 0` on `[d_lo, d_hi]`),
`min (f d_lo) (f d_hi) ≤ f d` where `f s := taum y1 y2 y3 s 2 2 + b_d * s`! -/
theorem taum_ear_quasiconcave_Icc {y1 y2 y3 b_d d_lo d_hi d : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb : 0 ≤ b_d) (hlo : 301 / 100 ≤ d_lo) (hd1 : d_lo ≤ d) (hd2 : d ≤ d_hi)
    (hDhi : 0 < deltaY y1 y2 y3 d_hi 2 2) :
    min (taum y1 y2 y3 d_lo 2 2 + b_d * d_lo) (taum y1 y2 y3 d_hi 2 2 + b_d * d_hi) ≤
      taum y1 y2 y3 d 2 2 + b_d * d := by
  let f : ℝ → ℝ := fun s => taum y1 y2 y3 s 2 2 + b_d * s
  let f' : ℝ → ℝ := fun s => b_d + 2 * y1 * (s / Real.sqrt (deltaY y1 y2 y3 s 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 s)
  have hD_on : ∀ s ∈ Set.Icc d_lo d_hi, 0 < deltaY y1 y2 y3 s 2 2 := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact hDhi
    · exact lt_trans hDhi (ear56_deltaY_strictAnti h1 h2 h3 (by linarith [hs.1]) hlt)
  have hderiv_on : ∀ s ∈ Set.Icc d_lo d_hi, HasDerivAt f (f' s) s := fun s hs =>
    ear56_lin_hasDerivAt h1 h2 h3 (by linarith [hs.1]) (hD_on s hs)
  have hu_le : ∀ a b : ℝ, d_lo ≤ a → a ≤ b → b ≤ d_hi → xrr y2 y3 a ≤ xrr y2 y3 b := fun a b ha hab _ => by
    unfold xrr; have h23 : 0 < 2 * y2 * y3 := by nlinarith
    have hsq : a * a ≤ b * b := by nlinarith
    have := div_le_div_of_nonneg_right (show y2 * y2 + y3 * y3 - b * b ≤ y2 * y2 + y3 * y3 - a * a by linarith) h23.le
    linarith
  have hu_ge57 : ∀ s : ℝ, 301 / 100 ≤ s → (57 / 10 : ℝ) ≤ xrr y2 y3 s := fun s hs => by
    rw [xrr_eq_4div56 (by linarith) (by linarith)]
    rw [le_div_iff₀ (show 0 < y2 * y3 by nlinarith)]; nlinarith
  have hf'_sign : ∀ s t : ℝ, s ∈ Set.Icc d_lo d_hi → t ∈ Set.Icc d_lo d_hi → s ≤ t → f' s ≤ 0 → f' t ≤ 0 := by
    intro s t hs ht hst hfs
    have hDs : 0 < deltaY y1 y2 y3 s 2 2 := hD_on s hs
    have hDt : 0 < deltaY y1 y2 y3 t 2 2 := hD_on t ht
    have hDt_le : deltaY y1 y2 y3 t 2 2 ≤ deltaY y1 y2 y3 s 2 2 := by
      rcases eq_or_lt_of_le hst with rfl | hlt
      · exact le_rfl
      · exact (ear56_deltaY_strictAnti h1 h2 h3 (by linarith [hs.1]) hlt).le
    have hsq_le : Real.sqrt (deltaY y1 y2 y3 t 2 2) ≤ Real.sqrt (deltaY y1 y2 y3 s 2 2) :=
      Real.sqrt_le_sqrt hDt_le
    have hrat_le : s / Real.sqrt (deltaY y1 y2 y3 s 2 2) ≤ t / Real.sqrt (deltaY y1 y2 y3 t 2 2) := by
      have hsq_s : 0 < Real.sqrt (deltaY y1 y2 y3 s 2 2) := Real.sqrt_pos.mpr hDs
      have hsq_t : 0 < Real.sqrt (deltaY y1 y2 y3 t 2 2) := Real.sqrt_pos.mpr hDt
      rw [div_le_div_iff₀ hsq_s hsq_t]
      have hs0 : 0 < s := by linarith [hs.1]
      nlinarith
    have hu126 : 0 < upsX (y1 * y1) (y2 * y2) (2 * 2) := upsX_pos_of_pent_face h1 h2 ⟨le_rfl, by norm_num⟩
    have hu_t : 0 < upsX (y2 * y2) (y3 * y3) (t * t) := upsX_pos_of_deltaY_pos_5 (by linarith) hDt hu126
    have hH_le : ear56Hfun y1 y2 y3 (xrr y2 y3 t) ≤ ear56Hfun y1 y2 y3 (xrr y2 y3 s) :=
      ear56_hh_anti h1 h2 h3 (hu_ge57 s (by linarith [hs.1])) (hu_le s t hs.1 hst ht.2) (ear56_hu_lt16 h2 h3 hu_t)
    have hHs_nonpos : ear56Hfun y1 y2 y3 (xrr y2 y3 s) ≤ 0 := by
      have hfac_pos : 0 < 2 * y1 * (s / Real.sqrt (deltaY y1 y2 y3 s 2 2)) :=
        mul_pos (by linarith) (div_pos (by linarith [hs.1]) (Real.sqrt_pos.mpr hDs))
      dsimp only [f'] at hfs; nlinarith
    have hHt_nonpos : ear56Hfun y1 y2 y3 (xrr y2 y3 t) ≤ 0 := le_trans hH_le hHs_nonpos
    dsimp only [f'] at hfs ⊢
    have hy1p : 0 < 2 * y1 := by linarith
    have hm1 : 2 * y1 * (t / Real.sqrt (deltaY y1 y2 y3 t 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 t) ≤
        2 * y1 * (s / Real.sqrt (deltaY y1 y2 y3 s 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 s) := by
      have h1' : (t / Real.sqrt (deltaY y1 y2 y3 t 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 t) ≤
          (s / Real.sqrt (deltaY y1 y2 y3 s 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 s) := by
        have hs0 : 0 ≤ s / Real.sqrt (deltaY y1 y2 y3 s 2 2) :=
          (div_pos (by linarith [hs.1]) (Real.sqrt_pos.mpr hDs)).le
        nlinarith
      nlinarith
    linarith
  by_cases hfd : 0 ≤ f' d
  · have hmono : MonotoneOn f (Set.Icc d_lo d) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc d_lo d)
      · exact fun s hs => (hderiv_on s ⟨hs.1, le_trans hs.2 hd2⟩).continuousAt.continuousWithinAt
      · exact fun s hs => (hderiv_on s ⟨(interior_subset hs).1, le_trans (interior_subset hs).2 hd2⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsc := interior_subset hs
        rw [(hderiv_on s ⟨hsc.1, le_trans hsc.2 hd2⟩).deriv]
        by_contra hneg; push Not at hneg
        have := hf'_sign s d ⟨hsc.1, le_trans hsc.2 hd2⟩ ⟨hd1, hd2⟩ hsc.2 hneg.le
        rcases eq_or_lt_of_le hfd with h0 | hpos
        · have hDs := hD_on s ⟨hsc.1, le_trans hsc.2 hd2⟩
          have hDd := hD_on d ⟨hd1, hd2⟩
          have hlt : s < d := (Set.mem_Ioo.mp (by rwa [interior_Icc] at hs)).2
          have hDt_lt : deltaY y1 y2 y3 d 2 2 < deltaY y1 y2 y3 s 2 2 :=
            ear56_deltaY_strictAnti h1 h2 h3 (by linarith [hsc.1]) hlt
          have hsq_lt : Real.sqrt (deltaY y1 y2 y3 d 2 2) < Real.sqrt (deltaY y1 y2 y3 s 2 2) :=
            Real.sqrt_lt_sqrt hDd.le hDt_lt
          have hrat_lt : s / Real.sqrt (deltaY y1 y2 y3 s 2 2) < d / Real.sqrt (deltaY y1 y2 y3 d 2 2) := by
            have hsq_s := Real.sqrt_pos.mpr hDs; have hsq_d := Real.sqrt_pos.mpr hDd
            rw [div_lt_div_iff₀ hsq_s hsq_d]; nlinarith [hsc.1]
          have hu126 : 0 < upsX (y1 * y1) (y2 * y2) (2 * 2) := upsX_pos_of_pent_face h1 h2 ⟨le_rfl, by norm_num⟩
          have hu_d : 0 < upsX (y2 * y2) (y3 * y3) (d * d) := upsX_pos_of_deltaY_pos_5 (by linarith) hDd hu126
          have hH_le := ear56_hh_anti h1 h2 h3 (hu_ge57 s (by linarith [hsc.1])) (hu_le s d hsc.1 hlt.le hd2) (ear56_hu_lt16 h2 h3 hu_d)
          have hHs_neg : ear56Hfun y1 y2 y3 (xrr y2 y3 s) < 0 := by
            have hfac_pos : 0 < 2 * y1 * (s / Real.sqrt (deltaY y1 y2 y3 s 2 2)) :=
              mul_pos (by linarith) (div_pos (by linarith [hsc.1]) (Real.sqrt_pos.mpr hDs))
            dsimp only [f'] at hneg; nlinarith
          dsimp only [f'] at hneg h0
          have : 2 * y1 * (d / Real.sqrt (deltaY y1 y2 y3 d 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 d) <
              2 * y1 * (s / Real.sqrt (deltaY y1 y2 y3 s 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 s) := by
            have hstep : (d / Real.sqrt (deltaY y1 y2 y3 d 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 d) <
                (s / Real.sqrt (deltaY y1 y2 y3 s 2 2)) * ear56Hfun y1 y2 y3 (xrr y2 y3 s) := by
              have hs0 : 0 < s / Real.sqrt (deltaY y1 y2 y3 s 2 2) :=
                div_pos (by linarith [hsc.1]) (Real.sqrt_pos.mpr hDs)
              nlinarith
            nlinarith
          linarith
        · linarith
    exact le_trans (min_le_left _ _) (hmono ⟨le_rfl, hd1⟩ ⟨hd1, le_rfl⟩ hd1)
  · push Not at hfd
    have hanti : AntitoneOn f (Set.Icc d d_hi) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc d d_hi)
      · exact fun s hs => (hderiv_on s ⟨le_trans hd1 hs.1, hs.2⟩).continuousAt.continuousWithinAt
      · exact fun s hs => (hderiv_on s ⟨le_trans hd1 (interior_subset hs).1, (interior_subset hs).2⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsc := interior_subset hs
        rw [(hderiv_on s ⟨le_trans hd1 hsc.1, hsc.2⟩).deriv]
        exact hf'_sign d s ⟨hd1, hd2⟩ ⟨le_trans hd1 hsc.1, hsc.2⟩ hsc.1 hfd.le
    exact le_trans (min_le_right _ _) (hanti ⟨le_rfl, hd2⟩ ⟨hd2, le_rfl⟩ hd2)

private lemma ear56_deltaY_sum_nonpos {y1 y2 y3 : ℝ} (h2 : 2 ≤ y2) :
    deltaY y1 y2 y3 (y2 + y3) 2 2 ≤ 0 := by
  have hid : 4 * (y2 * y2) * deltaY y1 y2 y3 (y2 + y3) 2 2 =
      -(deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) 4 4 ((y2 + y3) * (y2 + y3))) ^ 2 := by
    unfold deltaY deltaX deltaX4; ring
  have hpos : 0 < 4 * (y2 * y2) := by nlinarith
  have hsq : 0 ≤ (deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) 4 4 ((y2 + y3) * (y2 + y3))) ^ 2 := sq_nonneg _
  nlinarith

theorem atn2_eq_arctan {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  split_ifs with hb hb2 hb3
  · rfl
  · have hBA : 0 < B / A := div_pos hb2 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_pos hBA]; ring
  · have hBA : B / A < 0 := div_neg_of_neg_of_pos hb3 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_neg hBA]; ring
  · have hB : B = 0 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb3)
    have hle : A ≤ |B| := le_of_not_gt hb
    rw [hB, abs_zero] at hle; linarith

private lemma dihY_pos_of_deltaY_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hD : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    0 < dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf deltaY at *
  have hx : 0 < Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [atn2_eq_arctan hx]
  linarith [Real.neg_pi_div_two_lt_arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) /
    Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)))]

private lemma sol0_le_5513 : sol0 ≤ (5513 / 10000 : ℝ) := by
  have h2 := mem_qSol0.2
  simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h2
  norm_num [qSol0, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2
  linarith

/-- **Unified 1D Ear Quasiconcavity Up to the Flat Boundary (`deltaY = 0`)**:
For ANY `b_d ≥ 0`, `3.01 ≤ d_lo ≤ d` with `0 < deltaY(d)`, and ANY lower bound `d_lb ≥ 3.01`
with `0 ≤ deltaY(d_lb)` (so `d_lb ≤ d_max`), if `B ≤ taum(d_lo) + b_d * d_lo` and
`B ≤ (5513 / 5200) * (y1 - 63 / 25) + b_d * d_lb`, then `B ≤ taum(d) + b_d * d`! -/
theorem taum_ear_quasiconcave_to_flat {y1 y2 y3 b_d d_lo d d_lb B : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb : 0 ≤ b_d) (hlo : 301 / 100 ≤ d_lo) (hd1 : d_lo ≤ d)
    (hD : 0 < deltaY y1 y2 y3 d 2 2)
    (_hlb : 301 / 100 ≤ d_lb) (hDlb : 0 ≤ deltaY y1 y2 y3 d_lb 2 2)
    (hB_lo : B ≤ taum y1 y2 y3 d_lo 2 2 + b_d * d_lo)
    (hB_flat : B ≤ (5513 / 5200 : ℝ) * (y1 - 63 / 25) + b_d * d_lb) :
    B ≤ taum y1 y2 y3 d 2 2 + b_d * d := by
  have hD_sum : deltaY y1 y2 y3 (y2 + y3) 2 2 ≤ 0 := ear56_deltaY_sum_nonpos h2.1
  have hd_lt_sum : d < y2 + y3 := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hD_sum; linarith
    · have := ear56_deltaY_strictAnti h1 h2 h3 (by linarith) hlt; linarith
  have hcontD : Continuous (fun s : ℝ => deltaY y1 y2 y3 s 2 2) := by
    unfold deltaY deltaX; fun_prop
  obtain ⟨d_max, hd_max_mem, hD_max⟩ :=
    intermediate_value_Icc' hd_lt_sum.le hcontD.continuousOn ⟨hD_sum, hD.le⟩
  have hd_lt_max : d < d_max := lt_of_le_of_ne hd_max_mem.1 (fun h => by rw [← h] at hD_max; linarith)
  have hlb_le_max : d_lb ≤ d_max := by
    by_contra hgt; push Not at hgt
    have := ear56_deltaY_strictAnti h1 h2 h3 (by linarith) hgt; linarith
  have hc1_hi : const1 ≤ (176 / 1000 : ℝ) := by
    have h := mem_qConst1.2; simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h
    norm_num [qConst1, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h; linarith
  have hrho1_le : rho y1 ≤ (6 / 5 : ℝ) := by rw [rho_eq]; nlinarith [const1_pos]
  have hrho2_ge : 0 ≤ rho y2 := by rw [rho_eq]; nlinarith [const1_pos]
  have hrho3_ge : 0 ≤ rho y3 := by rw [rho_eq]; nlinarith [const1_pos]
  have hflat_id : (5513 / 5200 : ℝ) * (y1 - 63 / 25) ≤ rho y1 * Real.pi - (Real.pi + sol0) := by
    have hsol := sol0_le_5513
    have hpi : Real.pi * const1 = sol0 := pi_mul_const1
    have hrew : rho y1 * Real.pi - (Real.pi + sol0) = (25 / 13 : ℝ) * sol0 * (y1 - 63 / 25) := by
      rw [rho_eq]
      calc (1 + (25 / 13 : ℝ) * const1 * (y1 - 2)) * Real.pi - (Real.pi + sol0)
          = (25 / 13 : ℝ) * (y1 - 2) * (Real.pi * const1) - sol0 := by ring
        _ = (25 / 13 : ℝ) * (y1 - 2) * sol0 - sol0 := by rw [hpi]
        _ = (25 / 13 : ℝ) * sol0 * (y1 - 63 / 25) := by ring
    rw [hrew]; nlinarith
  apply le_of_forall_pos_le_add
  intro eps heps
  set eps1 : ℝ := eps / 4
  have heps1 : 0 < eps1 := by positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)) (eps1 / 2) (by positivity)
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set dD : ℝ := (5 / M') ^ 2 / (4 * (63 / 25 : ℝ) ^ 2 + 1)
  have hdD_pos : 0 < dD := by positivity
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hcontD.continuousAt (x := d_max)) dD hdD_pos
  set s : ℝ := max ((d + d_max) / 2) (d_max - min (η / 2) (eps1 / (b_d + 1)))
  have hs_gt : d < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs_lt : s < d_max := by
    apply max_lt (by linarith)
    have hmin : 0 < min (η / 2) (eps1 / (b_d + 1)) := lt_min (by positivity) (by positivity)
    linarith
  have hDs : 0 < deltaY y1 y2 y3 s 2 2 := by
    have := ear56_deltaY_strictAnti h1 h2 h3 (by linarith) hs_lt; linarith
  have hs_close_η : |s - d_max| < η := by
    rw [abs_of_neg (by linarith)]
    have hle : d_max - min (η / 2) (eps1 / (b_d + 1)) ≤ s := le_max_right _ _
    have hmin : min (η / 2) (eps1 / (b_d + 1)) ≤ η / 2 := min_le_left _ _
    linarith
  have hDs_lt : deltaY y1 y2 y3 s 2 2 < dD := by
    have hdist := hη hs_close_η
    dsimp only at hD_max
    rw [hD_max, Real.dist_eq, sub_zero, abs_of_pos hDs] at hdist
    exact hdist
  have hdx4_ge5 : (5 : ℝ) ≤ -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (s * s) 4 4) := by
    unfold deltaX4
    have hx1 : 4 ≤ y1 * y1 ∧ y1 * y1 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
    have hx2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
    have hx3 : 4 ≤ y3 * y3 ∧ y3 * y3 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
    have hx4 : (301 / 100 : ℝ) ^ 2 ≤ s * s := by nlinarith
    have hprod : 0 ≤ (y2 * y2 - 4) * (y3 * y3 - 4) := by nlinarith
    have hlin : -(y1 * y1) + y2 * y2 + y3 * y3 - 2 * (s * s) + 8 ≤ -(14 / 10 : ℝ) := by nlinarith
    nlinarith
  have hrad_pos : 0 < Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 s 2 2) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))) hDs)
  have hrad_lt : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 s 2 2) < 5 / M' := by
    rw [Real.sqrt_lt' (by positivity)]
    have hcoef : 4 * (y1 * y1) < 4 * (63 / 25 : ℝ) ^ 2 + 1 := by nlinarith
    have h1' : 4 * (y1 * y1) * deltaY y1 y2 y3 s 2 2 < (4 * (63 / 25 : ℝ) ^ 2 + 1) * dD := by
      nlinarith
    have h2' : (4 * (63 / 25 : ℝ) ^ 2 + 1) * dD = (5 / M') ^ 2 := by
      dsimp only [dD]; field_simp
    linarith
  have harg_ge : M ≤ -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (s * s) 4 4) /
      Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 s 2 2) := by
    have hgeM' : M' ≤ -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (s * s) 4 4) /
        Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 s 2 2) := by
      rw [le_div_iff₀ hrad_pos]
      have : M' * Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 s 2 2) < M' * (5 / M') :=
        mul_lt_mul_of_pos_left hrad_lt hM'_pos
      have : M' * (5 / M') = 5 := by field_simp [hM'_pos.ne']
      linarith
    exact le_trans (le_max_left M 1) hgeM'
  have hdih1_ge : Real.pi - eps1 / 2 ≤ dihY y1 y2 y3 s 2 2 := by
    have hdist := hM _ harg_ge
    rw [Real.dist_eq] at hdist
    have hatan : Real.pi / 2 - eps1 / 2 ≤ Real.arctan
        (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (s * s) 4 4) /
          Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 s 2 2)) := by
      linarith [(abs_lt.mp hdist).1]
    unfold dihY dihXf
    have hx4 : 4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (s * s) (2 * 2) (2 * 2) =
        4 * (y1 * y1) * deltaY y1 y2 y3 s 2 2 := by unfold deltaY; ring
    have hdx4_eq : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (s * s) (2 * 2) (2 * 2) =
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (s * s) 4 4 := by norm_num
    rw [hx4, hdx4_eq, atn2_eq_arctan hrad_pos]
    linarith
  have hdih2_pos : 0 < dihY y2 y3 y1 2 2 s := by
    apply dihY_pos_of_deltaY_pos (by linarith)
    have : deltaY y2 y3 y1 2 2 s = deltaY y1 y2 y3 s 2 2 := by unfold deltaY deltaX; ring
    linarith
  have hdih3_pos : 0 < dihY y3 y1 y2 2 s 2 := by
    apply dihY_pos_of_deltaY_pos (by linarith)
    have : deltaY y3 y1 y2 2 s 2 = deltaY y1 y2 y3 s 2 2 := by unfold deltaY deltaX; ring
    linarith
  have hbd_close : b_d * d_lb - eps1 ≤ b_d * s := by
    have hle : d_max - min (η / 2) (eps1 / (b_d + 1)) ≤ s := le_max_right _ _
    have hmin : min (η / 2) (eps1 / (b_d + 1)) ≤ eps1 / (b_d + 1) := min_le_right _ _
    have hdiff : d_max - s ≤ eps1 / (b_d + 1) := by linarith
    have hmul : b_d * (d_max - s) ≤ b_d * (eps1 / (b_d + 1)) := mul_le_mul_of_nonneg_left hdiff hb
    have hfrac : b_d * (eps1 / (b_d + 1)) ≤ eps1 := by
      have hp : 0 < b_d + 1 := by linarith
      rw [mul_div_assoc', div_le_iff₀ hp]; nlinarith
    have hblb : b_d * d_lb ≤ b_d * d_max := mul_le_mul_of_nonneg_left hlb_le_max hb
    linarith
  have htaum_s : B - eps ≤ taum y1 y2 y3 s 2 2 + b_d * s := by
    rw [taum_eq_rhoDih]
    have h2' : 0 ≤ rho y2 * dihY y2 y3 y1 2 2 s := mul_nonneg hrho2_ge hdih2_pos.le
    have h3' : 0 ≤ rho y3 * dihY y3 y1 y2 2 s 2 := mul_nonneg hrho3_ge hdih3_pos.le
    have h1' : rho y1 * Real.pi - (6 / 5 : ℝ) * (eps1 / 2) ≤ rho y1 * dihY y1 y2 y3 s 2 2 := by
      have hrho1_nn : 0 ≤ rho y1 := by rw [rho_eq]; nlinarith [const1_pos]
      nlinarith
    dsimp only [eps1] at h1' hbd_close
    linarith
  have hq := taum_ear_quasiconcave_Icc h1 h2 h3 hb hlo hd1 hs_gt.le hDs
  have hmin_ge : B - eps ≤ min (taum y1 y2 y3 d_lo 2 2 + b_d * d_lo) (taum y1 y2 y3 s 2 2 + b_d * s) :=
    le_min (by linarith) htaum_s
  linarith

/-- Version of `taum_ear_quasiconcave_to_flat` that also covers the degenerate boundary `deltaY = 0`! -/
theorem taum_ear_quasiconcave_to_flat_nonneg {y1 y2 y3 b_d d_lo d d_lb B : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hb : 0 ≤ b_d) (hlo : 301 / 100 ≤ d_lo) (hd1 : d_lo ≤ d)
    (hD : 0 ≤ deltaY y1 y2 y3 d 2 2)
    (hlb : 301 / 100 ≤ d_lb) (hDlb : 0 ≤ deltaY y1 y2 y3 d_lb 2 2)
    (hB_lo : B ≤ taum y1 y2 y3 d_lo 2 2 + b_d * d_lo)
    (hB_flat : B ≤ (5513 / 5200 : ℝ) * (y1 - 63 / 25) + b_d * d_lb) :
    B ≤ taum y1 y2 y3 d 2 2 + b_d * d := by
  rcases eq_or_lt_of_le hD with hD0 | hDpos
  · have hD0' : deltaY y1 y2 y3 d 2 2 = 0 := hD0.symm
    have hlb_le : d_lb ≤ d := by
      by_contra hgt; push Not at hgt
      have := ear56_deltaY_strictAnti h1 h2 h3 (by linarith) hgt; linarith
    have hflat_id : (5513 / 5200 : ℝ) * (y1 - 63 / 25) ≤ rho y1 * Real.pi - (Real.pi + sol0) := by
      have hsol := sol0_le_5513
      have hpi : Real.pi * const1 = sol0 := pi_mul_const1
      have hrew : rho y1 * Real.pi - (Real.pi + sol0) = (25 / 13 : ℝ) * sol0 * (y1 - 63 / 25) := by
        rw [rho_eq]
        calc (1 + (25 / 13 : ℝ) * const1 * (y1 - 2)) * Real.pi - (Real.pi + sol0)
            = (25 / 13 : ℝ) * (y1 - 2) * (Real.pi * const1) - sol0 := by ring
          _ = (25 / 13 : ℝ) * (y1 - 2) * sol0 - sol0 := by rw [hpi]
          _ = (25 / 13 : ℝ) * sol0 * (y1 - 63 / 25) := by ring
      rw [hrew]; nlinarith
    have hatn2_zero_ge : ∀ y : ℝ, -(Real.pi / 2) ≤ atn2 0 y := fun y => by
      unfold atn2
      have h1' : ¬ |y| < (0 : ℝ) := not_lt.mpr (abs_nonneg y)
      simp only [h1', ↓reduceIte, zero_div, Real.arctan_zero, sub_zero]
      split_ifs <;> linarith [Real.pi_pos]
    have hdx4_neg : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) < 0 := by
      unfold deltaX4
      have hx1 : 4 ≤ y1 * y1 ∧ y1 * y1 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
      have hx2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
      have hx3 : 4 ≤ y3 * y3 ∧ y3 * y3 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
      have hx4 : (301 / 100 : ℝ) ^ 2 ≤ d * d := by nlinarith
      have hprod : 0 ≤ (y2 * y2 - 4) * (y3 * y3 - 4) := by nlinarith
      have hlin : -(y1 * y1) + y2 * y2 + y3 * y3 - 2 * (d * d) + 8 ≤ -(14 / 10 : ℝ) := by nlinarith
      nlinarith
    have hdih1 : dihY y1 y2 y3 d 2 2 = Real.pi := by
      unfold dihY dihXf
      have hΔ : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) = 0 := hD0'
      rw [hΔ, mul_zero, Real.sqrt_zero]
      unfold atn2
      have h1' : ¬ |-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2))| < (0 : ℝ) :=
        not_lt.mpr (abs_nonneg _)
      have h2' : (0 : ℝ) < -(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2)) := by linarith
      simp only [h1', h2', ↓reduceIte, zero_div, Real.arctan_zero, sub_zero]; ring
    have hdih2 : 0 ≤ dihY y2 y3 y1 2 2 d := by
      unfold dihY dihXf
      have hΔ : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (2 * 2) (2 * 2) (d * d) = 0 := by
        have : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (2 * 2) (2 * 2) (d * d) = deltaY y1 y2 y3 d 2 2 := by
          unfold deltaY deltaX; ring
        rw [this, hD0']
      rw [hΔ, mul_zero, Real.sqrt_zero]
      linarith [hatn2_zero_ge (-(deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (2 * 2) (2 * 2) (d * d)))]
    have hdih3 : 0 ≤ dihY y3 y1 y2 2 d 2 := by
      unfold dihY dihXf
      have hΔ : deltaX (y3 * y3) (y1 * y1) (y2 * y2) (2 * 2) (d * d) (2 * 2) = 0 := by
        have : deltaX (y3 * y3) (y1 * y1) (y2 * y2) (2 * 2) (d * d) (2 * 2) = deltaY y1 y2 y3 d 2 2 := by
          unfold deltaY deltaX; ring
        rw [this, hD0']
      rw [hΔ, mul_zero, Real.sqrt_zero]
      linarith [hatn2_zero_ge (-(deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (2 * 2) (d * d) (2 * 2)))]
    have hrho2 : 0 ≤ rho y2 := by rw [rho_eq]; nlinarith [const1_pos]
    have hrho3 : 0 ≤ rho y3 := by rw [rho_eq]; nlinarith [const1_pos]
    have htaum : (5513 / 5200 : ℝ) * (y1 - 63 / 25) ≤ taum y1 y2 y3 d 2 2 := by
      rw [taum_eq_rhoDih, hdih1]
      nlinarith [mul_nonneg hrho2 hdih2, mul_nonneg hrho3 hdih3]
    have hbmul : b_d * d_lb ≤ b_d * d := mul_le_mul_of_nonneg_left hlb_le hb
    linarith
  · exact taum_ear_quasiconcave_to_flat h1 h2 h3 hb hlo hd1 hDpos hlb hDlb hB_lo hB_flat

end Kepler.Text.Local.PentHexDirect
