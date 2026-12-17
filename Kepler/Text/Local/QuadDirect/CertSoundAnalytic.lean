/-
Kepler.Text.Local.QuadDirect.CertSoundAnalytic — Corner Checkers & Analytic Bridges for Pilot B4b.

Contents:
1. 64-corner integer concavity/convexity checkers (`deltaX > c`, `deltaX4 < B`, `-deltaX4 < B`),
   plus 3-line `upsX > 0` and `twoEulerAY > 0` on quad boxes.
2. Exact weighted dihedral `y4`-derivative (`num1` polynomial identity), `taum` `S_3` symmetries,
   `taum` monotonicity in `y4/y5/y6`, and the **Exact Parabolic `y4`-Unimodality Collapse**
   (`lagrangeF_ge_of_y4_lo`) reducing singular 6D (`Δ = 0`) to nonsingular 5D (`y4 = 3.00 / 3.05`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Text.Local.QuadDirect.QuadGeom
public import Kepler.Nli.Engines.LpCompact.Bridges

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000

/-! ## 1. 64-Corner Concavity / Convexity Checkers & Elementary Box Preconditions -/

def deltaXZ (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
    x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
    x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
    x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

def deltaX4Z (x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 +
    x1 * (-x1 + x2 + x3 - x4 + x5 + x6)

/-- Tangent upper bound for `deltaX4` replacing `-x1^2` by `-2*m*x1 + m^2` (affine in all 6 coords). -/
def d4TanZ (m x1 x2 x3 x4 x5 x6 : ℤ) : ℤ :=
  (-2 * m * x1 + m * m) + x1 * (x2 + x3 - 2 * x4 + x5 + x6) + (x5 - x3) * (x2 - x6)

def allCorners6 (p : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool)
    (l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ) : Bool :=
  [false, true].all fun b1 =>
  [false, true].all fun b2 =>
  [false, true].all fun b3 =>
  [false, true].all fun b4 =>
  [false, true].all fun b5 =>
  [false, true].all fun b6 =>
    p (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
      (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6)

private theorem all_bool_true_q {p : Bool → Bool} (h : [false, true].all p = true) (b : Bool) :
    p b = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private theorem allCorners6_spec {p : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    {l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ}
    (h : allCorners6 p l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 = true)
    (b1 b2 b3 b4 b5 b6 : Bool) :
    p (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
      (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) = true :=
  all_bool_true_q (all_bool_true_q (all_bool_true_q (all_bool_true_q
    (all_bool_true_q (all_bool_true_q h b1) b2) b3) b4) b5) b6

/-- Concave quadratic (`a ≤ 0`) exceeds `bound` on `[u, v]` if it does at both endpoints. -/
theorem quad_concave_gt_of_endpoints {a b c bound u v t : ℝ} (ha : a ≤ 0)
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
theorem quad_convex_lt_of_endpoints {a b c bound u v t : ℝ} (ha : 0 ≤ a)
    (hut : u ≤ t) (htv : t ≤ v)
    (hu : a * u ^ 2 + b * u + c < bound) (hv : a * v ^ 2 + b * v + c < bound) :
    a * t ^ 2 + b * t + c < bound := by
  have h := quad_concave_gt_of_endpoints (a := -a) (b := -b) (c := -c) (bound := -bound)
    (by linarith) hut htv (by linarith) (by linarith)
  linarith

/-- Affine function (`a = 0`) is strictly below `bound` on `[u, v]` if at both endpoints. -/
theorem affine_lt_of_endpoints {b c bound u v t : ℝ}
    (hut : u ≤ t) (htv : t ≤ v)
    (hu : b * u + c < bound) (hv : b * v + c < bound) :
    b * t + c < bound := by
  have h := quad_convex_lt_of_endpoints (a := 0) (b := b) (c := c) (bound := bound)
    le_rfl hut htv (by simpa using hu) (by simpa using hv)
  simpa using h

/-- 64-corner lower bound `bound < deltaX` on any nonnegative real box. -/
theorem deltaX_gt_of_corners6 {bound l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 x1 x2 x3 x4 x5 x6 : ℝ}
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
    exact quad_concave_gt_of_endpoints (by linarith [hb3 b3]) hx6.1 hx6.2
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
    exact quad_concave_gt_of_endpoints (by linarith [hb2 b2]) hx5.1 hx5.2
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
    exact quad_concave_gt_of_endpoints (by linarith [hb1 b1]) hx4.1 hx4.2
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
    exact quad_concave_gt_of_endpoints (by linarith) hx3.1 hx3.2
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
    exact quad_concave_gt_of_endpoints (by linarith) hx2.1 hx2.2
      (by rw [← heq l2]; exact hstep3 b1 false)
      (by rw [← heq h2]; exact hstep3 b1 true)
  have heq : ∀ s : ℝ, deltaX s x2 x3 x4 x5 x6 =
      (-x4) * s ^ 2 +
      (x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6) * s +
      (x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6) -
        x2 * x3 * x4 - x4 * x5 * x6) := fun s => by unfold deltaX; ring
  rw [heq x1]
  exact quad_concave_gt_of_endpoints (by linarith) hx1.1 hx1.2
    (by rw [← heq l1]; exact hstep2 false)
    (by rw [← heq h1]; exact hstep2 true)

/-- Integer-scaled 64-corner lower bound `(c : ℝ) < deltaX x1..x6`. -/
theorem deltaX_gt_of_allCorners (D c l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ)
    (hD : 0 < D) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3)
    (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5) (hl6 : 0 ≤ l6)
    (hchk : allCorners6 (fun a1 a2 a3 a4 a5 a6 => decide (c * D * D * D < deltaXZ a1 a2 a3 a4 a5 a6))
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
  apply deltaX_gt_of_corners6
    (div_nonneg (by exact_mod_cast hl1) hDr.le)
    (div_nonneg (by exact_mod_cast hl2) hDr.le)
    (div_nonneg (by exact_mod_cast hl3) hDr.le)
    (div_nonneg (by exact_mod_cast hl4) hDr.le)
    (div_nonneg (by exact_mod_cast hl5) hDr.le)
    (div_nonneg (by exact_mod_cast hl6) hDr.le)
    hx1 hx2 hx3 hx4 hx5 hx6
  intro b1 b2 b3 b4 b5 b6
  have hZ : c * D * D * D < deltaXZ (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
      (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) :=
    of_decide_eq_true (allCorners6_spec hchk b1 b2 b3 b4 b5 b6)
  have hR : ((c * D * D * D : ℤ) : ℝ) <
      (deltaXZ (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
               (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℝ) := by exact_mod_cast hZ
  have hcond : ∀ (b : Bool) (h l : ℤ),
      cond b ((h : ℝ) / (D : ℝ)) ((l : ℝ) / (D : ℝ)) = ((cond b h l : ℤ) : ℝ) / (D : ℝ) := by
    intro b h l; cases b <;> rfl
  simp only [hcond]
  have hhom : deltaX ((cond b1 h1 l1 : ℤ) / (D : ℝ)) ((cond b2 h2 l2 : ℤ) / (D : ℝ))
      ((cond b3 h3 l3 : ℤ) / (D : ℝ)) ((cond b4 h4 l4 : ℤ) / (D : ℝ))
      ((cond b5 h5 l5 : ℤ) / (D : ℝ)) ((cond b6 h6 l6 : ℤ) / (D : ℝ)) =
      (deltaXZ (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
               (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℝ) / (D : ℝ) ^ 3 := by
    unfold deltaX deltaXZ; push_cast; field_simp [hDne]
  rw [hhom, lt_div_iff₀ hD3]
  push_cast at hR
  linarith

/-- Integer-scaled 64-corner upper bound `deltaX4 x1..x6 < (B : ℝ)` via tangent at `m / D`. -/
theorem deltaX4_lt_of_allCorners (D m B l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ)
    (hD : 0 < D)
    (hchk : allCorners6 (fun a1 a2 a3 a4 a5 a6 => decide (d4TanZ m a1 a2 a3 a4 a5 a6 < B * D * D))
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
    have hZ : d4TanZ m (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
        (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) < B * D * D :=
      of_decide_eq_true (allCorners6_spec hchk b1 b2 b3 b4 b5 b6)
    have hR : (d4TanZ m (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
        (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℝ) < ((B * D * D : ℤ) : ℝ) := by
      exact_mod_cast hZ
    have hcond : ∀ (b : Bool) (h l : ℤ),
        cond b ((h : ℝ) / (D : ℝ)) ((l : ℝ) / (D : ℝ)) = ((cond b h l : ℤ) : ℝ) / (D : ℝ) := by
      intro b h l; cases b <;> rfl
    simp only [hcond]
    have hhom : F ((cond b1 h1 l1 : ℤ) / (D : ℝ)) ((cond b2 h2 l2 : ℤ) / (D : ℝ))
        ((cond b3 h3 l3 : ℤ) / (D : ℝ)) ((cond b4 h4 l4 : ℤ) / (D : ℝ))
        ((cond b5 h5 l5 : ℤ) / (D : ℝ)) ((cond b6 h6 l6 : ℤ) / (D : ℝ)) =
        (d4TanZ m (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
          (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℝ) / (D : ℝ) ^ 2 := by
      dsimp only [F, mr]; unfold d4TanZ; push_cast; field_simp [hDne]
    rw [hhom, div_lt_iff₀ hD2]
    push_cast at hR ⊢; linarith
  -- Peel 6 affine dimensions
  have s6 : ∀ b1 b2 b3 b4 b5 : Bool,
      F (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)) (cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D))
        (cond b5 ((h5 : ℝ) / D) ((l5 : ℝ) / D)) x6 < B := fun b1 b2 b3 b4 b5 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    set a3 := cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D); set a4 := cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)
    set a5 := cond b5 ((h5 : ℝ) / D) ((l5 : ℝ) / D)
    have heq : ∀ s, F a1 a2 a3 a4 a5 s = (a1 - (a5 - a3)) * s +
        ((-2 * mr * a1 + mr * mr) + a1 * (a2 + a3 - 2 * a4 + a5) + (a5 - a3) * a2) := fun s => by dsimp only [F]; ring
    rw [heq x6]; exact affine_lt_of_endpoints hx6.1 hx6.2 (by rw [← heq]; exact hcor b1 b2 b3 b4 b5 false)
      (by rw [← heq]; exact hcor b1 b2 b3 b4 b5 true)
  have s5 : ∀ b1 b2 b3 b4 : Bool,
      F (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)) (cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)) x5 x6 < B := fun b1 b2 b3 b4 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    set a3 := cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D); set a4 := cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)
    have heq : ∀ s, F a1 a2 a3 a4 s x6 = (a1 + a2 - x6) * s +
        ((-2 * mr * a1 + mr * mr) + a1 * (a2 + a3 - 2 * a4 + x6) - a3 * (a2 - x6)) := fun s => by dsimp only [F]; ring
    rw [heq x5]; exact affine_lt_of_endpoints hx5.1 hx5.2 (by rw [← heq]; exact s6 b1 b2 b3 b4 false)
      (by rw [← heq]; exact s6 b1 b2 b3 b4 true)
  have s4 : ∀ b1 b2 b3 : Bool,
      F (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)) x4 x5 x6 < B := fun b1 b2 b3 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    set a3 := cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)
    have heq : ∀ s, F a1 a2 a3 s x5 x6 = (-2 * a1) * s +
        ((-2 * mr * a1 + mr * mr) + a1 * (a2 + a3 + x5 + x6) + (x5 - a3) * (a2 - x6)) := fun s => by dsimp only [F]; ring
    rw [heq x4]; exact affine_lt_of_endpoints hx4.1 hx4.2 (by rw [← heq]; exact s5 b1 b2 b3 false)
      (by rw [← heq]; exact s5 b1 b2 b3 true)
  have s3 : ∀ b1 b2 : Bool,
      F (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)) x3 x4 x5 x6 < B := fun b1 b2 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    have heq : ∀ s, F a1 a2 s x4 x5 x6 = (a1 - (a2 - x6)) * s +
        ((-2 * mr * a1 + mr * mr) + a1 * (a2 - 2 * x4 + x5 + x6) + x5 * (a2 - x6)) := fun s => by dsimp only [F]; ring
    rw [heq x3]; exact affine_lt_of_endpoints hx3.1 hx3.2 (by rw [← heq]; exact s4 b1 b2 false)
      (by rw [← heq]; exact s4 b1 b2 true)
  have s2 : ∀ b1 : Bool, F (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) x2 x3 x4 x5 x6 < B := fun b1 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)
    have heq : ∀ s, F a1 s x3 x4 x5 x6 = (a1 + x5 - x3) * s +
        ((-2 * mr * a1 + mr * mr) + a1 * (x3 - 2 * x4 + x5 + x6) - (x5 - x3) * x6) := fun s => by dsimp only [F]; ring
    rw [heq x2]; exact affine_lt_of_endpoints hx2.1 hx2.2 (by rw [← heq]; exact s3 b1 false)
      (by rw [← heq]; exact s3 b1 true)
  have heq : ∀ s, F s x2 x3 x4 x5 x6 = (-2 * mr + x2 + x3 - 2 * x4 + x5 + x6) * s +
      (mr * mr + (x5 - x3) * (x2 - x6)) := fun s => by dsimp only [F]; ring
  rw [heq x1]; exact affine_lt_of_endpoints hx1.1 hx1.2 (by rw [← heq]; exact s2 false)
    (by rw [← heq]; exact s2 true)

/-- Integer-scaled 64-corner upper bound `-deltaX4 x1..x6 < (B : ℝ)` (convex in `x1`, affine in `x2..x6`). -/
theorem negDeltaX4_lt_of_allCorners (D B l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 l6 h6 : ℤ)
    (hD : 0 < D)
    (hchk : allCorners6 (fun a1 a2 a3 a4 a5 a6 => decide (-deltaX4Z a1 a2 a3 a4 a5 a6 < B * D * D))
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
    have hZ : -deltaX4Z (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
        (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) < B * D * D :=
      of_decide_eq_true (allCorners6_spec hchk b1 b2 b3 b4 b5 b6)
    have hR : ((-deltaX4Z (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
        (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℤ) : ℝ) < ((B * D * D : ℤ) : ℝ) := by
      exact_mod_cast hZ
    have hcond : ∀ (b : Bool) (h l : ℤ),
        cond b ((h : ℝ) / (D : ℝ)) ((l : ℝ) / (D : ℝ)) = ((cond b h l : ℤ) : ℝ) / (D : ℝ) := by
      intro b h l; cases b <;> rfl
    simp only [hcond]
    have hhom : G ((cond b1 h1 l1 : ℤ) / (D : ℝ)) ((cond b2 h2 l2 : ℤ) / (D : ℝ))
        ((cond b3 h3 l3 : ℤ) / (D : ℝ)) ((cond b4 h4 l4 : ℤ) / (D : ℝ))
        ((cond b5 h5 l5 : ℤ) / (D : ℝ)) ((cond b6 h6 l6 : ℤ) / (D : ℝ)) =
        ((-deltaX4Z (cond b1 h1 l1) (cond b2 h2 l2) (cond b3 h3 l3)
          (cond b4 h4 l4) (cond b5 h5 l5) (cond b6 h6 l6) : ℤ) : ℝ) / (D : ℝ) ^ 2 := by
      dsimp only [G]; unfold deltaX4 deltaX4Z; push_cast; field_simp [hDne]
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
    rw [heq x6]; exact affine_lt_of_endpoints hx6.1 hx6.2 (by rw [← heq]; exact hcor b1 b2 b3 b4 b5 false)
      (by rw [← heq]; exact hcor b1 b2 b3 b4 b5 true)
  have s5 : ∀ b1 b2 b3 b4 : Bool,
      G (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)) (cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)) x5 x6 < B := fun b1 b2 b3 b4 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    set a3 := cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D); set a4 := cond b4 ((h4 : ℝ) / D) ((l4 : ℝ) / D)
    have heq : ∀ s, G a1 a2 a3 a4 s x6 = (x6 - a1 - a2) * s +
        (a1 ^ 2 + a1 * (2 * a4 - a2 - a3 - x6) + a3 * (a2 - x6)) := fun s => by dsimp only [G]; unfold deltaX4; ring
    rw [heq x5]; exact affine_lt_of_endpoints hx5.1 hx5.2 (by rw [← heq]; exact s6 b1 b2 b3 b4 false)
      (by rw [← heq]; exact s6 b1 b2 b3 b4 true)
  have s4 : ∀ b1 b2 b3 : Bool,
      G (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D))
        (cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)) x4 x5 x6 < B := fun b1 b2 b3 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    set a3 := cond b3 ((h3 : ℝ) / D) ((l3 : ℝ) / D)
    have heq : ∀ s, G a1 a2 a3 s x5 x6 = (2 * a1) * s +
        (a1 ^ 2 - a1 * (a2 + a3 + x5 + x6) - (x5 - a3) * (a2 - x6)) := fun s => by dsimp only [G]; unfold deltaX4; ring
    rw [heq x4]; exact affine_lt_of_endpoints hx4.1 hx4.2 (by rw [← heq]; exact s5 b1 b2 b3 false)
      (by rw [← heq]; exact s5 b1 b2 b3 true)
  have s3 : ∀ b1 b2 : Bool,
      G (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) (cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)) x3 x4 x5 x6 < B := fun b1 b2 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D); set a2 := cond b2 ((h2 : ℝ) / D) ((l2 : ℝ) / D)
    have heq : ∀ s, G a1 a2 s x4 x5 x6 = (a2 - x6 - a1) * s +
        (a1 ^ 2 + a1 * (2 * x4 - a2 - x5 - x6) - x5 * (a2 - x6)) := fun s => by dsimp only [G]; unfold deltaX4; ring
    rw [heq x3]; exact affine_lt_of_endpoints hx3.1 hx3.2 (by rw [← heq]; exact s4 b1 b2 false)
      (by rw [← heq]; exact s4 b1 b2 true)
  have s2 : ∀ b1 : Bool, G (cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)) x2 x3 x4 x5 x6 < B := fun b1 => by
    set a1 := cond b1 ((h1 : ℝ) / D) ((l1 : ℝ) / D)
    have heq : ∀ s, G a1 s x3 x4 x5 x6 = (x3 - x5 - a1) * s +
        (a1 ^ 2 + a1 * (2 * x4 - x3 - x5 - x6) + (x5 - x3) * x6) := fun s => by dsimp only [G]; unfold deltaX4; ring
    rw [heq x2]; exact affine_lt_of_endpoints hx2.1 hx2.2 (by rw [← heq]; exact s3 b1 false)
      (by rw [← heq]; exact s3 b1 true)
  have heq : ∀ s, G s x2 x3 x4 x5 x6 = 1 * s ^ 2 + (2 * x4 - x2 - x3 - x5 - x6) * s +
      (-(x5 - x3) * (x2 - x6)) := fun s => by dsimp only [G]; unfold deltaX4; ring
  change G x1 x2 x3 x4 x5 x6 < B
  rw [heq x1]
  exact quad_convex_lt_of_endpoints (by norm_num) hx1.1 hx1.2
    (by rw [← heq]; exact s2 false) (by rw [← heq]; exact s2 true)

/-- 3-line strict positivity of `upsX (a*a) (b*b) (c*c)` on any quad face (`a,b ∈ [2, 63/25], c ∈ [2, 61/20]`). -/
theorem upsX_pos_of_quad_face {a b c : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25) (hc : 2 ≤ c ∧ c ≤ 61 / 20) :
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

/-- 4-line strict positivity of `twoEulerAY` on any quad box (`y1..y3 ∈ [2, 63/25], y4 ≤ 61/20, y5 ≤ 63/25, y6 ≤ 5657/2000`). -/
theorem twoEulerAY_pos_of_quad {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 0 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 0 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 0 ≤ y6 ∧ y6 ≤ 5657 / 2000) :
    0 < twoEulerAY y1 y2 y3 y4 y5 y6 := by
  have hid : twoEulerAY y1 y2 y3 y4 y5 y6 =
      y1 * ((y2 + y3) ^ 2 - y4 ^ 2) + y2 * (y1 ^ 2 + y3 ^ 2 - y5 ^ 2) +
      y3 * (y1 ^ 2 + y2 ^ 2 - y6 ^ 2) := by
    unfold twoEulerAY; ring
  rw [hid]
  have h1a : (4 : ℝ) ^ 2 - (61 / 20 : ℝ) ^ 2 ≤ (y2 + y3) ^ 2 - y4 ^ 2 := by nlinarith
  have h1 : 2 * (4 ^ 2 - (61 / 20 : ℝ) ^ 2) ≤ y1 * ((y2 + y3) ^ 2 - y4 ^ 2) := by nlinarith
  have h2a : (2 : ℝ) ^ 2 + 2 ^ 2 - (63 / 25 : ℝ) ^ 2 ≤ y1 ^ 2 + y3 ^ 2 - y5 ^ 2 := by nlinarith
  have h2 : 2 * (2 ^ 2 + 2 ^ 2 - (63 / 25 : ℝ) ^ 2) ≤ y2 * (y1 ^ 2 + y3 ^ 2 - y5 ^ 2) := by nlinarith
  have h3 : (63 / 25 : ℝ) * (2 ^ 2 + 2 ^ 2 - (5657 / 2000 : ℝ) ^ 2) ≤ y3 * (y1 ^ 2 + y2 ^ 2 - y6 ^ 2) := by
    have h4a : (2 ^ 2 + 2 ^ 2 - (5657 / 2000 : ℝ) ^ 2) ≤ y1 ^ 2 + y2 ^ 2 - y6 ^ 2 := by nlinarith
    have hneg : (2 ^ 2 + 2 ^ 2 - (5657 / 2000 : ℝ) ^ 2) ≤ 0 := by norm_num
    nlinarith
  linarith

theorem sqrt_4_mul_sq_mul_q {y d : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  rw [show 4 * (y * y) * d = (2 * y) ^ 2 * d by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]


/-- 4-triangle Lagrange functional `0.5*taum + cDih*(dih1 - dih2 - dih3) + r1*(2*y1 - y2 - y3)`. -/
noncomputable def lagrangeFGen (cDih r1 : ℝ) (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * taum y1 y2 y3 y4 y5 y6 +
  cDih * (dihY y1 y2 y3 y4 y5 y6 - dihY y2 y3 y1 y5 y6 y4 - dihY y3 y1 y2 y6 y4 y5) +
  r1 * (2 * y1 - y2 - y3)

/-- Concrete Pilot B4b Lagrange functional (`cDih = 7/40`, `r1 = -3/20`). -/
noncomputable def lagrangeF (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  lagrangeFGen (7 / 40) (-3 / 20) y1 y2 y3 y4 y5 y6

/-! ## 4. `taum` Symmetries, Exact Weighted `y4`-Derivative & Parabolic Unimodality Collapse -/

theorem dihY_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y3 y2 y4 y6 y5 = dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf deltaX deltaX4
  congr 3 <;> ring

theorem taum_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y3 y2 y4 y6 y5 = taum y1 y2 y3 y4 y5 y6 := by
  rw [taum_eq_rho_dihY, taum_eq_rho_dihY]
  rw [dihY_swap23 y1 y2 y3 y4 y5 y6, dihY_swap23 y3 y1 y2 y6 y4 y5, dihY_swap23 y2 y3 y1 y5 y6 y4]
  ring

theorem taum_cyc (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y2 y3 y1 y5 y6 y4 = taum y1 y2 y3 y4 y5 y6 := by
  rw [taum_eq_rho_dihY, taum_eq_rho_dihY]; ring

theorem lagrangeF_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    lagrangeF y1 y3 y2 y4 y6 y5 = lagrangeF y1 y2 y3 y4 y5 y6 := by
  unfold lagrangeF lagrangeFGen
  rw [taum_swap23, dihY_swap23 y1 y2 y3 y4 y5 y6, dihY_swap23 y3 y1 y2 y6 y4 y5, dihY_swap23 y2 y3 y1 y5 y6 y4]
  ring

theorem taum_regular_zero : taum 2 2 2 2 2 2 = 0 := by
  rw [taum_eq_rho_dihY]
  have hrho : rho 2 = 1 := by unfold rho; ring
  have hsol : solY 2 2 2 2 2 2 = sol0 := solY_regular_eq_sol0
  unfold solY at hsol
  rw [hrho]; linarith

/-- Exact `y4`-derivative of `e1*dih1 + e2*dih2 + e3*dih3` expressed via `num1`. -/
theorem weightedDih_hasDerivAt_y4 (e1 e2 e3 y1 y2 y3 y4 y5 y6 : ℝ)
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
  have hs1 : Real.sqrt (4 * (y1 * y1) * D) = 2 * y1 * Real.sqrt D := sqrt_4_mul_sq_mul_q hy1
  have hs2 : Real.sqrt (4 * (y2 * y2) * D) = 2 * y2 * Real.sqrt D := sqrt_4_mul_sq_mul_q hy2
  have hs3 : Real.sqrt (4 * (y3 * y3) * D) = 2 * y3 * Real.sqrt D := sqrt_4_mul_sq_mul_q hy3
  have hsqD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hd
  have hneD : Real.sqrt D ≠ 0 := ne_of_gt hsqD
  have hneU : upsX (y2 * y2) (y3 * y3) (y4 * y4) ≠ 0 := ne_of_gt hu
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
theorem taum_mono_y4 (y1 y2 y3 p q y5 y6 : ℝ)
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
    have h := (weightedDih_hasDerivAt_y4 (rho y1) (rho y2) (rho y3) y1 y2 y3 t y5 y6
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

theorem taum_mono_y5 (y1 y2 y3 y4 p q y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 t y6)
    (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y3 * y3) (y1 * y1) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 t) (xrr y1 y2 y6) (xrr y2 y3 y4)) :
    taum y1 y2 y3 y4 p y6 ≤ taum y1 y2 y3 y4 q y6 := by
  rw [← taum_cyc y1 y2 y3 y4 p y6, ← taum_cyc y1 y2 y3 y4 q y6]
  apply taum_mono_y4 y2 y3 y1 p q y6 y4 hy2 hy3 hy1 hp hpq
  · intro t ht; unfold deltaY; rw [g4d_deltaX_p231564]; exact hd t ht
  · exact hu
  · intro t ht
    have hxrr_sym : ∀ a b c : ℝ, xrr b a c = xrr a b c := fun a b c => by unfold xrr; ring
    simpa only [hxrr_sym] using hnum t ht

theorem taum_mono_y6 (y1 y2 y3 y4 y5 p q : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hp : 0 < p) (hpq : p ≤ q)
    (hd : ∀ t ∈ Set.Icc p q, 0 < deltaY y1 y2 y3 y4 y5 t)
    (hu : ∀ t ∈ Set.Icc p q, 0 < upsX (y1 * y1) (y2 * y2) (t * t))
    (hnum : ∀ t ∈ Set.Icc p q, 0 < num1 (rho y3) (rho y1) (rho y2) (xrr y1 y2 t) (xrr y2 y3 y4) (xrr y1 y3 y5)) :
    taum y1 y2 y3 y4 y5 p ≤ taum y1 y2 y3 y4 y5 q := by
  rw [← taum_cyc y1 y2 y3 y4 y5 p, ← taum_cyc y2 y3 y1 y5 p y4,
      ← taum_cyc y1 y2 y3 y4 y5 q, ← taum_cyc y2 y3 y1 y5 q y4]
  apply taum_mono_y4 y3 y1 y2 p q y4 y5 hy3 hy1 hy2 hp hpq
  · intro t ht; unfold deltaY; rw [g4d_deltaX_p312645]; exact hd t ht
  · exact hu
  · intro t ht
    have hxrr_sym : ∀ a b c : ℝ, xrr b a c = xrr a b c := fun a b c => by unfold xrr; ring
    simpa only [hxrr_sym] using hnum t ht

/-! ### Exact Parabolic `y4`-Unimodality Collapse (`6D → 5D`, zero `Δ = 0` singularity!) -/

private theorem dihY_nonneg (y1 y2 y3 y4 y5 y6 : ℝ) : 0 ≤ dihY y1 y2 y3 y4 y5 y6 := by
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

private theorem arctan_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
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

private theorem dihY_ge_pi_sub_of_neg_d4 {y1 y2 y3 y4 y5 y6 eps : ℝ}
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
    le_trans (arctan_le_self_of_nonneg (div_nonneg hx hneg.le)) hdiv
  linarith

private theorem quad_four_delta_add_d4_sq (x1 x2 x3 x4 x5 x6 : ℝ) :
    4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 =
      upsX x1 x2 x6 * upsX x1 x3 x5 := by
  unfold deltaX deltaX4 upsX; ring

private theorem upsX_pos_of_deltaY_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy2 : 0 < y2) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6)) :
    0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) := by
  have hid := quad_four_delta_add_d4_sq (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4)
  have hD : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) = deltaY y1 y2 y3 y4 y5 y6 :=
    g4d_deltaX_p231564 _ _ _ _ _ _
  have hu_sym : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
    unfold upsX; ring
  rw [hD, hu_sym] at hid
  have hlhs : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) * upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
    have hy2sq : 0 < y2 * y2 := mul_pos hy2 hy2
    nlinarith [sq_nonneg (deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4))]
  exact pos_of_mul_pos_left hlhs hu126.le

private theorem lagrangeF_ge_flat_floor {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd1 : Real.pi - 1 / 20 ≤ dihY y1 y2 y3 y4 y5 y6) :
    (15 / 100 : ℝ) ≤ lagrangeF y1 y2 y3 y4 y5 y6 := by
  have hpi := mem_qPi
  have hpi_lo : (314 / 100 : ℝ) ≤ Real.pi := by
    have h1 := hpi.1
    simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h1
    norm_num [qPi, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1; linarith
  have hpi_hi : Real.pi ≤ (315 / 100 : ℝ) := by
    have h2 := hpi.2
    simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h2
    norm_num [qPi, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2; linarith
  have hsol_hi : sol0 ≤ (56 / 100 : ℝ) := by
    have h2 := mem_qSol0.2
    simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h2
    norm_num [qSol0, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2; linarith
  have hc1_lo : (17 / 100 : ℝ) ≤ const1 := by
    have h1 := mem_qConst1.1
    simp only [Kepler.Text.TaylorSecond.Wt0Jet.QI.toQI] at h1
    norm_num [qConst1, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1; linarith
  have hrho1 : 1 + (25 / 13 : ℝ) * (17 / 100) * (y1 - 2) ≤ rho y1 := by
    rw [rho_eq]; nlinarith
  have hrho2 : 1 ≤ rho y2 := by rw [rho_eq]; nlinarith [const1_pos]
  have hrho3 : 1 ≤ rho y3 := by rw [rho_eq]; nlinarith [const1_pos]
  have he1 : (1 / 2 : ℝ) * (1 + (25 / 13 : ℝ) * (17 / 100) * (y1 - 2)) + 7 / 40 ≤
      (1 / 2 : ℝ) * rho y1 + 7 / 40 := by linarith
  have he2 : 0 ≤ (1 / 2 : ℝ) * rho y2 - 7 / 40 := by linarith
  have he3 : 0 ≤ (1 / 2 : ℝ) * rho y3 - 7 / 40 := by linarith
  have hd2 := dihY_nonneg y2 y3 y1 y5 y6 y4
  have hd3 := dihY_nonneg y3 y1 y2 y6 y4 y5
  have hF : lagrangeF y1 y2 y3 y4 y5 y6 =
      ((1 / 2 : ℝ) * rho y1 + 7 / 40) * dihY y1 y2 y3 y4 y5 y6 +
      ((1 / 2 : ℝ) * rho y2 - 7 / 40) * dihY y2 y3 y1 y5 y6 y4 +
      ((1 / 2 : ℝ) * rho y3 - 7 / 40) * dihY y3 y1 y2 y6 y4 y5 -
      (1 / 2 : ℝ) * (Real.pi + sol0) + (-3 / 20 : ℝ) * (2 * y1 - y2 - y3) := by
    unfold lagrangeF lagrangeFGen; rw [taum_eq_rho_dihY]; ring
  rw [hF]
  have hm1 : ((1 / 2 : ℝ) * (1 + (25 / 13 : ℝ) * (17 / 100) * (y1 - 2)) + 7 / 40) * (Real.pi - 1 / 20) ≤
      ((1 / 2 : ℝ) * rho y1 + 7 / 40) * dihY y1 y2 y3 y4 y5 y6 := by
    nlinarith
  have hm2 : 0 ≤ ((1 / 2 : ℝ) * rho y2 - 7 / 40) * dihY y2 y3 y1 y5 y6 y4 := mul_nonneg he2 hd2
  have hm3 : 0 ≤ ((1 / 2 : ℝ) * rho y3 - 7 / 40) * dihY y3 y1 y2 y6 y4 y5 := mul_nonneg he3 hd3
  nlinarith

/-- **Exact Parabolic `y4`-Unimodality Collapse** (`6D → 5D`):
If `deltaY(y4_0) > 0`, `num1(y4_0) > 0`, and `c ≤ lagrangeF(y4_0)` (with `c ≤ 15/100`),
then `c ≤ lagrangeF(y4)` for EVERY `y4 ≥ y4_0` with `0 ≤ deltaY(y4)`! -/
theorem lagrangeF_ge_of_y4_lo {y1 y2 y3 y4 y5 y6 y4_0 c : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4_0 : 3 ≤ y4_0 ∧ y4_0 ≤ 61 / 20) (hy4 : y4_0 ≤ y4)
    (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 5657 / 2000)
    (hD0 : 0 < deltaY y1 y2 y3 y4_0 y5 y6)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6)
    (hnum0 : 0 < num1 ((1 / 2 : ℝ) * rho y1 + 7 / 40) ((1 / 2 : ℝ) * rho y2 - 7 / 40)
      ((1 / 2 : ℝ) * rho y3 - 7 / 40) (xrr y2 y3 y4_0) (xrr y1 y3 y5) (xrr y1 y2 y6))
    (hF0 : c ≤ lagrangeF y1 y2 y3 y4_0 y5 y6)
    (hc : c ≤ 15 / 100) :
    c ≤ lagrangeF y1 y2 y3 y4 y5 y6 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x5 := y5 * y5; set x6 := y6 * y6
  set e1 := (1 / 2 : ℝ) * rho y1 + 7 / 40
  set e2 := (1 / 2 : ℝ) * rho y2 - 7 / 40
  set e3 := (1 / 2 : ℝ) * rho y3 - 7 / 40
  have hy1p : 0 < y1 := by linarith
  have hy2p : 0 < y2 := by linarith
  have hy3p : 0 < y3 := by linarith
  have he1p : 0 < e1 := by
    have hr : 1 ≤ rho y1 := by rw [rho_eq]; nlinarith [const1_pos]
    dsimp only [e1]; linarith
  have hu126 : 0 < upsX x1 x2 x6 := upsX_pos_of_quad_face hy1 hy2 ⟨by linarith, by linarith⟩
  have hu135 : 0 < upsX x1 x3 x5 := upsX_pos_of_quad_face hy1 hy3 ⟨by linarith, by linarith⟩
  have hu_prod : (225 : ℝ) ≤ upsX x1 x2 x6 * upsX x1 x3 x5 := by
    have hlow : ∀ a b d : ℝ, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) →
        (2 ≤ d ∧ d ≤ 5657 / 2000) → (15 : ℝ) ≤ upsX (a * a) (b * b) (d * d) := by
      intro a b d ha hb hd
      have hid : upsX (a * a) (b * b) (d * d) = (a + b + d) * (a + b - d) * (a + d - b) * (b + d - a) := by
        unfold upsX; ring
      rw [hid]
      have h1 : (6 : ℝ) ≤ a + b + d := by linarith
      have h2 : (117 / 100 : ℝ) ≤ a + b - d := by linarith
      have h3 : (148 / 100 : ℝ) ≤ a + d - b := by linarith
      have h4 : (148 / 100 : ℝ) ≤ b + d - a := by linarith
      have h12 : (6 : ℝ) * (117 / 100) ≤ (a + b + d) * (a + b - d) := by nlinarith
      have h34 : (148 / 100 : ℝ) * (148 / 100) ≤ (a + d - b) * (b + d - a) := by nlinarith
      nlinarith
    have ha := hlow y1 y2 y6 hy1 hy2 hy6
    have hb := hlow y1 y3 y5 hy1 hy3 ⟨hy5.1, by linarith⟩
    nlinarith
  -- Quadratic form of deltaX in s = t^2: D(s) = -x1*s^2 + B*s + C, with D'(s) = deltaX4!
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
  set eps : ℝ := min (1 / 10000 : ℝ) (Dq (y4_0 * y4_0) / 2)
  have heps_pos : 0 < eps := lt_min (by norm_num) (by linarith [hD0_q])
  have heps_le1 : eps ≤ 1 / 10000 := min_le_left _ _
  have heps_ltD0 : eps < Dq (y4_0 * y4_0) := lt_of_le_of_lt (min_le_right _ _) (by linarith [hD0_q])
  -- Floor lemma: any t > y4_0 with 0 ≤ Dq(t^2) ≤ eps satisfies c ≤ lagrangeF(t)
  have hfloor : ∀ t : ℝ, y4_0 < t → 0 ≤ Dq (t * t) → Dq (t * t) ≤ eps →
      c ≤ lagrangeF y1 y2 y3 t y5 y6 := by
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
    have hid := quad_four_delta_add_d4_sq x1 x2 x3 (t * t) x5 x6
    have hx1_hi : x1 ≤ (63 / 25 : ℝ) ^ 2 := by dsimp only [x1]; nlinarith
    have h4xD : 4 * x1 * Dq (t * t) ≤ 1 / 100 := by
      have : 4 * x1 * Dq (t * t) ≤ 4 * (63 / 25 : ℝ) ^ 2 * (1 / 10000) := by nlinarith
      linarith
    have hd4_sq : (100 : ℝ) ≤ (deltaX4 x1 x2 x3 (t * t) x5 x6) ^ 2 := by
      change 4 * x1 * Dq (t * t) + _ = _ at hid
      linarith
    have hd4_ge10 : (10 : ℝ) ≤ -deltaX4 x1 x2 x3 (t * t) x5 x6 := by nlinarith
    have hsqrt_le : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 t y5 y6) ≤
        (1 / 20 : ℝ) * (-deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6)) := by
      have h1 : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 t y5 y6) ≤ 1 / 10 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by change 4 * x1 * Dq (t * t) ≤ (1 / 10 : ℝ) ^ 2; linarith⟩
      linarith
    have hdih := dihY_ge_pi_sub_of_neg_d4 (y1 := y1) (y2 := y2) (y3 := y3) (y4 := t) (y5 := y5) (y6 := y6)
      (by linarith) (by norm_num) (by norm_num) hsqrt_le
    exact le_trans hc (lagrangeF_ge_flat_floor hy1 hy2 hy3 hdih)
  -- Derivative formula for lagrangeF in t when deltaY > 0
  let N (u : ℝ) : ℝ := num1 e1 e2 e3 u (xrr y1 y3 y5) (xrr y1 y2 y6)
  have hN_quad : ∀ u : ℝ, N u = (-4 * e1) * u ^ 2 +
      (4 * (16 * e1 - (8 - xrr y1 y3 y5) * e2 - (8 - xrr y1 y2 y6) * e3)) * u +
      (-32 * (xrr y1 y3 y5 - xrr y1 y2 y6) * (e2 - e3)) := fun u => by
    dsimp only [N]; unfold num1; ring
  have hF_deriv : ∀ t : ℝ, 0 < deltaY y1 y2 y3 t y5 y6 →
      HasDerivAt (fun s => lagrangeF y1 y2 y3 s y5 y6)
        (2 * t * (y1 * y2 ^ 2 * y3 ^ 2 / 64) * N (xrr y2 y3 t) /
          (Real.sqrt (deltaY y1 y2 y3 t y5 y6) * upsX (y2 * y2) (y3 * y3) (t * t))) t := fun t hDt => by
    have hu_t : 0 < upsX (y2 * y2) (y3 * y3) (t * t) := upsX_pos_of_deltaY_pos hy2p hDt hu126
    have h1 := (weightedDih_hasDerivAt_y4 e1 e2 e3 y1 y2 y3 t y5 y6 hy1p hy2p hy3p hDt hu_t).add_const
      (-(1 / 2 : ℝ) * (Real.pi + sol0) + (-3 / 20 : ℝ) * (2 * y1 - y2 - y3))
    have hfun : (fun s => lagrangeF y1 y2 y3 s y5 y6) =
        fun s => (e1 * dihY y1 y2 y3 s y5 y6 + e2 * dihY y2 y3 y1 y5 y6 s + e3 * dihY y3 y1 y2 y6 s y5) +
          (-(1 / 2 : ℝ) * (Real.pi + sol0) + (-3 / 20 : ℝ) * (2 * y1 - y2 - y3)) := by
      funext s; unfold lagrangeF lagrangeFGen; rw [taum_eq_rho_dihY]; dsimp only [e1, e2, e3]; ring
    rw [hfun]; exact h1
  -- Split into 3 exhaustive cases
  rcases eq_or_lt_of_le hy4 with rfl | hy4_gt
  · exact hF0
  by_cases hsmall : Dq (y4 * y4) ≤ eps
  · exact hfloor y4 hy4_gt hD hsmall
  push Not at hsmall
  have hDy4_pos : 0 < Dq (y4 * y4) := lt_trans heps_pos hsmall
  -- Concavity of N(u) in u:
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
  · -- Case 2a: N ≥ 0 on [y4_0, y4] ⇒ lagrangeF is increasing on [y4_0, y4]!
    have hD_on : ∀ t ∈ Set.Icc y4_0 y4, 0 < deltaY y1 y2 y3 t y5 y6 := fun t ht => by
      change 0 < Dq (t * t)
      rw [hDq_eq (t * t)]
      exact quad_concave_gt_of_endpoints (u := y4_0 * y4_0) (v := y4 * y4) (t := t * t)
        (by dsimp only [x1]; nlinarith) (by nlinarith [ht.1, hy4_0.1]) (by nlinarith [ht.1, ht.2, hy4_0.1])
        (by rw [← hDq_eq]; exact hD0_q) (by rw [← hDq_eq]; exact hDy4_pos)
    have hN_on : ∀ t ∈ Set.Icc y4_0 y4, 0 ≤ N (xrr y2 y3 t) := fun t ht => by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hNy4
      · have h1 := hu_mono y4_0 t (by linarith) ht.1
        have h2 := hu_mono t y4 (by linarith [ht.1]) ht.2
        have hpos_eps : ∀ δ > 0, -δ < N (xrr y2 y3 t) := fun δ hδ => by
          rw [hN_quad]
          exact quad_concave_gt_of_endpoints (by linarith) h1 h2
            (by rw [← hN_quad]; linarith [hnum0]) (by rw [← hN_quad]; linarith)
        by_contra hneg; push Not at hneg
        linarith [hpos_eps (-N (xrr y2 y3 t) / 2) (by linarith)]
    have hmono : MonotoneOn (fun s => lagrangeF y1 y2 y3 s y5 y6) (Set.Icc y4_0 y4) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc y4_0 y4)
      · exact fun t ht => (hF_deriv t (hD_on t ht)).continuousAt.continuousWithinAt
      · exact fun t ht => (hF_deriv t (hD_on t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have htc := interior_subset ht
        rw [(hF_deriv t (hD_on t htc)).deriv]
        have htpos : 0 < t := by linarith [htc.1]
        have hsq : 0 < Real.sqrt (deltaY y1 y2 y3 t y5 y6) := Real.sqrt_pos.mpr (hD_on t htc)
        have hu' : 0 < upsX (y2 * y2) (y3 * y3) (t * t) := upsX_pos_of_deltaY_pos hy2p (hD_on t htc) hu126
        have hN' : 0 ≤ N (xrr y2 y3 t) := hN_on t htc
        positivity
    exact le_trans hF0 (hmono ⟨le_rfl, hy4_gt.le⟩ ⟨hy4_gt.le, le_rfl⟩ hy4_gt.le)
  · -- Case 2b: N(y4) < 0 ⇒ lagrangeF decreases from y4 to t_near where Dq(t_near^2) = eps!
    push Not at hNy4
    have hu_y4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) := upsX_pos_of_deltaY_pos hy2p hDy4_pos hu126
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
      have hid := quad_four_delta_add_d4_sq (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) ((y2 + y3) * (y2 + y3))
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
      exact quad_concave_gt_of_endpoints (u := y4 * y4) (v := t_near * t_near) (t := t * t)
        (by dsimp only [x1]; nlinarith) (by nlinarith [ht.1, hy4_0.1, hy4_gt]) (by nlinarith [ht.1, ht.2, hy4_0.1, hy4_gt])
        (by rw [← hDq_eq]; exact hDy4_pos) (by rw [← hDq_eq, ht_eq]; exact heps_pos)
    have hN_on : ∀ t ∈ Set.Icc y4 t_near, N (xrr y2 y3 t) ≤ 0 := fun t ht => by
      by_contra hpos; push Not at hpos
      have hu1 := hu_strict y4_0 y4 (by linarith) hy4_gt
      have hu2 := hu_mono y4 t (by linarith) ht.1
      have hbad : 0 < N (xrr y2 y3 y4) := by
        rw [hN_quad]
        exact quad_concave_gt_of_endpoints (by linarith) hu1.le hu2
          (by rw [← hN_quad]; exact hnum0) (by rw [← hN_quad]; exact hpos)
      linarith
    have hanti : AntitoneOn (fun s => lagrangeF y1 y2 y3 s y5 y6) (Set.Icc y4 t_near) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc y4 t_near)
      · exact fun t ht => (hF_deriv t (hD_on t ht)).continuousAt.continuousWithinAt
      · exact fun t ht => (hF_deriv t (hD_on t (interior_subset ht))).differentiableAt.differentiableWithinAt
      · intro t ht
        have htc := interior_subset ht
        rw [(hF_deriv t (hD_on t htc)).deriv]
        have htpos : 0 < t := by linarith [htc.1]
        have hsq : 0 < Real.sqrt (deltaY y1 y2 y3 t y5 y6) := Real.sqrt_pos.mpr (hD_on t htc)
        have hu' : 0 < upsX (y2 * y2) (y3 * y3) (t * t) := upsX_pos_of_deltaY_pos hy2p (hD_on t htc) hu126
        have hN' : N (xrr y2 y3 t) ≤ 0 := hN_on t htc
        have hnum_le : 2 * t * (y1 * y2 ^ 2 * y3 ^ 2 / 64) * N (xrr y2 y3 t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hN'
        exact div_nonpos_of_nonpos_of_nonneg hnum_le (by positivity)
    have hdec : lagrangeF y1 y2 y3 t_near y5 y6 ≤ lagrangeF y1 y2 y3 y4 y5 y6 :=
      hanti ⟨le_rfl, ht_gt_y4.le⟩ ⟨ht_gt_y4.le, le_rfl⟩ ht_gt_y4.le
    exact le_trans (hfloor t_near (lt_trans hy4_gt ht_gt_y4) (by rw [ht_eq]; exact heps_pos.le) ht_eq.le) hdec

end Kepler.Text.Local.QuadDirect
