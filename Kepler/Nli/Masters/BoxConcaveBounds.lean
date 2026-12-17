/-
Kepler.Nli.Masters.BoxConcaveBounds — Exact 64-Corner Concave/Multi-Affine Bounds for `deltaX` & `deltaX4`.

Since `deltaX(x1..x6)` has negative quadratic coefficient `-x_opp < 0` in every variable `x_i`,
its minimum on any positive 6D box `[a1,b1] × ... × [a6,b6]` is attained at one of the 64 corners!
Similarly `deltaX4(xa, xb, xc, xd, xe, xf)` is concave in `xa` (`-xa^2`) and affine in `xb..xf`.
This gives 100% elementary, shard-free proofs of `deltaXY > c` and `dihRatio` bounds on
`RM3b`, `RM5`, `gamma3f`, and `TM1 Box B`.

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion

public import Kepler.Nli.Masters.RestDagDeriv

@[expose] public section

namespace Kepler.Nli.Masters

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (deltaXY vec6)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

/-! ## 1. 1D Concave-Quadratic & Affine Endpoint Lower Bounds -/

theorem concave_quad_ge {a b c lo hi x M : ℝ}
    (ha : a ≤ 0) (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (hlo : M ≤ a * lo * lo + b * lo + c)
    (hhi : M ≤ a * hi * hi + b * hi + c) :
    M ≤ a * x * x + b * x + c := by
  by_cases heq : lo = hi
  · have : x = lo := by linarith
    subst this; exact hlo
  · have hpos : 0 < hi - lo := lt_of_le_of_ne (by linarith) (fun h => heq (by linarith))
    have hid : (hi - lo) * (a * x * x + b * x + c) =
        (hi - x) * (a * lo * lo + b * lo + c) +
        (x - lo) * (a * hi * hi + b * hi + c) +
        (-a) * (hi - lo) * (x - lo) * (hi - x) := by ring
    have ht1 : (hi - x) * M ≤ (hi - x) * (a * lo * lo + b * lo + c) :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have ht2 : (x - lo) * M ≤ (x - lo) * (a * hi * hi + b * hi + c) :=
      mul_le_mul_of_nonneg_left hhi (by linarith)
    have ht3 : 0 ≤ (-a) * (hi - lo) * (x - lo) * (hi - x) := by
      have h1 : 0 ≤ (-a) * (hi - lo) := mul_nonneg (by linarith) (le_of_lt hpos)
      have h2 : 0 ≤ (x - lo) * (hi - x) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hsum : (hi - lo) * M ≤ (hi - lo) * (a * x * x + b * x + c) := by linarith
    nlinarith

theorem affine_ge {b c lo hi x M : ℝ}
    (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (hlo : M ≤ b * lo + c) (hhi : M ≤ b * hi + c) :
    M ≤ b * x + c := by
  have h := concave_quad_ge (a := 0) (b := b) (c := c) (M := M) (le_refl 0) hx1 hx2 (by linarith) (by linarith)
  linarith

theorem affine_le {b c lo hi x M : ℝ}
    (hx1 : lo ≤ x) (hx2 : x ≤ hi)
    (hlo : b * lo + c ≤ M) (hhi : b * hi + c ≤ M) :
    b * x + c ≤ M := by
  have h := affine_ge (b := -b) (c := -c) (M := -M) hx1 hx2 (by linarith) (by linarith)
  linarith

/-! ## 2. 6-Variable Concave Minimization for `deltaX` -/

theorem deltaX_ge_var1 {a1 b1 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx4 : 0 ≤ x4) (h1l : a1 ≤ x1) (h1h : x1 ≤ b1)
    (hlo : M ≤ deltaX a1 x2 x3 x4 x5 x6) (hhi : M ≤ deltaX b1 x2 x3 x4 x5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hrew : ∀ t, deltaX t x2 x3 x4 x5 x6 =
      (-x4) * t * t + (x4 * (x2 + x3 - x4 + x5 + x6) + x2 * x5 + x3 * x6 - x3 * x5 - x2 * x6) * t +
      (x2 * x5 * (-x2 + x3 + x4 - x5 + x6) + x3 * x6 * (x2 - x3 + x4 + x5 - x6) - x2 * x3 * x4 - x4 * x5 * x6) := by
    intro t; unfold deltaX; ring
  rw [hrew] at hlo hhi ⊢
  exact concave_quad_ge (by linarith) h1l h1h hlo hhi

theorem deltaX_ge_var2 {a2 b2 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx5 : 0 ≤ x5) (h2l : a2 ≤ x2) (h2h : x2 ≤ b2)
    (hlo : M ≤ deltaX x1 a2 x3 x4 x5 x6) (hhi : M ≤ deltaX x1 b2 x3 x4 x5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 t x3 x4 x5 x6 = deltaX t x3 x1 x5 x6 x4 := fun t => by unfold deltaX; ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx5 h2l h2h hlo hhi

theorem deltaX_ge_var3 {a3 b3 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx6 : 0 ≤ x6) (h3l : a3 ≤ x3) (h3h : x3 ≤ b3)
    (hlo : M ≤ deltaX x1 x2 a3 x4 x5 x6) (hhi : M ≤ deltaX x1 x2 b3 x4 x5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 x2 t x4 x5 x6 = deltaX t x1 x2 x6 x4 x5 := fun t => by unfold deltaX; ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx6 h3l h3h hlo hhi

theorem deltaX_ge_var4 {a4 b4 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx1 : 0 ≤ x1) (h4l : a4 ≤ x4) (h4h : x4 ≤ b4)
    (hlo : M ≤ deltaX x1 x2 x3 a4 x5 x6) (hhi : M ≤ deltaX x1 x2 x3 b4 x5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 x2 x3 t x5 x6 = deltaX t x3 x5 x1 x6 x2 := fun t => by unfold deltaX; ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx1 h4l h4h hlo hhi

theorem deltaX_ge_var5 {a5 b5 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx2 : 0 ≤ x2) (h5l : a5 ≤ x5) (h5h : x5 ≤ b5)
    (hlo : M ≤ deltaX x1 x2 x3 x4 a5 x6) (hhi : M ≤ deltaX x1 x2 x3 x4 b5 x6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 x2 x3 x4 t x6 = deltaX t x1 x6 x2 x4 x3 := fun t => by unfold deltaX; ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx2 h5l h5h hlo hhi

theorem deltaX_ge_var6 {a6 b6 x1 x2 x3 x4 x5 x6 M : ℝ}
    (hx3 : 0 ≤ x3) (h6l : a6 ≤ x6) (h6h : x6 ≤ b6)
    (hlo : M ≤ deltaX x1 x2 x3 x4 x5 a6) (hhi : M ≤ deltaX x1 x2 x3 x4 x5 b6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have hs : ∀ t, deltaX x1 x2 x3 x4 x5 t = deltaX t x1 x5 x3 x4 x2 := fun t => by unfold deltaX; ring
  rw [hs] at hlo hhi ⊢; exact deltaX_ge_var1 hx3 h6l h6h hlo hhi

/-- 64-corner lower bound for `deltaX` on any non-negative 6D box. -/
theorem deltaX_ge_of_64corners {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 M : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (h1 : a1 ≤ x1 ∧ x1 ≤ b1) (h2 : a2 ≤ x2 ∧ x2 ≤ b2) (h3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (h4 : a4 ≤ x4 ∧ x4 ≤ b4) (h5 : a5 ≤ x5 ∧ x5 ≤ b5) (h6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hcor : ∀ c1 ∈ ({a1, b1} : Set ℝ), ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ),
      ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      M ≤ deltaX c1 c2 c3 c4 c5 c6) :
    M ≤ deltaX x1 x2 x3 x4 x5 x6 := by
  have step6 : ∀ c1 c2 c3 c4 c5, c1 ∈ ({a1, b1} : Set ℝ) → c2 ∈ ({a2, b2} : Set ℝ) →
      c3 ∈ ({a3, b3} : Set ℝ) → c4 ∈ ({a4, b4} : Set ℝ) → c5 ∈ ({a5, b5} : Set ℝ) →
      0 ≤ c3 → M ≤ deltaX c1 c2 c3 c4 c5 x6 := fun c1 c2 c3 c4 c5 hc1 hc2 hc3 hc4 hc5 h3p =>
    deltaX_ge_var6 h3p h6.1 h6.2 (hcor c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 a6 (by simp))
      (hcor c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 b6 (by simp))
  have step5 : ∀ c1 c2 c3 c4, c1 ∈ ({a1, b1} : Set ℝ) → c2 ∈ ({a2, b2} : Set ℝ) →
      c3 ∈ ({a3, b3} : Set ℝ) → c4 ∈ ({a4, b4} : Set ℝ) →
      0 ≤ c2 → 0 ≤ c3 → M ≤ deltaX c1 c2 c3 c4 x5 x6 := fun c1 c2 c3 c4 hc1 hc2 hc3 hc4 h2p h3p =>
    deltaX_ge_var5 h2p h5.1 h5.2 (step6 c1 c2 c3 c4 a5 hc1 hc2 hc3 hc4 (by simp) h3p)
      (step6 c1 c2 c3 c4 b5 hc1 hc2 hc3 hc4 (by simp) h3p)
  have step4 : ∀ c1 c2 c3, c1 ∈ ({a1, b1} : Set ℝ) → c2 ∈ ({a2, b2} : Set ℝ) → c3 ∈ ({a3, b3} : Set ℝ) →
      0 ≤ c1 → 0 ≤ c2 → 0 ≤ c3 → M ≤ deltaX c1 c2 c3 x4 x5 x6 := fun c1 c2 c3 hc1 hc2 hc3 h1p h2p h3p =>
    deltaX_ge_var4 h1p h4.1 h4.2 (step5 c1 c2 c3 a4 hc1 hc2 hc3 (by simp) h2p h3p)
      (step5 c1 c2 c3 b4 hc1 hc2 hc3 (by simp) h2p h3p)
  have h1b : 0 ≤ b1 := le_trans ha1 (le_trans h1.1 h1.2)
  have h2b : 0 ≤ b2 := le_trans ha2 (le_trans h2.1 h2.2)
  have h3b : 0 ≤ b3 := le_trans ha3 (le_trans h3.1 h3.2)
  have step3 : ∀ c1 c2, c1 ∈ ({a1, b1} : Set ℝ) → c2 ∈ ({a2, b2} : Set ℝ) →
      0 ≤ c1 → 0 ≤ c2 → M ≤ deltaX c1 c2 x3 x4 x5 x6 := fun c1 c2 hc1 hc2 h1p h2p =>
    deltaX_ge_var3 (le_trans ha6 h6.1) h3.1 h3.2
      (step4 c1 c2 a3 hc1 hc2 (by simp) h1p h2p ha3)
      (step4 c1 c2 b3 hc1 hc2 (by simp) h1p h2p h3b)
  have step2 : ∀ c1, c1 ∈ ({a1, b1} : Set ℝ) → 0 ≤ c1 → M ≤ deltaX c1 x2 x3 x4 x5 x6 := fun c1 hc1 h1p =>
    deltaX_ge_var2 (le_trans ha5 h5.1) h2.1 h2.2
      (step3 c1 a2 hc1 (by simp) h1p ha2)
      (step3 c1 b2 hc1 (by simp) h1p h2b)
  exact deltaX_ge_var1 (le_trans ha4 h4.1) h1.1 h1.2
    (step2 a1 (by simp) ha1) (step2 b1 (by simp) h1b)

/-! ## 3. 64-Corner Lower Bound & 32-Corner Upper Bound for `deltaX4` -/

theorem deltaX4_ge_of_64corners {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 M : ℝ}
    (h1 : a1 ≤ x1 ∧ x1 ≤ b1) (h2 : a2 ≤ x2 ∧ x2 ≤ b2) (h3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (h4 : a4 ≤ x4 ∧ x4 ≤ b4) (h5 : a5 ≤ x5 ∧ x5 ≤ b5) (h6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hcor : ∀ c1 ∈ ({a1, b1} : Set ℝ), ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ),
      ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      M ≤ deltaX4 c1 c2 c3 c4 c5 c6) :
    M ≤ deltaX4 x1 x2 x3 x4 x5 x6 := by
  -- Concave in x1 (`-x1^2`), affine in x2, x3, x4, x5, x6!
  have g1 : ∀ y2 y3 y4 y5 y6, M ≤ deltaX4 a1 y2 y3 y4 y5 y6 → M ≤ deltaX4 b1 y2 y3 y4 y5 y6 →
      M ≤ deltaX4 x1 y2 y3 y4 y5 y6 := fun y2 y3 y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 t y2 y3 y4 y5 y6 = (-1) * t * t + (y2 + y3 - 2 * y4 + y5 + y6) * t + (-y2 * y3 + y2 * y5 + y3 * y6 - y5 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact concave_quad_ge (by norm_num) h1.1 h1.2 hlo hhi
  have g2 : ∀ y3 y4 y5 y6, M ≤ deltaX4 x1 a2 y3 y4 y5 y6 → M ≤ deltaX4 x1 b2 y3 y4 y5 y6 →
      M ≤ deltaX4 x1 x2 y3 y4 y5 y6 := fun y3 y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 t y3 y4 y5 y6 = (x1 - y3 + y5) * t + (x1 * (-x1 + y3 - y4 + y5 + y6) - x1 * y4 + y3 * y6 - y5 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h2.1 h2.2 hlo hhi
  have g3 : ∀ y4 y5 y6, M ≤ deltaX4 x1 x2 a3 y4 y5 y6 → M ≤ deltaX4 x1 x2 b3 y4 y5 y6 →
      M ≤ deltaX4 x1 x2 x3 y4 y5 y6 := fun y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 t y4 y5 y6 = (x1 - x2 + y6) * t + (x1 * (-x1 + x2 - y4 + y5 + y6) - x1 * y4 + x2 * y5 - y5 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h3.1 h3.2 hlo hhi
  have g4 : ∀ y5 y6, M ≤ deltaX4 x1 x2 x3 a4 y5 y6 → M ≤ deltaX4 x1 x2 x3 b4 y5 y6 →
      M ≤ deltaX4 x1 x2 x3 x4 y5 y6 := fun y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 t y5 y6 = (-2 * x1) * t + (x1 * (-x1 + x2 + x3 + y5 + y6) - x2 * x3 + x2 * y5 + x3 * y6 - y5 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h4.1 h4.2 hlo hhi
  have g5 : ∀ y6, M ≤ deltaX4 x1 x2 x3 x4 a5 y6 → M ≤ deltaX4 x1 x2 x3 x4 b5 y6 →
      M ≤ deltaX4 x1 x2 x3 x4 x5 y6 := fun y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 x4 t y6 = (x1 + x2 - y6) * t + (x1 * (-x1 + x2 + x3 - x4 + y6) - x2 * x3 - x1 * x4 + x3 * y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h5.1 h5.2 hlo hhi
  have g6 : M ≤ deltaX4 x1 x2 x3 x4 x5 a6 → M ≤ deltaX4 x1 x2 x3 x4 x5 b6 →
      M ≤ deltaX4 x1 x2 x3 x4 x5 x6 := fun hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 x4 x5 t = (x1 + x3 - x5) * t + (x1 * (-x1 + x2 + x3 - x4 + x5) - x2 * x3 - x1 * x4 + x2 * x5) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_ge h6.1 h6.2 hlo hhi
  apply g6 <;> apply g5 <;> apply g4 <;> apply g3 <;> apply g2 <;> apply g1 <;>
    exact hcor _ (by simp) _ (by simp) _ (by simp) _ (by simp) _ (by simp) _ (by simp)

/-- Upper bound for `deltaX4`: affine in `x2..x6`, quadratic `-x1^2 + B*x1 + C ≤ C + B^2/4` or
monotone in `x1`! Since `-x1^2 + (x2+x3-2*x4+x5+x6)*x1` is bounded above by replacing `-x1^2`
with `-a1^2 - 2*a1*(x1 - a1)` (tangent line at `a1`!), which IS affine in ALL 6 variables! -/
theorem deltaX4_le_of_64corners {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 M : ℝ}
    (h1 : a1 ≤ x1 ∧ x1 ≤ b1) (h2 : a2 ≤ x2 ∧ x2 ≤ b2) (h3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (h4 : a4 ≤ x4 ∧ x4 ≤ b4) (h5 : a5 ≤ x5 ∧ x5 ≤ b5) (h6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hcor : ∀ c1 ∈ ({a1, b1} : Set ℝ), ∀ c2 ∈ ({a2, b2} : Set ℝ), ∀ c3 ∈ ({a3, b3} : Set ℝ),
      ∀ c4 ∈ ({a4, b4} : Set ℝ), ∀ c5 ∈ ({a5, b5} : Set ℝ), ∀ c6 ∈ ({a6, b6} : Set ℝ),
      deltaX4 c1 c2 c3 c4 c5 c6 + (c1 - a1) * (c1 - a1) ≤ M) :
    deltaX4 x1 x2 x3 x4 x5 x6 ≤ M := by
  have htan : deltaX4 x1 x2 x3 x4 x5 x6 ≤ deltaX4 x1 x2 x3 x4 x5 x6 + (x1 - a1) * (x1 - a1) := by nlinarith
  refine le_trans htan ?_
  -- `L(x1..x6) := deltaX4(x1..x6) + (x1 - a1)^2` is AFFINE in ALL 6 variables!
  have f1 : ∀ y2 y3 y4 y5 y6, deltaX4 a1 y2 y3 y4 y5 y6 + (a1 - a1)*(a1 - a1) ≤ M →
      deltaX4 b1 y2 y3 y4 y5 y6 + (b1 - a1)*(b1 - a1) ≤ M →
      deltaX4 x1 y2 y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y2 y3 y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 t y2 y3 y4 y5 y6 + (t - a1)*(t - a1) =
        (y2 + y3 - 2*y4 + y5 + y6 - 2*a1) * t + (a1*a1 - y2*y3 + y2*y5 + y3*y6 - y5*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h1.1 h1.2 hlo hhi
  have f2 : ∀ y3 y4 y5 y6, deltaX4 x1 a2 y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 b2 y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y3 y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 t y3 y4 y5 y6 + (x1 - a1)*(x1 - a1) =
        (x1 - y3 + y5) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + y3 - y4 + y5 + y6) - x1*y4 + y3*y6 - y5*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h2.1 h2.2 hlo hhi
  have f3 : ∀ y4 y5 y6, deltaX4 x1 x2 a3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 b3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 y4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y4 y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 t y4 y5 y6 + (x1 - a1)*(x1 - a1) =
        (x1 - x2 + y6) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + x2 - y4 + y5 + y6) - x1*y4 + x2*y5 - y5*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h3.1 h3.2 hlo hhi
  have f4 : ∀ y5 y6, deltaX4 x1 x2 x3 a4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 b4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 y5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y5 y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 t y5 y6 + (x1 - a1)*(x1 - a1) =
        (-2*x1) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + x2 + x3 + y5 + y6) - x2*x3 + x2*y5 + x3*y6 - y5*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h4.1 h4.2 hlo hhi
  have f5 : ∀ y6, deltaX4 x1 x2 x3 x4 a5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 b5 y6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 x5 y6 + (x1 - a1)*(x1 - a1) ≤ M := fun y6 hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 x4 t y6 + (x1 - a1)*(x1 - a1) =
        (x1 + x2 - y6) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + x2 + x3 - x4 + y6) - x2*x3 - x1*x4 + x3*y6) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h5.1 h5.2 hlo hhi
  have f6 : deltaX4 x1 x2 x3 x4 x5 a6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 x5 b6 + (x1 - a1)*(x1 - a1) ≤ M →
      deltaX4 x1 x2 x3 x4 x5 x6 + (x1 - a1)*(x1 - a1) ≤ M := fun hlo hhi => by
    have hr : ∀ t, deltaX4 x1 x2 x3 x4 x5 t + (x1 - a1)*(x1 - a1) =
        (x1 + x3 - x5) * t + ((x1 - a1)*(x1 - a1) + x1*(-x1 + x2 + x3 - x4 + x5) - x2*x3 - x1*x4 + x2*x5) := by
      intro t; unfold deltaX4; ring
    rw [hr] at hlo hhi ⊢; exact affine_le h6.1 h6.2 hlo hhi
  apply f6 <;> apply f5 <;> apply f4 <;> apply f3 <;> apply f2 <;> apply f1 <;>
    exact hcor _ (by simp) _ (by simp) _ (by simp) _ (by simp) _ (by simp) _ (by simp)

/-! ## 4. Concrete Bounds on `RM3b`, `RM5`, `gamma3f`, and `Box B` -/

/-- Convenience: `a ≤ y ≤ b` (`0 ≤ a`) implies `a^2 ≤ y*y ≤ b^2`. -/
theorem sq_mem_of_bounds {a b y : ℝ} (ha : 0 ≤ a) (h1 : a ≤ y) (h2 : y ≤ b) :
    a * a ≤ y * y ∧ y * y ≤ b * b :=
  ⟨by nlinarith, by nlinarith⟩

/-- On `RM3b` (`[2.4635, 2.6508] × [2, 2.46352] × [2.4635, 2.828427125] × [2, 2.46352]³`):
`169 < deltaXY x` and `dihRatio k x < 1` for ALL `k : Fin 6`! -/
theorem rm3b_delta_and_dih (x : Fin 6 → ℝ)
    (h0 : (24635 / 10000 : ℝ) ≤ x 0 ∧ x 0 ≤ 6627 / 2500)
    (h1 : (2 : ℝ) ≤ x 1 ∧ x 1 ≤ 246352 / 100000)
    (h2 : (24635 / 10000 : ℝ) ≤ x 2 ∧ x 2 ≤ 2828427125 / 1000000000)
    (h3 : (2 : ℝ) ≤ x 3 ∧ x 3 ≤ 246352 / 100000)
    (h4 : (2 : ℝ) ≤ x 4 ∧ x 4 ≤ 246352 / 100000)
    (h5 : (2 : ℝ) ≤ x 5 ∧ x 5 ≤ 246352 / 100000) :
    169 < deltaXY x ∧ ∀ k : Fin 6, dihRatio k x < 1 := by
  have hx0 : (606 / 100 : ℝ) ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ 703 / 100 :=
    ⟨by nlinarith, by nlinarith⟩
  have hx1 : (4 : ℝ) ≤ x 1 * x 1 ∧ x 1 * x 1 ≤ 607 / 100 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : (606 / 100 : ℝ) ≤ x 2 * x 2 ∧ x 2 * x 2 ≤ 801 / 100 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : (4 : ℝ) ≤ x 3 * x 3 ∧ x 3 * x 3 ≤ 607 / 100 := ⟨by nlinarith, by nlinarith⟩
  have hx4 : (4 : ℝ) ≤ x 4 * x 4 ∧ x 4 * x 4 ≤ 607 / 100 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (4 : ℝ) ≤ x 5 * x 5 ∧ x 5 * x 5 ≤ 607 / 100 := ⟨by nlinarith, by nlinarith⟩
  have hD : (170 : ℝ) ≤ deltaXY x := by
    unfold deltaXY
    refine deltaX_ge_of_64corners (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hx0 hx1 hx2 hx3 hx4 hx5 ?_
    intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
    rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> rcases hc3 with rfl | rfl <;>
      rcases hc4 with rfl | rfl <;> rcases hc5 with rfl | rfl <;> rcases hc6 with rfl | rfl <;>
      norm_num [deltaX]
  refine ⟨by linarith, fun k => ?_⟩
  have hsd : (13 : ℝ) < Real.sqrt (deltaXY x) := by
    rw [show (13 : ℝ) = Real.sqrt 169 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hpos : ∀ i : Fin 6, (2 : ℝ) ≤ x i := fun i => by
    match i with | 0 | 1 | 2 | 3 | 4 | 5 => linarith
  have hden : (52 : ℝ) < x (restDihPerm k.val 0) * (2 * Real.sqrt (deltaXY x)) := by
    have := hpos (restDihPerm k.val 0); nlinarith
  have hdx : (-40 : ℝ) ≤ deltaX4 (x (restDihPerm k.val 0) * x (restDihPerm k.val 0))
      (x (restDihPerm k.val 1) * x (restDihPerm k.val 1)) (x (restDihPerm k.val 2) * x (restDihPerm k.val 2))
      (x (restDihPerm k.val 3) * x (restDihPerm k.val 3)) (x (restDihPerm k.val 4) * x (restDihPerm k.val 4))
      (x (restDihPerm k.val 5) * x (restDihPerm k.val 5)) := by
    fin_cases k <;> (
      simp only [restDihPerm, vec6, Fin.isValue]
      refine deltaX4_ge_of_64corners (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) ?_
      intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> rcases hc3 with rfl | rfl <;>
        rcases hc4 with rfl | rfl <;> rcases hc5 with rfl | rfl <;> rcases hc6 with rfl | rfl <;>
        norm_num [deltaX4])
  unfold dihRatio
  rw [← div_eq_mul_inv, div_lt_one (by linarith)]
  linarith

/-- On `RM5` (`[2.4635, 2.6508] × [2, 2.52] × [2, 2.46352] × [2.6508, 2.828427125] × [2, 2.46352]²`):
`50 < deltaXY x`, `-1 < dihRatio k x` for `k ∈ {0, 3}`, and `dihRatio k x < 1` for `k ∈ {1, 2, 4, 5}`! -/
theorem rm5_delta_and_dih (x : Fin 6 → ℝ)
    (h0 : (24635 / 10000 : ℝ) ≤ x 0 ∧ x 0 ≤ 6627 / 2500)
    (h1 : (2 : ℝ) ≤ x 1 ∧ x 1 ≤ 63 / 25)
    (h2 : (2 : ℝ) ≤ x 2 ∧ x 2 ≤ 246352 / 100000)
    (h3 : (6627 / 2500 : ℝ) ≤ x 3 ∧ x 3 ≤ 2828427125 / 1000000000)
    (h4 : (2 : ℝ) ≤ x 4 ∧ x 4 ≤ 246352 / 100000)
    (h5 : (2 : ℝ) ≤ x 5 ∧ x 5 ≤ 246352 / 100000) :
    50 < deltaXY x ∧
    ∀ k : Fin 6, if vec6 true false false true false false k then -1 < dihRatio k x else dihRatio k x < 1 := by
  have hx0 : (6068 / 1000 : ℝ) ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ 7027 / 1000 := ⟨by nlinarith, by nlinarith⟩
  have hx1 : (4 : ℝ) ≤ x 1 * x 1 ∧ x 1 * x 1 ≤ 6351 / 1000 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : (4 : ℝ) ≤ x 2 * x 2 ∧ x 2 * x 2 ≤ 6069 / 1000 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : (7026 / 1000 : ℝ) ≤ x 3 * x 3 ∧ x 3 * x 3 ≤ 8001 / 1000 := ⟨by nlinarith, by nlinarith⟩
  have hx4 : (4 : ℝ) ≤ x 4 * x 4 ∧ x 4 * x 4 ≤ 6069 / 1000 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (4 : ℝ) ≤ x 5 * x 5 ∧ x 5 * x 5 ≤ 6069 / 1000 := ⟨by nlinarith, by nlinarith⟩
  have hD : (52 : ℝ) ≤ deltaXY x := by
    unfold deltaXY
    refine deltaX_ge_of_64corners (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hx0 hx1 hx2 hx3 hx4 hx5 ?_
    intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
    rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> rcases hc3 with rfl | rfl <;>
      rcases hc4 with rfl | rfl <;> rcases hc5 with rfl | rfl <;> rcases hc6 with rfl | rfl <;>
      norm_num [deltaX]
  have hsd : (72 / 10 : ℝ) < Real.sqrt (deltaXY x) := by
    rw [show (72 / 10 : ℝ) = Real.sqrt (5184 / 100) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  refine ⟨by linarith, fun k => ?_⟩
  fin_cases k
  · -- k = 0: need -1 < dihRatio 0 x, i.e., dx4_0 < 2 * x0 * sqrt(D); here 2 * 2.4635 * 7.2 = 35.47 > 28
    simp only [vec6, ↓reduceIte]
    have hden : (35 : ℝ) < x 0 * (2 * Real.sqrt (deltaXY x)) := by nlinarith
    have hdx : deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) ≤ 30 := by
      refine deltaX4_le_of_64corners hx0 hx1 hx2 hx3 hx4 hx5 ?_
      intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> rcases hc3 with rfl | rfl <;>
        rcases hc4 with rfl | rfl <;> rcases hc5 with rfl | rfl <;> rcases hc6 with rfl | rfl <;>
        norm_num [deltaX4]
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, lt_div_iff₀ (by linarith)]; linarith
  · -- k = 1: dx4_1 > 0 => dihRatio 1 x < 0 < 1
    simp only [vec6, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < x 1 * (2 * Real.sqrt (deltaXY x)) := by nlinarith
    have hdx : (0 : ℝ) ≤ deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) := by
      refine deltaX4_ge_of_64corners hx1 hx2 hx0 hx4 hx5 hx3 ?_
      intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> rcases hc3 with rfl | rfl <;>
        rcases hc4 with rfl | rfl <;> rcases hc5 with rfl | rfl <;> rcases hc6 with rfl | rfl <;>
        norm_num [deltaX4]
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, div_lt_one hden]; linarith
  · -- k = 2: dx4_2 > 0
    simp only [vec6, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < x 2 * (2 * Real.sqrt (deltaXY x)) := by nlinarith
    have hdx : (0 : ℝ) ≤ deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) := by
      refine deltaX4_ge_of_64corners hx2 hx0 hx1 hx5 hx3 hx4 ?_
      intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> rcases hc3 with rfl | rfl <;>
        rcases hc4 with rfl | rfl <;> rcases hc5 with rfl | rfl <;> rcases hc6 with rfl | rfl <;>
        norm_num [deltaX4]
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, div_lt_one hden]; linarith
  · -- k = 3: 2 * 2.6508 * 7.2 = 38.17; check tangent upper bound of dx4_3 (with (c1-a1)^2 <= 0.95 -> max <= 38.8, wait: use sqrt(54) = 7.34 -> 2*2.6508*7.34 = 38.96!)
    simp only [vec6, ↓reduceIte]
    have hD54 : (54 : ℝ) ≤ deltaXY x := by
      unfold deltaXY
      refine deltaX_ge_of_64corners (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hx0 hx1 hx2 hx3 hx4 hx5 ?_
      intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> rcases hc3 with rfl | rfl <;>
        rcases hc4 with rfl | rfl <;> rcases hc5 with rfl | rfl <;> rcases hc6 with rfl | rfl <;>
        norm_num [deltaX]
    have hsd54 : (734 / 100 : ℝ) < Real.sqrt (deltaXY x) := by
      rw [show (734 / 100 : ℝ) = Real.sqrt (538756 / 10000) by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hden : (389 / 10 : ℝ) < x 3 * (2 * Real.sqrt (deltaXY x)) := by nlinarith
    have hdx : deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) ≤ 388 / 10 := by
      refine deltaX4_le_of_64corners hx3 hx2 hx4 hx0 hx5 hx1 ?_
      intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> rcases hc3 with rfl | rfl <;>
        rcases hc4 with rfl | rfl <;> rcases hc5 with rfl | rfl <;> rcases hc6 with rfl | rfl <;>
        norm_num [deltaX4]
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, lt_div_iff₀ (by linarith)]; linarith
  · -- k = 4: dx4_4 > 0
    simp only [vec6, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < x 4 * (2 * Real.sqrt (deltaXY x)) := by nlinarith
    have hdx : (0 : ℝ) ≤ deltaX4 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2) := by
      refine deltaX4_ge_of_64corners hx4 hx0 hx5 hx1 hx3 hx2 ?_
      intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> rcases hc3 with rfl | rfl <;>
        rcases hc4 with rfl | rfl <;> rcases hc5 with rfl | rfl <;> rcases hc6 with rfl | rfl <;>
        norm_num [deltaX4]
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, div_lt_one hden]; linarith
  · -- k = 5: dx4_5 > 0
    simp only [vec6, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < x 5 * (2 * Real.sqrt (deltaXY x)) := by nlinarith
    have hdx : (0 : ℝ) ≤ deltaX4 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1) := by
      refine deltaX4_ge_of_64corners hx5 hx0 hx4 hx2 hx3 hx1 ?_
      intro c1 hc1 c2 hc2 c3 hc3 c4 hc4 c5 hc5 c6 hc6
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> rcases hc3 with rfl | rfl <;>
        rcases hc4 with rfl | rfl <;> rcases hc5 with rfl | rfl <;> rcases hc6 with rfl | rfl <;>
        norm_num [deltaX4]
    simp only [dihRatio, restDihPerm, vec6, Fin.isValue]
    rw [← div_eq_mul_inv, div_lt_one hden]; linarith

/-- On `gamma3f` box (`y1 ∈ [2.4635, 2.6508], y2, y6 ∈ [2, 2.46352]`):
all 3 radial `dx4 ≤ 0` and all 3 base `dx4 ≥ 0`! -/
theorem g3f_dx4_signs (x : Fin 6 → ℝ)
    (h0 : (24635 / 10000 : ℝ) ≤ x 0 ∧ x 0 ≤ 6627 / 2500)
    (h1 : (2 : ℝ) ≤ x 1 ∧ x 1 ≤ 246352 / 100000)
    (h5 : (2 : ℝ) ≤ x 5 ∧ x 5 ≤ 246352 / 100000) :
    (deltaX4 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ≤ 0 ∧
     deltaX4 2 2 2 (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) ≤ 0 ∧
     deltaX4 2 2 2 (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) ≤ 0) ∧
    (0 ≤ deltaX4 (x 0 * x 0) 2 (x 1 * x 1) 2 (x 5 * x 5) 2 ∧
     0 ≤ deltaX4 (x 1 * x 1) 2 (x 5 * x 5) 2 (x 0 * x 0) 2 ∧
     0 ≤ deltaX4 (x 5 * x 5) 2 (x 1 * x 1) 2 (x 0 * x 0) 2) := by
  have hx0 : (606 / 100 : ℝ) ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ 703 / 100 := ⟨by nlinarith, by nlinarith⟩
  have hx1 : (4 : ℝ) ≤ x 1 * x 1 ∧ x 1 * x 1 ≤ 607 / 100 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (4 : ℝ) ≤ x 5 * x 5 ∧ x 5 * x 5 ≤ 607 / 100 := ⟨by nlinarith, by nlinarith⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold deltaX4; nlinarith
  · unfold deltaX4; nlinarith
  · unfold deltaX4; nlinarith
  · unfold deltaX4; nlinarith
  · unfold deltaX4; nlinarith
  · unfold deltaX4; nlinarith

end Kepler.Nli.Masters
