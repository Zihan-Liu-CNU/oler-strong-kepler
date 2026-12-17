/-
Kepler.Nli.T11Direct.T11MonoKit — lane `t11-direct-20-close-w1` (2026-12-10).

Shared monotonicity, concavity-at-vertices, Box B hull, 5429/1586 linear lower bounds,
7796/2314 delta barrier lemmas, 5202826650_a algebraic bridge, and 9563139965_d MVT
interior-point pinning toolkit for closing ALL 18 A2a+A2b `T11-direct` debts.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.BernBoxSound
public import Kepler.Nli.Certs.T11Direct.MonoPolyCerts
public import Kepler.Nli.Certs.T11Direct.K2Align
public import Kepler.Nli.Certs.T11Direct.K2DerivAlign
public import Kepler.Nli.Certs.Kc.Kit.TaumSlotKit
public import Kepler.Nli.Certs.Slim.BoxBMono
public import Kepler.Nli.Certs.Has140.Has140MonoKit
public import Kepler.Nli.Certs.T11Direct.PadeMatan

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Kepler.Nli.T11Direct.T11MonoKit

open Kepler.Text
open Kepler.Nli.T11Direct.BernBoxCore (Poly unitBox)
open Kepler.Nli.T11Direct.BernBoxSound
open Kepler.Nli.T11Direct.MonoPolyCerts
open Kepler.Nli.T11Direct.K2Core
open Kepler.Nli.T11Direct.K2Align
open Kepler.Nli.T11Direct.K2DerivDag
open Kepler.Nli.T11Direct.K2DerivAlign
open Kepler.Nli.Kc
open Kepler.Nli.Slim.BoxBMono
open Kepler.Nli.Has140 (taum_swap23 taum_swap12 taum_swap13 deltaX_ear_lt_of_lt)
open Kepler.Text (xrr_bounds_2_p22)

/-! ## 1. Concavity-at-vertices checkers for `deltaX`, `deltaX4`, and `upsX` -/

theorem quad_concave_ge {a b c lo hi x m : ℝ} (ha : a ≤ 0)
    (hlo : lo ≤ x) (hhi : x ≤ hi)
    (h1 : m < a * lo ^ 2 + b * lo + c) (h2 : m < a * hi ^ 2 + b * hi + c) :
    m < a * x ^ 2 + b * x + c := by
  by_cases heq : lo = hi
  · have : x = lo := by linarith
    subst this; exact h1
  · have hpos : 0 < hi - lo := lt_of_le_of_ne (by linarith) (fun h => heq (by linarith))
    have hdiff :
        (hi - lo) * (a * x ^ 2 + b * x + c) -
        ((hi - x) * (a * lo ^ 2 + b * lo + c) + (x - lo) * (a * hi ^ 2 + b * hi + c)) =
        (-a) * (hi - lo) * (x - lo) * (hi - x) := by ring
    have hnn : 0 ≤ (-a) * (hi - lo) * (x - lo) * (hi - x) := by
      have : 0 ≤ -a := by linarith
      have : 0 ≤ x - lo := by linarith
      have : 0 ≤ hi - x := by linarith
      positivity
    have hcomb : (hi - lo) * m <
        (hi - x) * (a * lo ^ 2 + b * lo + c) + (x - lo) * (a * hi ^ 2 + b * hi + c) := by
      have hA : (hi - x) * m ≤ (hi - x) * (a * lo ^ 2 + b * lo + c) :=
        mul_le_mul_of_nonneg_left h1.le (by linarith)
      have hB : (x - lo) * m ≤ (x - lo) * (a * hi ^ 2 + b * hi + c) :=
        mul_le_mul_of_nonneg_left h2.le (by linarith)
      rcases eq_or_lt_of_le hlo with rfl | hlt
      · nlinarith
      · have hB' : (x - lo) * m < (x - lo) * (a * hi ^ 2 + b * hi + c) :=
          mul_lt_mul_of_pos_left h2 (by linarith)
        linarith
    nlinarith

theorem deltaX_gt_of_corners {m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (hx1 : a1 ≤ x1 ∧ x1 ≤ b1) (hx2 : a2 ≤ x2 ∧ x2 ≤ b2) (hx3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (hx4 : a4 ≤ x4 ∧ x4 ≤ b4) (hx5 : a5 ≤ x5 ∧ x5 ≤ b5) (hx6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hc : ∀ i1 i2 i3 i4 i5 i6 : Bool,
      m < deltaX (if i1 then b1 else a1) (if i2 then b2 else a2) (if i3 then b3 else a3)
                 (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6)) :
    m < deltaX x1 x2 x3 x4 x5 x6 := by
  have step1 : ∀ i2 i3 i4 i5 i6 : Bool,
      m < deltaX x1 (if i2 then b2 else a2) (if i3 then b3 else a3)
                    (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) := by
    intro i2 i3 i4 i5 i6
    set u2 := if i2 then b2 else a2; set u3 := if i3 then b3 else a3
    set u4 := if i4 then b4 else a4; set u5 := if i5 then b5 else a5; set u6 := if i6 then b6 else a6
    have hu4 : 0 ≤ u4 := by cases i4 <;> dsimp [u4] <;> linarith
    have hform : ∀ t, deltaX t u2 u3 u4 u5 u6 =
        (-u4) * t ^ 2 + (u4 * (u2 + u3 - u4 + u5 + u6) + u2 * u5 + u3 * u6 - u3 * u5 - u2 * u6) * t +
        (u2 * u5 * (-u2 + u3 + u4 - u5 + u6) + u3 * u6 * (u2 - u3 + u4 + u5 - u6) - u2 * u3 * u4 - u4 * u5 * u6) := by
      intro t; unfold deltaX; ring
    rw [hform]
    exact quad_concave_ge (by linarith) hx1.1 hx1.2 (by rw [← hform]; exact hc false i2 i3 i4 i5 i6)
      (by rw [← hform]; exact hc true i2 i3 i4 i5 i6)
  have step2 : ∀ i3 i4 i5 i6 : Bool,
      m < deltaX x1 x2 (if i3 then b3 else a3)
                    (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) := by
    intro i3 i4 i5 i6
    set u3 := if i3 then b3 else a3; set u4 := if i4 then b4 else a4
    set u5 := if i5 then b5 else a5; set u6 := if i6 then b6 else a6
    have hu5 : 0 ≤ u5 := by cases i5 <;> dsimp [u5] <;> linarith
    have hform : ∀ t, deltaX x1 t u3 u4 u5 u6 =
        (-u5) * t ^ 2 + (u5 * (x1 + u3 + u4 - u5 + u6) + x1 * u4 + u3 * u6 - u3 * u4 - x1 * u6) * t +
        (x1 * u4 * (-x1 + u3 - u4 + u5 + u6) + u3 * u6 * (x1 - u3 + u4 + u5 - u6) - x1 * u3 * u5 - u4 * u5 * u6) := by
      intro t; unfold deltaX; ring
    rw [hform]
    exact quad_concave_ge (by linarith) hx2.1 hx2.2 (by rw [← hform]; exact step1 false i3 i4 i5 i6)
      (by rw [← hform]; exact step1 true i3 i4 i5 i6)
  have step3 : ∀ i4 i5 i6 : Bool,
      m < deltaX x1 x2 x3 (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) := by
    intro i4 i5 i6
    set u4 := if i4 then b4 else a4; set u5 := if i5 then b5 else a5; set u6 := if i6 then b6 else a6
    have hu6 : 0 ≤ u6 := by cases i6 <;> dsimp [u6] <;> linarith
    have hform : ∀ t, deltaX x1 x2 t u4 u5 u6 =
        (-u6) * t ^ 2 + (u6 * (x1 + x2 + u4 + u5 - u6) + x1 * u4 + x2 * u5 - x2 * u4 - x1 * u5) * t +
        (x1 * u4 * (-x1 + x2 - u4 + u5 + u6) + x2 * u5 * (x1 - x2 + u4 - u5 + u6) - x1 * x2 * u6 - u4 * u5 * u6) := by
      intro t; unfold deltaX; ring
    rw [hform]
    exact quad_concave_ge (by linarith) hx3.1 hx3.2 (by rw [← hform]; exact step2 false i4 i5 i6)
      (by rw [← hform]; exact step2 true i4 i5 i6)
  have step4 : ∀ i5 i6 : Bool,
      m < deltaX x1 x2 x3 x4 (if i5 then b5 else a5) (if i6 then b6 else a6) := by
    intro i5 i6
    set u5 := if i5 then b5 else a5; set u6 := if i6 then b6 else a6
    have hform : ∀ t, deltaX x1 x2 x3 t u5 u6 =
        (-x1) * t ^ 2 + (x1 * (-x1 + x2 + x3 + u5 + u6) + x2 * u5 + x3 * u6 - x2 * x3 - u5 * u6) * t +
        (x2 * u5 * (x1 - x2 + x3 - u5 + u6) + x3 * u6 * (x1 + x2 - x3 + u5 - u6) - x1 * x3 * u5 - x1 * x2 * u6) := by
      intro t; unfold deltaX; ring
    rw [hform]
    exact quad_concave_ge (by linarith) hx4.1 hx4.2 (by rw [← hform]; exact step3 false i5 i6)
      (by rw [← hform]; exact step3 true i5 i6)
  have step5 : ∀ i6 : Bool, m < deltaX x1 x2 x3 x4 x5 (if i6 then b6 else a6) := by
    intro i6
    set u6 := if i6 then b6 else a6
    have hform : ∀ t, deltaX x1 x2 x3 x4 t u6 =
        (-x2) * t ^ 2 + (x2 * (x1 - x2 + x3 + x4 + u6) + x1 * x4 + x3 * u6 - x1 * x3 - x4 * u6) * t +
        (x1 * x4 * (-x1 + x2 + x3 - x4 + u6) + x3 * u6 * (x1 + x2 - x3 + x4 - u6) - x2 * x3 * x4 - x1 * x2 * u6) := by
      intro t; unfold deltaX; ring
    rw [hform]
    exact quad_concave_ge (by linarith) hx5.1 hx5.2 (by rw [← hform]; exact step4 false i6)
      (by rw [← hform]; exact step4 true i6)
  have hform : ∀ t, deltaX x1 x2 x3 x4 x5 t =
      (-x3) * t ^ 2 + (x3 * (x1 + x2 - x3 + x4 + x5) + x1 * x4 + x2 * x5 - x1 * x2 - x4 * x5) * t +
      (x1 * x4 * (-x1 + x2 + x3 - x4 + x5) + x2 * x5 * (x1 - x2 + x3 + x4 - x5) - x2 * x3 * x4 - x1 * x3 * x5) := by
    intro t; unfold deltaX; ring
  rw [hform]
  exact quad_concave_ge (by linarith) hx6.1 hx6.2 (by rw [← hform]; exact step5 false)
    (by rw [← hform]; exact step5 true)

def deltaQ (x1 x2 x3 x4 x5 x6 : ℚ) : ℚ :=
  x1 * x4 * (-x1 + x2 + x3 - x4 + x5 + x6) +
  x2 * x5 * (x1 - x2 + x3 + x4 - x5 + x6) +
  x3 * x6 * (x1 + x2 - x3 + x4 + x5 - x6) -
  x2 * x3 * x4 - x1 * x3 * x5 - x1 * x2 * x6 - x4 * x5 * x6

def deltaBoxGtQ (m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℚ) : Bool :=
  [false, true].all fun i1 => [false, true].all fun i2 => [false, true].all fun i3 =>
  [false, true].all fun i4 => [false, true].all fun i5 => [false, true].all fun i6 =>
    decide (m < deltaQ (if i1 then b1 else a1) (if i2 then b2 else a2) (if i3 then b3 else a3)
                       (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6))

theorem deltaX_gt_of_boxQ {m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℚ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (ha4 : 0 ≤ a4) (ha5 : 0 ≤ a5) (ha6 : 0 ≤ a6)
    (hchk : deltaBoxGtQ m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : (a1 : ℝ) ≤ x1 ∧ x1 ≤ (b1 : ℝ)) (hx2 : (a2 : ℝ) ≤ x2 ∧ x2 ≤ (b2 : ℝ))
    (hx3 : (a3 : ℝ) ≤ x3 ∧ x3 ≤ (b3 : ℝ)) (hx4 : (a4 : ℝ) ≤ x4 ∧ x4 ≤ (b4 : ℝ))
    (hx5 : (a5 : ℝ) ≤ x5 ∧ x5 ≤ (b5 : ℝ)) (hx6 : (a6 : ℝ) ≤ x6 ∧ x6 ≤ (b6 : ℝ)) :
    (m : ℝ) < deltaX x1 x2 x3 x4 x5 x6 := by
  refine deltaX_gt_of_corners (by exact_mod_cast ha1) (by exact_mod_cast ha2) (by exact_mod_cast ha3)
    (by exact_mod_cast ha4) (by exact_mod_cast ha5) (by exact_mod_cast ha6) hx1 hx2 hx3 hx4 hx5 hx6 ?_
  intro i1 i2 i3 i4 i5 i6
  unfold deltaBoxGtQ at hchk
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hchk
  have hmem : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
  have hq := hchk i1 (hmem i1) i2 (hmem i2) i3 (hmem i3) i4 (hmem i4) i5 (hmem i5) i6 (hmem i6)
  have hite : ∀ (b : Bool) (u v : ℚ), ((if b then u else v : ℚ) : ℝ) = if b then (u : ℝ) else (v : ℝ) :=
    fun b u v => by cases b <;> rfl
  have hcast : ((deltaQ (if i1 then b1 else a1) (if i2 then b2 else a2) (if i3 then b3 else a3)
                        (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) : ℚ) : ℝ) =
      deltaX (if i1 then (b1 : ℝ) else (a1 : ℝ)) (if i2 then (b2 : ℝ) else (a2 : ℝ))
             (if i3 then (b3 : ℝ) else (a3 : ℝ)) (if i4 then (b4 : ℝ) else (a4 : ℝ))
             (if i5 then (b5 : ℝ) else (a5 : ℝ)) (if i6 then (b6 : ℝ) else (a6 : ℝ)) := by
    unfold deltaQ deltaX; push_cast; simp only [hite]
  rw [← hcast]
  exact_mod_cast hq

theorem deltaX4_gt_of_corners {m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : a1 ≤ x1 ∧ x1 ≤ b1) (hx2 : a2 ≤ x2 ∧ x2 ≤ b2) (hx3 : a3 ≤ x3 ∧ x3 ≤ b3)
    (hx4 : a4 ≤ x4 ∧ x4 ≤ b4) (hx5 : a5 ≤ x5 ∧ x5 ≤ b5) (hx6 : a6 ≤ x6 ∧ x6 ≤ b6)
    (hc : ∀ i1 i2 i3 i4 i5 i6 : Bool,
      m < deltaX4 (if i1 then b1 else a1) (if i2 then b2 else a2) (if i3 then b3 else a3)
                  (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6)) :
    m < deltaX4 x1 x2 x3 x4 x5 x6 := by
  have step1 : ∀ i2 i3 i4 i5 i6 : Bool,
      m < deltaX4 x1 (if i2 then b2 else a2) (if i3 then b3 else a3)
                     (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) := by
    intro i2 i3 i4 i5 i6
    set u2 := if i2 then b2 else a2; set u3 := if i3 then b3 else a3
    set u4 := if i4 then b4 else a4; set u5 := if i5 then b5 else a5; set u6 := if i6 then b6 else a6
    have hform : ∀ t, deltaX4 t u2 u3 u4 u5 u6 =
        (-1 : ℝ) * t ^ 2 + (u2 + u3 - 2 * u4 + u5 + u6) * t + (u2 * u5 + u3 * u6 - u2 * u3 - u5 * u6) := by
      intro t; unfold deltaX4; ring
    rw [hform]
    exact quad_concave_ge (by norm_num) hx1.1 hx1.2 (by rw [← hform]; exact hc false i2 i3 i4 i5 i6)
      (by rw [← hform]; exact hc true i2 i3 i4 i5 i6)
  have step2 : ∀ i3 i4 i5 i6 : Bool,
      m < deltaX4 x1 x2 (if i3 then b3 else a3)
                     (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) := by
    intro i3 i4 i5 i6
    set u3 := if i3 then b3 else a3; set u4 := if i4 then b4 else a4
    set u5 := if i5 then b5 else a5; set u6 := if i6 then b6 else a6
    have hform : ∀ t, deltaX4 x1 t u3 u4 u5 u6 =
        0 * t ^ 2 + (x1 + u5 - u3) * t + (x1 * (-x1 + u3 - 2 * u4 + u5 + u6) + u3 * u6 - u5 * u6) := by
      intro t; unfold deltaX4; ring
    rw [hform]
    exact quad_concave_ge le_rfl hx2.1 hx2.2 (by rw [← hform]; exact step1 false i3 i4 i5 i6)
      (by rw [← hform]; exact step1 true i3 i4 i5 i6)
  have step3 : ∀ i4 i5 i6 : Bool,
      m < deltaX4 x1 x2 x3 (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) := by
    intro i4 i5 i6
    set u4 := if i4 then b4 else a4; set u5 := if i5 then b5 else a5; set u6 := if i6 then b6 else a6
    have hform : ∀ t, deltaX4 x1 x2 t u4 u5 u6 =
        0 * t ^ 2 + (x1 + u6 - x2) * t + (x1 * (-x1 + x2 - 2 * u4 + u5 + u6) + x2 * u5 - u5 * u6) := by
      intro t; unfold deltaX4; ring
    rw [hform]
    exact quad_concave_ge le_rfl hx3.1 hx3.2 (by rw [← hform]; exact step2 false i4 i5 i6)
      (by rw [← hform]; exact step2 true i4 i5 i6)
  have step4 : ∀ i5 i6 : Bool,
      m < deltaX4 x1 x2 x3 x4 (if i5 then b5 else a5) (if i6 then b6 else a6) := by
    intro i5 i6
    set u5 := if i5 then b5 else a5; set u6 := if i6 then b6 else a6
    have hform : ∀ t, deltaX4 x1 x2 x3 t u5 u6 =
        0 * t ^ 2 + (-2 * x1) * t + (x1 * (-x1 + x2 + x3 + u5 + u6) + x2 * u5 + x3 * u6 - x2 * x3 - u5 * u6) := by
      intro t; unfold deltaX4; ring
    rw [hform]
    exact quad_concave_ge le_rfl hx4.1 hx4.2 (by rw [← hform]; exact step3 false i5 i6)
      (by rw [← hform]; exact step3 true i5 i6)
  have step5 : ∀ i6 : Bool, m < deltaX4 x1 x2 x3 x4 x5 (if i6 then b6 else a6) := by
    intro i6
    set u6 := if i6 then b6 else a6
    have hform : ∀ t, deltaX4 x1 x2 x3 x4 t u6 =
        0 * t ^ 2 + (x1 + x2 - u6) * t + (x1 * (-x1 + x2 + x3 - 2 * x4 + u6) + x3 * u6 - x2 * x3) := by
      intro t; unfold deltaX4; ring
    rw [hform]
    exact quad_concave_ge le_rfl hx5.1 hx5.2 (by rw [← hform]; exact step4 false i6)
      (by rw [← hform]; exact step4 true i6)
  have hform : ∀ t, deltaX4 x1 x2 x3 x4 x5 t =
      0 * t ^ 2 + (x1 + x3 - x5) * t + (x1 * (-x1 + x2 + x3 - 2 * x4 + x5) + x2 * x5 - x2 * x3) := by
    intro t; unfold deltaX4; ring
  rw [hform]
  exact quad_concave_ge le_rfl hx6.1 hx6.2 (by rw [← hform]; exact step5 false)
    (by rw [← hform]; exact step5 true)

def deltaX4Q (x1 x2 x3 x4 x5 x6 : ℚ) : ℚ :=
  x1 * (-x1 + x2 + x3 - 2 * x4 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6

def deltaX4BoxGtQ (m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℚ) : Bool :=
  [false, true].all fun i1 => [false, true].all fun i2 => [false, true].all fun i3 =>
  [false, true].all fun i4 => [false, true].all fun i5 => [false, true].all fun i6 =>
    decide (m < deltaX4Q (if i1 then b1 else a1) (if i2 then b2 else a2) (if i3 then b3 else a3)
                         (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6))

theorem deltaX4_gt_of_boxQ {m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℚ}
    (hchk : deltaX4BoxGtQ m a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = true)
    {x1 x2 x3 x4 x5 x6 : ℝ}
    (hx1 : (a1 : ℝ) ≤ x1 ∧ x1 ≤ (b1 : ℝ)) (hx2 : (a2 : ℝ) ≤ x2 ∧ x2 ≤ (b2 : ℝ))
    (hx3 : (a3 : ℝ) ≤ x3 ∧ x3 ≤ (b3 : ℝ)) (hx4 : (a4 : ℝ) ≤ x4 ∧ x4 ≤ (b4 : ℝ))
    (hx5 : (a5 : ℝ) ≤ x5 ∧ x5 ≤ (b5 : ℝ)) (hx6 : (a6 : ℝ) ≤ x6 ∧ x6 ≤ (b6 : ℝ)) :
    (m : ℝ) < deltaX4 x1 x2 x3 x4 x5 x6 := by
  refine deltaX4_gt_of_corners hx1 hx2 hx3 hx4 hx5 hx6 ?_
  intro i1 i2 i3 i4 i5 i6
  unfold deltaX4BoxGtQ at hchk
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hchk
  have hmem : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
  have hq := hchk i1 (hmem i1) i2 (hmem i2) i3 (hmem i3) i4 (hmem i4) i5 (hmem i5) i6 (hmem i6)
  have hite : ∀ (b : Bool) (u v : ℚ), ((if b then u else v : ℚ) : ℝ) = if b then (u : ℝ) else (v : ℝ) :=
    fun b u v => by cases b <;> rfl
  have hcast : ((deltaX4Q (if i1 then b1 else a1) (if i2 then b2 else a2) (if i3 then b3 else a3)
                          (if i4 then b4 else a4) (if i5 then b5 else a5) (if i6 then b6 else a6) : ℚ) : ℝ) =
      deltaX4 (if i1 then (b1 : ℝ) else (a1 : ℝ)) (if i2 then (b2 : ℝ) else (a2 : ℝ))
              (if i3 then (b3 : ℝ) else (a3 : ℝ)) (if i4 then (b4 : ℝ) else (a4 : ℝ))
              (if i5 then (b5 : ℝ) else (a5 : ℝ)) (if i6 then (b6 : ℝ) else (a6 : ℝ)) := by
    unfold deltaX4Q deltaX4; push_cast; simp only [hite]; ring
  rw [← hcast]
  exact_mod_cast hq

theorem upsX_pos_of_tri {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : b < a + c) (h3 : a < b + c) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [upsX_sq_heron]
  have hp1 : 0 < a + b + c := by linarith
  have hp2 : 0 < a + b - c := by linarith
  have hp3 : 0 < a - b + c := by linarith
  have hp4 : 0 < -a + b + c := by linarith
  positivity

/-- Pure algebra: `deltaX4 x1 x2 x3 x4 4 4 < 0` on `x1, x2, x3 ∈ [4, 6.3504], x4 ≥ 7.99`. -/
theorem deltaX4_44_neg {x1 x2 x3 x4 : ℝ}
    (h1l : 4 ≤ x1) (_h1h : x1 ≤ 6.3504) (h2l : 4 ≤ x2) (h2h : x2 ≤ 6.3504)
    (h3l : 4 ≤ x3) (h3h : x3 ≤ 6.3504) (h4l : 7.99 ≤ x4) :
    deltaX4 x1 x2 x3 x4 4 4 < 0 := by
  unfold deltaX4
  -- Decreasing in x4 (coeff -2*x1 < 0) and decreasing in x1 (deriv -2*x1 + x2 + x3 - 7.98 <= -3.27 < 0)!
  have h4 : x1 * (-x1 + x2 + x3 - 2 * x4 + 4 + 4) + x2 * 4 + x3 * 4 - x2 * x3 - 4 * 4 ≤
      x1 * (-x1 + x2 + x3 - 2 * 7.99 + 4 + 4) + x2 * 4 + x3 * 4 - x2 * x3 - 4 * 4 := by
    nlinarith
  have h1 : x1 * (-x1 + x2 + x3 - 2 * 7.99 + 4 + 4) ≤ 4 * (-4 + x2 + x3 - 2 * 7.99 + 4 + 4) := by
    have : x1 * (-x1 + x2 + x3 - 2 * 7.99 + 4 + 4) - 4 * (-4 + x2 + x3 - 2 * 7.99 + 4 + 4) =
        (x1 - 4) * (-x1 - 4 + x2 + x3 - 7.98) := by ring
    nlinarith
  have h23 : 4 * (-4 + x2 + x3 - 2 * 7.99 + 4 + 4) + x2 * 4 + x3 * 4 - x2 * x3 - 4 * 4 =
      -(8 - x2) * (8 - x3) + 0.08 := by ring
  nlinarith [mul_le_mul (show (1.6 : ℝ) ≤ 8 - x2 by linarith) (show (1.6 : ℝ) ≤ 8 - x3 by linarith)
    (by norm_num) (by linarith)]

/-- Pure algebra: `deltaX4 x1 x2 x3 9 x5 x6 < 4` on `x1, x2, x3 ∈ [4, 6.3504], x5, x6 ∈ [4, 5.02]`. -/
theorem deltaX4_9_lt_four {x1 x2 x3 x5 x6 : ℝ}
    (h1l : 4 ≤ x1) (h1h : x1 ≤ 6.3504) (h2l : 4 ≤ x2) (h2h : x2 ≤ 6.3504)
    (h3l : 4 ≤ x3) (h3h : x3 ≤ 6.3504)
    (h5l : 4 ≤ x5) (h5h : x5 ≤ 5.02) (h6l : 4 ≤ x6) (h6h : x6 ≤ 5.02) :
    deltaX4 x1 x2 x3 9 x5 x6 < 4 := by
  unfold deltaX4
  -- Affine in x5 (coeff x1+x2-x6 >= 4+4-5.02 > 0) and x6 (coeff x1+x3-x5 > 0), so <= at x5=x6=5.02!
  have h56 : x1 * (-x1 + x2 + x3 - 2 * 9 + x5 + x6) + x2 * x5 + x3 * x6 - x2 * x3 - x5 * x6 ≤
      x1 * (-x1 + x2 + x3 - 2 * 9 + 5.02 + 5.02) + x2 * 5.02 + x3 * 5.02 - x2 * x3 - 5.02 * 5.02 := by
    have c5 : 0 ≤ x1 + x2 - x6 := by linarith
    have c6 : 0 ≤ x1 + x3 - 5.02 := by linarith
    nlinarith
  -- Now affine in x2 (coeff x1 + 5.02 - x3 >= 4+5.02-6.3504 > 0) and x3 (coeff x1 + 5.02 - x2 > 0), so <= at x2=x3=6.3504!
  have h23 : x1 * (-x1 + x2 + x3 - 2 * 9 + 5.02 + 5.02) + x2 * 5.02 + x3 * 5.02 - x2 * x3 - 5.02 * 5.02 ≤
      x1 * (-x1 + 6.3504 + 6.3504 - 2 * 9 + 5.02 + 5.02) + 6.3504 * 5.02 + 6.3504 * 5.02 - 6.3504 * 6.3504 - 5.02 * 5.02 := by
    have c2 : 0 ≤ x1 + 5.02 - x3 := by linarith
    have c3 : 0 ≤ x1 + 5.02 - 6.3504 := by linarith
    nlinarith
  nlinarith [sq_nonneg (x1 - 4)]

/-! ## 2. Soundness of `MonoPolyCerts.num1Poly4` and Superboxes S1–S6 -/

private noncomputable def rhoAt (c1 y : ℝ) : ℝ :=
  1 + (y - 2) * c1 / ((2 : ℝ) * h0 - 2)

private theorem rhoAt_const1 (y : ℝ) : rhoAt const1 y = rho y := by
  unfold rhoAt rho
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hc1 : const1 = sol0 / Real.pi := by
    have hm := pi_mul_const1
    field_simp [hpi]; linarith
  rw [hc1]

private noncomputable def num1At4 (c1 y1 y2 y3 x4 x5 x6 : ℝ) : ℝ :=
  let v := 8 * (1 - (y2 * y2 + y3 * y3 - x4) / (2 * y2 * y3))
  let w := 8 * (1 - (y1 * y1 + y3 * y3 - x5) / (2 * y1 * y3))
  let u := 8 * (1 - (y1 * y1 + y2 * y2 - x6) / (2 * y1 * y2))
  num1 (rhoAt c1 y1) (rhoAt c1 y2) (rhoAt c1 y3) v w u

private theorem num1At4_eq_num1 (y1 y2 y3 y4 y5 y6 : ℝ) :
    num1At4 const1 y1 y2 y3 (y4 * y4) (y5 * y5) (y6 * y6) =
      num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  unfold num1At4 xrr
  simp only [rhoAt_const1]

private theorem eval_num1Poly4_alg (c1r Y1 Y2 Y3 X4 X5 X6 : ℝ)
    (hy1 : Y1 ≠ 0) (hy2 : Y2 ≠ 0) (hy3 : Y3 ≠ 0) :
    let E1 := 520000 + c1r * (Y1 - 200)
    let E2 := 520000 + c1r * (Y2 - 200)
    let E3 := 520000 + c1r * (Y3 - 200)
    let V := 4 * (2 * (Y2 * Y3) - Y2 * Y2 - Y3 * Y3 + 100 * X4)
    let W := 4 * (2 * (Y1 * Y3) - Y1 * Y1 - Y3 * Y3 + 100 * X5)
    let U := 4 * (2 * (Y1 * Y2) - Y1 * Y1 - Y2 * Y2 + 100 * X6)
    let Y123 := Y1 * Y2 * Y3
    let Y23 := Y2 * Y3
    let tA := Y1 * (V * V) * E1
    let tB := 8 * ((Y23 * Y2 * W - Y23 * Y3 * U) * (E2 - E3))
    let tC1 := 16 * (Y123 * V) * E1
    let tC2 := (Y2 * V * W - 8 * (Y123 * V)) * E2
    let tC3 := (Y3 * V * U - 8 * (Y123 * V)) * E3
    (-4 : ℝ) * (tA + tB - (tC1 + (tC2 + tC3))) =
      (520000 : ℝ) * Y1 * (Y2 * Y3) ^ 2 *
        num1At4 (c1r / 10000) (Y1 / 100) (Y2 / 100) (Y3 / 100) (X4 / 100) (X5 / 100) (X6 / 100) := by
  unfold num1At4 num1 rhoAt
  have hh0 : (2 : ℝ) * h0 - 2 = (52 : ℝ) / 100 := by norm_num [h0]
  rw [hh0]
  field_simp [hy1, hy2, hy3]
  ring

private theorem num1At4_pos_of_cert {c1Num a4 w4 X5 X6 : Int}
    (hw4 : 0 < w4)
    (hcert : BernBoxCore.allDegsOK [num1Poly4 c1Num a4 w4 X5 X6] [degNum1] = true ∧
      BernBoxCore.checkBoxTree [num1Poly4 c1Num a4 w4 X5 X6] [degNum1] (unitBox 4) (.leaf [(0, 1)]) = true)
    {y1 y2 y3 x4 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : (a4 : ℝ) / 100 ≤ x4 ∧ x4 ≤ ((a4 + w4 : Int) : ℝ) / 100) :
    0 < num1At4 ((c1Num : ℝ) / 10000) y1 y2 y3 x4 ((X5 : ℝ) / 100) ((X6 : ℝ) / 100) := by
  let t : Fin 4 → ℝ := ![ (100 * y1 - 200) / 52, (100 * y2 - 200) / 52,
                           (100 * y3 - 200) / 52, (100 * x4 - (a4 : ℝ)) / (w4 : ℝ) ]
  have hw4R : (0 : ℝ) < (w4 : ℝ) := Int.cast_pos.mpr hw4
  have ht : ∀ i : Fin 4, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i
    · dsimp [t]; constructor <;> linarith
    · dsimp [t]; constructor <;> linarith
    · dsimp [t]; constructor <;> linarith
    · dsimp [t]; constructor
      · exact div_nonneg (by linarith) hw4R.le
      · rw [div_le_one hw4R]; push_cast at h4; linarith
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound [num1Poly4 c1Num a4 w4 X5 X6] [degNum1] (.leaf [(0, 1)])
    hcert.1 hcert.2 t ht
  simp only [List.mem_singleton] at hp; subst hp
  have hy1p : (0 : ℝ) < y1 := lt_of_lt_of_le (by norm_num) h1.1
  have hy2p : (0 : ℝ) < y2 := lt_of_lt_of_le (by norm_num) h2.1
  have hy3p : (0 : ℝ) < y3 := lt_of_lt_of_le (by norm_num) h3.1
  have hev : evalPoly (num1Poly4 c1Num a4 w4 X5 X6) t =
      (520000 : ℝ) * (100 * y1) * ((100 * y2) * (100 * y3)) ^ 2 *
        num1At4 ((c1Num : ℝ) / 10000) y1 y2 y3 x4 ((X5 : ℝ) / 100) ((X6 : ℝ) / 100) := by
    have hY1 : ∀ hp : 0 < 4, ((200 : Int) : ℝ) + ((52 : Int) : ℝ) * t ⟨0, hp⟩ = 100 * y1 := fun _ => by
      dsimp [t]; push_cast; ring
    have hY2 : ∀ hp : 1 < 4, ((200 : Int) : ℝ) + ((52 : Int) : ℝ) * t ⟨1, hp⟩ = 100 * y2 := fun _ => by
      dsimp [t]; push_cast; ring
    have hY3 : ∀ hp : 2 < 4, ((200 : Int) : ℝ) + ((52 : Int) : ℝ) * t ⟨2, hp⟩ = 100 * y3 := fun _ => by
      dsimp [t]; push_cast; ring
    have hX4 : ∀ hp : 3 < 4, (a4 : ℝ) + (w4 : ℝ) * t ⟨3, hp⟩ = 100 * x4 := fun _ => by
      dsimp [t]; field_simp [hw4R.ne']; ring
    have hmul : evalPoly (num1Poly4 c1Num a4 w4 X5 X6) t =
        (520000 : ℝ) * (100 * y1) * ((100 * y2) * (100 * y3)) ^ 2 *
          num1At4 ((c1Num : ℝ) / 10000) ((100 * y1) / 100) ((100 * y2) / 100) ((100 * y3) / 100)
            ((100 * x4) / 100) ((X5 : ℝ) / 100) ((X6 : ℝ) / 100) := by
      unfold num1Poly4
      simp only [c_evalPoly_add, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pLin]
      simp only [hY1, hY2, hY3, hX4]
      push_cast
      exact eval_num1Poly4_alg (c1Num : ℝ) (100 * y1) (100 * y2) (100 * y3) (100 * x4) (X5 : ℝ) (X6 : ℝ)
        (mul_pos (by norm_num) hy1p).ne' (mul_pos (by norm_num) hy2p).ne' (mul_pos (by norm_num) hy3p).ne'
    rw [hmul, show (100 * y1) / 100 = y1 by ring, show (100 * y2) / 100 = y2 by ring,
        show (100 * y3) / 100 = y3 by ring, show (100 * x4) / 100 = x4 by ring]
  rw [hev] at hpos
  have hfac : (0 : ℝ) < (520000 : ℝ) * (100 * y1) * ((100 * y2) * (100 * y3)) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (mul_pos (by norm_num) hy1p))
      (sq_pos_of_pos (mul_pos (mul_pos (by norm_num) hy2p) (mul_pos (by norm_num) hy3p)))
  exact (mul_pos_iff_of_pos_left hfac).mp hpos

/-- `num1At4` is affine in `(c1, x5, x6)`, so positivity at all `(c1, x5, x6)` corners implies positivity everywhere! -/
private theorem num1At4_pos_of_x5_x6_c1 {y1 y2 y3 x4 x5 x6 x5lo x5hi x6lo x6hi : ℝ}
    (hx5 : x5lo ≤ x5 ∧ x5 ≤ x5hi) (hx6 : x6lo ≤ x6 ∧ x6 ≤ x6hi)
    (h1 : ∀ c1 ∈ ({(1754 : ℝ) / 10000, (1755 : ℝ) / 10000} : Set ℝ),
      ∀ u5 ∈ ({x5lo, x5hi} : Set ℝ), ∀ u6 ∈ ({x6lo, x6hi} : Set ℝ),
        0 < num1At4 c1 y1 y2 y3 x4 u5 u6) :
    0 < num1At4 const1 y1 y2 y3 x4 x5 x6 := by
  have hc1 := const1_bounds
  -- Step 1: linear interpolation in x6
  have hx6_step : ∀ c1 ∈ ({(1754 : ℝ) / 10000, (1755 : ℝ) / 10000} : Set ℝ),
      ∀ u5 ∈ ({x5lo, x5hi} : Set ℝ), 0 < num1At4 c1 y1 y2 y3 x4 u5 x6 := by
    intro c1 hc1m u5 hu5m
    have ha := h1 c1 hc1m u5 hu5m x6lo (Or.inl rfl)
    have hb := h1 c1 hc1m u5 hu5m x6hi (Or.inr rfl)
    by_cases heq : x6lo = x6hi
    · have : x6 = x6lo := by linarith
      subst this; exact ha
    · have hpos : 0 < x6hi - x6lo := lt_of_le_of_ne (by linarith) (fun h => heq (by linarith))
      have haff : (x6hi - x6lo) * num1At4 c1 y1 y2 y3 x4 u5 x6 =
          (x6hi - x6) * num1At4 c1 y1 y2 y3 x4 u5 x6lo +
          (x6 - x6lo) * num1At4 c1 y1 y2 y3 x4 u5 x6hi := by
        unfold num1At4 num1; ring
      have hsum : 0 < (x6hi - x6) * num1At4 c1 y1 y2 y3 x4 u5 x6lo +
          (x6 - x6lo) * num1At4 c1 y1 y2 y3 x4 u5 x6hi := by
        rcases eq_or_lt_of_le hx6.1 with rfl | hlt
        · nlinarith
        · have hA : 0 ≤ (x6hi - x6) * num1At4 c1 y1 y2 y3 x4 u5 x6lo := mul_nonneg (by linarith) ha.le
          have hB : 0 < (x6 - x6lo) * num1At4 c1 y1 y2 y3 x4 u5 x6hi := mul_pos (by linarith) hb
          linarith
      nlinarith
  -- Step 2: linear interpolation in x5
  have hx5_step : ∀ c1 ∈ ({(1754 : ℝ) / 10000, (1755 : ℝ) / 10000} : Set ℝ),
      0 < num1At4 c1 y1 y2 y3 x4 x5 x6 := by
    intro c1 hc1m
    have ha := hx6_step c1 hc1m x5lo (Or.inl rfl)
    have hb := hx6_step c1 hc1m x5hi (Or.inr rfl)
    by_cases heq : x5lo = x5hi
    · have : x5 = x5lo := by linarith
      subst this; exact ha
    · have hpos : 0 < x5hi - x5lo := lt_of_le_of_ne (by linarith) (fun h => heq (by linarith))
      have haff : (x5hi - x5lo) * num1At4 c1 y1 y2 y3 x4 x5 x6 =
          (x5hi - x5) * num1At4 c1 y1 y2 y3 x4 x5lo x6 +
          (x5 - x5lo) * num1At4 c1 y1 y2 y3 x4 x5hi x6 := by
        unfold num1At4 num1; ring
      have hsum : 0 < (x5hi - x5) * num1At4 c1 y1 y2 y3 x4 x5lo x6 +
          (x5 - x5lo) * num1At4 c1 y1 y2 y3 x4 x5hi x6 := by
        rcases eq_or_lt_of_le hx5.1 with rfl | hlt
        · nlinarith
        · have hA : 0 ≤ (x5hi - x5) * num1At4 c1 y1 y2 y3 x4 x5lo x6 := mul_nonneg (by linarith) ha.le
          have hB : 0 < (x5 - x5lo) * num1At4 c1 y1 y2 y3 x4 x5hi x6 := mul_pos (by linarith) hb
          linarith
      nlinarith
  -- Step 3: linear interpolation in c1
  have ha := hx5_step ((1754 : ℝ) / 10000) (Or.inl rfl)
  have hb := hx5_step ((1755 : ℝ) / 10000) (Or.inr rfl)
  have haff : ((1755 : ℝ) / 10000 - (1754 : ℝ) / 10000) * num1At4 const1 y1 y2 y3 x4 x5 x6 =
      ((1755 : ℝ) / 10000 - const1) * num1At4 ((1754 : ℝ) / 10000) y1 y2 y3 x4 x5 x6 +
      (const1 - (1754 : ℝ) / 10000) * num1At4 ((1755 : ℝ) / 10000) y1 y2 y3 x4 x5 x6 := by
    unfold num1At4 num1 rhoAt; ring
  have hsum : 0 < ((1755 : ℝ) / 10000 - const1) * num1At4 ((1754 : ℝ) / 10000) y1 y2 y3 x4 x5 x6 +
      (const1 - (1754 : ℝ) / 10000) * num1At4 ((1755 : ℝ) / 10000) y1 y2 y3 x4 x5 x6 := by
    rcases eq_or_lt_of_le hc1.1 with heq | hlt
    · rw [← heq]; nlinarith
    · have hA : 0 ≤ ((1755 : ℝ) / 10000 - const1) * num1At4 ((1754 : ℝ) / 10000) y1 y2 y3 x4 x5 x6 :=
        mul_nonneg (by linarith [hc1.2]) ha.le
      have hB : 0 < (const1 - (1754 : ℝ) / 10000) * num1At4 ((1755 : ℝ) / 10000) y1 y2 y3 x4 x5 x6 :=
        mul_pos (by linarith) hb
      linarith
  nlinarith

theorem num1_pos_S1 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 2.52) (h5 : 2 ≤ y5 ∧ y5 ≤ 3.01) (h6 : 2.52 ≤ y6 ∧ y6 ≤ 3.01) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  rw [← num1At4_eq_num1]
  refine num1At4_pos_of_x5_x6_c1 (x5lo := 400 / 100) (x5hi := 907 / 100) (x6lo := 635 / 100) (x6hi := 907 / 100)
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ?_
  intro c1 hc1 u5 hu5 u6 hu6
  have hx4 : ((400 : Int) : ℝ) / 100 ≤ y4 * y4 ∧ y4 * y4 ≤ (((400 + 236 : Int) : ℝ) / 100) := by
    constructor <;> norm_num <;> nlinarith
  rcases hc1 with rfl | rfl <;> rcases hu5 with rfl | rfl <;> rcases hu6 with rfl | rfl
  · simpa using num1At4_pos_of_cert (by decide) cert_S1_1754_400_635 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S1_1754_400_907 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S1_1754_907_635 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S1_1754_907_907 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S1_1755_400_635 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S1_1755_400_907 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S1_1755_907_635 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S1_1755_907_907 h1 h2 h3 hx4

theorem num1_pos_S2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.52 ≤ y4 ∧ y4 ≤ 3.01) (h5 : 2.52 ≤ y5 ∧ y5 ≤ 3.01) (h6 : 2.52 ≤ y6 ∧ y6 ≤ 3.01) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  rw [← num1At4_eq_num1]
  refine num1At4_pos_of_x5_x6_c1 (x5lo := 635 / 100) (x5hi := 907 / 100) (x6lo := 635 / 100) (x6hi := 907 / 100)
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ?_
  intro c1 hc1 u5 hu5 u6 hu6
  have hx4 : ((635 : Int) : ℝ) / 100 ≤ y4 * y4 ∧ y4 * y4 ≤ (((635 + 272 : Int) : ℝ) / 100) := by
    constructor <;> norm_num <;> nlinarith
  rcases hc1 with rfl | rfl <;> rcases hu5 with rfl | rfl <;> rcases hu6 with rfl | rfl
  · simpa using num1At4_pos_of_cert (by decide) cert_S2_1754_635_635 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S2_1754_635_907 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S2_1754_907_635 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S2_1754_907_907 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S2_1755_635_635 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S2_1755_635_907 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S2_1755_907_635 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S2_1755_907_907 h1 h2 h3 hx4

theorem num1_pos_S3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.52 ≤ y4 ∧ y4 ≤ 3.01) (h5 : 2.8284 ≤ y5 ∧ y5 ≤ 3.01) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  rw [← num1At4_eq_num1]
  refine num1At4_pos_of_x5_x6_c1 (x5lo := 799 / 100) (x5hi := 907 / 100) (x6lo := 400 / 100) (x6hi := 636 / 100)
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ?_
  intro c1 hc1 u5 hu5 u6 hu6
  have hx4 : ((635 : Int) : ℝ) / 100 ≤ y4 * y4 ∧ y4 * y4 ≤ (((635 + 272 : Int) : ℝ) / 100) := by
    constructor <;> norm_num <;> nlinarith
  rcases hc1 with rfl | rfl <;> rcases hu5 with rfl | rfl <;> rcases hu6 with rfl | rfl
  · simpa using num1At4_pos_of_cert (by decide) cert_S3_1754_799_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S3_1754_799_636 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S3_1754_907_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S3_1754_907_636 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S3_1755_799_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S3_1755_799_636 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S3_1755_907_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S3_1755_907_636 h1 h2 h3 hx4

theorem num1_pos_S4 {y1 y2 y3 y4 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 3.01 ≤ y4 ∧ y4 ≤ 3.166) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 3.01) (xrr y1 y2 2) := by
  rw [← num1At4_eq_num1]
  refine num1At4_pos_of_x5_x6_c1 (x5lo := 906 / 100) (x5hi := 907 / 100) (x6lo := 400 / 100) (x6hi := 400 / 100)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_
  intro c1 hc1 u5 hu5 u6 hu6
  have hx4 : ((906 : Int) : ℝ) / 100 ≤ y4 * y4 ∧ y4 * y4 ≤ (((906 + 97 : Int) : ℝ) / 100) := by
    constructor <;> norm_num <;> nlinarith
  rcases hc1 with rfl | rfl <;> rcases hu5 with rfl | rfl <;> rcases hu6 with rfl | rfl
  · simpa using num1At4_pos_of_cert (by decide) cert_S4_1754_906_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S4_1754_906_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S4_1754_907_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S4_1754_907_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S4_1755_906_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S4_1755_906_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S4_1755_907_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S4_1755_907_400 h1 h2 h3 hx4

theorem num1_pos_S5 {y1 y2 y3 y4 y5 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.52 ≤ y4 ∧ y4 ≤ 2.90) (h5 : 2.52 ≤ y5 ∧ y5 ≤ 3.01) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 2) := by
  rw [← num1At4_eq_num1]
  refine num1At4_pos_of_x5_x6_c1 (x5lo := 635 / 100) (x5hi := 907 / 100) (x6lo := 400 / 100) (x6hi := 400 / 100)
    ⟨by nlinarith, by nlinarith⟩ ⟨by norm_num, by norm_num⟩ ?_
  intro c1 hc1 u5 hu5 u6 hu6
  have hx4 : ((635 : Int) : ℝ) / 100 ≤ y4 * y4 ∧ y4 * y4 ≤ (((635 + 206 : Int) : ℝ) / 100) := by
    constructor <;> norm_num <;> nlinarith
  rcases hc1 with rfl | rfl <;> rcases hu5 with rfl | rfl <;> rcases hu6 with rfl | rfl
  · simpa using num1At4_pos_of_cert (by decide) cert_S5_1754_635_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S5_1754_635_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S5_1754_907_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S5_1754_907_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S5_1755_635_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S5_1755_635_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S5_1755_907_400 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S5_1755_907_400 h1 h2 h3 hx4

theorem num1_pos_S6 {y1 y2 y3 y4 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.52 ≤ y4 ∧ y4 ≤ 3.01) (h6 : 2.90 ≤ y6 ∧ y6 ≤ 3.01) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 2) (xrr y1 y2 y6) := by
  rw [← num1At4_eq_num1]
  refine num1At4_pos_of_x5_x6_c1 (x5lo := 400 / 100) (x5hi := 400 / 100) (x6lo := 841 / 100) (x6hi := 907 / 100)
    ⟨by norm_num, by norm_num⟩ ⟨by nlinarith, by nlinarith⟩ ?_
  intro c1 hc1 u5 hu5 u6 hu6
  have hx4 : ((635 : Int) : ℝ) / 100 ≤ y4 * y4 ∧ y4 * y4 ≤ (((635 + 272 : Int) : ℝ) / 100) := by
    constructor <;> norm_num <;> nlinarith
  rcases hc1 with rfl | rfl <;> rcases hu5 with rfl | rfl <;> rcases hu6 with rfl | rfl
  · simpa using num1At4_pos_of_cert (by decide) cert_S6_1754_400_841 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S6_1754_400_907 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S6_1754_400_841 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S6_1754_400_907 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S6_1755_400_841 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S6_1755_400_907 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S6_1755_400_841 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S6_1755_400_907 h1 h2 h3 hx4

theorem num1_pos_S7 {y1 y2 y3 y4 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 3.01 ≤ y4 ∧ y4 ≤ 3.237) (h6 : 3.01 ≤ y6 ∧ y6 ≤ 3.237) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 2) (xrr y1 y2 y6) := by
  rw [← num1At4_eq_num1]
  refine num1At4_pos_of_x5_x6_c1 (x5lo := 400 / 100) (x5hi := 400 / 100) (x6lo := 906 / 100) (x6hi := 1048 / 100)
    ⟨by norm_num, by norm_num⟩ ⟨by nlinarith, by nlinarith⟩ ?_
  intro c1 hc1 u5 hu5 u6 hu6
  have hx4 : ((906 : Int) : ℝ) / 100 ≤ y4 * y4 ∧ y4 * y4 ≤ (((906 + 142 : Int) : ℝ) / 100) := by
    constructor <;> norm_num <;> nlinarith
  rcases hc1 with rfl | rfl <;> rcases hu5 with rfl | rfl <;> rcases hu6 with rfl | rfl
  · simpa using num1At4_pos_of_cert (by decide) cert_S7_1754_400_906 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S7_1754_400_1048 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S7_1754_400_906 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S7_1754_400_1048 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S7_1755_400_906 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S7_1755_400_1048 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S7_1755_400_906 h1 h2 h3 hx4
  · simpa using num1At4_pos_of_cert (by decide) cert_S7_1755_400_1048 h1 h2 h3 hx4

theorem num1_sym23 (e1 e2 e3 a2 b2 c2 : ℝ) :
    num1 e1 e2 e3 a2 b2 c2 = num1 e1 e3 e2 a2 c2 b2 := by
  unfold num1; ring

/-- Generic `taum` downward pinning helpers (`y4`, `y5`, `y6`). -/
theorem taum_pin_y4 {y1 y2 y3 lo y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hlo : 0 < lo) (hle : lo ≤ y4)
    (hbox : ∀ c ∈ Set.Icc lo y4, 0 < deltaY y1 y2 y3 c y5 y6 ∧ 0 < upsX (y2 * y2) (y3 * y3) (c * c))
    (hnum : ∀ c ∈ Set.Ioo lo y4, 0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 c) (xrr y1 y3 y5) (xrr y1 y2 y6)) :
    taum y1 y2 y3 lo y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 := by
  have hm := taumCombo_monoOn_y4 0 y1 y2 y3 lo y4 y5 y6 hy1 hy2 hy3 hlo hle hbox
    (by simpa only [add_zero] using hnum)
  have hstep := hm ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  simpa only [zero_mul, add_zero] using hstep

theorem taum_pin_y5 {y1 y2 y3 y4 lo y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hlo : 0 < lo) (hle : lo ≤ y5)
    (hbox : ∀ c ∈ Set.Icc lo y5, 0 < deltaY y1 y2 y3 y4 c y6 ∧ 0 < upsX (y1 * y1) (y3 * y3) (c * c))
    (hnum : ∀ c ∈ Set.Ioo lo y5, 0 < num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 c) (xrr y1 y2 y6) (xrr y2 y3 y4)) :
    taum y1 y2 y3 y4 lo y6 ≤ taum y1 y2 y3 y4 y5 y6 := by
  have hm := taumCombo_monoOn_y5 0 y1 y2 y3 y4 lo y5 y6 hy1 hy2 hy3 hlo hle hbox
    (by simpa only [add_zero] using hnum)
  have hstep := hm ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  simpa only [zero_mul, add_zero] using hstep

theorem taum_pin_y6 {y1 y2 y3 y4 y5 lo y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hlo : 0 < lo) (hle : lo ≤ y6)
    (hbox : ∀ c ∈ Set.Icc lo y6, 0 < deltaY y1 y2 y3 y4 y5 c ∧ 0 < upsX (y1 * y1) (y2 * y2) (c * c))
    (hnum : ∀ c ∈ Set.Ioo lo y6, 0 < num1 (rho y3) (rho y1) (rho y2) (xrr y1 y2 c) (xrr y2 y3 y4) (xrr y1 y3 y5)) :
    taum y1 y2 y3 y4 y5 lo ≤ taum y1 y2 y3 y4 y5 y6 := by
  have hm := taumCombo_monoOn_y6 0 y1 y2 y3 y4 y5 lo y6 hy1 hy2 hy3 hlo hle hbox
    (by simpa only [add_zero] using hnum)
  have hstep := hm ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  simpa only [zero_mul, add_zero] using hstep

/-! ## 3. Box B (`5708`, `1586`, `5429`) hull and linear lower bounds -/

private theorem deltaX_sym126 (a b c d e f : ℝ) :
    deltaX a b c d e f = deltaX c a b f d e := by unfold deltaX; ring

theorem boxB_d126_gt20_of_ge229 {y1 y2 y6 : ℝ}
    (h1 : 2.29 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h6 : 3.01 ≤ y6 ∧ y6 ≤ 3.237) :
    20 < deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 (y6 * y6) := by
  let t : Fin 3 → ℝ := ![(1000 * y1 - 2290) / 230, (1000 * y2 - 2000) / 520, (1000 * y6 - 3010) / 227]
  have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> (dsimp [t]; constructor <;> linarith)
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound [polyBoxBOut] [degBoxBOut] (.leaf [(0, 1)])
    cert_BoxBOut.1 cert_BoxBOut.2 t ht
  simp only [List.mem_singleton] at hp; subst hp
  have hev : evalPoly polyBoxBOut t =
      (1000000000000000000 : ℝ) * (deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 (y6 * y6) - 20) := by
    unfold polyBoxBOut
    simp only [c_evalPoly_sub, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp [t]; push_cast; unfold deltaX; ring
  rw [hev] at hpos; linarith

theorem boxB_d126_L126_gt20 {y1 y2 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.29) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.29) :
    20 < deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4
      ((1.04 + 0.5 * y1 + 0.5 * y2) * (1.04 + 0.5 * y1 + 0.5 * y2)) := by
  let t : Fin 2 → ℝ := ![(200 * y1 - 400) / 58, (200 * y2 - 400) / 58]
  have ht : ∀ i : Fin 2, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> (dsimp [t]; constructor <;> linarith)
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound [polyBoxBL126] [degBoxB2] (.leaf [(0, 1)])
    cert_BoxBL126.1 cert_BoxBL126.2 t ht
  simp only [List.mem_singleton] at hp; subst hp
  have hev : evalPoly polyBoxBL126 t =
      (64000000000000 : ℝ) * (deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4
        ((1.04 + 0.5 * y1 + 0.5 * y2) * (1.04 + 0.5 * y1 + 0.5 * y2)) - 20) := by
    unfold polyBoxBL126
    simp only [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp [t]; push_cast; unfold deltaX; ring
  rw [hev] at hpos; linarith

theorem boxB_d126_305_gt20 {y1 y2 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.29) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.29) :
    20 < deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 (3.05 * 3.05) := by
  let t : Fin 2 → ℝ := ![(100 * y1 - 200) / 29, (100 * y2 - 200) / 29]
  have ht : ∀ i : Fin 2, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> (dsimp [t]; constructor <;> linarith)
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound [polyBoxB305] [degBoxB2] (.leaf [(0, 1)])
    cert_BoxB305.1 cert_BoxB305.2 t ht
  simp only [List.mem_singleton] at hp; subst hp
  have hev : evalPoly polyBoxB305 t =
      (1000000000000 : ℝ) * (deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 (3.05 * 3.05) - 20) := by
    unfold polyBoxB305
    simp only [c_evalPoly_sub, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp [t]; push_cast; unfold deltaX; ring
  rw [hev] at hpos; linarith

theorem boxB_d126_hull {y1 y2 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h6 : 3.01 ≤ y6 ∧ y6 ≤ 3.237)
    (hle : deltaX (y1 * y1) (y2 * y2) (4 * h0 * h0) 4 4 (y6 * y6) ≤ 20) :
    y1 ≤ 2.29 ∧ y2 ≤ 2.29 ∧ 1.04 + 0.5 * y1 + 0.5 * y2 ≤ y6 ∧ 3.05 ≤ y6 := by
  have hh0 : (4 : ℝ) * h0 * h0 = 2.52 * 2.52 := by norm_num [h0]
  rw [hh0] at hle
  have hy1 : y1 ≤ 2.29 := by
    by_contra hgt; push Not at hgt
    linarith [boxB_d126_gt20_of_ge229 ⟨hgt.le, h1.2⟩ h2 h6]
  have hy2 : y2 ≤ 2.29 := by
    by_contra hgt; push Not at hgt
    have hsw : deltaX (y2 * y2) (y1 * y1) (2.52 * 2.52) 4 4 (y6 * y6) =
        deltaX (y1 * y1) (y2 * y2) (2.52 * 2.52) 4 4 (y6 * y6) := by unfold deltaX; ring
    linarith [boxB_d126_gt20_of_ge229 ⟨hgt.le, h2.2⟩ h1 h6]
  have hneg : ∀ u, 3.01 ≤ u → u ≤ 3.5 →
      0 < -deltaX4 (2.52 * 2.52) (y1 * y1) (y2 * y2) (u * u) 4 4 := by
    intro u hu1 _
    have := deltaX4_44_neg (x1 := 2.52 * 2.52) (x2 := y1 * y1) (x3 := y2 * y2) (x4 := u * u)
      (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    linarith
  have hL : 1.04 + 0.5 * y1 + 0.5 * y2 ≤ y6 := by
    by_contra hlt; push Not at hlt
    have hgt := boxB_d126_L126_gt20 ⟨h1.1, hy1⟩ ⟨h2.1, hy2⟩
    rw [deltaX_sym126] at hle hgt
    have hdec := deltaX_ear_lt_of_lt (s1 := 2.52 * 2.52) (a := y1) (b := y2)
      (by linarith) hlt (hneg y6 h6.1 (by linarith)) (hneg _ (by linarith) (by linarith))
    linarith
  have h305 : 3.05 ≤ y6 := by
    by_contra hlt; push Not at hlt
    have hgt := boxB_d126_305_gt20 ⟨h1.1, hy1⟩ ⟨h2.1, hy2⟩
    rw [deltaX_sym126] at hle hgt
    have hdec := deltaX_ear_lt_of_lt (s1 := 2.52 * 2.52) (a := y1) (b := y2)
      (by linarith) hlt (hneg y6 h6.1 (by linarith)) (hneg 3.05 (by norm_num) (by norm_num))
    linarith
  exact ⟨hy1, hy2, hL, h305⟩

/-- Wing-symmetric twin of `BoxBMono.box135_taum_lower_y6`:
on `y1, y2 ≤ 2.29, y6 ≥ 3.05`, `taum(3.01) + 0.15 * (y5 - 3.01) ≤ taum(y5)`. -/
theorem box126_taum_lower_y5_229 {y1 y2 y3 y5 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ 2.29)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ 2.29)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ 2.52)
    (h5l : (3.01 : ℝ) ≤ y5) (h5h : y5 ≤ 3.237)
    (h6l : (3.05 : ℝ) ≤ y6) (h6h : y6 ≤ 3.237) :
    taum y1 y2 y3 2 3.01 y6 + (0.15 : ℝ) * (y5 - 3.01) ≤ taum y1 y2 y3 2 y5 y6 := by
  have h := box135_taum_lower_y6 (y1 := y1) (y2 := y3) (y3 := y2) (y5 := y6) (y6 := y5)
    h1l (by norm_num; linarith) h3l (by norm_num; linarith) h2l (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
  rw [Kepler.Nli.Has140.taum_swap23 y1 y2 y3 2 ((301 : ℝ) / 100) y6,
      Kepler.Nli.Has140.taum_swap23 y1 y2 y3 2 y5 y6] at h
  have e1 : ((301 : ℝ) / 100) = (3.01 : ℝ) := by norm_num
  have e2 : ((15 : ℝ) / 100) = (0.15 : ℝ) := by norm_num
  rw [e1, e2] at h; exact h

/-- `5429238960` linear lower bound:
`-0.052 + 0.30*(y1 - 2) + 0.24*(y3 - 2) ≤ 0.15*(y5 - 3.01) + mud135xV1_t11 2 2 2 - sol0`. -/
theorem boxB_5429_linear_lb {y1 y3 y5 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.29) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h5 : 3.01 ≤ y5 ∧ y5 ≤ 3.237) :
    (-0.052 : ℝ) + 0.30 * (y1 - 2) + 0.24 * (y3 - 2) ≤
      0.15 * (y5 - 3.01) +
        muY_t11 2 y1 y3 * Real.sqrt (deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4) - sol0 := by
  let t : Fin 3 → ℝ := ![(1000 * y1 - 2000) / 290, (1000 * y3 - 2000) / 520, (1000 * y5 - 3010) / 227]
  have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> (dsimp [t]; constructor <;> linarith)
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound [poly5429LB] [deg5429LB] (.leaf [(0, 1)])
    cert_5429LB.1 cert_5429LB.2 t ht
  simp only [List.mem_singleton] at hp; subst hp
  set A : ℝ := (-0.052 : ℝ) + 0.551286 + 0.30 * (y1 - 2) + 0.24 * (y3 - 2) - 0.15 * (y5 - 3.01)
  have hev : evalPoly poly5429LB t =
      (10000000000000000000000000000 : ℝ) *
        (muY_t11 2 y1 y3 ^ 2 * deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4 - A ^ 2) := by
    unfold poly5429LB
    simp only [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_mul, c_evalPoly_pDeltaX,
      c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp [t, A]; push_cast; unfold muY_t11 deltaX; ring
  rw [hev] at hpos
  have hsq : A ^ 2 < muY_t11 2 y1 y3 ^ 2 * deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4 := by linarith
  have hmu : 0 < muY_t11 2 y1 y3 := by unfold muY_t11; linarith
  have hd_nn : 0 ≤ deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4 := by
    by_contra hneg; push Not at hneg
    nlinarith [sq_nonneg A, sq_nonneg (muY_t11 2 y1 y3)]
  have hrt : A ≤ muY_t11 2 y1 y3 * Real.sqrt (deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4) := by
    by_cases hA : A ≤ 0
    · exact le_trans hA (mul_nonneg hmu.le (Real.sqrt_nonneg _))
    · push Not at hA
      have hprod_sq : (muY_t11 2 y1 y3 * Real.sqrt (deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4)) ^ 2 =
          muY_t11 2 y1 y3 ^ 2 * deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4 := by
        rw [mul_pow, Real.sq_sqrt hd_nn]
      nlinarith [mul_nonneg hmu.le (Real.sqrt_nonneg (deltaX (y1 * y1) 4 (y3 * y3) 4 (y5 * y5) 4))]
  have hsol := sol0_bounds.2
  dsimp [A] at hrt
  linarith

/-- `1586903463` airtight lower bound on `flatTerm2_135x_t11 20 4 4` (with `y5` slope canceling `5/4`!):
`-0.271 + 0.848*(y1 - 2) + 0.848*(y3 - 2) + (5/4)*(3.237 - y5) ≤ flatTerm2_135x_t11 20 4 4`. -/
theorem boxB_1586_flatTerm2_lb {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.29) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.29) (h5 : 3.01 ≤ y5 ∧ y5 ≤ 3.237) :
    (-0.271 : ℝ) + 0.848 * (y1 - 2) + 0.848 * (y3 - 2) + (5 / 4 : ℝ) * (3.237 - y5) ≤
      yOfX (flatTerm2_135x_t11 20 4 4) y1 y2 y3 y4 y5 y6 := by
  let t : Fin 3 → ℝ := ![(10000 * y1 - 20000) / 2900, (10000 * y3 - 20000) / 2900, (10000 * y5 - 30100) / 2270]
  have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> (dsimp [t]; constructor <;> linarith)
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound [poly1586Le] [deg1586Le] (.leaf [(0, 1)])
    cert_1586Le.1 cert_1586Le.2 t ht
  simp only [List.mem_singleton] at hp; subst hp
  set Le : ℝ := (2.265 : ℝ) + 0.80 * (y1 - 2) + 0.80 * (y3 - 2) + 1.20 * (3.237 - y5)
  have hev : evalPoly poly1586Le t =
      (15625000000000000000000 : ℝ) *
        (deltaX (Le * Le) (y1 * y1) (y3 * y3) (y5 * y5) 4 4 - 20) := by
    unfold poly1586Le
    simp only [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp [t, Le]; push_cast; unfold deltaX; ring
  rw [hev] at hpos
  have hd : (20 : ℝ) ≤ deltaX (Le * Le) (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := by linarith
  have hLe_nn : 0 ≤ Le := by dsimp [Le]; linarith
  have hft : flatTerm_t11 Le ≤ yOfX (flatTerm2_135x_t11 20 4 4) y1 y2 y3 y4 y5 y6 := by
    unfold yOfX flatTerm2_135x_t11
    exact flatTermX_edge2_ge hLe_nn (by nlinarith : 0 < y5 * y5) hd
  -- Bound flatTerm_t11 Le = (sol0 / 0.52) * (Le - 2.52) using sol0 ∈ [0.551285, 0.551286]
  have hsol := sol0_bounds
  have hden : (2 : ℝ) * h0 - 2 = (52 : ℝ) / 100 := by norm_num [h0]
  have hrat_lo : (1.06016 : ℝ) ≤ sol0 / ((2 : ℝ) * h0 - 2) := by rw [hden]; linarith
  have hrat_hi : sol0 / ((2 : ℝ) * h0 - 2) ≤ (1.06017 : ℝ) := by rw [hden]; linarith
  have hft_eq : flatTerm_t11 Le = (sol0 / ((2 : ℝ) * h0 - 2)) * (Le - 2.52) := by
    unfold flatTerm_t11
    have h252 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
    rw [h252]; ring
  have hlin : (-0.271 : ℝ) + 0.848 * (y1 - 2) + 0.848 * (y3 - 2) + (5 / 4 : ℝ) * (3.237 - y5) ≤
      (sol0 / ((2 : ℝ) * h0 - 2)) * (Le - 2.52) := by
    dsimp [Le]
    have h1nn : 0 ≤ y1 - 2 := by linarith
    have h3nn : 0 ≤ y3 - 2 := by linarith
    have h5nn : 0 ≤ 3.237 - y5 := by linarith
    nlinarith
  linarith

/-! ## 4. `2314572187`, `7796879304`, and `5202826650_a` barrier & bridge lemmas -/

theorem delta_u4_2314_lt_80 {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) :
    deltaX (y1 * y1) (y2 * y2) (y3 * y3) (u4_2314 y1 y2 y3 * u4_2314 y1 y2 y3) 4 4 < 80 := by
  let t : Fin 3 → ℝ := ![(5000 * y1 - 10000) / 2600, (5000 * y2 - 10000) / 2600, (5000 * y3 - 10000) / 2600]
  have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> (dsimp [t]; constructor <;> linarith)
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound [poly2314U4] [deg7796] (.leaf [(0, 1)])
    cert_2314U4.1 cert_2314U4.2 t ht
  simp only [List.mem_singleton] at hp; subst hp
  have hev : evalPoly poly2314U4 t =
      (244140625000000000000 : ℝ) *
        (80 - deltaX (y1 * y1) (y2 * y2) (y3 * y3) (u4_2314 y1 y2 y3 * u4_2314 y1 y2 y3) 4 4) := by
    unfold poly2314U4
    simp only [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp [t]; push_cast; unfold u4_2314 deltaX; ring
  rw [hev] at hpos; linarith

theorem delta_l4_7796_gt_80 {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) :
    80 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (l4_7796 y1 y2 y3 * l4_7796 y1 y2 y3) 4 4 := by
  let t : Fin 3 → ℝ := ![(5000 * y1 - 10000) / 2600, (5000 * y2 - 10000) / 2600, (5000 * y3 - 10000) / 2600]
  have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> (dsimp [t]; constructor <;> linarith)
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound [poly7796L4] [deg7796] (.leaf [(0, 1)])
    cert_7796L4.1 cert_7796L4.2 t ht
  simp only [List.mem_singleton] at hp; subst hp
  have hev : evalPoly poly7796L4 t =
      (244140625000000000000 : ℝ) *
        (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (l4_7796 y1 y2 y3 * l4_7796 y1 y2 y3) 4 4 - 80) := by
    unfold poly7796L4
    simp only [c_evalPoly_sub, c_evalPoly_add, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp [t]; push_cast; unfold l4_7796 deltaX; ring
  rw [hev] at hpos; linarith

theorem delta_h4_7796_lt_0 {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) :
    deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((l4_7796 y1 y2 y3 + 0.34) * (l4_7796 y1 y2 y3 + 0.34)) 4 4 < 0 := by
  let t : Fin 3 → ℝ := ![(5000 * y1 - 10000) / 2600, (5000 * y2 - 10000) / 2600, (5000 * y3 - 10000) / 2600]
  have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> (dsimp [t]; constructor <;> linarith)
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound [poly7796H4] [deg7796] (.leaf [(0, 1)])
    cert_7796H4.1 cert_7796H4.2 t ht
  simp only [List.mem_singleton] at hp; subst hp
  have hev : evalPoly poly7796H4 t =
      -(244140625000000000000 : ℝ) *
        deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((l4_7796 y1 y2 y3 + 0.34) * (l4_7796 y1 y2 y3 + 0.34)) 4 4 := by
    unfold poly7796H4
    simp only [c_evalPoly_neg, c_evalPoly_add, c_evalPoly_pDeltaX, c_evalPoly_pSq, c_evalPoly_const, c_evalPoly_pLin]
    dsimp [t]; push_cast; unfold l4_7796 deltaX; ring
  rw [hev] at hpos; linarith

theorem deltaX4_l4_7796_neg {y1 y2 y3 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (l4_7796 y1 y2 y3 * l4_7796 y1 y2 y3) 4 4 < 0 := by
  have hl4 : (2.83 : ℝ) ≤ l4_7796 y1 y2 y3 := by unfold l4_7796; linarith
  exact deltaX4_44_neg (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    (by nlinarith) (by nlinarith) (by nlinarith)

/-- Exact identity relating `taum` and `tauResidualX_t11` on `y5 = y6 = 2` (for 0-leaf `5202826650_a`!):
when `y1 = 2.52`, `flatTermX_t11 (y1*y1) = 0`, so `taum = √Δ * tauResidualX_t11`! -/
theorem taum_eq_sqrt_mul_tauResidualX_252 {y2 y3 y4 : ℝ}
    (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4)
    (hd1 : deltaX4 (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 < 0)
    (hd2 : 0 < deltaX4 (y2 * y2) (y3 * y3) (2.52 * 2.52) 4 4 (y4 * y4))
    (hd3 : 0 < deltaX4 (y3 * y3) (2.52 * 2.52) (y2 * y2) 4 (y4 * y4) 4) :
    taum 2.52 y2 y3 y4 2 2 =
      Real.sqrt (deltaX (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4) *
        tauResidualX_t11 (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by
  have h1 : (0 : ℝ) < 2.52 := by norm_num
  have h4eq : (4 : ℝ) = 2 * 2 := by norm_num
  have hD' : 0 < deltaX (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) (2 * 2) (2 * 2) := by rwa [← h4eq]
  rw [← Kepler.Nli.T11Direct.K2Flat56Sound.taumX4Atn_eq_taum h1 hy2 hy3 hD']
  unfold Kepler.Nli.T11Direct.K2Flat56Sound.taumX4Atn tauResidualX_t11
    rotate2_t11 rotate3_t11 rhazimXDivSqrtdeltaPosbranch_t11 dihXDivSqrtdeltaPosbranch_t11
  -- Express each `Real.arctan (-d4 / (2*y*√Δ))` via `matan_t11 (4*x*Δ / d4^2)`!
  set D := deltaX (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4
  set sD := Real.sqrt D
  have hsD : 0 < sD := Real.sqrt_pos.mpr hD
  have hrot2 : deltaX (y2 * y2) (y3 * y3) (2.52 * 2.52) 4 4 (y4 * y4) = D := by dsimp [D]; unfold deltaX; ring
  have hrot3 : deltaX (y3 * y3) (2.52 * 2.52) (y2 * y2) 4 (y4 * y4) 4 = D := by dsimp [D]; unfold deltaX; ring
  have hs1 : Real.sqrt (2.52 * 2.52) = 2.52 := Real.sqrt_mul_self (by norm_num)
  have hs2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self hy2.le
  have hs3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self hy3.le
  have hsq41 : Real.sqrt (4 * (2.52 * 2.52)) = 2 * 2.52 := by
    rw [show (4 : ℝ) * (2.52 * 2.52) = (2 * 2.52) * (2 * 2.52) by ring]; exact Real.sqrt_mul_self (by norm_num)
  have hsq42 : Real.sqrt (4 * (y2 * y2)) = 2 * y2 := by
    rw [show (4 : ℝ) * (y2 * y2) = (2 * y2) * (2 * y2) by ring]; exact Real.sqrt_mul_self (by linarith)
  have hsq43 : Real.sqrt (4 * (y3 * y3)) = 2 * y3 := by
    rw [show (4 : ℝ) * (y3 * y3) = (2 * y3) * (2 * y3) by ring]; exact Real.sqrt_mul_self (by linarith)
  have hsp1 : Real.sqrt (4 * (2.52 * 2.52) * D) = 2 * 2.52 * sD := by
    rw [show (4 : ℝ) * (2.52 * 2.52) = (2 * 2.52) * (2 * 2.52) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by norm_num)]
  have hsp2 : Real.sqrt (4 * (y2 * y2) * D) = 2 * y2 * sD := by
    rw [show (4 : ℝ) * (y2 * y2) = (2 * y2) * (2 * y2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by linarith)]
  have hsp3 : Real.sqrt (4 * (y3 * y3) * D) = 2 * y3 * sD := by
    rw [show (4 : ℝ) * (y3 * y3) = (2 * y3) * (2 * y3) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by linarith)]
  -- For d4 < 0: π/2 + arctan(-d4 / (2*y*sD)) = π + sD * (2*y / d4 * matan_t11 (4*y^2*D / d4^2))
  have hatn_neg : ∀ {y d : ℝ}, 0 < y → d < 0 →
      Real.pi / 2 + Real.arctan (-d / (2 * y * sD)) =
        Real.pi + sD * (2 * y / d * matan_t11 (4 * (y * y) * D / d ^ 2)) := by
    intro y d hy hd
    have hpos : 0 < -d / (2 * y * sD) := div_pos (by linarith) (by positivity)
    have hinv := Real.arctan_inv_of_pos hpos
    have heq : (-d / (2 * y * sD))⁻¹ = 2 * y * sD / (-d) := by field_simp
    rw [heq] at hinv
    have hu : 0 < 4 * (y * y) * D / d ^ 2 := div_pos (by positivity) (sq_pos_of_neg hd)
    have hm : matan_t11 (4 * (y * y) * D / d ^ 2) =
        Real.arctan (2 * y * sD / (-d)) / (2 * y * sD / (-d)) := by
      unfold matan_t11
      rw [if_neg hu.ne', if_pos hu]
      have hd_sq : Real.sqrt (d ^ 2) = -d := by
        rw [show d ^ 2 = (-d) * (-d) by ring]; exact Real.sqrt_mul_self (by linarith)
      have htop : Real.sqrt (4 * (y * y) * D) = 2 * y * sD := by
        rw [show (4 : ℝ) * (y * y) * D = (2 * y * sD) * (2 * y * sD) by
          calc (4 : ℝ) * (y * y) * D = (2 * y) ^ 2 * sD ^ 2 := by rw [Real.sq_sqrt hD.le]; ring
            _ = (2 * y * sD) * (2 * y * sD) := by ring]
        exact Real.sqrt_mul_self (by positivity)
      rw [Real.sqrt_div (by positivity), htop, hd_sq]
    rw [hm]
    have hne1 : d ≠ 0 := hd.ne; have hne2 : y ≠ 0 := hy.ne'; have hne3 : sD ≠ 0 := hsD.ne'
    have h1' : Real.arctan (-d / (2 * y * sD)) = Real.pi / 2 - Real.arctan (2 * y * sD / (-d)) := by linarith
    rw [h1']; field_simp [hne1, hne2, hne3]; ring
  -- For d4 > 0: π/2 + arctan(-d4 / (2*y*sD)) = sD * (2*y / d4 * matan_t11 (4*y^2*D / d4^2))
  have hatn_pos : ∀ {y d : ℝ}, 0 < y → 0 < d →
      Real.pi / 2 + Real.arctan (-d / (2 * y * sD)) =
        sD * (2 * y / d * matan_t11 (4 * (y * y) * D / d ^ 2)) := by
    intro y d hy hd
    have hpos : 0 < d / (2 * y * sD) := div_pos hd (by positivity)
    have hneg : -d / (2 * y * sD) = -(d / (2 * y * sD)) := by ring
    rw [hneg, Real.arctan_neg]
    have hinv := Real.arctan_inv_of_pos hpos
    have heq : (d / (2 * y * sD))⁻¹ = 2 * y * sD / d := by field_simp
    rw [heq] at hinv
    have hsub : Real.pi / 2 + -Real.arctan (d / (2 * y * sD)) = Real.arctan (2 * y * sD / d) := by linarith
    rw [hsub]
    have hu : 0 < 4 * (y * y) * D / d ^ 2 := div_pos (by positivity) (sq_pos_of_pos hd)
    have hm : matan_t11 (4 * (y * y) * D / d ^ 2) =
        Real.arctan (2 * y * sD / d) / (2 * y * sD / d) := by
      unfold matan_t11
      rw [if_neg hu.ne', if_pos hu]
      have hd_sq : Real.sqrt (d ^ 2) = d := Real.sqrt_sq hd.le
      have htop : Real.sqrt (4 * (y * y) * D) = 2 * y * sD := by
        rw [show (4 : ℝ) * (y * y) * D = (2 * y * sD) * (2 * y * sD) by
          calc (4 : ℝ) * (y * y) * D = (2 * y) ^ 2 * sD ^ 2 := by rw [Real.sq_sqrt hD.le]; ring
            _ = (2 * y * sD) * (2 * y * sD) := by ring]
        exact Real.sqrt_mul_self (by positivity)
      rw [Real.sqrt_div (by positivity), htop, hd_sq]
    rw [hm]
    have hne1 : d ≠ 0 := hd.ne'; have hne2 : y ≠ 0 := hy.ne'; have hne3 : sD ≠ 0 := hsD.ne'
    field_simp [hne1, hne2, hne3]
  dsimp only
  rw [← h4eq]
  change (1 + const1 * (25 / 13) * (2.52 - 2)) *
      (Real.pi / 2 + Real.arctan (-deltaX4 (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 /
        Real.sqrt (4 * (2.52 * 2.52) * D))) +
    (1 + const1 * (25 / 13) * (y2 - 2)) *
      (Real.pi / 2 + Real.arctan (-deltaX4 (y2 * y2) (y3 * y3) (2.52 * 2.52) 4 4 (y4 * y4) /
        Real.sqrt (4 * (y2 * y2) * D))) +
    (1 + const1 * (25 / 13) * (y3 - 2)) *
      (Real.pi / 2 + Real.arctan (-deltaX4 (y3 * y3) (2.52 * 2.52) (y2 * y2) 4 (y4 * y4) 4 /
        Real.sqrt (4 * (y3 * y3) * D))) -
    (1 + const1) * Real.pi = _
  rw [hsp1, hsp2, hsp3, hs1, hs2, hs3, hsq41, hsq42, hsq43, hrot2, hrot3,
      hatn_neg h1 hd1, hatn_pos hy2 hd2, hatn_pos hy3 hd3,
      Kepler.Nli.T11Direct.PadeMatan.rhoICD_eq_cLy 2.52,
      Kepler.Nli.T11Direct.PadeMatan.rhoICD_eq_cLy y2,
      Kepler.Nli.T11Direct.PadeMatan.rhoICD_eq_cLy y3]
  ring

/-! ## 5. `9563139965_d` 5D K2 derivative bounds & interior-point MVT pinning -/

theorem deriv_y5_le_of_cert {lo hi : Fin 5 → CQR} {t : CTree 5} {twoM : CQR}
    (hchk : checkTree (fun _ sq => mk9563dDerivDag5D twoM true sq) .none lo hi t = true)
    {y1 y2 y3 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6))
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hx : ∀ i : Fin 5, cqrToR (lo i) ≤ (![y1, y2, y3, y5, y6] : Fin 5 → ℝ) i ∧
                        (![y1, y2, y3, y5, y6] : Fin 5 → ℝ) i ≤ cqrToR (hi i)) :
    num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * y5 /
      (2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5) * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6))) ≤
      cqrToR twoM / 2 := by
  obtain ⟨_, sq, hpos⟩ := checkTree_sound (fun _ sq => mk9563dDerivDag5D twoM true sq) .none lo hi t hchk
    ![y1, y2, y3, y5, y6] hx trivial
  obtain ⟨rs, hev⟩ := eval_mk9563dDerivDag5D twoM true sq y1 y2 y3 y5 y6 hy1.ne' hy2.ne' hy3.ne'
  have hlt := hpos _ rs hev
  simp only [↓reduceIte] at hlt
  have hx5 := (xrr_bounds_2_p22 y1 y3 y5 hy1 hy3 hy5).mp hu5
  have hden : 0 < 2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5) * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6)) := by
    have h16 : 0 < 16 - xrr y1 y3 y5 := by linarith [hx5.2]
    have hsd : 0 < Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6)) := Real.sqrt_pos.mpr hD
    have hv : 0 < xrr y1 y3 y5 := hx5.1
    positivity
  rw [div_le_iff₀ hden]; linarith

theorem deriv_y5_ge_of_cert {lo hi : Fin 5 → CQR} {t : CTree 5} {twoM : CQR}
    (hchk : checkTree (fun _ sq => mk9563dDerivDag5D twoM false sq) .none lo hi t = true)
    {y1 y2 y3 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6))
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hx : ∀ i : Fin 5, cqrToR (lo i) ≤ (![y1, y2, y3, y5, y6] : Fin 5 → ℝ) i ∧
                        (![y1, y2, y3, y5, y6] : Fin 5 → ℝ) i ≤ cqrToR (hi i)) :
    cqrToR twoM / 2 ≤
    num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * y5 /
      (2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5) * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6))) := by
  obtain ⟨_, sq, hpos⟩ := checkTree_sound (fun _ sq => mk9563dDerivDag5D twoM false sq) .none lo hi t hchk
    ![y1, y2, y3, y5, y6] hx trivial
  obtain ⟨rs, hev⟩ := eval_mk9563dDerivDag5D twoM false sq y1 y2 y3 y5 y6 hy1.ne' hy2.ne' hy3.ne'
  have hlt := hpos _ rs hev
  simp only [Bool.false_eq_true, ↓reduceIte] at hlt
  have hx5 := (xrr_bounds_2_p22 y1 y3 y5 hy1 hy3 hy5).mp hu5
  have hden : 0 < 2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5) * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6)) := by
    have h16 : 0 < 16 - xrr y1 y3 y5 := by linarith [hx5.2]
    have hsd : 0 < Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6)) := Real.sqrt_pos.mpr hD
    have hv : 0 < xrr y1 y3 y5 := hx5.1
    positivity
  rw [le_div_iff₀ hden]; linarith

/-- MVT interior-point pinning in `y5` for `taum(y1,y2,y3,3,y5,y6) - 0.5*y5`:
given `∀ q ∈ [a5, b5], mLo ≤ ∂taum/∂y5(q) ≤ mHi` and `p5 ∈ [a5, b5]`,
for any `y5 ∈ [a5, b5]`,
`taum(p5) - 0.5*p5 - max (max 0 (mHi - 0.5) * (p5 - a5)) (max 0 (0.5 - mLo) * (b5 - p5)) ≤ taum(y5) - 0.5*y5`! -/
theorem taum_sub_half_pin_y5 {y1 y2 y3 a5 b5 p5 y5 y6 mLo mHi pen : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (ha5 : 0 < a5)
    (hp5 : a5 ≤ p5 ∧ p5 ≤ b5) (hy5 : a5 ≤ y5 ∧ y5 ≤ b5)
    (hbox : ∀ q ∈ Set.Icc a5 b5, 0 < deltaY y1 y2 y3 3 q y6 ∧ 0 < upsX (y1 * y1) (y3 * y3) (q * q))
    (hderivLo : p5 < b5 → ∀ q ∈ Set.Icc a5 b5,
      mLo ≤ num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * q /
        (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 3 q y6)))
    (hderivHi : a5 < p5 → ∀ q ∈ Set.Icc a5 b5,
      num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * q /
        (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 3 q y6)) ≤ mHi)
    (hpenL : (mHi - 0.5) * (p5 - a5) ≤ pen)
    (hpenR : (0.5 - mLo) * (b5 - p5) ≤ pen)
    (hpen0 : 0 ≤ pen) :
    taum y1 y2 y3 3 p5 y6 - 0.5 * p5 - pen ≤ taum y1 y2 y3 3 y5 y6 - 0.5 * y5 := by
  have hd_at : ∀ q ∈ Set.Icc a5 b5,
      HasDerivAt (fun t => taum y1 y2 y3 3 t y6)
        (num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * q /
          (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 3 q y6))) q := by
    intro q hq
    have h := taumCombo_hasDerivAt_y5 0 y1 y2 y3 3 q y6 hy1 hy2 hy3 (by linarith [hq.1])
      (hbox q hq).1 (hbox q hq).2
    simp only [zero_mul, add_zero] at h
    have hcyc : deltaX 4 4 4 (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) =
        deltaX 4 4 4 (xrr y2 y3 3) (xrr y1 y3 q) (xrr y1 y2 y6) := by unfold deltaX; ring
    have hxrr := delta_x_xrr_p22 y1 y2 y3 3 q y6 hy1.ne' hy2.ne' hy3.ne'
    have hsqrt : Real.sqrt (deltaX 4 4 4 (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3)) =
        8 * Real.sqrt (deltaY y1 y2 y3 3 q y6) / (y1 * y2 * y3) := by
      rw [hcyc, hxrr, Real.sqrt_div (by nlinarith [(hbox q hq).1]),
          Real.sqrt_mul (by norm_num), show Real.sqrt (64 : ℝ) = 8 by
            rw [show (64 : ℝ) = 8 * 8 by norm_num]; exact Real.sqrt_mul_self (by norm_num),
          Real.sqrt_sq (by positivity)]
    have heq : num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) /
        (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaX 4 4 4 (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3))) *
        (8 * q / (y1 * y3)) =
        num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * q /
          (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 3 q y6)) := by
      rw [hsqrt]
      have hsd : Real.sqrt (deltaY y1 y2 y3 3 q y6) ≠ 0 := (Real.sqrt_pos.mpr (hbox q hq).1).ne'
      have hx5b := (xrr_bounds_2_p22 y1 y3 q hy1 hy3 (by linarith [hq.1])).mp (hbox q hq).2
      have hne1 : xrr y1 y3 q ≠ 0 := hx5b.1.ne'
      have hne2 : 16 - xrr y1 y3 q ≠ 0 := by linarith [hx5b.2]
      field_simp [hy1.ne', hy2.ne', hy3.ne', hsd, hne1, hne2]
    rwa [heq] at h
  rcases lt_trichotomy y5 p5 with hlt | rfl | hgt
  · -- y5 < p5: g(q) = taum(q) - mHi * q is antitone on [a5, b5]
    have hhi := hderivHi (by linarith)
    have hsub : ∀ q ∈ Set.Icc a5 b5,
        HasDerivAt (fun t => taum y1 y2 y3 3 t y6 - mHi * t)
          (num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * q /
            (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 3 q y6)) - mHi) q :=
      fun q hq => (hd_at q hq).sub (by simpa using (hasDerivAt_id q).const_mul mHi)
    have hanti : AntitoneOn (fun q => taum y1 y2 y3 3 q y6 - mHi * q) (Set.Icc a5 b5) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · intro q hq; exact (hsub q hq).continuousAt.continuousWithinAt
      · intro q hq; exact (hsub q (interior_subset hq)).differentiableAt.differentiableWithinAt
      · intro q hq
        have hq' := interior_subset hq
        rw [(hsub q hq').deriv]
        linarith [hhi q hq']
    have hstep := hanti hy5 hp5 hlt.le
    by_cases hm : 0 ≤ mHi - 0.5
    · have : (mHi - 0.5) * (p5 - y5) ≤ (mHi - 0.5) * (p5 - a5) :=
        mul_le_mul_of_nonneg_left (by linarith) hm
      linarith
    · have : (mHi - 0.5) * (p5 - y5) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
  · linarith
  · -- p5 < y5: g(q) = taum(q) - mLo * q is monotone on [a5, b5]
    have hlo := hderivLo (by linarith)
    have hsub : ∀ q ∈ Set.Icc a5 b5,
        HasDerivAt (fun t => taum y1 y2 y3 3 t y6 - mLo * t)
          (num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * q /
            (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 3 q y6)) - mLo) q :=
      fun q hq => (hd_at q hq).sub (by simpa using (hasDerivAt_id q).const_mul mLo)
    have hmono : MonotoneOn (fun q => taum y1 y2 y3 3 q y6 - mLo * q) (Set.Icc a5 b5) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro q hq; exact (hsub q hq).continuousAt.continuousWithinAt
      · intro q hq; exact (hsub q (interior_subset hq)).differentiableAt.differentiableWithinAt
      · intro q hq
        have hq' := interior_subset hq
        rw [(hsub q hq').deriv]
        linarith [hlo q hq']
    have hstep := hmono hp5 hy5 hgt.le
    by_cases hm : 0 ≤ 0.5 - mLo
    · have : (0.5 - mLo) * (y5 - p5) ≤ (0.5 - mLo) * (b5 - p5) :=
        mul_le_mul_of_nonneg_left (by linarith) hm
      linarith
    · have : (0.5 - mLo) * (y5 - p5) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith

/-- Symmetric `y6` version via `taum_swap23`! -/
theorem taum_sub_half_pin_y6 {y1 y2 y3 y5 a6 b6 p6 y6 mLo mHi pen : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (ha6 : 0 < a6)
    (hp6 : a6 ≤ p6 ∧ p6 ≤ b6) (hy6 : a6 ≤ y6 ∧ y6 ≤ b6)
    (hbox : ∀ q ∈ Set.Icc a6 b6, 0 < deltaY y1 y3 y2 3 q y5 ∧ 0 < upsX (y1 * y1) (y2 * y2) (q * q))
    (hderivLo : p6 < b6 → ∀ q ∈ Set.Icc a6 b6,
      mLo ≤ num1 (rho y3) (rho y2) (rho y1) (xrr y1 y2 q) (xrr y1 y3 y5) (xrr y3 y2 3) * y3 * q /
        (2 * xrr y1 y2 q * (16 - xrr y1 y2 q) * Real.sqrt (deltaY y1 y3 y2 3 q y5)))
    (hderivHi : a6 < p6 → ∀ q ∈ Set.Icc a6 b6,
      num1 (rho y3) (rho y2) (rho y1) (xrr y1 y2 q) (xrr y1 y3 y5) (xrr y3 y2 3) * y3 * q /
        (2 * xrr y1 y2 q * (16 - xrr y1 y2 q) * Real.sqrt (deltaY y1 y3 y2 3 q y5)) ≤ mHi)
    (hpenL : (mHi - 0.5) * (p6 - a6) ≤ pen)
    (hpenR : (0.5 - mLo) * (b6 - p6) ≤ pen)
    (hpen0 : 0 ≤ pen) :
    taum y1 y2 y3 3 y5 p6 - 0.5 * p6 - pen ≤ taum y1 y2 y3 3 y5 y6 - 0.5 * y6 := by
  rw [← Kepler.Nli.Has140.taum_swap23 y1 y2 y3 3 y5 p6, ← Kepler.Nli.Has140.taum_swap23 y1 y2 y3 3 y5 y6]
  exact taum_sub_half_pin_y5 hy1 hy3 hy2 ha6 hp6 hy6 hbox hderivLo hderivHi hpenL hpenR hpen0

end Kepler.Nli.T11Direct.T11MonoKit
