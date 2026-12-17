/-
  Kepler.Text.LP.M25.DeltaY3 — `deltaY` positivity on `[2,2.52]^5 × {3}`
  (lane `hlp-m25-faceonly-w1`, PLAN-3FAM §4).

  This is the `y4 = 3` companion of `deltaY_pos_of_Icc_252`
  (`LpGeoIneq106.lean:40`), needed by the `ineq104` fan-guard supply to lift
  the `LpIneqs` statement 077 (box `y4 = 3`) to `y4' ≥ 3` via
  `dih_y_mono_p22` (`LocalAuto22.lean:5136`).

  Numeric anchor: `deltaX x1 x2 x3 9 x5 x6` on `[4,6.3504]^5` has corner
  minimum 18.56348928 > 0; it is concave in each variable (square-term
  coefficient `-x4 = -9 < 0`), so the corner check is complete.

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpGeoIneq106

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.M25

open Kepler.Text

/-- `deltaY y1 y2 y3 3 y5 y6 > 0` on the `[2, 2.52]^5` box. -/
theorem deltaY_pos_of_Icc_3 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 < deltaY y1 y2 y3 3 y5 y6 := by
  unfold deltaY deltaX
  set x1 := y1 * y1
  set x2 := y2 * y2
  set x3 := y3 * y3
  set x5 := y5 * y5
  set x6 := y6 * y6
  have hx1 : 4 ≤ x1 ∧ x1 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : 4 ≤ x2 ∧ x2 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : 4 ≤ x3 ∧ x3 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : 4 ≤ x5 ∧ x5 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : 4 ≤ x6 ∧ x6 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have ha : 0 ≤ x1 - 4 := by linarith
  have hb : 0 ≤ 6.3504 - x1 := by linarith
  have hc : 0 ≤ x2 - 4 := by linarith
  have hd : 0 ≤ 6.3504 - x2 := by linarith
  have he : 0 ≤ x3 - 4 := by linarith
  have hf : 0 ≤ 6.3504 - x3 := by linarith
  have hg : 0 ≤ x5 - 4 := by linarith
  have hh : 0 ≤ 6.3504 - x5 := by linarith
  have hi : 0 ≤ x6 - 4 := by linarith
  have hj : 0 ≤ 6.3504 - x6 := by linarith
  nlinarith [mul_nonneg ha hc, mul_nonneg ha he, mul_nonneg ha hg, mul_nonneg ha hi,
    mul_nonneg hb hd, mul_nonneg hb hf, mul_nonneg hb hh, mul_nonneg hb hj,
    mul_nonneg hc he, mul_nonneg hc hg, mul_nonneg hc hi,
    mul_nonneg hd hf, mul_nonneg hd hh, mul_nonneg hd hj,
    mul_nonneg he hg, mul_nonneg he hi, mul_nonneg hf hh, mul_nonneg hf hj,
    mul_nonneg hg hi, mul_nonneg hh hj,
    sq_nonneg (x2 - x6), sq_nonneg (x3 - x5), sq_nonneg (x2 - x3), sq_nonneg (x5 - x6)]


end Kepler.Text.LP.M25
