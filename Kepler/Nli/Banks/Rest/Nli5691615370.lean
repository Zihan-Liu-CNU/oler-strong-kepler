/-
Kepler.Nli.Banks.Rest.Nli5691615370 — lane `nli-5691615370-plemma-w1` (2026-12-08):
pure-algebra proof of `LemmaA` and dual glue for HOL inequality `5691615370`
(closing both `nliT11_5691615370 : mainEstimate_5691615370` and
`nliLp_5691615370 : CertifiedIneqHolds "5691615370"`).

Mathematical summary:
Let `s = y2 + y5`, `t = y3 + y6`, `a = (y2 - y5)^2`, `b = (y3 - y6)^2`.
Expanding `Kepler.Text.deltaY 3 y2 y3 3 y5 y6` yields the exact polynomial identity

  32 * deltaY 3 y2 y3 3 y5 y6
    = (s^2 + t^2 - 36) * (36^2 - (s^2 - t^2)^2)
    + (a + b) * ((s - t)^2 - 36) * ((s + t)^2 - 36)
    + (a - b)^2 * (s^2 + t^2 + 36 - a - b).

On the simplex `y2, y3, y5, y6 >= 2` and `y2 + y3 + y5 + y6 <= 8.472`
(note: each `y_i <= 2.472 < 2.52`, so the upper box face `2.52` is inactive):
1. Putting `u = s - 4 >= 0`, `v = t - 4 >= 0`, `u + v <= 59/125`:
   `a <= u^2` (since `u^2 - a = 4(y2 - 2)(y5 - 2) >= 0`), similarly `b <= v^2`,
   hence `a + b <= u^2 + v^2 <= (u + v)^2 <= (59/125)^2 < 1`, and `(a - b)^2 <= a + b`.
2. In the `a, b` perturbation terms:
   `((s - t)^2 - 36) * ((s + t)^2 - 36) <= (-35) * 28 = -980`,
   while `0 <= s^2 + t^2 + 36 - a - b <= 86`.
   Thus Term 2 + Term 3 <= (-980 + 86) * (a + b) = -894 * (a + b) <= 0.
3. In the symmetric principal term:
   `s^2 + t^2 - 36 = (u + v)^2 + 8(u + v) - 4 - 2uv <= (59/125)^2 + 8*(59/125) - 4 = -19/15625`,
   and `(s^2 - t^2)^2 = (s - t)^2 * (s + t)^2 <= (59/125)^2 * (1059/125)^2 = (62481/15625)^2`,
   so `36^2 - (s^2 - t^2)^2 >= 312502374639 / 244140625`.
   Multiplying yields the exact sharp maximum on the domain:
     `deltaY 3 y2 y3 3 y5 y6 <= -5937545118141 / 122070312500000` (approx -0.0486403696),
   attained at `(y2, y3, y5, y6) = (2, 559/250, 2, 559/250)` (and its V4 orbit).

Glue:
Case split on `y2 + y3 + y5 + y6 <= 8.472`:
- left branch -> `LemmaA` -> `deltaY < 0` (`Or.inl`);
- right branch -> `y2 + y3 + y5 + y6 > 8.472` (`Or.inr (Or.inl ...)`).
The 4 ordering disjuncts never appear. No `sorry`, `axiom`, or `native_decide`.
-/

module

public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Local.Scs.MainEstimate

public import Kepler.Text.Local.Scs.AppendixConcl

public import Kepler.LP.StaticBridge.LpIneqProps

@[expose] public section

namespace Kepler.Nli5691615370

open Kepler.Text

/-- Exact polynomial identity for `32 * deltaY 3 y2 y3 3 y5 y6` in symmetric
pair-sum / pair-difference coordinates. -/
theorem deltaY_3_identity (y2 y3 y5 y6 : ℝ) :
    32 * deltaY 3 y2 y3 3 y5 y6 =
      ((y2 + y5) ^ 2 + (y3 + y6) ^ 2 - 36) *
          (36 ^ 2 - ((y2 + y5) ^ 2 - (y3 + y6) ^ 2) ^ 2) +
        ((y2 - y5) ^ 2 + (y3 - y6) ^ 2) *
          (((y2 + y5) - (y3 + y6)) ^ 2 - 36) *
          (((y2 + y5) + (y3 + y6)) ^ 2 - 36) +
        ((y2 - y5) ^ 2 - (y3 - y6) ^ 2) ^ 2 *
          ((y2 + y5) ^ 2 + (y3 + y6) ^ 2 + 36 - (y2 - y5) ^ 2 - (y3 - y6) ^ 2) := by
  unfold deltaY deltaX
  ring

/-- Sharp global upper bound for `deltaY 3 y2 y3 3 y5 y6` on the simplex
`y_i >= 2` and `y2 + y3 + y5 + y6 <= 8.472`. -/
theorem lemmaA_sharp (y2 y3 y5 y6 : ℝ)
    (h2l : (2 : ℝ) ≤ y2) (h3l : (2 : ℝ) ≤ y3)
    (h5l : (2 : ℝ) ≤ y5) (h6l : (2 : ℝ) ≤ y6)
    (hsum : y2 + y3 + y5 + y6 ≤ (8.472 : ℝ)) :
    deltaY 3 y2 y3 3 y5 y6 ≤ -(5937545118141 : ℝ) / 122070312500000 := by
  set s : ℝ := y2 + y5
  set t : ℝ := y3 + y6
  set a : ℝ := (y2 - y5) ^ 2
  set b : ℝ := (y3 - y6) ^ 2
  set u : ℝ := s - 4
  set v : ℝ := t - 4
  have hu0 : 0 ≤ u := by dsimp only [u, s]; linarith only [h2l, h5l]
  have hv0 : 0 ≤ v := by dsimp only [v, t]; linarith only [h3l, h6l]
  have huv : u + v ≤ (59 : ℝ) / 125 := by dsimp only [u, v, s, t]; linarith only [hsum]
  have ha0 : 0 ≤ a := sq_nonneg (y2 - y5)
  have hb0 : 0 ≤ b := sq_nonneg (y3 - y6)
  have ha_le : a ≤ u ^ 2 := by
    have h : u ^ 2 - a = 4 * (y2 - 2) * (y5 - 2) := by dsimp only [u, s, a]; ring
    nlinarith only [h, h2l, h5l]
  have hb_le : b ≤ v ^ 2 := by
    have h : v ^ 2 - b = 4 * (y3 - 2) * (y6 - 2) := by dsimp only [v, t, b]; ring
    nlinarith only [h, h3l, h6l]
  have hab_le_one : a + b ≤ 1 := by
    have huv2 : u ^ 2 + v ^ 2 ≤ (u + v) ^ 2 := by nlinarith only [hu0, hv0]
    nlinarith only [ha_le, hb_le, huv2, hu0, hv0, huv]
  have hst_diff_sq : (s - t) ^ 2 ≤ ((59 : ℝ) / 125) ^ 2 := by
    have h1 : -((59 : ℝ) / 125) ≤ s - t := by
      dsimp only [u, v] at hu0 hv0 huv; linarith only [hu0, hv0, huv]
    have h2 : s - t ≤ (59 : ℝ) / 125 := by
      dsimp only [u, v] at hu0 hv0 huv; linarith only [hu0, hv0, huv]
    nlinarith only [h1, h2]
  have hst_sum_lo : (8 : ℝ) ≤ s + t := by
    dsimp only [u, v] at hu0 hv0; linarith only [hu0, hv0]
  have hst_sum_hi : s + t ≤ (1059 : ℝ) / 125 := by
    dsimp only [u, v] at huv; linarith only [huv]
  have hterm2_coeff : ((s - t) ^ 2 - 36) * ((s + t) ^ 2 - 36) ≤ -980 := by
    have hsq : ((59 : ℝ) / 125) ^ 2 ≤ 1 := by norm_num
    have h1 : (s - t) ^ 2 - 36 ≤ -35 := by linarith only [hst_diff_sq, hsq]
    have h2 : (28 : ℝ) ≤ (s + t) ^ 2 - 36 := by nlinarith only [hst_sum_lo]
    nlinarith only [h1, h2]
  have hterm2 : (a + b) * ((s - t) ^ 2 - 36) * ((s + t) ^ 2 - 36) ≤ -980 * (a + b) := by
    have h : (a + b) * (((s - t) ^ 2 - 36) * ((s + t) ^ 2 - 36)) ≤ (a + b) * (-980) :=
      mul_le_mul_of_nonneg_left hterm2_coeff (by linarith only [ha0, hb0])
    rw [← mul_assoc] at h
    linarith only [h]
  have hdiff_sq_le : (a - b) ^ 2 ≤ a + b := by
    have h1 : (a - b) ^ 2 ≤ (a + b) ^ 2 := by nlinarith only [ha0, hb0]
    have h2 : (a + b) ^ 2 ≤ a + b := by nlinarith only [ha0, hb0, hab_le_one]
    linarith only [h1, h2]
  have hquad_coeff_nonneg : 0 ≤ s ^ 2 + t ^ 2 + 36 - a - b := by
    nlinarith only [hab_le_one, sq_nonneg s, sq_nonneg t]
  have hquad_coeff_hi : s ^ 2 + t ^ 2 + 36 - a - b ≤ 86 := by
    have hs5 : s ≤ 5 := by dsimp only [u, v] at hv0 huv; linarith only [hv0, huv]
    have ht5 : t ≤ 5 := by dsimp only [u, v] at hu0 huv; linarith only [hu0, huv]
    have hs0 : 0 ≤ s := by dsimp only [u] at hu0; linarith only [hu0]
    have ht0 : 0 ≤ t := by dsimp only [v] at hv0; linarith only [hv0]
    nlinarith only [hs5, ht5, hs0, ht0, ha0, hb0]
  have hterm3 : (a - b) ^ 2 * (s ^ 2 + t ^ 2 + 36 - a - b) ≤ 86 * (a + b) := by
    have h1 : (a - b) ^ 2 * (s ^ 2 + t ^ 2 + 36 - a - b) ≤ (a + b) * 86 :=
      mul_le_mul hdiff_sq_le hquad_coeff_hi hquad_coeff_nonneg (by linarith only [ha0, hb0])
    linarith only [h1]
  have hsum_sq : s ^ 2 + t ^ 2 - 36 ≤ -(19 : ℝ) / 15625 := by
    have hrel : s ^ 2 + t ^ 2 - 36 = (u + v) ^ 2 + 8 * (u + v) - 4 - 2 * u * v := by
      dsimp only [u, v]; ring
    nlinarith only [hrel, hu0, hv0, huv]
  have hdiff2_sq : (s ^ 2 - t ^ 2) ^ 2 ≤ ((62481 : ℝ) / 15625) ^ 2 := by
    have hfac : (s ^ 2 - t ^ 2) ^ 2 = (s - t) ^ 2 * (s + t) ^ 2 := by ring
    have hsum2 : (s + t) ^ 2 ≤ ((1059 : ℝ) / 125) ^ 2 := by
      nlinarith only [hst_sum_lo, hst_sum_hi]
    have hmul :
        (s - t) ^ 2 * (s + t) ^ 2 ≤ ((59 : ℝ) / 125) ^ 2 * ((1059 : ℝ) / 125) ^ 2 :=
      mul_le_mul hst_diff_sq hsum2 (sq_nonneg (s + t)) (by norm_num)
    rw [hfac]
    have heq :
        ((59 : ℝ) / 125) ^ 2 * ((1059 : ℝ) / 125) ^ 2 = ((62481 : ℝ) / 15625) ^ 2 := by
      norm_num
    linarith only [hmul, heq]
  have hfac2_lo : (312502374639 : ℝ) / 244140625 ≤ 36 ^ 2 - (s ^ 2 - t ^ 2) ^ 2 := by
    have heq :
        (36 : ℝ) ^ 2 - ((62481 : ℝ) / 15625) ^ 2 = (312502374639 : ℝ) / 244140625 := by
      norm_num
    linarith only [hdiff2_sq, heq]
  have hterm1 :
      (s ^ 2 + t ^ 2 - 36) * (36 ^ 2 - (s ^ 2 - t ^ 2) ^ 2) ≤
        -(5937545118141 : ℝ) / 3814697265625 := by
    have hneg :
        ((312502374639 : ℝ) / 244140625) * ((19 : ℝ) / 15625) ≤
          (36 ^ 2 - (s ^ 2 - t ^ 2) ^ 2) * (-(s ^ 2 + t ^ 2 - 36)) :=
      mul_le_mul hfac2_lo (by linarith only [hsum_sq]) (by norm_num) (by linarith only [hfac2_lo])
    have hprod :
        ((312502374639 : ℝ) / 244140625) * ((19 : ℝ) / 15625) =
          (5937545118141 : ℝ) / 3814697265625 := by
      norm_num
    have hcomm :
        (36 ^ 2 - (s ^ 2 - t ^ 2) ^ 2) * (-(s ^ 2 + t ^ 2 - 36)) =
          -((s ^ 2 + t ^ 2 - 36) * (36 ^ 2 - (s ^ 2 - t ^ 2) ^ 2)) := by
      ring
    linarith only [hneg, hprod, hcomm]
  have hid :
      32 * deltaY 3 y2 y3 3 y5 y6 =
        (s ^ 2 + t ^ 2 - 36) * (36 ^ 2 - (s ^ 2 - t ^ 2) ^ 2) +
          (a + b) * ((s - t) ^ 2 - 36) * ((s + t) ^ 2 - 36) +
          (a - b) ^ 2 * (s ^ 2 + t ^ 2 + 36 - a - b) := by
    simpa only [s, t, a, b] using deltaY_3_identity y2 y3 y5 y6
  linarith only [hid, hterm1, hterm2, hterm3, ha0, hb0]

/-- Attainment of the sharp bound at the exact rational maximizer
`(y2, y3, y5, y6) = (2, 559/250, 2, 559/250)`. -/
theorem lemmaA_attained :
    deltaY 3 2 (559 / 250) 3 2 (559 / 250) = -(5937545118141 : ℝ) / 122070312500000 := by
  unfold deltaY deltaX
  norm_num

/-- Explicit simple rational negative bound `-6/125` (= `-0.048`, stronger than `-1/25`). -/
theorem lemmaA_neg_bound (y2 y3 y5 y6 : ℝ)
    (h2l : (2 : ℝ) ≤ y2) (h3l : (2 : ℝ) ≤ y3)
    (h5l : (2 : ℝ) ≤ y5) (h6l : (2 : ℝ) ≤ y6)
    (hsum : y2 + y3 + y5 + y6 ≤ (8.472 : ℝ)) :
    deltaY 3 y2 y3 3 y5 y6 ≤ -(6 : ℝ) / 125 := by
  have h := lemmaA_sharp y2 y3 y5 y6 h2l h3l h5l h6l hsum
  linarith

/-- Core Lemma A in the exact work-order signature. -/
theorem lemmaA :
    ∀ y2 y3 y5 y6 : ℝ,
      (2 : ℝ) ≤ y2 → y2 ≤ (2.52 : ℝ) →
      (2 : ℝ) ≤ y3 → y3 ≤ (2.52 : ℝ) →
      (2 : ℝ) ≤ y5 → y5 ≤ (2.52 : ℝ) →
      (2 : ℝ) ≤ y6 → y6 ≤ (2.52 : ℝ) →
      y2 + y3 + y5 + y6 ≤ (8.472 : ℝ) →
      deltaY 3 y2 y3 3 y5 y6 < 0 := by
  intro y2 y3 y5 y6 h2l _ h3l _ h5l _ h6l _ hsum
  have h := lemmaA_sharp y2 y3 y5 y6 h2l h3l h5l h6l hsum
  linarith

/-- Glue 1: closes `mainEstimate_5691615370` (`LocalAuto1.lean:1901`) via case split
on `y2 + y3 + y5 + y6 <= 8.472`; the 4 ordering disjuncts are never used. -/
theorem mainEstimate_5691615370_proved : mainEstimate_5691615370 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rcases le_or_gt (y2 + y3 + y5 + y6) (8.472 : ℝ) with hle | hgt
  · left
    have hy1 : y1 = 3 := by linarith
    have hy4 : y4 = 3 := by linarith
    rw [hy1, hy4]
    exact lemmaA y2 y3 y5 y6 h2l h2h h3l h3h h5l h5h h6l h6h hle
  · right
    left
    exact hgt

/-- Glue 2: closes `lpIneqStatement_095` (`LpIneqProps.lean:1118`) via case split
on `y2 + y3 + y5 + y6 <= 8.472`; the 4 ordering disjuncts are never used. -/
theorem lpIneqStatement_095_proved : Kepler.Assembly.lpIneqStatement_095 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  rcases le_or_gt (y2 + y3 + y5 + y6) (8.472 : ℝ) with hle | hgt
  · left
    have hy1 : y1 = 3 := by linarith [h1.1, h1.2]
    have hy4 : y4 = 3 := by linarith [h4.1, h4.2]
    rw [hy1, hy4]
    exact lemmaA y2 y3 y5 y6 h2.1 h2.2 h3.1 h3.2 h5.1 h5.2 h6.1 h6.2 hle
  · right
    left
    exact hgt

end Kepler.Nli5691615370
