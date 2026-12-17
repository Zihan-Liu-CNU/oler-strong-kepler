/-
Kepler.Nli.Banks.Rest.Nli8673686234 — lane `g23sweep-close-w1` (2026-12-09).
Pure-algebra closure of HOL `lp_ineqs` items 119/120 (`ineq.hl:1932/1914`):
`lpIneqStatement_119` = `CertifiedIneqHolds "8673686234 c"` and
`lpIneqStatement_120` = `CertifiedIneqHolds "8673686234 b"`.
Upstream scout: `g23-siblings-poly569-sweep-w1` §2 (identity re-verified
exactly at 400+ rational points on two independent engines; lean side closed
by `ring` + linear chains over rational constants).

Mathematical summary.  With `s = y2+y5`, `t = y3+y6`, `C = y1*y1+y4*y4`,
`q = y1*y1-y4*y4`, `a = (y2-y5)*(y2-y5)`, `b = (y3-y6)*(y3-y6)`:

  32 * deltaY y1 y2 y3 y4 y5 y6
    = (s*s + t*t - 2*C) * (4*(C*C) - (s*s - t*t)*(s*s - t*t))     (Term 1)
    + (a + b) * ((s - t)*(s - t) - 2*C) * ((s + t)*(s + t) - 2*C) (Term 2)
    + (a - b)*(a - b) * (s*s + t*t + 2*C - a - b)                 (Term 3)
    + 16*q*(y2*y2 - y5*y5)*(y3*y3 - y6*y6)                        (Term Q1)
    - 8*q*q*(y2*y2 + y3*y3 + y5*y5 + y6*y6 - C).                  (Term Q2)

Branch domain (`y2+y3+y5+y6 - 7.99 <= 2.75 * ((y1+y4)/2 - sqrt8)`), with
`d = (y1+y4)/2 - sqrt8`, `w = y2+y3+y5+y6 - 8`, `u = s-4`, `v = t-4`:

1. `0 <= d <= 429/2500`;  `0 <= w <= 4619/10000`;  `w <= 11/4*d - 1/100`.
2. `s*s + t*t <= 32 + 8*w + w*w`;  `2*C >= 32 + 8*sqrt8*d + 4*d*d`
   (`sqrt8 >= 7071/2500`); hence, by case `d <= 1/6` (`w*w` bounded by
   `(11/4*d - 1/100)*(11/4*d - 1/100) = (121/16)*d*d - (11/200)*d + 1/10000`,
   then `d*d <= d/6` folds the `d*d` term linearly; the combined chain gives
   `-0.0884*d` margin) or `d >= 1/6` (`w*w <= (4619/10000)*w`),
   `s*s + t*t - 2*C <= -1/20`.
3. `4*(C*C) - (s*s-t*t)*(s*s-t*t) >= 1000`: `C >= 16` and
   `(s*s-t*t)*(s*s-t*t) = ((s-t)*(s+t))*((s-t)*(s+t)) <= w*w*(8+w)*(8+w) < 24`.
4. Term 1 `<= -50`; Term 2 `<= -868*(a+b)` (factors `<= -31`, `>= 28`);
   Term 3 `<= 86*(a+b)` (`(a-b)*(a-b) <= a+b <= w*w <= 1`, factor `<= 86`);
   Q1 `<= 350*(a+b)` (`|q| <= 1`, `q*(...) <= K`, `K = s*t*((a+b)/2) <=
   10*(a+b) <= 350*(a+b)` via `2|xy| <= x*x+y*y` and `s,t <= 4+w <= 4.4619`);
   Q2 `<= 16` (`y2*y2+y3*y3+y5*y5+y6*y6 >= 16 >= C-2`, `|q| <= 1`).
   Total: `32*deltaY <= -50 + 16 - 432*(a+b) <= -34 < 0`.

Glue: `_c` is the 3-way disjunction (left branch `Or.inl`; else the aux
negativity gives the right one — the middle `0.00385`-deposit disjunct is
never needed); `_b` (y4 = 3 pinned, y1 free in `[sqrt8, 3]`) re-runs the
same case split against the lower threshold `2.75*(y1 - sqrt8)` and lowers
it to the mean threshold via `y4 = 3 >= y1` (note: the scout's `_b`
skeleton derived `y1 = 3`, which the actual `_b` box does not pin — the
general route covers it instead).

No `sorry`, `axiom`, `native_decide`.  Trust class = standard three.
-/

module

public import Kepler.Text.Trig.SphereKit
public import Kepler.LP.StaticBridge.LpIneqProps

@[expose] public section

namespace Kepler.Nli8673686234

open Kepler.Text

/-- Exact polynomial identity for `32 * deltaY y1 y2 y3 y4 y5 y6` in
pair-sum / pair-difference coordinates (generalizes the `y1 = y4 = 3`
identity `Kepler.Nli5691615370.deltaY_3_identity`). -/
theorem deltaY_867_identity (y1 y2 y3 y4 y5 y6 : ℝ) :
    (32 : ℝ) * deltaY y1 y2 y3 y4 y5 y6 =
      ((y2 + y5) * (y2 + y5) + (y3 + y6) * (y3 + y6) - (2 : ℝ) * (y1 * y1 + y4 * y4)) *
          ((4 : ℝ) * ((y1 * y1 + y4 * y4) * (y1 * y1 + y4 * y4)) -
            ((y2 + y5) * (y2 + y5) - (y3 + y6) * (y3 + y6)) *
              ((y2 + y5) * (y2 + y5) - (y3 + y6) * (y3 + y6))) +
        ((y2 - y5) * (y2 - y5) + (y3 - y6) * (y3 - y6)) *
          (((y2 + y5) - (y3 + y6)) * ((y2 + y5) - (y3 + y6)) -
            (2 : ℝ) * (y1 * y1 + y4 * y4)) *
          (((y2 + y5) + (y3 + y6)) * ((y2 + y5) + (y3 + y6)) -
            (2 : ℝ) * (y1 * y1 + y4 * y4)) +
        ((y2 - y5) * (y2 - y5) - (y3 - y6) * (y3 - y6)) *
          ((y2 - y5) * (y2 - y5) - (y3 - y6) * (y3 - y6)) *
          ((y2 + y5) * (y2 + y5) + (y3 + y6) * (y3 + y6) +
            (2 : ℝ) * (y1 * y1 + y4 * y4) -
            (y2 - y5) * (y2 - y5) - (y3 - y6) * (y3 - y6)) +
        (16 : ℝ) * (y1 * y1 - y4 * y4) * ((y2 * y2 - y5 * y5) * (y3 * y3 - y6 * y6)) -
        (8 : ℝ) * (y1 * y1 - y4 * y4) * (y1 * y1 - y4 * y4) *
          (y2 * y2 + y3 * y3 + y5 * y5 + y6 * y6 - (y1 * y1 + y4 * y4)) := by
  unfold deltaY deltaX
  ring

/-- Branch-domain negativity: on the `_c`/`_b` box, if
`y2+y3+y5+y6 - 7.99 <= 2.75 * ((y1+y4)/2 - sqrt8)` then `deltaY < 0`. -/
theorem deltaY_867_branch_neg (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : sqrt8 ≤ y1) (h1h : y1 ≤ (3.0 : ℝ))
    (h2l : (2.07 : ℝ) ≤ y2) (h2h : y2 ≤ (2 : ℝ) * h0)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (2 : ℝ) * h0)
    (h4l : sqrt8 ≤ y4) (h4h : y4 ≤ (3.0 : ℝ))
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ (2 : ℝ) * h0)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ (2 : ℝ) * h0)
    (hsum : (y2 + y3 + y5 + y6) - (7.99 : ℝ) ≤
      (2.75 : ℝ) * ((y1 + y4) / (2 : ℝ) - sqrt8)) :
    deltaY y1 y2 y3 y4 y5 y6 < (0 : ℝ) := by
  -- numeric box facts
  have h02 : (2 : ℝ) * h0 = 2.52 := by
    have h0v : h0 = (1.26 : ℝ) := rfl
    norm_num [h0v]
  have h2h' : y2 ≤ (2.52 : ℝ) := by linarith only [h2h, h02]
  have h3h' : y3 ≤ (2.52 : ℝ) := by linarith only [h3h, h02]
  have h5h' : y5 ≤ (2.52 : ℝ) := by linarith only [h5h, h02]
  have h6h' : y6 ≤ (2.52 : ℝ) := by linarith only [h6h, h02]
  have hsq8nn : (0 : ℝ) ≤ sqrt8 := Real.sqrt_nonneg 8
  have hsq8mul : sqrt8 * sqrt8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ (8 : ℝ))
  have hs8lo : (7071 : ℝ) / 2500 ≤ sqrt8 := by
    have h1 : ((7071 : ℝ) / 2500) * ((7071 : ℝ) / 2500) ≤ (8 : ℝ) := by norm_num
    have h2 : ((7071 : ℝ) / 2500) * ((7071 : ℝ) / 2500) ≤ sqrt8 * sqrt8 := by
      linarith only [h1, hsq8mul]
    exact (mul_self_le_mul_self_iff (by norm_num : (0 : ℝ) ≤ (7071 : ℝ) / 2500)
      hsq8nn).mpr h2
  have h1nn : (0 : ℝ) ≤ y1 := le_trans (Real.sqrt_nonneg 8) h1l
  have h4nn : (0 : ℝ) ≤ y4 := le_trans (Real.sqrt_nonneg 8) h4l
  have hy1sq8 : (8 : ℝ) ≤ y1 * y1 := by
    have h := (mul_self_le_mul_self_iff hsq8nn h1nn).mp h1l
    linarith only [h, hsq8mul]
  have hy4sq8 : (8 : ℝ) ≤ y4 * y4 := by
    have h := (mul_self_le_mul_self_iff hsq8nn h4nn).mp h4l
    linarith only [h, hsq8mul]
  have hy1sq9 : y1 * y1 ≤ (9 : ℝ) := by
    have h := (mul_self_le_mul_self_iff h1nn (by norm_num : (0 : ℝ) ≤ (3.0 : ℝ))).mp h1h
    linarith only [h]
  have hy4sq9 : y4 * y4 ≤ (9 : ℝ) := by
    have h := (mul_self_le_mul_self_iff h4nn (by norm_num : (0 : ℝ) ≤ (3.0 : ℝ))).mp h4h
    linarith only [h]
  -- abbreviations
  set s : ℝ := y2 + y5 with hsdef
  set t : ℝ := y3 + y6 with htdef
  set C : ℝ := y1 * y1 + y4 * y4 with hCdef
  set q : ℝ := y1 * y1 - y4 * y4 with hqdef
  set a : ℝ := (y2 - y5) * (y2 - y5) with hadef
  set b : ℝ := (y3 - y6) * (y3 - y6) with hbdef
  set d : ℝ := (y1 + y4) / (2 : ℝ) - sqrt8 with hddef
  set w : ℝ := y2 + y3 + y5 + y6 - (8 : ℝ) with hwdef
  set u : ℝ := s - (4 : ℝ) with hudef
  set v : ℝ := t - (4 : ℝ) with hvdef
  -- d range, w range, w <= 11/4*d - 1/100
  have hd0 : (0 : ℝ) ≤ d := by linarith only [hddef, h1l, h4l]
  have hdmax : d ≤ (429 : ℝ) / 2500 := by
    have h1 : d ≤ (3 : ℝ) - sqrt8 := by linarith only [hddef, h1h, h4h]
    linarith only [h1, hs8lo]
  have hw0 : (0 : ℝ) ≤ w := by linarith only [hwdef, h2l, h3l, h5l, h6l]
  have hww : w ≤ (4619 : ℝ) / 10000 := by
    linarith only [hwdef, hddef, hsum, hs8lo, h1h, h4h]
  have hwe : w ≤ (11 : ℝ) / 4 * d - (1 : ℝ) / 100 := by linarith only [hwdef, hddef, hsum]
  -- s, t, u, v basics
  have hu0 : (0 : ℝ) ≤ u := by linarith only [hudef, hsdef, h2l, h5l]
  have hv0 : (0 : ℝ) ≤ v := by linarith only [hvdef, htdef, h3l, h6l]
  have huv : u + v = w := by dsimp only [u, v, s, t, w]; ring
  have hs0 : (0 : ℝ) ≤ s := by linarith only [hsdef, h2l, h5l]
  have ht0 : (0 : ℝ) ≤ t := by linarith only [htdef, h3l, h6l]
  have hs_le : s ≤ (4 : ℝ) + w := by linarith only [hudef, hv0, huv]
  have ht_le : t ≤ (4 : ℝ) + w := by linarith only [hvdef, hu0, huv]
  have hstlo : (8 : ℝ) ≤ s + t := by linarith only [hsdef, htdef, h2l, h3l, h5l, h6l]
  have hsteq : s + t = (8 : ℝ) + w := by dsimp only [s, t, w]; ring
  have hstnn : (0 : ℝ) ≤ s + t := by linarith only [hstlo]
  -- |s - t| <= w, hence (s-t)*(s-t) <= w*w
  have habs1 : -(w : ℝ) ≤ s - t := by linarith only [hsdef, htdef, hwdef, h2l, h5l]
  have habs2 : s - t ≤ w := by linarith only [hsdef, htdef, hwdef, h3l, h6l]
  have hst_le_w : (s - t) * (s - t) ≤ w * w := by
    have h1 : (0 : ℝ) ≤ w - (s - t) := by linarith only [habs2]
    have h2 : (0 : ℝ) ≤ w + (s - t) := by linarith only [habs1]
    have h3 : (0 : ℝ) ≤ (w - (s - t)) * (w + (s - t)) := mul_nonneg h1 h2
    nlinarith only [h3]
  -- a, b bounds
  have ha0 : (0 : ℝ) ≤ a := mul_self_nonneg (y2 - y5)
  have hb0 : (0 : ℝ) ≤ b := mul_self_nonneg (y3 - y6)
  have hab_le : a ≤ u * u := by
    have h : u * u - a = (4 : ℝ) * (y2 - (2 : ℝ)) * (y5 - (2 : ℝ)) := by
      dsimp only [u, s, a]; ring
    nlinarith only [h, mul_nonneg (by linarith only [h2l] : (0 : ℝ) ≤ y2 - (2 : ℝ))
      (by linarith only [h5l] : (0 : ℝ) ≤ y5 - (2 : ℝ))]
  have hb_le : b ≤ v * v := by
    have h : v * v - b = (4 : ℝ) * (y3 - (2 : ℝ)) * (y6 - (2 : ℝ)) := by
      dsimp only [v, t, b]; ring
    nlinarith only [h, mul_nonneg (by linarith only [h3l] : (0 : ℝ) ≤ y3 - (2 : ℝ))
      (by linarith only [h6l] : (0 : ℝ) ≤ y6 - (2 : ℝ))]
  have hab_le_w : a + b ≤ w * w := by
    have hp2 : (0 : ℝ) ≤ u * v := mul_nonneg hu0 hv0
    have huv2 : u * u + v * v ≤ (u + v) * (u + v) := by
      have hEq : (u + v) * (u + v) = u * u + (2 : ℝ) * (u * v) + v * v := by ring
      linarith only [hEq, hp2]
    have hw2 : (u + v) * (u + v) ≤ w * w := by rw [huv]
    linarith only [hab_le, hb_le, huv2, hw2]
  have hab_le_1 : a + b ≤ (1 : ℝ) := by
    have h1 : w * w ≤ (4619 : ℝ) / 10000 * ((4619 : ℝ) / 10000) :=
      mul_le_mul hww hww hw0 (by norm_num)
    have h2 : ((4619 : ℝ) / 10000) * ((4619 : ℝ) / 10000) ≤ (1 : ℝ) := by norm_num
    linarith only [hab_le_w, h1, h2]
  have hsqab : (a - b) * (a - b) ≤ a + b := by
    have h1 : (a - b) * (a - b) ≤ (a + b) * (a + b) := by nlinarith only [ha0, hb0]
    have h2 : (a + b) * (a + b) ≤ a + b := by nlinarith only [ha0, hb0, hab_le_1]
    linarith only [h1, h2]
  -- C bounds
  have hC16 : (16 : ℝ) ≤ C := by linarith only [hCdef, hy1sq8, hy4sq8]
  have hC18 : C ≤ (18 : ℝ) := by linarith only [hCdef, hy1sq9, hy4sq9]
  -- 2*C >= 4*m*m = 32 + 8*sqrt8*d + 4*d*d  (m = (y1+y4)/2, d = m - sqrt8)
  have hC4m2 : (4 : ℝ) * ((y1 + y4) / (2 : ℝ)) * ((y1 + y4) / (2 : ℝ)) ≤ (2 : ℝ) * C := by
    have hEq : (2 : ℝ) * C -
        (4 : ℝ) * ((y1 + y4) / (2 : ℝ)) * ((y1 + y4) / (2 : ℝ)) =
        (y1 - y4) * (y1 - y4) := by dsimp only [C]; ring
    linarith only [hEq, mul_self_nonneg (y1 - y4)]
  have hCge : (32 : ℝ) + (8 : ℝ) * sqrt8 * d + (4 : ℝ) * d * d ≤ (2 : ℝ) * C := by
    have hEq : (4 : ℝ) * ((y1 + y4) / (2 : ℝ)) * ((y1 + y4) / (2 : ℝ)) =
        (32 : ℝ) + (8 : ℝ) * sqrt8 * d + (4 : ℝ) * d * d := by
      dsimp only [d]
      linear_combination (norm := ring_nf) (4 : ℝ) * hsq8mul
    linarith only [hC4m2, hEq]
  -- s*s + t*t <= 32 + 8*w + w*w
  have hst2 : s * s + t * t ≤ (32 : ℝ) + (8 : ℝ) * w + w * w := by
    have h1 : s * s + t * t =
        ((s + t) * (s + t) + (s - t) * (s - t)) / (2 : ℝ) := by ring
    have h2 : (s + t) * (s + t) = ((8 : ℝ) + w) * ((8 : ℝ) + w) := by
      rw [hsteq]
    nlinarith only [h1, h2, hst_le_w]
  -- 8*sqrt8*d >= 8*alpha*d  (alpha = 7071/2500; used in both hkey cases)
  have hαd : (56568 : ℝ) / 2500 * d ≤ (8 : ℝ) * sqrt8 * d := by
    nlinarith only [hs8lo, hd0]
  -- KEY: s*s + t*t - 2*C <= -799/10000  (case split on d <= 1/6)
  have hkey : s * s + t * t - (2 : ℝ) * C ≤ -(1 : ℝ) / 20 := by
    have h4d0 : (0 : ℝ) ≤ (4 : ℝ) * d * d := by
      have h : (0 : ℝ) ≤ d * d := mul_self_nonneg d
      linarith only [h]
    rcases le_or_gt d ((1 : ℝ) / 6) with hd6 | hd6
    · -- d <= 1/6: w*w <= (11/4*d - 1/100)*(11/4*d - 1/100)
      have hwe0 : (0 : ℝ) ≤ (11 : ℝ) / 4 * d - (1 : ℝ) / 100 := by linarith only [hw0, hwe]
      have hw2e : w * w ≤
          ((11 : ℝ) / 4 * d - (1 : ℝ) / 100) * ((11 : ℝ) / 4 * d - (1 : ℝ) / 100) :=
        mul_le_mul hwe hwe hw0 hwe0
      have he2d : ((11 : ℝ) / 4 * d - (1 : ℝ) / 100) *
            ((11 : ℝ) / 4 * d - (1 : ℝ) / 100) =
          (121 : ℝ) / 16 * d * d - (11 : ℝ) / 200 * d + (1 : ℝ) / 10000 := by ring
      have hdd6 : d * d ≤ (1 : ℝ) / 6 * d := by nlinarith only [hd0, hd6]
      have hw8 : (8 : ℝ) * w ≤ (22 : ℝ) * d - (2 : ℝ) / 25 := by linarith only [hwe]
      linarith only [hst2, hCge, hw2e, he2d, hw8, hαd, hdd6, hd0]
    · -- d >= 1/6: w*w <= (4619/10000)*w
      have hw2w : w * w ≤ (4619 : ℝ) / 10000 * w := by
        have h1 : w * w ≤ ((4619 : ℝ) / 10000) * w := by nlinarith only [hw0, hww]
        linarith only [h1]
      have hw8' : ((8 : ℝ) + (4619 : ℝ) / 10000) * w -
          (8 : ℝ) * sqrt8 * d ≤ (25721 : ℝ) / 40000 * d - (84619 : ℝ) / 1000000 := by
        nlinarith only [hwe, hs8lo, hd0]
      have hquad : (25721 : ℝ) / 40000 * d - (4 : ℝ) * d * d ≤
          -(2837 : ℝ) / 720000 := by
        have h2 : (25721 : ℝ) / 40000 - (4 : ℝ) * d ≤ -(2837 : ℝ) / 120000 := by
          linarith only [hd6]
        have h3 : (-(2837 : ℝ) / 120000) ≤ (0 : ℝ) := by norm_num
        nlinarith only [hd6, h2, h3]
      linarith only [hst2, hCge, hw2w, hw8', h4d0, hαd, hd0, hquad]
  -- second principal factor >= 1000
  have hf2 : (1000 : ℝ) ≤ (4 : ℝ) * (C * C) -
      (s * s - t * t) * (s * s - t * t) := by
    have hcc : (16 : ℝ) * (16 : ℝ) ≤ C * C :=
      mul_le_mul hC16 hC16 (by norm_num) (by linarith only [hC16])
    have h1 : (4 : ℝ) * (C * C) ≥ (4 : ℝ) * ((16 : ℝ) * (16 : ℝ)) := by linarith only [hcc]
    have h2 : (s * s - t * t) * (s * s - t * t) ≤ (24 : ℝ) := by
      have h5 : (s + t) * (s + t) ≤ ((84619 : ℝ) / 10000) * ((84619 : ℝ) / 10000) := by
        have hhi : s + t ≤ (84619 : ℝ) / 10000 := by linarith only [hsteq, hww]
        exact mul_le_mul hhi hhi hstnn (by norm_num)
      have h8 : w * w ≤ ((4619 : ℝ) / 10000) * ((4619 : ℝ) / 10000) :=
        mul_le_mul hww hww hw0 (by norm_num)
      -- (s^2-t^2)^2 = (s-t)^2 (s+t)^2 <= w^2 (s+t)^2 <= w^2 k2 <= k1 k2 <= 24
      have step1 : ((s - t) * (s - t)) * ((s + t) * (s + t)) ≤
          (w * w) * ((s + t) * (s + t)) :=
        mul_le_mul_of_nonneg_right hst_le_w (mul_self_nonneg (s + t))
      have step2 : (w * w) * ((s + t) * (s + t)) ≤
          (w * w) * (((84619 : ℝ) / 10000) * ((84619 : ℝ) / 10000)) :=
        mul_le_mul_of_nonneg_left h5 (mul_self_nonneg w)
      have step3 : (w * w) * (((84619 : ℝ) / 10000) * ((84619 : ℝ) / 10000)) ≤
          (((4619 : ℝ) / 10000) * ((4619 : ℝ) / 10000)) *
            (((84619 : ℝ) / 10000) * ((84619 : ℝ) / 10000)) :=
        mul_le_mul_of_nonneg_right h8 (by norm_num)
      have step4 : (((4619 : ℝ) / 10000) * ((4619 : ℝ) / 10000)) *
            (((84619 : ℝ) / 10000) * ((84619 : ℝ) / 10000)) ≤ (24 : ℝ) := by
        norm_num
      have hbridge : (s * s - t * t) * (s * s - t * t) =
          ((s - t) * (s - t)) * ((s + t) * (s + t)) := by ring
      linarith only [hbridge, step1, step2, step3, step4]
    linarith only [h1, h2]
  -- Term 1 <= -799/10
  have hT1 : (s * s + t * t - (2 : ℝ) * C) *
      ((4 : ℝ) * (C * C) - (s * s - t * t) * (s * s - t * t)) ≤ -(50 : ℝ) := by
    have hX : s * s + t * t - (2 : ℝ) * C ≤ -(1 : ℝ) / 20 := hkey
    have hY : (1000 : ℝ) ≤ (4 : ℝ) * (C * C) -
        (s * s - t * t) * (s * s - t * t) := hf2
    have hX0 : s * s + t * t - (2 : ℝ) * C ≤ (0 : ℝ) := by linarith only [hX]
    have hstep1 : (s * s + t * t - (2 : ℝ) * C) *
        ((4 : ℝ) * (C * C) - (s * s - t * t) * (s * s - t * t)) ≤
        (s * s + t * t - (2 : ℝ) * C) * (1000 : ℝ) := by
      have h1 : ((4 : ℝ) * (C * C) - (s * s - t * t) * (s * s - t * t)) *
          (s * s + t * t - (2 : ℝ) * C) ≤
          (1000 : ℝ) * (s * s + t * t - (2 : ℝ) * C) :=
        mul_le_mul_of_nonpos_right hY hX0
      have h2 : (s * s + t * t - (2 : ℝ) * C) *
          ((4 : ℝ) * (C * C) - (s * s - t * t) * (s * s - t * t)) =
          ((4 : ℝ) * (C * C) - (s * s - t * t) * (s * s - t * t)) *
            (s * s + t * t - (2 : ℝ) * C) := by ring
      have h3 : (s * s + t * t - (2 : ℝ) * C) * (1000 : ℝ) =
          (1000 : ℝ) * (s * s + t * t - (2 : ℝ) * C) := by ring
      linarith only [h1, h2, h3]
    have hstep2 : (s * s + t * t - (2 : ℝ) * C) * (1000 : ℝ) ≤
        -(1 : ℝ) / 20 * (1000 : ℝ) := by linarith only [hX]
    have hnum : -(1 : ℝ) / 20 * (1000 : ℝ) = -(50 : ℝ) := by norm_num
    linarith only [hstep1, hstep2, hnum]
  -- Term 2 <= -868 * (a + b)
  have hF1 : (s - t) * (s - t) - (2 : ℝ) * C ≤ -(31 : ℝ) := by
    have h1 : w * w ≤ (1 : ℝ) := by
      have hkw : w * w ≤ ((4619 : ℝ) / 10000) * ((4619 : ℝ) / 10000) :=
        mul_le_mul hww hww hw0 (by norm_num)
      have hk : ((4619 : ℝ) / 10000) * ((4619 : ℝ) / 10000) ≤ (1 : ℝ) := by
        norm_num
      linarith only [hkw, hk]
    have h3 : (2 : ℝ) * C ≥ (32 : ℝ) := by linarith only [hC16]
    linarith only [hst_le_w, h1, h3]
  have hF2 : (28 : ℝ) ≤ (s + t) * (s + t) - (2 : ℝ) * C := by
    have h1 : (8 : ℝ) * (8 : ℝ) ≤ (s + t) * (s + t) :=
      mul_le_mul hstlo hstlo (by norm_num) hstnn
    have h3 : (2 : ℝ) * C ≤ (36 : ℝ) := by linarith only [hC18]
    linarith only [h1, h3]
  have hF2nn : (0 : ℝ) ≤ (s + t) * (s + t) - (2 : ℝ) * C := by linarith only [hF2]
  have hT2 : (a + b) * ((s - t) * (s - t) - (2 : ℝ) * C) *
      ((s + t) * (s + t) - (2 : ℝ) * C) ≤ -(868 : ℝ) * (a + b) := by
    have hprod1 : ((s - t) * (s - t) - (2 : ℝ) * C) *
        ((s + t) * (s + t) - (2 : ℝ) * C) ≤
        (-(31 : ℝ)) * ((s + t) * (s + t) - (2 : ℝ) * C) :=
      mul_le_mul_of_nonneg_right hF1 hF2nn
    have hprod2 : (-(31 : ℝ)) * ((s + t) * (s + t) - (2 : ℝ) * C) ≤
        (-(31 : ℝ)) * (28 : ℝ) := by
      apply mul_le_mul_of_nonpos_left hF2
      norm_num
    have hab0 : (0 : ℝ) ≤ a + b := by linarith only [ha0, hb0]
    have hprod3 : ((s - t) * (s - t) - (2 : ℝ) * C) *
        ((s + t) * (s + t) - (2 : ℝ) * C) ≤ -(868 : ℝ) := by
      have hnum : (-(31 : ℝ)) * (28 : ℝ) = -(868 : ℝ) := by norm_num
      linarith only [hprod1, hprod2, hnum]
    have hstep : (a + b) * (((s - t) * (s - t) - (2 : ℝ) * C) *
        ((s + t) * (s + t) - (2 : ℝ) * C)) ≤ (a + b) * (-(868 : ℝ)) :=
      mul_le_mul_of_nonneg_left hprod3 hab0
    have hassoc : (a + b) * ((s - t) * (s - t) - (2 : ℝ) * C) *
        ((s + t) * (s + t) - (2 : ℝ) * C) =
        (a + b) * (((s - t) * (s - t) - (2 : ℝ) * C) *
          ((s + t) * (s + t) - (2 : ℝ) * C)) := by ring
    have hcomm : (a + b) * (-(868 : ℝ)) = -(868 : ℝ) * (a + b) := by ring
    linarith only [hstep, hassoc, hcomm]
  -- Term 3 <= 86 * (a + b)
  have hF3lo : (0 : ℝ) ≤ s * s + t * t + (2 : ℝ) * C - a - b := by
    have h1 : (s + t) * (s + t) ≤ (2 : ℝ) * (s * s + t * t) := by
      have hid : (2 : ℝ) * (s * s + t * t) - (s + t) * (s + t) = (s - t) * (s - t) := by ring
      linarith only [hid, mul_self_nonneg (s - t)]
    have h2 : (8 : ℝ) * (8 : ℝ) ≤ (s + t) * (s + t) :=
      mul_le_mul hstlo hstlo (by norm_num) hstnn
    have h3 : (2 : ℝ) * C ≥ (32 : ℝ) := by linarith only [hC16]
    have h4 : a + b ≤ (1 : ℝ) := hab_le_1
    linarith only [h1, h2, h3, h4]
  have hF3hi : s * s + t * t + (2 : ℝ) * C - a - b ≤ (86 : ℝ) := by
    have hab0 : (0 : ℝ) ≤ a + b := by linarith only [ha0, hb0]
    have h1 : w * w ≤ (1 : ℝ) := by
      have hkw : w * w ≤ ((4619 : ℝ) / 10000) * ((4619 : ℝ) / 10000) :=
        mul_le_mul hww hww hw0 (by norm_num)
      have hk : ((4619 : ℝ) / 10000) * ((4619 : ℝ) / 10000) ≤ (1 : ℝ) := by
        norm_num
      linarith only [hkw, hk]
    have h3 : (2 : ℝ) * C ≤ (36 : ℝ) := by linarith only [hC18]
    have h4 : (8 : ℝ) * w ≤ (4 : ℝ) := by linarith only [hww]
    linarith only [hst2, h1, h3, h4, hab0]
  have hT3 : (a - b) * (a - b) * (s * s + t * t + (2 : ℝ) * C - a - b)
      ≤ (86 : ℝ) * (a + b) := by
    have hab0 : (0 : ℝ) ≤ a + b := by linarith only [ha0, hb0]
    have hstep1 : ((a - b) * (a - b)) * (s * s + t * t + (2 : ℝ) * C - a - b)
        ≤ (a + b) * (s * s + t * t + (2 : ℝ) * C - a - b) :=
      mul_le_mul_of_nonneg_right hsqab hF3lo
    have hstep2 : (a + b) * (s * s + t * t + (2 : ℝ) * C - a - b)
        ≤ (a + b) * (86 : ℝ) := mul_le_mul_of_nonneg_left hF3hi hab0
    have hcomm : (a + b) * (86 : ℝ) = (86 : ℝ) * (a + b) := by ring
    linarith only [hstep1, hstep2, hcomm]
  -- Q1 = 16*q*(y2*y2-y5*y5)*(y3*y3-y6*y6) <= 350*(a+b)
  have hst3 : s * t ≤ (20 : ℝ) := by
    have h446 : (44619 : ℝ) / 10000 = (4 : ℝ) + (4619 : ℝ) / 10000 := by norm_num
    have hs446 : s ≤ (44619 : ℝ) / 10000 := by linarith only [hs_le, hww, h446]
    have ht446 : t ≤ (44619 : ℝ) / 10000 := by linarith only [ht_le, hww, h446]
    have h1 : s * t ≤ ((44619 : ℝ) / 10000) * ((44619 : ℝ) / 10000) :=
      mul_le_mul hs446 ht446 ht0 (by norm_num)
    have h2 : ((44619 : ℝ) / 10000) * ((44619 : ℝ) / 10000) ≤ (20 : ℝ) := by norm_num
    linarith only [h1, h2]
  have hq1 : (16 : ℝ) * q * ((y2 * y2 - y5 * y5) * (y3 * y3 - y6 * y6))
      ≤ (350 : ℝ) * (a + b) := by
    have hab0 : (0 : ℝ) ≤ a + b := by linarith only [ha0, hb0]
    have hst0 : (0 : ℝ) ≤ s * t := mul_nonneg hs0 ht0
    have hq1b : -(1 : ℝ) ≤ q ∧ q ≤ (1 : ℝ) := by
      dsimp only [q]
      constructor <;> linarith only [hy1sq9, hy4sq8, hy1sq8, hy4sq9]
    have h2uv : ((2 : ℝ)) * (y2 - y5) * (y3 - y6) ≤ a + b := by
      have h : a + b - (2 : ℝ) * (y2 - y5) * (y3 - y6) =
          (y2 - y5 - (y3 - y6)) * (y2 - y5 - (y3 - y6)) := by
        dsimp only [a, b]; ring
      linarith only [h, mul_self_nonneg (y2 - y5 - (y3 - y6))]
    have h2uvn : -((2 : ℝ)) * (y2 - y5) * (y3 - y6) ≤ a + b := by
      have h : a + b + (2 : ℝ) * (y2 - y5) * (y3 - y6) =
          (y2 - y5 + (y3 - y6)) * (y2 - y5 + (y3 - y6)) := by
        dsimp only [a, b]; ring
      linarith only [h, mul_self_nonneg (y2 - y5 + (y3 - y6))]
    have hprod : (y2 * y2 - y5 * y5) * (y3 * y3 - y6 * y6) =
        s * t * ((y2 - y5) * (y3 - y6)) := by dsimp only [s, t]; ring
    have hp_hi : s * t * ((y2 - y5) * (y3 - y6)) ≤ s * t * ((a + b) / (2 : ℝ)) := by
      have hhalf : (y2 - y5) * (y3 - y6) ≤ (a + b) / (2 : ℝ) := by linarith only [h2uv]
      exact mul_le_mul_of_nonneg_left hhalf hst0
    have hp_lo : -(s * t * ((a + b) / (2 : ℝ))) ≤ s * t * ((y2 - y5) * (y3 - y6)) := by
      have hhalf : -((a + b) / (2 : ℝ)) ≤ (y2 - y5) * (y3 - y6) := by linarith only [h2uvn]
      have hstep := mul_le_mul_of_nonneg_left hhalf hst0
      have hbridge : s * t * (-((a + b) / (2 : ℝ))) =
          -(s * t * ((a + b) / (2 : ℝ))) := by ring
      linarith only [hstep, hbridge]
    have hqp : q * ((y2 * y2 - y5 * y5) * (y3 * y3 - y6 * y6))
        ≤ s * t * ((a + b) / (2 : ℝ)) := by
      rw [hprod]
      have hA : (0 : ℝ) ≤ (1 : ℝ) - q := by linarith only [hq1b.2]
      have hB : (0 : ℝ) ≤ (1 : ℝ) + q := by linarith only [hq1b.1]
      have hC' : (0 : ℝ) ≤ s * t * ((a + b) / (2 : ℝ)) -
          s * t * ((y2 - y5) * (y3 - y6)) := by linarith only [hp_hi]
      have hD : (0 : ℝ) ≤ s * t * ((a + b) / (2 : ℝ)) +
          s * t * ((y2 - y5) * (y3 - y6)) := by linarith only [hp_lo]
      -- q*K' <= K by the exact half-sum certificate
      -- 2*(K - q*K') = (1-q)*(K+K') + (1+q)*(K-K')
      have hhalf : (2 : ℝ) * (s * t * ((a + b) / (2 : ℝ)) -
          q * (s * t * ((y2 - y5) * (y3 - y6)))) =
          (1 - q) * (s * t * ((a + b) / (2 : ℝ)) +
            s * t * ((y2 - y5) * (y3 - y6))) +
          (1 + q) * (s * t * ((a + b) / (2 : ℝ)) -
            s * t * ((y2 - y5) * (y3 - y6))) := by ring
      have hm1 : (0 : ℝ) ≤ (1 - q) * (s * t * ((a + b) / (2 : ℝ)) +
          s * t * ((y2 - y5) * (y3 - y6))) := mul_nonneg hA hD
      have hm2 : (0 : ℝ) ≤ (1 + q) * (s * t * ((a + b) / (2 : ℝ)) -
          s * t * ((y2 - y5) * (y3 - y6))) := mul_nonneg hB hC'
      linarith only [hhalf, hm1, hm2]
    have hKle : s * t * ((a + b) / (2 : ℝ)) ≤ (10 : ℝ) * (a + b) := by
      have h0 : (0 : ℝ) ≤ (a + b) / (2 : ℝ) := by linarith only [hab0]
      have h1 : s * t * ((a + b) / (2 : ℝ)) ≤ (20 : ℝ) * ((a + b) / (2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hst3 h0
      linarith only [h1]
    have hqp' : (16 : ℝ) * q * ((y2 * y2 - y5 * y5) * (y3 * y3 - y6 * y6)) ≤
        (16 : ℝ) * (s * t * ((a + b) / (2 : ℝ))) := by linarith only [hqp]
    linarith only [hqp', hKle, hab0]
  -- Q2 = -8*q*q*(X+Y-C) <= 16
  have hq2 : -(8 : ℝ) * q * q *
      ((y2 * y2 + y3 * y3 + y5 * y5 + y6 * y6) - C) ≤ (16 : ℝ) := by
    have h2ge : (2 : ℝ) ≤ y2 := by linarith only [h2l]
    have h3ge : (2 : ℝ) ≤ y3 := h3l
    have h5ge : (2 : ℝ) ≤ y5 := h5l
    have h6ge : (2 : ℝ) ≤ y6 := h6l
    have h24 : (2 : ℝ) * (2 : ℝ) ≤ y2 * y2 :=
      (mul_self_le_mul_self_iff (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
        (by linarith only [h2ge] : (0 : ℝ) ≤ y2)).mp h2ge
    have h34 : (2 : ℝ) * (2 : ℝ) ≤ y3 * y3 :=
      (mul_self_le_mul_self_iff (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
        (by linarith only [h3ge] : (0 : ℝ) ≤ y3)).mp h3ge
    have h54 : (2 : ℝ) * (2 : ℝ) ≤ y5 * y5 :=
      (mul_self_le_mul_self_iff (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
        (by linarith only [h5ge] : (0 : ℝ) ≤ y5)).mp h5ge
    have h64 : (2 : ℝ) * (2 : ℝ) ≤ y6 * y6 :=
      (mul_self_le_mul_self_iff (by norm_num : (0 : ℝ) ≤ (2 : ℝ))
        (by linarith only [h6ge] : (0 : ℝ) ≤ y6)).mp h6ge
    have hXY16 : (16 : ℝ) ≤ y2 * y2 + y3 * y3 + y5 * y5 + y6 * y6 := by
      linarith only [h24, h34, h54, h64]
    have hXYC : -(2 : ℝ) ≤ (y2 * y2 + y3 * y3 + y5 * y5 + y6 * y6) - C := by
      linarith only [hXY16, hC18]
    have hqlo : (0 : ℝ) ≤ (1 : ℝ) + q := by
      dsimp only [q]; linarith only [hy1sq8, hy4sq9]
    have hqhi : (0 : ℝ) ≤ (1 : ℝ) - q := by
      dsimp only [q]; linarith only [hy1sq9, hy4sq8]
    have hq2b : q * q ≤ (1 : ℝ) := by nlinarith only [hqlo, hqhi]
    have hcoef : -(8 : ℝ) * q * q ≤ (0 : ℝ) := by
      have h : (0 : ℝ) ≤ q * q := mul_self_nonneg q
      linarith only [h]
    have hstep := mul_le_mul_of_nonpos_left hXYC hcoef
    have hnum : -(8 : ℝ) * q * q * (-(2 : ℝ)) = (16 : ℝ) * (q * q) := by ring
    linarith only [hstep, hnum, hq2b]
  -- identity + assembly
  have hab0 : (0 : ℝ) ≤ a + b := by linarith only [ha0, hb0]
  have hqsum : (16 : ℝ) * q * ((y2 * y2 - y5 * y5) * (y3 * y3 - y6 * y6)) -
      (8 : ℝ) * q * q * ((y2 * y2 + y3 * y3 + y5 * y5 + y6 * y6) - C)
      ≤ (350 : ℝ) * (a + b) + (16 : ℝ) := by linarith only [hq1, hq2]
  have hnegab : -(868 : ℝ) * (a + b) + (86 : ℝ) * (a + b) + (350 : ℝ) * (a + b)
      ≤ (0 : ℝ) := by
    linarith only [hab0]
  have h32 : (32 : ℝ) * deltaY y1 y2 y3 y4 y5 y6 ≤ -(34 : ℝ) := by
    have hid : (32 : ℝ) * deltaY y1 y2 y3 y4 y5 y6 =
        (s * s + t * t - (2 : ℝ) * C) *
            ((4 : ℝ) * (C * C) - (s * s - t * t) * (s * s - t * t)) +
          (a + b) * ((s - t) * (s - t) - (2 : ℝ) * C) *
            ((s + t) * (s + t) - (2 : ℝ) * C) +
          (a - b) * (a - b) * (s * s + t * t + (2 : ℝ) * C - a - b) +
          (16 : ℝ) * q * ((y2 * y2 - y5 * y5) * (y3 * y3 - y6 * y6)) -
          (8 : ℝ) * q * q *
            (y2 * y2 + y3 * y3 + y5 * y5 + y6 * y6 - C) := by
      simpa only [s, t, C, q, a, b] using deltaY_867_identity y1 y2 y3 y4 y5 y6
    rw [hid]
    linarith only [hT1, hT2, hT3, hqsum, hnegab]
  linarith only [h32]

/-- `lpIneqStatement_119` (`CertifiedIneqHolds "8673686234 c"`), proved. -/
theorem lpIneqStatement_119_proved : Kepler.Assembly.lpIneqStatement_119 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  obtain ⟨h1l, h1h⟩ := h1
  obtain ⟨h2l, h2h⟩ := h2
  obtain ⟨h3l, h3h⟩ := h3
  obtain ⟨h4l, h4h⟩ := h4
  obtain ⟨h5l, h5h⟩ := h5
  obtain ⟨h6l, h6h⟩ := h6
  rcases le_or_gt ((y2 + y3 + y5 + y6) - (7.99 : ℝ))
      ((2.75 : ℝ) * ((y1 + y4) / (2 : ℝ) - sqrt8)) with hle | hgt
  · exact Or.inr (Or.inr (deltaY_867_branch_neg y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
      h3l h3h h4l h4h h5l h5h h6l h6h hle))
  · exact Or.inl hgt

/-- `lpIneqStatement_120` (`CertifiedIneqHolds "8673686234 b"`), proved from
the same branch lemma: the `y4 = 3` pin lowers the mean threshold
`2.75*((y1+y4)/2 - sqrt8)` to `2.75*(y1 - sqrt8)` because `y4 = 3 >= y1`. -/
theorem lpIneqStatement_120_proved : Kepler.Assembly.lpIneqStatement_120 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  obtain ⟨h1l, h1h⟩ := h1
  obtain ⟨h2l, h2h⟩ := h2
  obtain ⟨h3l, h3h⟩ := h3
  obtain ⟨h4l, h4h⟩ := h4
  obtain ⟨h5l, h5h⟩ := h5
  obtain ⟨h6l, h6h⟩ := h6
  have hy4 : y4 = (3.0 : ℝ) := by linarith
  have hs83 : sqrt8 ≤ (3.0 : ℝ) := by
    have h1 : sqrt8 * sqrt8 ≤ (3.0 : ℝ) * (3.0 : ℝ) := by
      have h2 : sqrt8 * sqrt8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ (8 : ℝ))
      linarith
    exact (mul_self_le_mul_self_iff (Real.sqrt_nonneg 8)
      (by norm_num : (0 : ℝ) ≤ (3.0 : ℝ))).mpr h1
  rcases le_or_gt ((y2 + y3 + y5 + y6) - (7.99 : ℝ)) ((2.75 : ℝ) * (y1 - sqrt8)) with
    hle | hgt
  · exact Or.inr (deltaY_867_branch_neg y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h
      h3l h3h (le_trans hs83 h4l) h4h h5l h5h h6l h6h (by linarith [hle, h1h, hy4]))
  · exact Or.inl hgt

end Kepler.Nli8673686234
