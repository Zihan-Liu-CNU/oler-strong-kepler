/-
Cohesive submodule `Kepler.Text.Packing.PA21.GrkCell3` (split from `PackingAuto21`).
-/
module

public import Kepler.Text.Packing.PA21.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Data.SetLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Matrix

/-! ## MERGE-INEQ wave 1: GRKIBMP dispatcher helpers

Mirror pieces of the HOL proof body (merge_ineq.hl:3794-3816), kept
private: the two `if`-expansions of `h0cut` (optimize.hl:138/146), the
numeric `h0 < hplus` (Nonlinear_lemma.hl:957-961), and the
`funext`-shape projection `nonf_gamma2_x1_div_a_v2
(functional_equation.hl:1237-1244)`. -/

/-- HOL `Optimize.h0cutA` (optimize.hl:138-144): at or below the cut
`2 * h0` the weight is `1`. -/
theorem p21_h0cutA (y : ℝ) (hy : y ≤ 2 * h0) : h0cut y = 1 := by
  simp only [h0cut, if_pos hy]

/-- HOL `Optimize.h0cutB` (optimize.hl:146-152): above the cut the
weight is `0`. -/
theorem p21_h0cutB (y : ℝ) (hy : 2 * h0 < y) : h0cut y = 0 := by
  simp only [h0cut, if_neg (show ¬(y ≤ 2 * h0) from fun hc => absurd hy (by linarith))]

/-- HOL `Nonlinear_lemma.h0_lt_hplus` (Nonlinear_lemma.hl:957-961):
numeric (`1.26 < 1.3254`). -/
theorem p21_h0_lt_hplus : h0 < hplus := by norm_num [h0, hplus]

/-- HOL `Functional_equation.nonf_gamma2_x1_div_a_v2`
(functional_equation.hl:1237-1244): the six-variable lift of
`gamma2_x_div_azim_v2` ignores its last five arguments. -/
private theorem p21_nonf_gamma2x1DivAV2 (m x1 x2 x3 x4 x5 x6 : ℝ) :
    gamma2x1DivAV2 m x1 x2 x3 x4 x5 x6 = gamma2_x_div_azim_v2 m x1 := rfl

/-- The same projection in the `y_of_x`-packaged form the bank entries
are stated in (`yOfX` rescales to squared lengths, and the lift projects
back to `y1` alone, exactly the `(y * y)` x-argument of `GRKIBMP_concl`). -/
private theorem p21_nonf_gamma2x1DivAV2_yOfX (m y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (gamma2x1DivAV2 m) y1 y2 y3 y4 y5 y6 = gamma2_x_div_azim_v2 m (y1 * y1) :=
  rfl

/-- HOL `GRKIBMP` (merge_ineq.hl:3794-3816, `add_hyp ["GRKIBMP A V2";
"GRKIBMP B V2"] GRKIBMP_concl`; ~20-line proof: entries ineq.hl:1520-1535 /
1537-1552 instantiated at y2..y6 := 1).  MERGE-INEQ wave 0 skeleton. -/
theorem GRKIBMP : grk_bank → GRKIBMP_concl := by
  -- :3799-3800 strip the two bank entries and instantiate them at
  -- y2..y6 := 1 (the [1,1] singleton boxes close by `le_rfl`).
  rintro ⟨hA, hB⟩ y hy2 hy8
  rcases lt_or_ge y (2 * hplus) with hlt | hge
  · -- :3815 short-edge side: entry A keeps `h0cut y` symbolic and gives
    -- the strict bound `> 0.008`; final REAL_ARITH lifts it to `≥ 0`.
    have hA1 := hA y 1 1 1 1 1 hy2 (le_of_lt hlt) le_rfl le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    rw [p21_nonf_gamma2x1DivAV2_yOfX] at hA1
    linarith
  · -- :3805-3810 long-edge side: `2 * h0 < 2 * hplus ≤ y` forces
    -- `h0cut y = 0` (h0cutB via h0_lt_hplus); entry B then supplies the
    -- nonnegativity with x-argument `y * y` unchanged (via the nonf
    -- defeq `p21_nonf_gamma2x1DivAV2_yOfX`).
    rw [p21_h0cutB y (by linarith [p21_h0_lt_hplus, hge])]
    exact hB y 1 1 1 1 1 hge hy8 le_rfl le_rfl le_rfl le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl le_rfl

/-! ## MERGE-INEQ wave 1+: the GRKIBMP B V2 bank entry, proved by hand
(grkibmb scout lane W1, 2026-10-12; docs/scouts/grkibmb-scout.md §2.1)

`bank_GRKIBMPBV2` is the sharp-edge entry: its kernel vanishes exactly at
the box corner y1 = √8 (both the `8 - x` and the `1 - √x/√8` factors die
there), so no interval subdivision can separate 0 — the hand proof walks
the factorization instead.  Structure (scout §2.1): for `y = y1 ∈
[2hplus, √8]`, `gamma2_x_div_azim_v2 0 (y*y) = (√8-y) * [(√8+y)y/24 -
4·mm1/(π·√8)]`; the first factor is ≥ 0 by the box, and the bracket is
minimized at y = 2hplus where the numeric seed `p21_mm1_lt_four_thirds`
(mm1 ≈ 1.0121 < 4/3) leaves a comfortable slack after cross-multiplication.

The seed upgrades the PA20 `HJKDESR1a_1cell` bound (mm1 < π√2/3): the
crude `arccos(1/3) ≤ π/2 - 1/3` is not enough for `mm1 < 4/3`, so we take
the sin-Taylor one step further via Mathlib's cubic lower bound
`Real.sin_ge_sub_cube` at the half angle — `cos(2u) = 1 - 2·sin²u ≤
1 - 2(u - u³/6)² < 1/3` for `u = 247/400` — giving `arccos(1/3) ≤ 247/200`
and hence `sol0 ≤ 3·247/200 - π`. -/

/-- Stepping stone for `p21_mm1_lt_four_thirds`: `arccos(1/3) ≤ 247/200`.
From `Real.sin_ge_sub_cube` at `u = 247/400` (`sin u ≥ u - u³/6 > 0`),
`cos(247/200) = 1 - 2·sin²u ≤ 1 - 2(u - u³/6)² < 1/3` (rational check),
then antitonicity of `arccos`. -/
private theorem p21_arccos_one_third_le : Real.arccos (1 / 3 : ℝ) ≤ 247 / 200 := by
  have hpi : (3.14:ℝ) < Real.pi := Real.pi_gt_d2
  have hcos : Real.cos (247 / 200) ≤ 1 / 3 := by
    have hsb := Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 247 / 400)
    have hpos : (0:ℝ) < 247 / 400 - (247 / 400) ^ 3 / 6 := by norm_num
    have hsq : (247 / 400 - (247 / 400) ^ 3 / 6) ^ 2 ≤ (Real.sin (247 / 400)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hsb 2
    have hhalf := Real.sin_sq_eq_half_sub (x := 247 / 400)
    have h2 : (2:ℝ) * (247 / 400) = 247 / 200 := by norm_num
    have hE : Real.cos (247 / 200) = 1 - 2 * (Real.sin (247 / 400)) ^ 2 := by
      rw [← h2, hhalf]; ring
    rw [hE]
    have hkey : (1:ℝ) / 3 < (247 / 400 - (247 / 400) ^ 3 / 6) ^ 2 := by norm_num
    linarith
  have hstep : Real.arccos (1 / 3) ≤ Real.arccos (Real.cos (247 / 200)) :=
    Real.arccos_le_arccos hcos
  rw [Real.arccos_cos (by linarith) (by linarith)] at hstep
  exact hstep

/-- Numeric seed for the GRKIBMP slice: `mm1 < 4/3` (mm1 ≈ 1.0121).
Strengthens PA20's `HJKDESR1a_1cell` (`mm1 < π·√2/3`), which is insufficient
here.  Chain: `sol0 = 3·arccos(1/3) - π ≤ 3·247/200 - π` (stepping stone
above), then `mm1 < 4/3 ⟺ sol0·(3√8+80) < 16π` via `tau0 = 4π - 20·sol0`,
closed by the everywhere-positive split `π(3√8+96) - 3·(247/200)(3√8+80)
= (3√8+96)(π - 3.14) + (5.04 - 1.695·√8)` with `3.14 < π` and `√8 ≤ 2.829`
(positive remainder ≈ 0.245). -/
private theorem p21_mm1_lt_four_thirds : mm1 < 4 / 3 := by
  have hpi : (3.14:ℝ) < Real.pi := Real.pi_gt_d2
  have hs8le : Real.sqrt 8 ≤ (2.829:ℝ) :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have har := p21_arccos_one_third_le
  have hsol : sol0 ≤ 3 * (247 / 200) - Real.pi := by
    have h0 : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
    linarith
  have htaupos : (0:ℝ) < tau0 := by
    have h0 : tau0 = 4 * Real.pi - 20 * sol0 := rfl
    linarith
  have hs8nn : (0:ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have hkey : sol0 * (3 * Real.sqrt 8 + 80) < 16 * Real.pi := by
    have hmul : sol0 * (3 * Real.sqrt 8 + 80)
        ≤ (3 * (247 / 200) - Real.pi) * (3 * Real.sqrt 8 + 80) :=
      mul_le_mul_of_nonneg_right hsol (by linarith)
    have hE1 : (3 * (247 / 200) - Real.pi) * (3 * Real.sqrt 8 + 80)
        = 3 * (247 / 200) * (3 * Real.sqrt 8 + 80)
          - Real.pi * (3 * Real.sqrt 8 + 80) := by ring
    have hE2 : Real.pi * (3 * Real.sqrt 8 + 96)
        = Real.pi * (3 * Real.sqrt 8 + 80) + 16 * Real.pi := by ring
    have hE3 : Real.pi * (3 * Real.sqrt 8 + 96)
        - 3 * (247 / 200) * (3 * Real.sqrt 8 + 80)
        = (3 * Real.sqrt 8 + 96) * (Real.pi - 3.14)
          + (5.04 - 1.695 * Real.sqrt 8) := by ring
    have h1 : (0:ℝ) ≤ (3 * Real.sqrt 8 + 96) * (Real.pi - 3.14) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : (0:ℝ) < 5.04 - 1.695 * Real.sqrt 8 := by linarith
    have hpos1 : (0:ℝ) < Real.pi * (3 * Real.sqrt 8 + 96)
        - 3 * (247 / 200) * (3 * Real.sqrt 8 + 80) := by
      rw [hE3]; linarith
    rw [hE1] at hmul
    linarith
  have hmm1 : mm1 = sol0 * Real.sqrt 8 / tau0 := rfl
  have h3 : (0:ℝ) < 3 := by norm_num
  have hstep : sol0 * Real.sqrt 8 < (4 / 3) * tau0 := by
    rw [show (4/3:ℝ) * tau0 = 4 * tau0 / 3 from by ring, lt_div_iff₀ h3]
    have hsplit : 4 * tau0 = 16 * Real.pi - 80 * sol0 := by
      have h0 : tau0 = 4 * Real.pi - 20 * sol0 := rfl
      rw [h0]; ring
    have hprod : sol0 * Real.sqrt 8 * 3 = sol0 * (3 * Real.sqrt 8 + 80)
        - 80 * sol0 := by ring
    linarith
  rw [hmm1]
  exact (div_lt_iff₀ htaupos).mpr hstep

/-- The sharp-edge GRKIBMP B V2 bank entry (HOL `GRKIBMP B V2`,
ineq.hl:1537-1552; sharp.hl:246 proves the corner equality), PROVED by hand
— no certificate needed.  Proof: the `y2..y6 ∈ [1,1]` box closes by
`le_rfl` inside `gamma2x1DivAV2` (projection to `y1`, via the rfl bridge
`p21_nonf_gamma2x1DivAV2_yOfX`); with `m = 0` the mm2/lfun term dies and
`√(y1²) = y1`; the kernel factors as `(√8-y1)·[(√8+y1)y1/24 -
4mm1/(π√8)]`; the first factor is nonnegative by the box, the bracket is
bounded below at `y1 = 2hplus` by monotone growth of `(√8+y)y`, and
`96·mm1 < 128 ≤ (√8+2hplus)·2hplus·π·√8` (numeric seed
`p21_mm1_lt_four_thirds` + `π > 3.14`, `√8 > 2.828`, `(√8)² = 8`)
cross-multiplies to the bracket's nonnegativity. -/
theorem bank_GRKIBMPBV2_proof : bank_GRKIBMPBV2 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy8 _ _ _ _ _ _ _ _ _ _
  have hppos : (0:ℝ) < hplus := by norm_num [hplus]
  have hpi : (3.14:ℝ) < Real.pi := Real.pi_gt_d2
  have hs8nn : (0:ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have h0y1 : 0 ≤ y1 := by linarith
  have hsqrt1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self h0y1
  have hrw : (8 - y1 * y1) * y1 / 24
        - 2 * (2 * mm1 / Real.pi) * (1 - y1 / Real.sqrt 8)
      = (Real.sqrt 8 - y1)
        * ((Real.sqrt 8 + y1) * y1 / 24 - 4 * mm1 / (Real.pi * Real.sqrt 8)) := by
    have hsq8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have hquad : (Real.sqrt 8 - y1) * (Real.sqrt 8 + y1) = 8 - y1 * y1 := by
      calc (Real.sqrt 8 - y1) * (Real.sqrt 8 + y1)
          = Real.sqrt 8 * Real.sqrt 8 - y1 * y1 := by ring
        _ = 8 - y1 * y1 := by rw [hsq8]
    have hden : (24:ℝ) * (Real.pi * Real.sqrt 8) ≠ 0 := by positivity
    refine mul_right_cancel₀ hden ?_
    have e1 : ((8 - y1 * y1) * y1 / 24
          - 2 * (2 * mm1 / Real.pi) * (1 - y1 / Real.sqrt 8))
        * ((24:ℝ) * (Real.pi * Real.sqrt 8))
        = (8 - y1 * y1) * y1 * (Real.pi * Real.sqrt 8)
          - 96 * mm1 * (Real.sqrt 8 - y1) := by
      field_simp
      ring
    have e2 : ((Real.sqrt 8 - y1)
          * ((Real.sqrt 8 + y1) * y1 / 24 - 4 * mm1 / (Real.pi * Real.sqrt 8)))
        * ((24:ℝ) * (Real.pi * Real.sqrt 8))
        = (Real.sqrt 8 - y1) * (Real.sqrt 8 + y1) * y1 * (Real.pi * Real.sqrt 8)
          - 96 * mm1 * (Real.sqrt 8 - y1) := by
      field_simp
      ring
    rw [hquad] at e2
    rw [e1, e2]
  have hbr : 0 ≤ (Real.sqrt 8 + y1) * y1 / 24
      - 4 * mm1 / (Real.pi * Real.sqrt 8) := by
    have hden : 0 < (24:ℝ) * (Real.pi * Real.sqrt 8) := by positivity
    have h43 : mm1 < 4 / 3 := p21_mm1_lt_four_thirds
    have hseed : (96:ℝ) * mm1 < 128 :=
      (mul_lt_mul_of_pos_left h43 (by norm_num : (0:ℝ) < 96)).trans_le (by norm_num)
    have hnum : (128:ℝ) ≤ (Real.sqrt 8 + 2 * hplus) * (2 * hplus)
        * (Real.pi * Real.sqrt 8) := by
      rw [show (2:ℝ) * hplus = 2.6508 from by norm_num [hplus]]
      have hs8ge : (2.828:ℝ) < Real.sqrt 8 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hE : (Real.sqrt 8 + 2.6508) * 2.6508 * (Real.pi * Real.sqrt 8)
          = (2.6508:ℝ) * (Real.sqrt 8 * Real.sqrt 8) * Real.pi
            + (2.6508 * 2.6508) * (Real.pi * Real.sqrt 8) := by ring
      rw [Real.mul_self_sqrt (by norm_num)] at hE
      have hC : (3.14 * 2.828:ℝ) ≤ Real.pi * Real.sqrt 8 :=
        mul_le_mul hpi.le hs8ge.le (by norm_num) (by positivity)
      linarith
    have hmono : (Real.sqrt 8 + 2 * hplus) * (2 * hplus)
        ≤ (Real.sqrt 8 + y1) * y1 :=
      mul_le_mul (by linarith) hy1 (by linarith) (by linarith)
    have hchain : (96:ℝ) * mm1 < (Real.sqrt 8 + y1) * y1
        * (Real.pi * Real.sqrt 8) := by
      calc (96:ℝ) * mm1 < 128 := hseed
        _ ≤ (Real.sqrt 8 + 2 * hplus) * (2 * hplus) * (Real.pi * Real.sqrt 8) := hnum
        _ ≤ (Real.sqrt 8 + y1) * y1 * (Real.pi * Real.sqrt 8) :=
              mul_le_mul_of_nonneg_right hmono (by positivity)
    have hcross : 0 ≤ (Real.sqrt 8 + y1) * y1 * (Real.pi * Real.sqrt 8)
        - 96 * mm1 := by linarith
    have hX0 : (Real.sqrt 8 + y1) * y1 / 24 - 4 * mm1 / (Real.pi * Real.sqrt 8)
        = ((Real.sqrt 8 + y1) * y1 * (Real.pi * Real.sqrt 8) - 96 * mm1)
          / ((24:ℝ) * (Real.pi * Real.sqrt 8)) := by
      field_simp
      ring
    rw [hX0]
    exact div_nonneg hcross hden.le
  rw [show yOfX (gamma2x1DivAV2 0) y1 y2 y3 y4 y5 y6
      = gamma2_x_div_azim_v2 0 (y1 * y1) from rfl]
  rw [show gamma2_x_div_azim_v2 0 (y1 * y1)
      = (8 - y1 * y1) * Real.sqrt (y1 * y1) / 24
        - (2 * (2 * mm1 / Real.pi) * (1 - Real.sqrt (y1 * y1) / Real.sqrt 8)
          - (8 * mm2 / Real.pi) * 0 * lfun (Real.sqrt (y1 * y1) / 2)) from rfl,
    hsqrt1, mul_zero, zero_mul, sub_zero, hrw]
  exact mul_nonneg (by linarith) hbr


/-! ## MERGE-INEQ wave 2: the GRKIBMP A V2 bank entry, hand-proved
analytically (grkibmb scout lane W2, 2026-10-12; docs/scouts/grkibmb-scout.md
§2.2)

`bank_GRKIBMPAV2` needs `0.008 < gamma2_x_div_azim_v2 (h0cut y1) (y1*y1)` on
`y1 ∈ [2, 2hplus]`, `y2..y6 ∈ [1,1]` (the lift ignores the last five
coordinates).  Fully elementary route, no certificates: split at the
`h0cut` breakpoint `2·h0 = 2.52` —
* m = 1 arm (`y1 ≤ 2·h0`): the weight is 1, `lfun` is linear
  (`lfun(y1/2) = (2h0−y1)/(2(h0−1))`, PA2:466), and after collecting terms
  the bound is affine in `y1` with positive slope and value `≈ 0.0091` at
  `y1 = 2` — one chord bound for the cubic `(8−y²)y/24` (exact identity
  `g(y) = 1/3 − (y−2)(y²+2y−4)/24` with `y²+2y−4 ≤ 7.3904` on the box) plus
  rational two-sided enclosures of `mm1`/`mm2`.
* m = 0 arm (`2·h0 < y1 ≤ 2·hplus`): the weight dies and the kernel is
  exactly the B V2 factorization `(√8−y1)·[(√8+y1)y1/24 − 4mm1/(π√8)]`
  (lemmatized below as `p21_av2_grk_factor`, the `hrw` of
  `bank_GRKIBMPBV2_proof`); both factors are bounded at their interval ends,
  product `≥ 0.1776·0.105 ≈ 0.0186 > 0.008`.

The numeric seed both arms consume is a sharpening of wave W1's
`p21_arccos_one_third_le` (247/200): the triple-angle identity
`cos 3w = 4cos³w − 3cos w` at `w = 1231/3000` (increasing on `[1/2,∞)`,
fed by the same sin-cubic half-angle bound) gives `arccos(1/3) ≤ 1.231`,
which through `sol0`/`tau0` yields the two-sided enclosure
`5023/5000 ≤ mm1 ≤ 507/500` (true value ≈ 1.0121) needed because the m = 1
arm cancels to within 2% of the target.  All numeric margins are exact
rational checks (`norm_num`), π bounds are Mathlib's `pi_gt_d6`/`pi_lt_d4`. -/

/-- Stepping stone for the A V2 slice: `arccos(1/3) ≤ 1231/1000` (true value
1.23096).  From `Real.sin_ge_sub_cube` at `w/2` with `w = 1231/3000`:
`cos w = 1 − 2sin²(w/2) ≤ 1 − 2(w/2 − w³/48)² =: c`, `cos w ≥ 1 − w²/2 ≥ 1/2`,
and `4x³ − 3x` is increasing on `[1/2, ∞)`, so by `Real.cos_three_mul`
`cos(3w) = 4cos³w − 3cos w ≤ 4c³ − 3c ≤ 1/3` (rational check); antitonicity
of `arccos` on `0 < 3w = 1231/1000 < π` finishes. -/
private theorem p21_arccos_one_third_le_1231 : Real.arccos (1 / 3 : ℝ) ≤ 1231 / 1000 := by
  have hw0 : (0 : ℝ) ≤ 1231 / 3000 / 2 := by norm_num
  have hsb := Real.sin_ge_sub_cube hw0
  have hpos : (0 : ℝ) < 1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6 := by norm_num
  have hsq : (1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6) ^ 2
      ≤ (Real.sin (1231 / 3000 / 2)) ^ 2 := pow_le_pow_left₀ (by norm_num) hsb 2
  have hhalf := Real.sin_sq_eq_half_sub (x := 1231 / 3000 / 2)
  have hcw : Real.cos (1231 / 3000)
      = 1 - 2 * (Real.sin (1231 / 3000 / 2)) ^ 2 := by
    conv_lhs => rw [← show (2 : ℝ) * (1231 / 3000 / 2) = 1231 / 3000 from by norm_num]
    rw [hhalf]
    ring
  have hcwUB : Real.cos (1231 / 3000)
      ≤ 1 - 2 * (1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6) ^ 2 := by
    rw [hcw]
    linarith
  have hsinle : Real.sin (1231 / 3000 / 2) ≤ 1231 / 3000 / 2 := by
    have := Real.sin_lt (by norm_num : (0 : ℝ) < 1231 / 3000 / 2)
    linarith
  have hsinpos : (0 : ℝ) ≤ Real.sin (1231 / 3000 / 2) := by linarith
  have hsin2 : (Real.sin (1231 / 3000 / 2)) ^ 2 ≤ (1231 / 3000 / 2) ^ 2 :=
    pow_le_pow_left₀ hsinpos hsinle 2
  have hcwLB : (1 : ℝ) / 2 ≤ Real.cos (1231 / 3000) := by
    rw [hcw]
    have h2 : (1231 / 3000 / 2) ^ 2 ≤ (41 : ℝ) / 100 := by norm_num
    linarith
  have hf : ∀ x y : ℝ, (1 : ℝ) / 2 ≤ x → x ≤ y → 4 * x ^ 3 - 3 * x ≤ 4 * y ^ 3 - 3 * y := by
    intro x y hx hxy
    have hd : 4 * y ^ 3 - 3 * y - (4 * x ^ 3 - 3 * x)
        = (y - x) * (4 * (x * x + y * x + y * y) - 3) := by ring
    have hp1 : (0 : ℝ) ≤ y - x := by linarith
    have hp2 : (0 : ℝ) ≤ 4 * (x * x + y * x + y * y) - 3 := by
      nlinarith [hx, hx, hxy]
    have hprod : (0 : ℝ) ≤ (y - x) * (4 * (x * x + y * x + y * y) - 3) :=
      mul_nonneg hp1 hp2
    linarith [hd, hprod]
  have hmono : 4 * (Real.cos (1231 / 3000)) ^ 3 - 3 * Real.cos (1231 / 3000)
      ≤ 4 * (1 - 2 * (1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6) ^ 2) ^ 3
        - 3 * (1 - 2 * (1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6) ^ 2) :=
    hf _ _ hcwLB hcwUB
  have hfin : 4 * (1 - 2 * (1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6) ^ 2) ^ 3
      - 3 * (1 - 2 * (1231 / 3000 / 2 - (1231 / 3000 / 2) ^ 3 / 6) ^ 2) ≤ (1 : ℝ) / 3 := by
    norm_num
  have hcos3 : Real.cos (3 * (1231 / 3000))
      = 4 * (Real.cos (1231 / 3000)) ^ 3 - 3 * Real.cos (1231 / 3000) :=
    Real.cos_three_mul _
  have hcosT : Real.cos (1231 / 1000) ≤ (1 : ℝ) / 3 := by
    rw [show (1231 : ℝ) / 1000 = 3 * (1231 / 3000) from by norm_num, hcos3]
    exact le_trans hmono hfin
  have hstep : Real.arccos (1 / 3) ≤ Real.arccos (Real.cos (1231 / 1000)) :=
    Real.arccos_le_arccos hcosT
  rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d2])] at hstep
  exact hstep

/-- Second stepping stone: `arcsin(1/3) ≤ 17/50`.  From `Real.sin_ge_sub_cube`
at `17/50` (`sin(0.34) ≥ 0.34 − 0.34³/6 ≥ 1/3`, exact rational check) and
monotonicity of `arcsin` (`Real.arcsin_le_iff_le_sin`). -/
private theorem p21_av2_arcsin_le_17_50 : Real.arcsin (1 / 3 : ℝ) ≤ 17 / 50 := by
  have hmem : (1 : ℝ) / 3 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem2 : (17 / 50 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_d2]⟩
  have hsb := Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 17 / 50)
  have hval : (1 : ℝ) / 3 ≤ 17 / 50 - (17 / 50) ^ 3 / 6 := by norm_num
  have hsin : (1 : ℝ) / 3 ≤ Real.sin (17 / 50) := by linarith
  exact (Real.arcsin_le_iff_le_sin hmem hmem2).mpr hsin

/-! ### sol0 / tau0 enclosures (both arms' numeric seed)

`sol0 = 3·arccos(1/3) − π ∈ [0.550796, 0.551408]`,
`tau0 = 4π − 20·sol0 ∈ [1.538208, 1.55048]` (true values 0.5507963 / 1.540658);
lower bound via `arccos_eq_pi_div_two_sub_arcsin` + `arcsin ≤ 17/50`,
upper via `arccos ≤ 1231/1000`, with `π ∈ (3.141592, 3.1416)`
(`Real.pi_gt_d6` / `Real.pi_lt_d4`). -/

private theorem p21_av2_sol0_le : sol0 ≤ 551408 / 1000000 := by
  have h0 : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  linarith [h0, p21_arccos_one_third_le_1231, Real.pi_gt_d6]

private theorem p21_av2_sol0_ge : 550796 / 1000000 ≤ sol0 := by
  have h0 : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  rw [h0, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [p21_av2_arcsin_le_17_50, Real.pi_gt_d6]

private theorem p21_av2_tau0_pos : (0 : ℝ) < tau0 := by
  have h0 : tau0 = 4 * Real.pi - 20 * sol0 := rfl
  linarith [h0, p21_av2_sol0_le, Real.pi_gt_d6]

private theorem p21_av2_tau0_ge : 1538208 / 1000000 ≤ tau0 := by
  have h0 : tau0 = 4 * Real.pi - 20 * sol0 := rfl
  linarith [h0, p21_av2_sol0_le, Real.pi_gt_d6]

private theorem p21_av2_tau0_le : tau0 ≤ 155048 / 100000 := by
  have h0 : tau0 = 4 * Real.pi - 20 * sol0 := rfl
  linarith [h0, p21_av2_sol0_ge, Real.pi_lt_d4]

/-! ### the mm1 two-sided enclosure

`mm1 = sol0·√8/tau0 ∈ [5023/5000, 507/500]` (true value ≈ 1.01203): the m = 1
arm's near-cancellation (kernel ≈ 0.0207 against target 0.008 at `y1 = 2`)
needs mm1 to ~0.2% accuracy, unattainable from wave W1's `mm1 < 4/3`.
Cross-multiplications `sol0·√8 ≤ (507/500)·tau0` resp.
`(5023/5000)·tau0 ≤ sol0·√8` close with margins ≈ 1.2e-4 / 2.6e-4. -/

private theorem p21_av2_mm1_le : mm1 ≤ 507 / 500 := by
  have hs8u : Real.sqrt 8 ≤ 282843 / 100000 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hn1 : sol0 * Real.sqrt 8
      ≤ (551408 : ℝ) / 1000000 * (282843 / 100000) :=
    mul_le_mul p21_av2_sol0_le hs8u (by norm_num) (by positivity)
  have hmm1 : mm1 = sol0 * Real.sqrt 8 / tau0 := rfl
  rw [hmm1]
  exact (div_le_iff₀ p21_av2_tau0_pos).mpr (by linarith [p21_av2_tau0_ge])

private theorem p21_av2_mm1_ge : 5023 / 5000 ≤ mm1 := by
  have hs8lo : (7071 : ℝ) / 2500 < Real.sqrt 8 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hn1 : (550796 : ℝ) / 1000000 * (7071 / 2500) ≤ sol0 * Real.sqrt 8 :=
    mul_le_mul p21_av2_sol0_ge hs8lo.le (by norm_num) (by linarith [p21_av2_sol0_ge])
  have hmm1 : mm1 = sol0 * Real.sqrt 8 / tau0 := rfl
  rw [hmm1]
  exact (le_div_iff₀ p21_av2_tau0_pos).mpr (by linarith [p21_av2_tau0_le])

/-- The B V2 kernel identity, lemmatized (the `hrw` step inside
`bank_GRKIBMPBV2_proof`, proved the same way: multiply by the positive
`24·π·√8`, `ring`). -/
private theorem p21_av2_grk_factor (y1 : ℝ) : (8 - y1 * y1) * y1 / 24
      - 2 * (2 * mm1 / Real.pi) * (1 - y1 / Real.sqrt 8)
    = (Real.sqrt 8 - y1)
      * ((Real.sqrt 8 + y1) * y1 / 24 - 4 * mm1 / (Real.pi * Real.sqrt 8)) := by
  have hsq8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hquad : (Real.sqrt 8 - y1) * (Real.sqrt 8 + y1) = 8 - y1 * y1 := by
    calc (Real.sqrt 8 - y1) * (Real.sqrt 8 + y1)
        = Real.sqrt 8 * Real.sqrt 8 - y1 * y1 := by ring
      _ = 8 - y1 * y1 := by rw [hsq8]
  have hden : (24 : ℝ) * (Real.pi * Real.sqrt 8) ≠ 0 := by positivity
  refine mul_right_cancel₀ hden ?_
  have e1 : ((8 - y1 * y1) * y1 / 24
        - 2 * (2 * mm1 / Real.pi) * (1 - y1 / Real.sqrt 8))
      * ((24 : ℝ) * (Real.pi * Real.sqrt 8))
      = (8 - y1 * y1) * y1 * (Real.pi * Real.sqrt 8)
        - 96 * mm1 * (Real.sqrt 8 - y1) := by
    field_simp
    ring
  have e2 : ((Real.sqrt 8 - y1)
        * ((Real.sqrt 8 + y1) * y1 / 24 - 4 * mm1 / (Real.pi * Real.sqrt 8)))
      * ((24 : ℝ) * (Real.pi * Real.sqrt 8))
      = (Real.sqrt 8 - y1) * (Real.sqrt 8 + y1) * y1 * (Real.pi * Real.sqrt 8)
        - 96 * mm1 * (Real.sqrt 8 - y1) := by
    field_simp
    ring
  rw [hquad] at e2
  rw [e1, e2]

/-- The m = 1 arm of `bank_GRKIBMPAV2` (`h0cut y1 = 1`, `y1 ∈ [2, 2·h0]`).
The `lfun` weight is the exact linear function `lfun(y1/2) = (2h0−y1)/(2(h0−1))`
(PA2:466), so after the `hexp` collection the goal is a cubic plus three
linear pieces in `y1`.  Bounds (all exact-rational, π ∈ (3.141592, 3.1416),
√8 ∈ (2.8284, 2.8285)): the cubic chord `g(y1) ≥ 1/3 − (y1−2)·(7.3904/24)`;
`−4mm1/π ≥ −1.2917` and `4mm1/(π√8)·y1 ≥ 0.45215·y1` (two-sided mm1);
`8mm2/(π·2(h0−1)) ≥ 0.1214` (mm2 = (6sol0−π)√2/(6tau0) ≥ 0.0248).  The
resulting affine under-estimate has positive slope 0.0228 and value
`≈ 0.0091 > 0.008` at `y1 = 2` — `linarith` closes. -/
private theorem p21_av2_arm1 (y1 : ℝ) (hy2 : 2 ≤ y1) (hle : y1 ≤ 2 * h0)
    (hM : mm1 ≤ 507 / 500) (hmlow : 5023 / 5000 ≤ mm1) :
    (0.008 : ℝ) < gamma2_x_div_azim_v2 1 (y1 * y1) := by
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < 3.1416 := Real.pi_lt_d4
  have hy0 : (0 : ℝ) ≤ y1 := by linarith
  have hsqrt1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self hy0
  have h252 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have h26 : (2 : ℝ) * (h0 - 1) = 0.52 := by norm_num [h0]
  have h252le : y1 ≤ 2.52 := by linarith
  have hlf2 : lfun (y1 / 2) = (2 * h0 - y1) / (2 * (h0 - 1)) := by
    show (h0 - y1 / 2) / (h0 - 1) = (2 * h0 - y1) / (2 * (h0 - 1))
    have hd : (h0 : ℝ) - 1 ≠ 0 := by norm_num [h0]
    refine div_eq_div_iff hd (by positivity) |>.mpr ?_
    ring
  have hexp : gamma2_x_div_azim_v2 1 (y1 * y1)
      = (8 - y1 * y1) * y1 / 24 - 4 * mm1 / Real.pi
        + 4 * mm1 / (Real.pi * Real.sqrt 8) * y1
        + 8 * mm2 / (Real.pi * (2 * (h0 - 1))) * (2 * h0 - y1) := by
    have h1 : gamma2_x_div_azim_v2 1 (y1 * y1)
        = (8 - y1 * y1) * Real.sqrt (y1 * y1) / 24
          - (2 * (2 * mm1 / Real.pi) * (1 - Real.sqrt (y1 * y1) / Real.sqrt 8)
            - (8 * mm2 / Real.pi) * 1 * lfun (Real.sqrt (y1 * y1) / 2)) := rfl
    rw [h1, hsqrt1, mul_one, hlf2]
    field_simp
    ring
  rw [hexp]
  -- g-chord: (8 − y²)y/24 is exactly 1/3 − (y−2)(y²+2y−4)/24, and y²+2y−4 ≤ 7.3904
  have h1 : y1 * y1 ≤ 2.52 * y1 := by nlinarith [h252le, hy0]
  have h2 : y1 * y1 + 2 * y1 - 4 ≤ 73904 / 10000 := by linarith
  have hg : (8 - y1 * y1) * y1 / 24
      ≥ (1 : ℝ) / 3 - (y1 - 2) * ((73904 : ℝ) / 10000 / 24) := by
    have hid : (8 - y1 * y1) * y1 / 24
        = (1 : ℝ) / 3 - (y1 - 2) * ((y1 * y1 + 2 * y1 - 4) / 24) := by ring
    have h3 : (y1 * y1 + 2 * y1 - 4) / 24 ≤ (73904 : ℝ) / 10000 / 24 := by
      have he : (y1 * y1 + 2 * y1 - 4) / 24 = (y1 * y1 + 2 * y1 - 4) * (1 / 24) := by ring
      have he2 : ((73904 : ℝ) / 10000) / 24 = (73904 : ℝ) / 10000 * (1 / 24) := by ring
      rw [he, he2]
      exact mul_le_mul_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 24)
    have hpos : (0 : ℝ) ≤ y1 - 2 := by linarith
    have h3' : (y1 - 2) * ((y1 * y1 + 2 * y1 - 4) / 24)
        ≤ (y1 - 2) * ((73904 : ℝ) / 10000 / 24) :=
      mul_le_mul_of_nonneg_left h3 hpos
    rw [hid]
    linarith
  -- mm1 upper: 4·mm1/π ≤ 1.2917
  have hpN : 4 * mm1 / Real.pi ≤ 12917 / 10000 := by
    have h5 : (4 : ℝ) * (507 / 500) ≤ (12917 : ℝ) / 10000 * Real.pi := by
      linarith
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [hM, h5])
  -- mm1 lower: 4·mm1/(π·√8) ≥ 0.45215
  have hpP : (45215 : ℝ) / 100000 ≤ 4 * mm1 / (Real.pi * Real.sqrt 8) := by
    have hs8u : Real.sqrt 8 ≤ 28285 / 10000 :=
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hU : Real.pi * Real.sqrt 8 ≤ 3.1416 * (28285 / 10000) :=
      mul_le_mul hpi2.le hs8u (by norm_num) (by positivity)
    have hq1 : (45215 : ℝ) / 100000 * (3.1416 * (28285 / 10000))
        ≤ (4 : ℝ) * (5023 / 5000) := by norm_num
    exact (le_div_iff₀ (by positivity)).mpr (by linarith [hU, hq1, hmlow])
  -- mm2 lower: 8·mm2/(π·2(h0−1)) ≥ 0.1214
  have hq2 : (1214 : ℝ) / 10000 ≤ 8 * mm2 / (Real.pi * (2 * (h0 - 1))) := by
    have hsq2 : (1.4142 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsol6 : (163176 : ℝ) / 1000000 ≤ 6 * sol0 - Real.pi := by
      linarith [p21_av2_sol0_ge, hpi2]
    have hprod : (163176 : ℝ) / 1000000 * 1.4142
        ≤ (6 * sol0 - Real.pi) * Real.sqrt 2 :=
      mul_le_mul hsol6 hsq2.le (by norm_num) (by linarith)
    have h0 : mm2 = (6 * sol0 - Real.pi) * Real.sqrt 2 / (6 * tau0) := rfl
    rw [h26]
    have hA : (1214 : ℝ) / 10000 * (Real.pi * 0.52) ≤ 1984 / 10000 := by
      linarith
    have hB : (1984 : ℝ) / 10000 ≤ 8 * mm2 := by
      have hden : (0 : ℝ) < 6 * tau0 := by linarith [p21_av2_tau0_pos]
      have hcore : (31 : ℝ) / 1250 * (6 * tau0)
          ≤ (6 * sol0 - Real.pi) * Real.sqrt 2 := by
        linarith [hprod, p21_av2_tau0_le]
      have h1 : (31 : ℝ) / 1250
          ≤ (6 * sol0 - Real.pi) * Real.sqrt 2 / (6 * tau0) :=
        (le_div_iff₀ hden).mpr hcore
      linarith [h1]
    have hden2 : (0 : ℝ) < Real.pi * 0.52 := by positivity
    have hT : (1214 : ℝ) / 10000 * (Real.pi * 0.52) ≤ 8 * mm2 := by
      linarith [hB, hpi2]
    exact (le_div_iff₀ hden2).mpr hT
  -- assemble: the bound is affine in y1 with value > 0.008 at y1 = 2
  have hpN' : -(4 * mm1 / Real.pi) ≥ -(12917 : ℝ) / 10000 := by linarith
  have hpP' : (45215 : ℝ) / 100000 * y1 ≤ 4 * mm1 / (Real.pi * Real.sqrt 8) * y1 :=
    mul_le_mul_of_nonneg_right hpP hy0
  have hqpos : (0 : ℝ) ≤ 2 * h0 - y1 := by linarith
  have hq' : (1214 : ℝ) / 10000 * (2 * h0 - y1)
      ≤ 8 * mm2 / (Real.pi * (2 * (h0 - 1))) * (2 * h0 - y1) :=
    mul_le_mul_of_nonneg_right hq2 hqpos
  linarith [hg, hpN', hpP', hq', hy2, h252, h252le]

/-- The m = 0 arm of `bank_GRKIBMPAV2` (`h0cut y1 = 0`, `2·h0 < y1 ≤ 2·hplus`):
the weight dies, and the kernel is the B V2 factorization
`(√8−y1)·[(√8+y1)y1/24 − 4mm1/(π√8)]` (via `p21_av2_grk_factor`).  On the
interval: `√8−y1 ≥ 2.8284−2.6508 = 0.1776`, the bracket `≥ 0.561582−0.4565 =
0.105082 ≥ 0.105` (bracket numerator minimized at `y1 = 2h0`, `4mm1/(π√8) ≤
0.4565` from `mm1 ≤ 507/500`), so the product `≥ 0.0186 > 0.008`. -/
private theorem p21_av2_arm0 (y1 : ℝ) (hgt : 2 * h0 < y1) (hhp : y1 ≤ 2 * hplus)
    (hM : mm1 ≤ 507 / 500) :
    (0.008 : ℝ) < gamma2_x_div_azim_v2 0 (y1 * y1) := by
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have h26508 : (2 : ℝ) * hplus = 2.6508 := by norm_num [hplus]
  have h252 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have hy0 : (0 : ℝ) ≤ y1 := by linarith
  have hsqrt1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self hy0
  have hgt2 : (2.52 : ℝ) < y1 := by linarith
  have hle : y1 ≤ 2.6508 := by linarith
  have hs8lo : (2.8284 : ℝ) < Real.sqrt 8 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hexp0 : gamma2_x_div_azim_v2 0 (y1 * y1)
      = (Real.sqrt 8 - y1)
        * ((Real.sqrt 8 + y1) * y1 / 24 - 4 * mm1 / (Real.pi * Real.sqrt 8)) := by
    have h1 : gamma2_x_div_azim_v2 0 (y1 * y1)
        = (8 - y1 * y1) * Real.sqrt (y1 * y1) / 24
          - (2 * (2 * mm1 / Real.pi) * (1 - Real.sqrt (y1 * y1) / Real.sqrt 8)
            - (8 * mm2 / Real.pi) * 0 * lfun (Real.sqrt (y1 * y1) / 2)) := rfl
    rw [h1, hsqrt1, mul_zero, zero_mul, sub_zero]
    exact p21_av2_grk_factor y1
  rw [hexp0]
  have e2 : (0.1776 : ℝ) ≤ Real.sqrt 8 - y1 := by linarith
  have hA : (2.8284 : ℝ) + 2.52 ≤ Real.sqrt 8 + y1 := by linarith
  have hB1 : ((2.8284 : ℝ) + 2.52) * 2.52 ≤ (Real.sqrt 8 + y1) * y1 :=
    mul_le_mul hA hgt2.le (by norm_num) (by linarith)
  have hB2 : 4 * mm1 / (Real.pi * Real.sqrt 8) ≤ 4565 / 10000 := by
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have hpL : (4 : ℝ) * (507 / 500)
        ≤ (4565 : ℝ) / 10000 * (3.141592 * 2.8284) := by norm_num
    have hpU : 3.141592 * 2.8284 ≤ Real.pi * Real.sqrt 8 :=
      mul_le_mul hpi1.le hs8lo.le (by norm_num) (by positivity)
    linarith [hpL, hpU, hM]
  have e4 : (0.105 : ℝ)
      ≤ (Real.sqrt 8 + y1) * y1 / 24 - 4 * mm1 / (Real.pi * Real.sqrt 8) := by
    linarith [hB1, hB2]
  have hmul : (0.1776 : ℝ) * 0.105
      ≤ (Real.sqrt 8 - y1)
        * ((Real.sqrt 8 + y1) * y1 / 24 - 4 * mm1 / (Real.pi * Real.sqrt 8)) :=
    mul_le_mul e2 e4 (by linarith) (by linarith [e2])
  linarith

/-- The sharp-edge group's A V2 bank entry (HOL `GRKIBMP A V2`,
ineq.hl:1520-1535, doc "gamma2 at least 0.008 per azim along critical edge"),
PROVED by hand — fully analytic, no certificate data.  Proof: the `y2..y6 ∈
[1,1]` box closes inside `gamma2x1DivAV2` via the rfl bridge
`p21_nonf_gamma2x1DivAV2_yOfX`; then `lt_trichotomy` on `y1` against the
`h0cut` breakpoint `2·h0`: at or below it the weight is `1` and the linear
`lfun` term carries the left part of the box (`p21_av2_arm1`, affine bound
`≈ 0.0091` at `y1 = 2`); above it the weight dies and the B V2 factored
kernel gives `≥ 0.0186` (`p21_av2_arm0`).  Numeric seed: the triple-angle
`arccos(1/3) ≤ 1231/1000` and the two-sided `mm1 ∈ [1.0046, 1.014]` (doc of
`p21_av2_mm1_le`).  Assembles with `bank_GRKIBMPBV2_proof` into
`grk_bank` (Assembly `nliGrkBank := ⟨bank_GRKIBMPAV2_proof,
bank_GRKIBMPBV2_proof⟩`). -/
theorem bank_GRKIBMPAV2_proof : bank_GRKIBMPAV2 := by
  intro y1 y2 y3 y4 y5 y6 hy2 hhp _ _ _ _ _ _ _ _ _ _
  have hM := p21_av2_mm1_le
  have hmlow := p21_av2_mm1_ge
  rw [show yOfX (gamma2x1DivAV2 (h0cut y1)) y1 y2 y3 y4 y5 y6
      = gamma2_x_div_azim_v2 (h0cut y1) (y1 * y1) from rfl]
  rcases lt_trichotomy y1 (2 * h0) with hlt | heq | hgt
  · rw [p21_h0cutA y1 (le_of_lt hlt)]
    exact p21_av2_arm1 y1 hy2 (le_of_lt hlt) hM hmlow
  · rw [p21_h0cutA y1 (le_of_eq heq)]
    exact p21_av2_arm1 y1 hy2 (le_of_eq heq) hM hmlow
  · rw [p21_h0cutB y1 hgt]
    exact p21_av2_arm0 y1 hgt hhp hM
/-! ## MERGE-INEQ wave 2a: the cell3 kit (docs/merge-ineq-channel.md §4.2-3)

The thirteen 2a kit items for `cell3_from_ineq_thm` (wave 2b), each with its
HOL anchor (all in `text_formalization/nonlinear/merge_ineq.hl` or its
dependencies).  Per charter §6.2 the HOL `ineq` box wrapper is not ported:
statements are the arrow/implication form throughout.  Registration of the
two def-level items:

- **Item 1** `gamma3f_x_div_sqrtdelta`: already carried by the tree at
  `IneqClosureDefs.lean:441` (`gamma3fXDivSqrtdelta`, verbatim operator
  composition against the batch-2 kit) — reused, no local def.
- **Item 2** `eulerA_x`: already materialized above (:162 `eulerAX`) —
  skipped.

The `mi_` prefix (Merge_ineq kit) is collision-free tree-wide.  -/

/-! ### Item 13: the Flyspeck-constants numeric seeds (norm_num-affine) -/

/-- Numeric seed: `1.414213 < sqrt 2` (Flyspeck_constants.bounds slice;
the PA19:357 pattern). -/
private theorem mi_sqrt2_lb : (1.414213 : ℝ) < Real.sqrt 2 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

/-- Numeric seed: `sqrt 2 < 1.414214`. -/
private theorem mi_sqrt2_ub : Real.sqrt 2 < 1.414214 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- `sqrt 8 = 2 * sqrt 2` (HOL `Nonlinear_lemma.sqrt8_sqrt2`,
nonlinear_lemma.hl:182). -/
theorem mi_sqrt8_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 2 ^ 2 * 2 from by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-- Numeric seed: `2.8 < sqrt 8`. -/
private theorem mi_sqrt8_lb : (2.8 : ℝ) < Real.sqrt 8 := by
  rw [mi_sqrt8_eq]; linarith [mi_sqrt2_lb]

/-! ### Item 3: eta_y_nn -/

/-- HOL `eta_y_nn` (merge_ineq.hl:3452-3462): nonnegativity of `eta_y`
(`sqrt` is nonnegative; the hypothesis keeps the HOL shape). -/
theorem mi_eta_y_nn (y4 y5 y6 : ℝ) (_h : 0 ≤ upsX (y4 * y4) (y5 * y5) (y6 * y6)) :
    0 ≤ eta_y y4 y5 y6 := Real.sqrt_nonneg _

/-- eta_y swap symmetries (the `Collect_geom.ETA_Y_SYYM` slice used by
`ETA_Y_LE_IMP_LT_ALL`/`gamma3f_sym`; `ups_x` is a symmetric polynomial). -/
theorem mi_eta_y_sym (y1 y2 y3 : ℝ) :
    eta_y y1 y2 y3 = eta_y y2 y1 y3 ∧ eta_y y1 y2 y3 = eta_y y1 y3 y2 := by
  constructor
  · show etaX (y1 * y1) (y2 * y2) (y3 * y3) = etaX (y2 * y2) (y1 * y1) (y3 * y3)
    simp only [etaX, upsX]; congr 1; ring
  · show etaX (y1 * y1) (y2 * y2) (y3 * y3) = etaX (y1 * y1) (y3 * y3) (y2 * y2)
    simp only [etaX, upsX]; congr 1; ring

/-! ### Item 4: UPS_X_POS -/

/-- HOL `TRI_UPS_X_STRICT_POS` (YSSKQOY.hl:340-346).  PackingAuto18 hosts
the chapter copy but sits outside this file's import closure, so the short
Heron-factorization proof is mirrored here (PackingAuto18.lean:478-505). -/
private theorem mi_sqUpsX (a b c : ℝ) :
    upsX (a * a) (b * b) (c * c)
      = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
  simp only [upsX]; ring

/-- HOL `TRI_UPS_X_STRICT_POS` (YSSKQOY.hl:340-346). -/
private theorem mi_TRI_UPS_X_STRICT_POS (a b c : ℝ) (ha : 0 < a) (_hb : 0 < b) (_hc : 0 ≤ c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < c + a) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [mi_sqUpsX]
  refine mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

/-- HOL `UPS_X_POS` (merge_ineq.hl:2917-2928). -/
theorem mi_UPS_X_POS (y1 y2 y3 : ℝ) (h1 : 2 ≤ y1) (h1' : y1 < 4) (h2 : 2 ≤ y2)
    (h2' : y2 < 4) (h3 : 2 ≤ y3) (h3' : y3 < 4) :
    0 < upsX (y1 * y1) (y2 * y2) (y3 * y3) :=
  mi_TRI_UPS_X_STRICT_POS y1 y2 y3 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

/-! ### Item 5: cell_3_delta_x_eta_x -/

/-- `sqrt t < sqrt 2 ↔ t < 2` for `0 ≤ t` (workhorse for items 5/6/7). -/
theorem mi_sqrt_lt_sqrt2 {t : ℝ} (_ht : 0 ≤ t) :
    Real.sqrt t < Real.sqrt 2 ↔ t < 2 := by
  rw [Real.sqrt_lt' (Real.sqrt_pos.mpr (by norm_num)),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- HOL `cell_3_delta_x_eta_x` (merge_ineq.hl:2873-2886): at the
`(2,2,2)`-pinned Cayley determinant, positivity is equivalent to
`eta_x < sqrt 2` (via `delta_x 2 2 2 x4 x5 x6 = 2*ups_x - x4*x5*x6`). -/
theorem mi_cell_3_delta_x_eta_x (x4 x5 x6 : ℝ) (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6)
    (hu : 0 < upsX x4 x5 x6) :
    (0 < deltaX 2 2 2 x4 x5 x6 ↔ etaX x4 x5 x6 < Real.sqrt 2) := by
  have hD : deltaX 2 2 2 x4 x5 x6 = 2 * upsX x4 x5 x6 - x4 * x5 * x6 := by
    simp only [deltaX, upsX]; ring
  have hprod : 0 < x4 * x5 * x6 := by positivity
  have ht : 0 ≤ x4 * x5 * x6 / upsX x4 x5 x6 := div_nonneg (le_of_lt hprod) (le_of_lt hu)
  constructor
  · intro hd
    rw [hD] at hd
    show Real.sqrt (x4 * x5 * x6 / upsX x4 x5 x6) < Real.sqrt 2
    rw [mi_sqrt_lt_sqrt2 ht, div_lt_iff₀ hu]
    linarith
  · intro he
    rw [hD]
    have he' : Real.sqrt (x4 * x5 * x6 / upsX x4 x5 x6) < Real.sqrt 2 := he
    have ht2 : x4 * x5 * x6 / upsX x4 x5 x6 < 2 := (mi_sqrt_lt_sqrt2 ht).mp he'
    rw [div_lt_iff₀ hu] at ht2
    linarith

/-- Core of `ETA_Y_BOUNDS`/`ETA_Y_LE_IMP_LT` (merge_ineq.hl:3179-3253):
under the `2 ≤ y < 4` box, `eta_y < sqrt 2` forces the `(2,2,2)`-pinned
Cayley determinant positive (UPS_X_POS + cell_3_delta_x_eta_x). -/
theorem mi_etaY_lt_sqrt2_delta (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 < 4)
    (h5 : 2 ≤ y5) (h5' : y5 < 4) (h6 : 2 ≤ y6) (h6' : y6 < 4)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    0 < deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
  have hcu := mi_UPS_X_POS y4 y5 y6 h4 h4' h5 h5' h6 h6'
  have key := mi_cell_3_delta_x_eta_x (y4 * y4) (y5 * y5) (y6 * y6)
    (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith)) hcu
  exact key.mpr het

/-! ### Item 6: ETA_Y_BOUNDS -/

/-- HOL `ETA_Y_BOUNDS` (merge_ineq.hl:3223-3253). -/
theorem mi_ETA_Y_BOUNDS (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    0 < upsX (y4 * y4) (y5 * y5) (y6 * y6) ∧
      0 < deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
  have h84 : Real.sqrt 8 < 4 := by rw [mi_sqrt8_eq]; linarith [mi_sqrt2_ub]
  have hlt4 : y4 < 4 := by linarith
  have hlt5 : y5 < 4 := by linarith
  have hlt6 : y6 < 4 := by linarith
  exact ⟨mi_UPS_X_POS y4 y5 y6 h4 hlt4 h5 hlt5 h6 hlt6,
    mi_etaY_lt_sqrt2_delta y4 y5 y6 h4 hlt4 h5 hlt5 h6 hlt6 het⟩

/-! ### Item 7: ETA_Y_LE_IMP_LT_ALL -/

/-- HOL `ETA_Y_LE_IMP_LT` (merge_ineq.hl:3179-3200), the single-slot base:
a maximizer at `sqrt 8` would make the `(2,2,2)`-determinant equal
`-2*(y5²+y6²-8)² ≤ 0`. -/
private theorem mi_ETA_Y_LE_IMP_LT (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) : y4 < Real.sqrt 8 := by
  have h84 : Real.sqrt 8 < 4 := by rw [mi_sqrt8_eq]; linarith [mi_sqrt2_ub]
  have hlt4 : y4 < 4 := by linarith
  have hlt5 : y5 < 4 := by linarith
  have hlt6 : y6 < 4 := by linarith
  by_contra hcon
  have h8 : y4 = Real.sqrt 8 := le_antisymm h4' (le_of_not_gt hcon)
  have hsq : y4 * y4 = 8 := by rw [h8]; exact Real.mul_self_sqrt (by norm_num)
  have hd := mi_etaY_lt_sqrt2_delta y4 y5 y6 h4 hlt4 h5 hlt5 h6 hlt6 het
  rw [hsq] at hd
  have hid : deltaX 2 2 2 8 (y5 * y5) (y6 * y6) = -2 * (y5 * y5 + y6 * y6 - 8) ^ 2 := by
    simp only [deltaX]; ring
  rw [hid] at hd
  linarith [sq_nonneg (y5 * y5 + y6 * y6 - 8)]

/-- HOL `ETA_Y_LE_IMP_LT_ALL` (merge_ineq.hl:3214-3222): all three slots,
via `eta_y` swap symmetry. -/
theorem mi_ETA_Y_LE_IMP_LT_ALL (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    y4 < Real.sqrt 8 ∧ y5 < Real.sqrt 8 ∧ y6 < Real.sqrt 8 := by
  have h54 : eta_y y5 y4 y6 < Real.sqrt 2 := by
    have he : eta_y y4 y5 y6 = eta_y y5 y4 y6 := (mi_eta_y_sym y4 y5 y6).1
    rw [← he]; exact het
  have h64 : eta_y y6 y5 y4 < Real.sqrt 2 := by
    have he : eta_y y4 y5 y6 = eta_y y6 y5 y4 := by
      rw [(mi_eta_y_sym y4 y5 y6).2, (mi_eta_y_sym y4 y6 y5).1,
        (mi_eta_y_sym y6 y4 y5).2]
    rw [← he]; exact het
  exact ⟨mi_ETA_Y_LE_IMP_LT y4 y5 y6 h4 h4' h5 h5' h6 h6' het,
    mi_ETA_Y_LE_IMP_LT y5 y4 y6 h5 h5' h4 h4' h6 h6' h54,
    mi_ETA_Y_LE_IMP_LT y6 y5 y4 h6 h6' h5 h5' h4 h4' h64⟩

/-! ### Item 12a: lmfun_h0cut -/

/-- HOL `lmfun_h0cut` (merge_ineq.hl:2889-2896): `lmfun` is `lfun` cut off
by the `h0cut` weight. -/
theorem mi_lmfun_h0cut (y : ℝ) : lmfun (y / 2) = lfun (y / 2) * h0cut y := by
  unfold lmfun lfun h0cut
  by_cases hy : y ≤ 2 * h0
  · rw [if_pos hy, if_pos (by linarith : y / 2 ≤ h0)]; ring
  · rw [if_neg hy, if_neg (by linarith : ¬ (y / 2 ≤ h0))]; ring

/-! ### Item 13 (cont.): the hminus cluster

`mi_hminus_exists` is the one non-mechanical 2a point (charter §6.1): the
IVT sign change of `marchal_quartic - lfun` over `[1.2, 1.26]` (HOL
`hminus_exists`, nonlinear_lemma.hl:846-880, `REAL_IVT_INCREASING`), then
epsilon spec (:882-890) and the `marchal_quartic > 0` on `[1, hplus)`
argument (:902-935) give `hminus < h0` (:937-951). -/

private theorem mi_marchalQuartic_sub_lfun_cont :
    ContinuousOn (fun h : ℝ => marchalQuartic h - lfun h) (Set.Icc 1.2 1.26) := by
  have hC : (Real.sqrt 2 - 1) * 5 * (hplus - 1) ≠ 0 := by
    rw [show hplus = 1.3254 from rfl]
    exact ne_of_gt (mul_pos (mul_pos (by linarith [mi_sqrt2_lb]) (by norm_num))
      (by norm_num))
  have hc1 : Continuous marchalQuartic := by
    unfold marchalQuartic
    refine Continuous.div ?_ continuous_const (fun _ => hC)
    refine Continuous.mul ?_ ?_
    · exact Continuous.mul (continuous_const.sub continuous_id)
        (continuous_id.sub continuous_const)
    · exact (by fun_prop :
        Continuous fun h : ℝ => (9 : ℝ) * h ^ 2 - 17 * h + 3)

  have hc2 : Continuous lfun := by
    unfold lfun
    exact Continuous.div (continuous_const.sub continuous_id) continuous_const
      (fun _ => by show (1.26 : ℝ) - 1 ≠ 0; norm_num)
  exact hc1.sub hc2 |>.continuousOn

private theorem mi_ivt_neg : marchalQuartic 1.2 - lfun 1.2 < 0 := by
  have hs1 : (1.414213 : ℝ) < Real.sqrt 2 := mi_sqrt2_lb
  have hs2 : Real.sqrt 2 < 1.414214 := mi_sqrt2_ub
  rw [sub_lt_zero]
  have hl : lfun 1.2 = 3 / 13 := by unfold lfun h0; norm_num
  rw [hl]
  show (Real.sqrt 2 - 1.2) * (1.2 - hplus) * (9 * 1.2 ^ 2 - 17 * 1.2 + 3)
      / ((Real.sqrt 2 - 1) * 5 * (hplus - 1)) < 3 / 13
  rw [show hplus = 1.3254 from rfl]
  rw [div_lt_iff₀ (mul_pos (mul_pos (by linarith [mi_sqrt2_lb]) (by norm_num))
    (by norm_num))]
  ring_nf
  linarith

private theorem mi_ivt_pos : 0 < marchalQuartic 1.26 - lfun 1.26 := by
  have hl : lfun 1.26 = 0 := by unfold lfun h0; norm_num
  rw [hl, sub_zero]
  show (0 : ℝ) < (Real.sqrt 2 - 1.26) * (1.26 - hplus) * (9 * 1.26 ^ 2 - 17 * 1.26 + 3)
      / ((Real.sqrt 2 - 1) * 5 * (hplus - 1))
  rw [show hplus = 1.3254 from rfl]
  have hB : (0 : ℝ) < (Real.sqrt 2 - 1) * 5 * (1.3254 - 1) :=
    mul_pos (mul_pos (by linarith [mi_sqrt2_lb]) (by norm_num)) (by norm_num)
  refine div_pos ?_ hB
  have e1 : (0 : ℝ) < Real.sqrt 2 - 1.26 := by linarith [mi_sqrt2_lb]
  have hbc : (0 : ℝ) < (1.26 - 1.3254) * (9 * 1.26 ^ 2 - 17 * 1.26 + 3) :=
    mul_pos_of_neg_of_neg (by norm_num) (by norm_num)
  rw [mul_assoc]
  exact mul_pos e1 hbc

/-- HOL `Nonlinear_lemma.hminus_exists` (nonlinear_lemma.hl:846-880):
the `marchal_quartic = lfun` crossing inside `[1.2, 1.26]`. -/
private theorem mi_hminus_exists :
    ∃ x, 1.2 ≤ x ∧ x < 1.3 ∧ marchalQuartic x = lmfun x := by
  have hcu : ContinuousOn (fun h : ℝ => marchalQuartic h - lfun h) (uIcc (1.2 : ℝ) 1.26) := by
    rw [Set.uIcc_of_le (by norm_num : (1.2 : ℝ) ≤ 1.26)]
    exact mi_marchalQuartic_sub_lfun_cont
  obtain ⟨x, hx, hfx⟩ := intermediate_value_uIcc hcu
    (Set.mem_uIcc_of_le (le_of_lt mi_ivt_neg) (le_of_lt mi_ivt_pos))
  have hxI : x ∈ Set.Icc (1.2 : ℝ) 1.26 := by
    rwa [Set.uIcc_of_le (by norm_num : (1.2 : ℝ) ≤ 1.26)] at hx
  have h12 : (1.2 : ℝ) ≤ x := hxI.1
  have h126 : x ≤ 1.26 := hxI.2
  have hx0 : x ≤ h0 := by show x ≤ 1.26; exact h126
  have hml : marchalQuartic x = lfun x := by
    have hfx' : marchalQuartic x - lfun x = 0 := hfx
    linarith [hfx']
  refine ⟨x, h12, by linarith, ?_⟩
  unfold lmfun
  rw [if_pos hx0]
  exact hml

/-- HOL `Nonlinear_lemma.hminus_prop` (nonlinear_lemma.hl:882-890):
the epsilon-selected `hminus` satisfies its defining predicate. -/
theorem mi_hminus_prop :
    1.2 ≤ hminus ∧ hminus < 1.3 ∧ marchalQuartic hminus = lmfun hminus :=
  Classical.epsilon_spec mi_hminus_exists

/-- HOL `Nonlinear_lemma.hminus_lt_h0` step (nonlinear_lemma.hl:902-935):
`marchal_quartic` is positive on `[1, hplus)`. -/
private theorem mi_marchalQuartic_pos (h : ℝ) (h1 : 1 ≤ h) (h2 : h < hplus) :
    0 < marchalQuartic h := by
  have h2' : h < 1.3254 := h2
  unfold marchalQuartic
  rw [show hplus = 1.3254 from rfl]
  refine div_pos ?_ (mul_pos (mul_pos (by linarith [mi_sqrt2_lb]) (by norm_num))
    (by norm_num))
  have hsh : (0 : ℝ) < Real.sqrt 2 - h := by linarith [mi_sqrt2_lb]
  have hq : (9 : ℝ) * h ^ 2 - 17 * h + 3 < 0 := by
    have hpos : (0 : ℝ) < h := by linarith
    have hsq : 9 * h ^ 2 < 9 * 1.3254 * h := by nlinarith [h2', hpos]
    linarith
  have hbc : (0 : ℝ) < (h - 1.3254) * (9 * h ^ 2 - 17 * h + 3) := by
    have e2 : (0 : ℝ) < -(h - 1.3254) := by linarith
    have e3 : (0 : ℝ) < -(9 * h ^ 2 - 17 * h + 3) := by linarith
    nlinarith
  rw [mul_assoc]
  exact mul_pos hsh hbc

/-- HOL `Nonlinear_lemma.hminus_lt_h0` (nonlinear_lemma.hl:937-951). -/
theorem mi_hminus_lt_h0 : hminus < h0 := by
  by_contra hcon
  obtain ⟨hm1, hm2, hm3⟩ := mi_hminus_prop
  have hge : h0 ≤ hminus := le_of_not_gt hcon
  have hl0 : lmfun hminus = 0 := by
    unfold lmfun
    split
    · have heq : hminus = h0 := le_antisymm ‹hminus ≤ h0› hge
      rw [heq, sub_self, zero_div]
    · rfl
  have hlt : hminus < hplus := by
    rw [show hplus = 1.3254 from rfl]; linarith [hm2]
  have hmq := mi_marchalQuartic_pos hminus (by linarith [hm1]) hlt
  rw [hl0] at hm3
  rw [hm3] at hmq
  exact lt_irrefl (0 : ℝ) hmq

/-- Numeric corollaries used by the cell3 tracks and `y_bounds`
(HOL: Flyspeck_constants.bounds + Nonlinear_lemma + REAL_ARITH). -/
theorem mi_two_hminus_le_two_h0 : 2 * hminus ≤ 2 * h0 := by
  linarith [mi_hminus_lt_h0]

theorem mi_two_le_two_hminus : 2 ≤ 2 * hminus := by
  linarith [mi_hminus_prop.1]

theorem mi_two_hminus_le_sqrt8 : 2 * hminus ≤ Real.sqrt 8 := by
  linarith [mi_hminus_prop.2.1, mi_sqrt8_lb]

theorem mi_two_hminus_le_two_sqrt2 : 2 * hminus ≤ 2 * Real.sqrt 2 := by
  rw [← mi_sqrt8_eq]; exact mi_two_hminus_le_sqrt8

theorem mi_two_hplus_le_two_sqrt2 : 2 * hplus ≤ 2 * Real.sqrt 2 := by
  have hhp : hplus = 1.3254 := rfl
  linarith [mi_sqrt8_eq, mi_sqrt8_lb, hhp]

theorem mi_201_le_two_h0 : (2.01 : ℝ) ≤ 2 * h0 := by norm_num [h0]

theorem mi_201_le_sqrt8 : (2.01 : ℝ) ≤ Real.sqrt 8 := by
  rw [mi_sqrt8_eq]; linarith [mi_sqrt2_lb]

/-! ### Item 12b: y_bounds -/

/-- HOL `y_bounds` (merge_ineq.hl:3809-3846): the eleven box-bridging
arithmetic implications. -/
theorem mi_y_bounds (y : ℝ) :
    (y ≤ 2 * hminus → y ≤ Real.sqrt 8) ∧
      (y ≤ Real.sqrt 8 → y ≤ 2 * Real.sqrt 2) ∧
      (y ≤ 2 * Real.sqrt 2 → y < 4) ∧
      (y < 2 * hminus → y ≤ 2 * hminus) ∧
      (y < 2 * hminus → y ≤ 2 * Real.sqrt 2) ∧
      (2 ≤ y → 0 < y) ∧
      (2 * hminus ≤ y → 2 ≤ y) ∧
      (2 ≤ y → 0 ≤ y) ∧
      (2 * hminus ≤ y → 0 ≤ y) ∧
      (y ≤ 2 * hminus → y ≤ 2 * h0) ∧
      (y ≤ 2 * hplus → y ≤ 2 * Real.sqrt 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => le_of_lt h, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => by linarith, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · linarith [mi_two_hminus_le_sqrt8]
  · rw [← mi_sqrt8_eq]; exact h
  · linarith [mi_sqrt2_ub]
  · linarith [mi_two_hminus_le_two_sqrt2]
  · linarith
  · linarith [mi_two_le_two_hminus]
  · linarith [mi_two_le_two_hminus]
  · linarith [mi_two_hminus_le_two_h0]
  · linarith [mi_two_hplus_le_two_sqrt2, mi_sqrt2_ub]

/-! ### Item 8: dih_y_div_sqrtdelta_pos -/

/-- Positivity of the posbranch body (service lemma for item 8; the HOL
route `dih_x_dih_x_div_sqrtdelta_posbranch` merge_ineq.hl:920 +
`dih_x_div_sqrtdelta_pos` :3158 is taken directly at the body here). -/
theorem mi_dihXDivSqrtdeltaPosbranch_nn (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1 : 0 < x1) (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (hd4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6) :
    0 ≤ dihXDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
  have ht : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 / deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 :=
    div_pos (by positivity) (by positivity)
  show 0 ≤ (Real.sqrt (4 * x1) / deltaX4 x1 x2 x3 x4 x5 x6) *
    matan (4 * x1 * deltaX x1 x2 x3 x4 x5 x6 / deltaX4 x1 x2 x3 x4 x5 x6 ^ 2)
  refine mul_nonneg (div_nonneg (Real.sqrt_nonneg (4 * x1)) (le_of_lt hd4)) ?_
  rw [matan, if_neg (ne_of_gt ht), if_pos ht]
  exact le_of_lt (div_pos (Real.arctan_pos.mpr (Real.sqrt_pos.mpr ht))
    (Real.sqrt_pos.mpr ht))

/-- HOL `delta_x4_pos` (merge_ineq.hl:2996-3009, via `delta_x4_2` :2991). -/
theorem mi_delta_x4_pos (x4 x5 x6 : ℝ) (h4 : 4 ≤ x4) (h5 : 4 ≤ x5) (h6 : 0 < x6)
    (h8 : x6 < 8) : 0 < deltaX4 x6 2 x5 2 x4 2 := by
  have hid : deltaX4 x6 2 x5 2 x4 2 = x6 * (x4 + x5 - x6) := by
    simp only [deltaX4]; ring
  rw [hid]
  exact mul_pos h6 (by linarith)

/-- HOL `dih_y_div_sqrtdelta_pos` (merge_ineq.hl:3264-3290). -/
theorem mi_dih_y_div_sqrtdelta_pos (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h5 : 2 ≤ y5)
    (h6 : 2 ≤ y6) (h4' : y4 ≤ 2 * Real.sqrt 2) (h5' : y5 ≤ 2 * Real.sqrt 2)
    (h6' : y6 ≤ 2 * Real.sqrt 2) (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    0 ≤ yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
      y4 y5 y6 := by
  have h8a : y4 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h4'
  have h8b : y5 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h5'
  have h8c : y6 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h6'
  obtain ⟨hlt4, hlt5, hlt6⟩ :=
    mi_ETA_Y_LE_IMP_LT_ALL y4 y5 y6 h4 h8a h5 h8b h6 h8c het
  obtain ⟨hu, hd⟩ := mi_ETA_Y_BOUNDS y4 y5 y6 h4 h8a h5 h8b h6 h8c het
  have hs4 : 0 ≤ y4 := by linarith
  have hs5 : 0 ≤ y5 := by linarith
  have hs6 : 0 ≤ y6 := by linarith
  have hp4 : 0 < y4 * y4 := by positivity
  have hsq4 : y4 * y4 < 8 := by
    have h1 : y4 * y4 < Real.sqrt 8 * Real.sqrt 8 := by
      nlinarith [hlt4, hs4, Real.sqrt_nonneg 8]
    rwa [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at h1
  have hyOfX : yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
      y4 y5 y6 = dih4XDivSqrtdeltaPosbranch 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold yOfX
    rw [show Real.sqrt 2 * Real.sqrt 2 = 2 from Real.mul_self_sqrt (by norm_num)]
  rw [hyOfX, show dih4XDivSqrtdeltaPosbranch 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)
      = dihXDivSqrtdeltaPosbranch (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 from rfl]
  refine mi_dihXDivSqrtdeltaPosbranch_nn _ _ _ _ _ _ hp4 ?_ ?_
  · have hid : deltaX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2
        = deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
      simp only [deltaX]; ring
    rw [hid]; exact hd
  · have hid : deltaX4 (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2
        = y4 * y4 * (y5 * y5 + y6 * y6 - y4 * y4) := by
      simp only [deltaX4]; ring
    rw [hid]
    have h8 : y5 * y5 + y6 * y6 - y4 * y4 > 0 := by
      have h5p : 4 ≤ y5 * y5 := by nlinarith
      have h6p : 4 ≤ y6 * y6 := by nlinarith
      linarith
    exact mul_pos hp4 h8

/-! ### Item 9: gamma3f_gamma3f_x_div_sqrtdelta -/

/-- HOL `gamma3f_x_div_sqrtdelta_arg3` (merge_ineq.hl:3331-3336): the
operator body ignores its first three slots. -/
theorem mi_gamma3fXDivSqrtdelta_arg3 (m4 m5 m6 x1 x2 x3 x4 x5 x6 : ℝ) :
    gamma3fXDivSqrtdelta m4 m5 m6 x1 x2 x3 x4 x5 x6
      = gamma3fXDivSqrtdelta m4 m5 m6 1 1 1 x4 x5 x6 := rfl

/-- HOL `gamma3f_y_div_sqrtdelta_arg3` (merge_ineq.hl:3343-3348): the same
invariance in the `y_of_x` packaging used by the bank entries. -/
theorem mi_gamma3fYDivSqrtdelta_arg3 (m4 m5 m6 : ℝ → ℝ) (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX (gamma3fXDivSqrtdelta (m4 y4) (m5 y5) (m6 y6)) y1 y2 y3 y4 y5 y6
      = yOfX (gamma3fXDivSqrtdelta (m4 y4) (m5 y5) (m6 y6)) 1 1 1 y4 y5 y6 := rfl

end Kepler.Text
