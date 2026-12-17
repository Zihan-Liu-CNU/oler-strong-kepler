/-
Kepler.Nli.T11Direct.PadeMatan — lane `t11-direct-20-close-w1` (2026-12-10).

Global rational Padé bounds on `matan_t11` (for all `u ≥ 0`), eliminating ALL
`arctan` and `√Δ` (and the `Δ = 0` derivative singularity!) from `tauResidualX_t11`:
  `3 / (3 + u) ≤ matan_t11 u ≤ (15 + 4 * u) / (15 + 9 * u)`  (for all `u ≥ 0`).
Also proves:
- `tauResidualX_ge_pade1`: pointwise rational lower bound `pade1X ≤ tauResidualX_t11`
- `hasDerivAt_pade1X`: exact `x4`-derivative `dt1 + dt2 + dt3`
- `arctan_mobiusPos` & `arctan_mobiusNeg`: Möbius `π/4` argument reduction for `dihXf`
- `rhoICD_eq_cLy` & `rhoICD_nonneg`

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Text.Local.Scs.MainEstimate

public import Kepler.Text.Local.Scs.AppendixConcl

public import Kepler.Nli.Certs.T11Direct.K2Flat56Arith
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Nli.T11Direct.PadeMatan

open Kepler.Text

/-! ## 1. Global Padé bounds on `matan_t11 u` for `u ≥ 0` -/

theorem arctan_ge_pade1_lo (t : ℝ) (ht : 0 ≤ t) :
    3 * t / (3 + t ^ 2) ≤ Real.arctan t := by
  let f : ℝ → ℝ := fun x => Real.arctan x - 3 * x / (3 + x ^ 2)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (4 * x ^ 4 / ((1 + x ^ 2) * (3 + x ^ 2) ^ 2)) x := by
    intro x _
    have hden : 3 + x ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := by
      simpa [one_div] using Real.hasDerivAt_arctan x
    have hnum : HasDerivAt (fun z : ℝ => 3 * z) 3 x := by
      simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
    have hbot : HasDerivAt (fun z : ℝ => 3 + z ^ 2) (2 * x) x := by
      have hsq : HasDerivAt (fun z : ℝ => z ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      simpa using hsq.const_add (3 : ℝ)
    have hq : HasDerivAt (fun z : ℝ => 3 * z / (3 + z ^ 2))
        ((3 * (3 + x ^ 2) - 3 * x * (2 * x)) / (3 + x ^ 2) ^ 2) x :=
      hnum.div hbot hden
    have hsub : HasDerivAt f (1 / (1 + x ^ 2) - (3 * (3 + x ^ 2) - 3 * x * (2 * x)) / (3 + x ^ 2) ^ 2) x :=
      h1.sub hq
    have hval : 1 / (1 + x ^ 2) - (3 * (3 + x ^ 2) - 3 * x * (2 * x)) / (3 + x ^ 2) ^ 2 =
        4 * x ^ 4 / ((1 + x ^ 2) * (3 + x ^ 2) ^ 2) := by
      have h1x : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp [hden, h1x]; ring
    rwa [hval] at hsub
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x (interior_subset hx)).deriv]
      positivity
  have h0 : f 0 ≤ f t := hmono Set.self_mem_Ici ht ht
  have hf0 : f 0 = 0 := by simp [f]
  linarith [h0, hf0]

theorem arctan_le_pade1_hi (t : ℝ) (ht : 0 ≤ t) :
    Real.arctan t ≤ (15 * t + 4 * t ^ 3) / (15 + 9 * t ^ 2) := by
  let g : ℝ → ℝ := fun x => (15 * x + 4 * x ^ 3) / (15 + 9 * x ^ 2) - Real.arctan x
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (36 * x ^ 6 / ((1 + x ^ 2) * (15 + 9 * x ^ 2) ^ 2)) x := by
    intro x _
    have hden : 15 + 9 * x ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := by
      simpa [one_div] using Real.hasDerivAt_arctan x
    have hnum : HasDerivAt (fun z : ℝ => 15 * z + 4 * z ^ 3) (15 + 12 * x ^ 2) x := by
      have ha : HasDerivAt (fun z : ℝ => 15 * z) 15 x := by
        simpa using (hasDerivAt_id x).const_mul (15 : ℝ)
      have hb : HasDerivAt (fun z : ℝ => 4 * z ^ 3) (12 * x ^ 2) x := by
        have hp := (hasDerivAt_pow 3 x).const_mul (4 : ℝ)
        have hval : (4 : ℝ) * ((3 : ℕ) * x ^ (3 - 1)) = 12 * x ^ 2 := by push_cast; ring
        rwa [hval] at hp
      exact ha.add hb
    have hbot : HasDerivAt (fun z : ℝ => 15 + 9 * z ^ 2) (18 * x) x := by
      have hb : HasDerivAt (fun z : ℝ => 9 * z ^ 2) (18 * x) x := by
        have hp := (hasDerivAt_pow 2 x).const_mul (9 : ℝ)
        have hval : (9 : ℝ) * ((2 : ℕ) * x ^ (2 - 1)) = 18 * x := by push_cast; ring
        rwa [hval] at hp
      simpa using hb.const_add (15 : ℝ)
    have hq : HasDerivAt (fun z : ℝ => (15 * z + 4 * z ^ 3) / (15 + 9 * z ^ 2))
        (((15 + 12 * x ^ 2) * (15 + 9 * x ^ 2) - (15 * x + 4 * x ^ 3) * (18 * x)) /
          (15 + 9 * x ^ 2) ^ 2) x :=
      hnum.div hbot hden
    have hsub : HasDerivAt g
        (((15 + 12 * x ^ 2) * (15 + 9 * x ^ 2) - (15 * x + 4 * x ^ 3) * (18 * x)) /
          (15 + 9 * x ^ 2) ^ 2 - 1 / (1 + x ^ 2)) x :=
      hq.sub h1
    have hval : ((15 + 12 * x ^ 2) * (15 + 9 * x ^ 2) - (15 * x + 4 * x ^ 3) * (18 * x)) /
          (15 + 9 * x ^ 2) ^ 2 - 1 / (1 + x ^ 2) =
        36 * x ^ 6 / ((1 + x ^ 2) * (15 + 9 * x ^ 2) ^ 2) := by
      have h1x : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp [hden, h1x]; ring
    rwa [hval] at hsub
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x (interior_subset hx)).deriv]
      positivity
  have h0 : g 0 ≤ g t := hmono Set.self_mem_Ici ht ht
  have hg0 : g 0 = 0 := by simp [g]
  linarith [h0, hg0]

theorem matan_ge_pade1_lo (u : ℝ) (hu : 0 ≤ u) :
    3 / (3 + u) ≤ matan_t11 u := by
  unfold matan_t11
  rcases hu.eq_or_lt with rfl | hpos
  · simp
  · rw [if_neg hpos.ne', if_pos hpos]
    set t := Real.sqrt u
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hpos
    have ht2 : t ^ 2 = u := Real.sq_sqrt hu
    have h := arctan_ge_pade1_lo t ht_pos.le
    rw [ht2] at h
    rw [le_div_iff₀ ht_pos]
    calc 3 / (3 + u) * t = 3 * t / (3 + u) := by ring
      _ ≤ Real.arctan t := h

theorem matan_le_pade1_hi (u : ℝ) (hu : 0 ≤ u) :
    matan_t11 u ≤ (15 + 4 * u) / (15 + 9 * u) := by
  unfold matan_t11
  rcases hu.eq_or_lt with rfl | hpos
  · norm_num
  · rw [if_neg hpos.ne', if_pos hpos]
    set t := Real.sqrt u
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hpos
    have ht2 : t ^ 2 = u := Real.sq_sqrt hu
    have h := arctan_le_pade1_hi t ht_pos.le
    rw [div_le_iff₀ ht_pos]
    calc Real.arctan t ≤ (15 * t + 4 * t ^ 3) / (15 + 9 * t ^ 2) := h
      _ = (15 + 4 * t ^ 2) / (15 + 9 * t ^ 2) * t := by ring
      _ = (15 + 4 * u) / (15 + 9 * u) * t := by rw [ht2]

/-! ## 2. Exact `rhoICD_t11` algebraic form and `pade1X` rational lower bound -/

theorem rhoICD_eq_cLy (y : ℝ) :
    rhoICD_t11 y = 1 + (const1 * (25 / 13 : ℝ)) * (y - 2) := by
  unfold rhoICD_t11 ly
  have h52 : (2.52 : ℝ) - 2 = 13 / 25 := by norm_num
  rw [h52]; ring

theorem rhoICD_nonneg {y : ℝ} (hy : 2 ≤ y) : 0 ≤ rhoICD_t11 y := by
  rw [rhoICD_eq_cLy]
  have hc : (0 : ℝ) < const1 := Kepler.Nli.T11Direct.K2Flat56Sound.const1_pos
  have h2 : 0 ≤ (const1 * (25 / 13 : ℝ)) * (y - 2) := by
    have : 0 ≤ y - 2 := by linarith
    positivity
  linarith

/-- Pure-rational `Pade1` lower bound for `tauResidualX_t11 x1 x2 x3 x4 4 4`. -/
noncomputable def pade1X (y1 y2 y3 x4 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let d := deltaX x1 x2 x3 x4 4 4
  let d4_1 := deltaX4 x1 x2 x3 x4 4 4
  let d4_2 := deltaX4 x2 x3 x1 4 4 x4
  let d4_3 := deltaX4 x3 x1 x2 4 x4 4
  rhoICD_t11 y1 * (2 * y1) * ((15 * (d4_1 * d4_1) + 16 * (x1 * d)) *
      (d4_1 * (15 * (d4_1 * d4_1) + 36 * (x1 * d)))⁻¹) +
  rhoICD_t11 y2 * (6 * (y2 * d4_2)) * (3 * (d4_2 * d4_2) + 4 * (x2 * d))⁻¹ +
  rhoICD_t11 y3 * (6 * (y3 * d4_3)) * (3 * (d4_3 * d4_3) + 4 * (x3 * d))⁻¹

theorem tauResidualX_ge_pade1 {y1 y2 y3 x4 : ℝ}
    (hy1 : 2 ≤ y1) (hy2 : 2 ≤ y2) (hy3 : 2 ≤ y3)
    (hd : 0 ≤ deltaX (y1 * y1) (y2 * y2) (y3 * y3) x4 4 4)
    (hd41 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) x4 4 4 < 0)
    (hd42 : 0 < deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) 4 4 x4)
    (hd43 : 0 < deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) 4 x4 4) :
    pade1X y1 y2 y3 x4 ≤ tauResidualX_t11 (y1 * y1) (y2 * y2) (y3 * y3) x4 4 4 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set d := deltaX x1 x2 x3 x4 4 4
  set d4_1 := deltaX4 x1 x2 x3 x4 4 4
  set d4_2 := deltaX4 x2 x3 x1 4 4 x4
  set d4_3 := deltaX4 x3 x1 x2 4 x4 4
  have hrot2_d : deltaX x2 x3 x1 4 4 x4 = d := by dsimp only [d]; unfold deltaX; ring
  have hrot3_d : deltaX x3 x1 x2 4 x4 4 = d := by dsimp only [d]; unfold deltaX; ring
  have hsq1 : Real.sqrt x1 = y1 := Real.sqrt_mul_self (by linarith)
  have hsq2 : Real.sqrt x2 = y2 := Real.sqrt_mul_self (by linarith)
  have hsq3 : Real.sqrt x3 = y3 := Real.sqrt_mul_self (by linarith)
  have hsq41 : Real.sqrt (4 * x1) = 2 * y1 := by
    rw [show 4 * x1 = (2 * y1) * (2 * y1) by dsimp [x1]; ring]
    exact Real.sqrt_mul_self (by linarith)
  have hsq42 : Real.sqrt (4 * x2) = 2 * y2 := by
    rw [show 4 * x2 = (2 * y2) * (2 * y2) by dsimp [x2]; ring]
    exact Real.sqrt_mul_self (by linarith)
  have hsq43 : Real.sqrt (4 * x3) = 2 * y3 := by
    rw [show 4 * x3 = (2 * y3) * (2 * y3) by dsimp [x3]; ring]
    exact Real.sqrt_mul_self (by linarith)
  have hx1_nn : 0 ≤ x1 := mul_self_nonneg y1
  have hx2_nn : 0 ≤ x2 := mul_self_nonneg y2
  have hx3_nn : 0 ≤ x3 := mul_self_nonneg y3
  have hu1 : 0 ≤ 4 * x1 * d / d4_1 ^ 2 := by positivity
  have hu2 : 0 ≤ 4 * x2 * d / d4_2 ^ 2 := by positivity
  have hu3 : 0 ≤ 4 * x3 * d / d4_3 ^ 2 := by positivity
  have hm1 := matan_le_pade1_hi _ hu1
  have hm2 := matan_ge_pade1_lo _ hu2
  have hm3 := matan_ge_pade1_lo _ hu3
  have hd41_ne : d4_1 ≠ 0 := hd41.ne
  have hd42_ne : d4_2 ≠ 0 := hd42.ne'
  have hd43_ne : d4_3 ≠ 0 := hd43.ne'
  have hQ1_pos : 0 < 15 * (d4_1 * d4_1) + 36 * (x1 * d) := by nlinarith [sq_pos_of_neg hd41, mul_nonneg hx1_nn hd]
  have hD2_pos : 0 < 3 * (d4_2 * d4_2) + 4 * (x2 * d) := by nlinarith [sq_pos_of_pos hd42, mul_nonneg hx2_nn hd]
  have hD3_pos : 0 < 3 * (d4_3 * d4_3) + 4 * (x3 * d) := by nlinarith [sq_pos_of_pos hd43, mul_nonneg hx3_nn hd]
  have hr1 := rhoICD_nonneg hy1
  have hr2 := rhoICD_nonneg hy2
  have hr3 := rhoICD_nonneg hy3
  have ht1 : rhoICD_t11 y1 * (2 * y1) * ((15 * (d4_1 * d4_1) + 16 * (x1 * d)) *
      (d4_1 * (15 * (d4_1 * d4_1) + 36 * (x1 * d)))⁻¹) ≤
      rhoICD_t11 y1 * ((2 * y1 / d4_1) * matan_t11 (4 * x1 * d / d4_1 ^ 2)) := by
    have hcoeff : rhoICD_t11 y1 * (2 * y1 / d4_1) ≤ 0 := by
      have : 2 * y1 / d4_1 < 0 := div_neg_of_pos_of_neg (by linarith) hd41
      nlinarith
    have hmul := mul_le_mul_of_nonpos_left hm1 hcoeff
    have halg : rhoICD_t11 y1 * (2 * y1 / d4_1) *
        ((15 + 4 * (4 * x1 * d / d4_1 ^ 2)) / (15 + 9 * (4 * x1 * d / d4_1 ^ 2))) =
        rhoICD_t11 y1 * (2 * y1) * ((15 * (d4_1 * d4_1) + 16 * (x1 * d)) *
          (d4_1 * (15 * (d4_1 * d4_1) + 36 * (x1 * d)))⁻¹) := by
      have hden1 : 15 + 9 * (4 * x1 * d / d4_1 ^ 2) ≠ 0 := by positivity
      field_simp [hd41_ne, hQ1_pos.ne', hden1]; ring
    linarith
  have ht2 : rhoICD_t11 y2 * (6 * (y2 * d4_2)) * (3 * (d4_2 * d4_2) + 4 * (x2 * d))⁻¹ ≤
      rhoICD_t11 y2 * ((2 * y2 / d4_2) * matan_t11 (4 * x2 * d / d4_2 ^ 2)) := by
    have hcoeff : 0 ≤ rhoICD_t11 y2 * (2 * y2 / d4_2) := by
      have : 0 < 2 * y2 / d4_2 := div_pos (by linarith) hd42
      positivity
    have hmul := mul_le_mul_of_nonneg_left hm2 hcoeff
    have halg : rhoICD_t11 y2 * (2 * y2 / d4_2) * (3 / (3 + 4 * x2 * d / d4_2 ^ 2)) =
        rhoICD_t11 y2 * (6 * (y2 * d4_2)) * (3 * (d4_2 * d4_2) + 4 * (x2 * d))⁻¹ := by
      have hden2 : 3 + 4 * x2 * d / d4_2 ^ 2 ≠ 0 := by positivity
      field_simp [hd42_ne, hD2_pos.ne', hden2]; ring
    linarith
  have ht3 : rhoICD_t11 y3 * (6 * (y3 * d4_3)) * (3 * (d4_3 * d4_3) + 4 * (x3 * d))⁻¹ ≤
      rhoICD_t11 y3 * ((2 * y3 / d4_3) * matan_t11 (4 * x3 * d / d4_3 ^ 2)) := by
    have hcoeff : 0 ≤ rhoICD_t11 y3 * (2 * y3 / d4_3) := by
      have : 0 < 2 * y3 / d4_3 := div_pos (by linarith) hd43
      positivity
    have hmul := mul_le_mul_of_nonneg_left hm3 hcoeff
    have halg : rhoICD_t11 y3 * (2 * y3 / d4_3) * (3 / (3 + 4 * x3 * d / d4_3 ^ 2)) =
        rhoICD_t11 y3 * (6 * (y3 * d4_3)) * (3 * (d4_3 * d4_3) + 4 * (x3 * d))⁻¹ := by
      have hden3 : 3 + 4 * x3 * d / d4_3 ^ 2 ≠ 0 := by positivity
      field_simp [hd43_ne, hD3_pos.ne', hden3]; ring
    linarith
  unfold pade1X tauResidualX_t11 rotate2_t11 rotate3_t11
    rhazimXDivSqrtdeltaPosbranch_t11 dihXDivSqrtdeltaPosbranch_t11
  dsimp only
  rw [hsq1, hsq2, hsq3, hsq41, hsq42, hsq43, hrot2_d, hrot3_d]
  linarith

/-! ## 3. Exact `x4`-derivative of `pade1X` (`dt1 + dt2 + dt3`) -/

noncomputable def dpade1T1 (y1 y2 y3 x4 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let d := deltaX x1 x2 x3 x4 4 4
  let d4_1 := deltaX4 x1 x2 x3 x4 4 4
  let Q1 := 15 * (d4_1 * d4_1) + 36 * (x1 * d)
  let num1 := 75 * (d4_1 * d4_1) ^ 2 + 180 * (x1 * d) * (d4_1 * d4_1) + 576 * (x1 * d) ^ 2
  rhoICD_t11 y1 * (4 * (y1 * x1)) * num1 / ((d4_1 * d4_1) * (Q1 * Q1))

noncomputable def dpade1T2 (y1 y2 y3 x4 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let d := deltaX x1 x2 x3 x4 4 4
  let d4_1 := deltaX4 x1 x2 x3 x4 4 4
  let d4_2 := deltaX4 x2 x3 x1 4 4 x4
  let D2 := 3 * (d4_2 * d4_2) + 4 * (x2 * d)
  let c2 := x1 + x2 - 4
  rhoICD_t11 y2 * (6 * y2) * (c2 * (4 * (x2 * d) - 3 * (d4_2 * d4_2)) - 4 * (x2 * (d4_2 * d4_1))) /
    (D2 * D2)

theorem hasDerivAt_deltaX_x4 (x1 x2 x3 x4 : ℝ) :
    HasDerivAt (fun z => deltaX x1 x2 x3 z 4 4) (deltaX4 x1 x2 x3 x4 4 4) x4 := by
  let b := x1 * (x2 + x3 - x1 + 8) + 4 * x2 + 4 * x3 - x2 * x3 - 16
  let c := 4 * x2 * (x1 + x3 - x2) + 4 * x3 * (x1 + x2 - x3) - 4 * x1 * x3 - 4 * x1 * x2
  have heq : (fun z => deltaX x1 x2 x3 z 4 4) = fun z => (-x1) * z ^ 2 + b * z + c := by
    funext z; dsimp only [b, c]; unfold deltaX; ring
  rw [heq]
  have h1 : HasDerivAt (fun z : ℝ => (-x1) * z ^ 2) ((-x1) * (2 * x4)) x4 := by
    have hp := (hasDerivAt_pow 2 x4).const_mul (-x1)
    have hval : (-x1) * ((2 : ℕ) * x4 ^ (2 - 1)) = (-x1) * (2 * x4) := by push_cast; ring
    rwa [hval] at hp
  have h2 : HasDerivAt (fun z : ℝ => b * z) b x4 := by
    simpa using (hasDerivAt_id x4).const_mul b
  have h3 := (h1.add h2).add_const c
  have hval : (-x1) * (2 * x4) + b = deltaX4 x1 x2 x3 x4 4 4 := by dsimp only [b]; unfold deltaX4; ring
  rwa [hval] at h3

theorem hasDerivAt_d4_1_x4 (x1 x2 x3 x4 : ℝ) :
    HasDerivAt (fun z => deltaX4 x1 x2 x3 z 4 4) (-2 * x1) x4 := by
  let c := x1 * (x2 + x3 - x1 + 8) + 4 * x2 + 4 * x3 - x2 * x3 - 16
  have heq : (fun z => deltaX4 x1 x2 x3 z 4 4) = fun z => (-2 * x1) * z + c := by
    funext z; dsimp only [c]; unfold deltaX4; ring
  rw [heq]
  have h1 : HasDerivAt (fun z : ℝ => (-2 * x1) * z) (-2 * x1) x4 := by
    simpa using (hasDerivAt_id x4).const_mul (-2 * x1)
  exact h1.add_const c

theorem hasDerivAt_d4_2_x4 (x1 x2 x3 x4 : ℝ) :
    HasDerivAt (fun z => deltaX4 x2 x3 x1 4 4 z) (x1 + x2 - 4) x4 := by
  let c := x2 * (x3 + x1 - x2 - 4) + 4 * x3 - x3 * x1
  have heq : (fun z => deltaX4 x2 x3 x1 4 4 z) = fun z => (x1 + x2 - 4) * z + c := by
    funext z; dsimp only [c]; unfold deltaX4; ring
  rw [heq]
  have h1 : HasDerivAt (fun z : ℝ => (x1 + x2 - 4) * z) (x1 + x2 - 4) x4 := by
    simpa using (hasDerivAt_id x4).const_mul (x1 + x2 - 4)
  exact h1.add_const c

theorem hasDerivAt_d4_3_x4 (x1 x2 x3 x4 : ℝ) :
    HasDerivAt (fun z => deltaX4 x3 x1 x2 4 z 4) (x1 + x3 - 4) x4 := by
  let c := x3 * (x1 + x2 - x3 - 4) + 4 * x2 - x1 * x2
  have heq : (fun z => deltaX4 x3 x1 x2 4 z 4) = fun z => (x1 + x3 - 4) * z + c := by
    funext z; dsimp only [c]; unfold deltaX4; ring
  rw [heq]
  have h1 : HasDerivAt (fun z : ℝ => (x1 + x3 - 4) * z) (x1 + x3 - 4) x4 := by
    simpa using (hasDerivAt_id x4).const_mul (x1 + x3 - 4)
  exact h1.add_const c

theorem hasDerivAt_pade1X (y1 y2 y3 x4 : ℝ)
    (hd41 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) x4 4 4 ≠ 0)
    (hQ1 : 15 * (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) x4 4 4 *
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) x4 4 4) +
        36 * (y1 * y1 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) x4 4 4) ≠ 0)
    (hD2 : 3 * (deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) 4 4 x4 *
        deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) 4 4 x4) +
        4 * (y2 * y2 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) x4 4 4) ≠ 0)
    (hD3 : 3 * (deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) 4 x4 4 *
        deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) 4 x4 4) +
        4 * (y3 * y3 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) x4 4 4) ≠ 0) :
    HasDerivAt (fun z => pade1X y1 y2 y3 z)
      (dpade1T1 y1 y2 y3 x4 + dpade1T2 y1 y2 y3 x4 + dpade1T2 y1 y3 y2 x4) x4 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  have hd := hasDerivAt_deltaX_x4 x1 x2 x3 x4
  have h1 := hasDerivAt_d4_1_x4 x1 x2 x3 x4
  have h2 := hasDerivAt_d4_2_x4 x1 x2 x3 x4
  have h3 := hasDerivAt_d4_3_x4 x1 x2 x3 x4
  -- Term 1
  have ht1 : HasDerivAt (fun z =>
      rhoICD_t11 y1 * (2 * y1) * ((15 * (deltaX4 x1 x2 x3 z 4 4 * deltaX4 x1 x2 x3 z 4 4) +
        16 * (x1 * deltaX x1 x2 x3 z 4 4)) *
        (deltaX4 x1 x2 x3 z 4 4 * (15 * (deltaX4 x1 x2 x3 z 4 4 * deltaX4 x1 x2 x3 z 4 4) +
        36 * (x1 * deltaX x1 x2 x3 z 4 4)))⁻¹))
      (dpade1T1 y1 y2 y3 x4) x4 := by
    have hsq1 : HasDerivAt (fun z => deltaX4 x1 x2 x3 z 4 4 * deltaX4 x1 x2 x3 z 4 4)
        ((-2 * x1) * deltaX4 x1 x2 x3 x4 4 4 + deltaX4 x1 x2 x3 x4 4 4 * (-2 * x1)) x4 := h1.mul h1
    have hnum := (hsq1.const_mul (15 : ℝ)).add ((hd.const_mul x1).const_mul (16 : ℝ))
    have hQ1d := (hsq1.const_mul (15 : ℝ)).add ((hd.const_mul x1).const_mul (36 : ℝ))
    have hbot : HasDerivAt (fun z => deltaX4 x1 x2 x3 z 4 4 *
        (15 * (deltaX4 x1 x2 x3 z 4 4 * deltaX4 x1 x2 x3 z 4 4) +
        36 * (x1 * deltaX x1 x2 x3 z 4 4))) _ x4 := h1.mul hQ1d
    have hbot_ne : deltaX4 x1 x2 x3 x4 4 4 *
        (15 * (deltaX4 x1 x2 x3 x4 4 4 * deltaX4 x1 x2 x3 x4 4 4) +
        36 * (x1 * deltaX x1 x2 x3 x4 4 4)) ≠ 0 := mul_ne_zero hd41 hQ1
    have hq := (hnum.div hbot hbot_ne).const_mul (rhoICD_t11 y1 * (2 * y1))
    have hfun : (fun z => rhoICD_t11 y1 * (2 * y1) * ((15 * (deltaX4 x1 x2 x3 z 4 4 * deltaX4 x1 x2 x3 z 4 4) +
        16 * (x1 * deltaX x1 x2 x3 z 4 4)) /
        (deltaX4 x1 x2 x3 z 4 4 * (15 * (deltaX4 x1 x2 x3 z 4 4 * deltaX4 x1 x2 x3 z 4 4) +
        36 * (x1 * deltaX x1 x2 x3 z 4 4))))) =
        fun z => rhoICD_t11 y1 * (2 * y1) * ((15 * (deltaX4 x1 x2 x3 z 4 4 * deltaX4 x1 x2 x3 z 4 4) +
        16 * (x1 * deltaX x1 x2 x3 z 4 4)) *
        (deltaX4 x1 x2 x3 z 4 4 * (15 * (deltaX4 x1 x2 x3 z 4 4 * deltaX4 x1 x2 x3 z 4 4) +
        36 * (x1 * deltaX x1 x2 x3 z 4 4)))⁻¹) := by funext z; simp only [div_eq_mul_inv]
    rw [← hfun]
    have hval : rhoICD_t11 y1 * (2 * y1) *
        (((15 * ((-2 * x1) * deltaX4 x1 x2 x3 x4 4 4 + deltaX4 x1 x2 x3 x4 4 4 * (-2 * x1)) +
            16 * (x1 * deltaX4 x1 x2 x3 x4 4 4)) *
          (deltaX4 x1 x2 x3 x4 4 4 * (15 * (deltaX4 x1 x2 x3 x4 4 4 * deltaX4 x1 x2 x3 x4 4 4) +
            36 * (x1 * deltaX x1 x2 x3 x4 4 4))) -
          (15 * (deltaX4 x1 x2 x3 x4 4 4 * deltaX4 x1 x2 x3 x4 4 4) + 16 * (x1 * deltaX x1 x2 x3 x4 4 4)) *
          ((-2 * x1) * (15 * (deltaX4 x1 x2 x3 x4 4 4 * deltaX4 x1 x2 x3 x4 4 4) + 36 * (x1 * deltaX x1 x2 x3 x4 4 4)) +
            deltaX4 x1 x2 x3 x4 4 4 * (15 * ((-2 * x1) * deltaX4 x1 x2 x3 x4 4 4 + deltaX4 x1 x2 x3 x4 4 4 * (-2 * x1)) +
              36 * (x1 * deltaX4 x1 x2 x3 x4 4 4)))) /
          (deltaX4 x1 x2 x3 x4 4 4 * (15 * (deltaX4 x1 x2 x3 x4 4 4 * deltaX4 x1 x2 x3 x4 4 4) +
            36 * (x1 * deltaX x1 x2 x3 x4 4 4))) ^ 2) = dpade1T1 y1 y2 y3 x4 := by
      unfold dpade1T1; dsimp only [x1, x2, x3]; field_simp [hd41, hQ1]; ring
    rw [← hval]
    simpa only [Pi.div_apply, Pi.mul_apply, Pi.add_apply] using hq
  -- Term 2
  have ht2 : HasDerivAt (fun z =>
      rhoICD_t11 y2 * (6 * (y2 * deltaX4 x2 x3 x1 4 4 z)) *
        (3 * (deltaX4 x2 x3 x1 4 4 z * deltaX4 x2 x3 x1 4 4 z) +
        4 * (x2 * deltaX x1 x2 x3 z 4 4))⁻¹)
      (dpade1T2 y1 y2 y3 x4) x4 := by
    have hnum := ((h2.const_mul y2).const_mul (6 : ℝ)).const_mul (rhoICD_t11 y2)
    have hbot : HasDerivAt (fun z => 3 * (deltaX4 x2 x3 x1 4 4 z * deltaX4 x2 x3 x1 4 4 z) +
        4 * (x2 * deltaX x1 x2 x3 z 4 4)) _ x4 := ((h2.mul h2).const_mul (3 : ℝ)).add ((hd.const_mul x2).const_mul (4 : ℝ))
    have hq := hnum.div hbot hD2
    have hfun : (fun z => rhoICD_t11 y2 * (6 * (y2 * deltaX4 x2 x3 x1 4 4 z)) /
        (3 * (deltaX4 x2 x3 x1 4 4 z * deltaX4 x2 x3 x1 4 4 z) + 4 * (x2 * deltaX x1 x2 x3 z 4 4))) =
        fun z => rhoICD_t11 y2 * (6 * (y2 * deltaX4 x2 x3 x1 4 4 z)) *
        (3 * (deltaX4 x2 x3 x1 4 4 z * deltaX4 x2 x3 x1 4 4 z) + 4 * (x2 * deltaX x1 x2 x3 z 4 4))⁻¹ := by
      funext z; simp only [div_eq_mul_inv]
    rw [← hfun]
    have hval : (rhoICD_t11 y2 * (6 * (y2 * (x1 + x2 - 4))) *
          (3 * (deltaX4 x2 x3 x1 4 4 x4 * deltaX4 x2 x3 x1 4 4 x4) + 4 * (x2 * deltaX x1 x2 x3 x4 4 4)) -
        rhoICD_t11 y2 * (6 * (y2 * deltaX4 x2 x3 x1 4 4 x4)) *
          (3 * ((x1 + x2 - 4) * deltaX4 x2 x3 x1 4 4 x4 + deltaX4 x2 x3 x1 4 4 x4 * (x1 + x2 - 4)) +
            4 * (x2 * deltaX4 x1 x2 x3 x4 4 4))) /
        (3 * (deltaX4 x2 x3 x1 4 4 x4 * deltaX4 x2 x3 x1 4 4 x4) + 4 * (x2 * deltaX x1 x2 x3 x4 4 4)) ^ 2 =
        dpade1T2 y1 y2 y3 x4 := by
      unfold dpade1T2; dsimp only [x1, x2, x3]; field_simp [hD2]; ring
    rw [← hval]
    exact hq
  -- Term 3 (symmetric to Term 2 under y2 ↔ y3)
  have ht3 : HasDerivAt (fun z =>
      rhoICD_t11 y3 * (6 * (y3 * deltaX4 x3 x1 x2 4 z 4)) *
        (3 * (deltaX4 x3 x1 x2 4 z 4 * deltaX4 x3 x1 x2 4 z 4) +
        4 * (x3 * deltaX x1 x2 x3 z 4 4))⁻¹)
      (dpade1T2 y1 y3 y2 x4) x4 := by
    have hnum := ((h3.const_mul y3).const_mul (6 : ℝ)).const_mul (rhoICD_t11 y3)
    have hbot : HasDerivAt (fun z => 3 * (deltaX4 x3 x1 x2 4 z 4 * deltaX4 x3 x1 x2 4 z 4) +
        4 * (x3 * deltaX x1 x2 x3 z 4 4)) _ x4 := ((h3.mul h3).const_mul (3 : ℝ)).add ((hd.const_mul x3).const_mul (4 : ℝ))
    have hq := hnum.div hbot hD3
    have hfun : (fun z => rhoICD_t11 y3 * (6 * (y3 * deltaX4 x3 x1 x2 4 z 4)) /
        (3 * (deltaX4 x3 x1 x2 4 z 4 * deltaX4 x3 x1 x2 4 z 4) + 4 * (x3 * deltaX x1 x2 x3 z 4 4))) =
        fun z => rhoICD_t11 y3 * (6 * (y3 * deltaX4 x3 x1 x2 4 z 4)) *
        (3 * (deltaX4 x3 x1 x2 4 z 4 * deltaX4 x3 x1 x2 4 z 4) + 4 * (x3 * deltaX x1 x2 x3 z 4 4))⁻¹ := by
      funext z; simp only [div_eq_mul_inv]
    rw [← hfun]
    have hval : (rhoICD_t11 y3 * (6 * (y3 * (x1 + x3 - 4))) *
          (3 * (deltaX4 x3 x1 x2 4 x4 4 * deltaX4 x3 x1 x2 4 x4 4) + 4 * (x3 * deltaX x1 x2 x3 x4 4 4)) -
        rhoICD_t11 y3 * (6 * (y3 * deltaX4 x3 x1 x2 4 x4 4)) *
          (3 * ((x1 + x3 - 4) * deltaX4 x3 x1 x2 4 x4 4 + deltaX4 x3 x1 x2 4 x4 4 * (x1 + x3 - 4)) +
            4 * (x3 * deltaX4 x1 x2 x3 x4 4 4))) /
        (3 * (deltaX4 x3 x1 x2 4 x4 4 * deltaX4 x3 x1 x2 4 x4 4) + 4 * (x3 * deltaX x1 x2 x3 x4 4 4)) ^ 2 =
        dpade1T2 y1 y3 y2 x4 := by
      unfold dpade1T2
      have hd_sym : deltaX (y1 * y1) (y3 * y3) (y2 * y2) x4 4 4 = deltaX (y1 * y1) (y2 * y2) (y3 * y3) x4 4 4 := by
        unfold deltaX; ring
      have hd41_sym : deltaX4 (y1 * y1) (y3 * y3) (y2 * y2) x4 4 4 = deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) x4 4 4 := by
        unfold deltaX4; ring
      have hd42_sym : deltaX4 (y3 * y3) (y2 * y2) (y1 * y1) 4 4 x4 = deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) 4 x4 4 := by
        unfold deltaX4; ring
      dsimp only [x1, x2, x3]
      rw [hd_sym, hd41_sym, hd42_sym]
      field_simp [hD3]; ring
    rw [← hval]
    exact hq
  exact (ht1.add ht2).add ht3

/-! ## 4. Möbius `π/4` shift identities for `dihXf` -/

theorem arctan_mobiusPos {a b : ℝ} (hb : 0 < b) (hsum : 0 < a + b) :
    Real.arctan (a / b) = Real.pi / 4 + Real.arctan ((a - b) / (a + b)) := by
  have h1 : -(Real.pi / 4) < Real.arctan (a / b) := by
    have hlt : (-1 : ℝ) < a / b := by rw [lt_div_iff₀ hb]; linarith
    have := Real.arctan_strictMono hlt
    rwa [Real.arctan_neg, Real.arctan_one] at this
  have h2 : Real.arctan (a / b) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hpi : 0 < Real.pi := Real.pi_pos
  set θ := Real.arctan (a / b) - Real.pi / 4
  have hθ_lo : -(Real.pi / 2) < θ := by dsimp only [θ]; linarith
  have hθ_hi : θ < Real.pi / 2 := by dsimp only [θ]; linarith
  have htan : Real.tan θ = (a - b) / (a + b) := by
    have hcos_pos : 0 < Real.cos (Real.arctan (a / b)) :=
      Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hcos_a : Real.cos (Real.arctan (a / b)) ≠ 0 := hcos_pos.ne'
    have hsin_eq : Real.sin (Real.arctan (a / b)) = (a / b) * Real.cos (Real.arctan (a / b)) := by
      have hta : Real.tan (Real.arctan (a / b)) = a / b := Real.tan_arctan _
      rw [Real.tan_eq_sin_div_cos] at hta
      exact (div_eq_iff hcos_a).mp hta
    change Real.tan (Real.arctan (a / b) - Real.pi / 4) = _
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub,
        Real.sin_pi_div_four, Real.cos_pi_div_four, hsin_eq]
    have hden_eq : Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) +
        a / b * Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) =
        ((a + b) / b) * Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) := by
      field_simp [hb.ne']; ring
    have hnum_eq : a / b * Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) -
        Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) =
        ((a - b) / b) * Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) := by
      field_simp [hb.ne']
    rw [hnum_eq, hden_eq]
    have hfac : Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) ≠ 0 := by positivity
    field_simp [hb.ne', hsum.ne', hfac]
  have hat : Real.arctan ((a - b) / (a + b)) = θ := by
    rw [← htan, Real.arctan_tan hθ_lo hθ_hi]
  dsimp only [θ] at hat; linarith

theorem arctan_mobiusNeg {a b : ℝ} (hb : 0 < b) (hdiff : 0 < b - a) :
    Real.arctan (a / b) = -(Real.pi / 4) + Real.arctan ((a + b) / (b - a)) := by
  have h1 : Real.arctan (a / b) < Real.pi / 4 := by
    have hlt : a / b < (1 : ℝ) := by rw [div_lt_iff₀ hb]; linarith
    have := Real.arctan_strictMono hlt
    rwa [Real.arctan_one] at this
  have h2 : -(Real.pi / 2) < Real.arctan (a / b) := Real.neg_pi_div_two_lt_arctan _
  have hpi : 0 < Real.pi := Real.pi_pos
  set θ := Real.arctan (a / b) + Real.pi / 4
  have hθ_lo : -(Real.pi / 2) < θ := by dsimp only [θ]; linarith
  have hθ_hi : θ < Real.pi / 2 := by dsimp only [θ]; linarith
  have htan : Real.tan θ = (a + b) / (b - a) := by
    have hcos_pos : 0 < Real.cos (Real.arctan (a / b)) :=
      Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have hcos_a : Real.cos (Real.arctan (a / b)) ≠ 0 := hcos_pos.ne'
    have hsin_eq : Real.sin (Real.arctan (a / b)) = (a / b) * Real.cos (Real.arctan (a / b)) := by
      have hta : Real.tan (Real.arctan (a / b)) = a / b := Real.tan_arctan _
      rw [Real.tan_eq_sin_div_cos] at hta
      exact (div_eq_iff hcos_a).mp hta
    change Real.tan (Real.arctan (a / b) + Real.pi / 4) = _
    rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add,
        Real.sin_pi_div_four, Real.cos_pi_div_four, hsin_eq]
    have hden_eq : Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) -
        a / b * Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) =
        ((b - a) / b) * Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) := by
      field_simp [hb.ne']
    have hnum_eq : a / b * Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) +
        Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) =
        ((a + b) / b) * Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) := by
      field_simp [hb.ne']
    rw [hnum_eq, hden_eq]
    have hfac : Real.cos (Real.arctan (a / b)) * (Real.sqrt 2 / 2) ≠ 0 := by positivity
    field_simp [hb.ne', hdiff.ne', hfac]
  have hat : Real.arctan ((a + b) / (b - a)) = θ := by
    rw [← htan, Real.arctan_tan hθ_lo hθ_hi]
  dsimp only [θ] at hat; linarith

end Kepler.Nli.T11Direct.PadeMatan
