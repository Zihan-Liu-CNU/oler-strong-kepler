/-
Kepler.Nli.T11Direct.CloseA2b2 — lane `t11-direct-20-close-w1` (2026-12-10).

Closes the 3 Group 4 `TAUMCOMBO` open sorry declarations in `Kepler.Nli.Assembly.Nli`:
- `mainEstimate_5405130650_proved` (pin `y5 → 2.52` via `S3`, `y6 → 2` via `S1`, then `Cert5405`)
- `mainEstimate_9563139965_d_proved` (re-exported from `Close9563d`)
- `mainEstimate_2314572187_proved` (WLOG `y2 ≤ y3`, `y4 ≤ u4_2314`, sheared 4D `Cert2314`)
Plus kernel-verified negative control `nc_a2b2_bad_5405`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.T11MonoKit
public import Kepler.Nli.Certs.T11Direct.Close9563d
public import Kepler.Nli.Certs.T11Direct.Cert5405
public import Kepler.Nli.Certs.T11Direct.Cert2314

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Kepler.Nli.T11Direct.CloseA2b2

open Kepler.Text
open Kepler.Nli.T11Direct.K2Core
open Kepler.Nli.T11Direct.K2Align
open Kepler.Nli.T11Direct.T11MonoKit
open Kepler.Nli.Has140 (taum_swap23)

private theorem sqrt8_bounds : (2.8284 : ℝ) ≤ Real.sqrt 8 ∧ Real.sqrt 8 ≤ (2.8285 : ℝ) := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_iff]; constructor <;> norm_num

private theorem xrr_sym (a b c : ℝ) : xrr a b c = xrr b a c := by
  unfold xrr; ring

/-! ## 1. `mainEstimate_5405130650` -/

private theorem delta_5405_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.8284 ≤ y4 ∧ y4 ≤ 3.01) (h5 : 2.52 ≤ y5 ∧ y5 ≤ 2.8285) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
  have hchk : deltaBoxGtQ 0 4 (636 / 100) 4 (636 / 100) 4 (636 / 100)
      (799 / 100) (907 / 100) (635 / 100) (801 / 100) 4 (636 / 100) = true := by decide +kernel
  have h := deltaX_gt_of_boxQ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hchk
    (x1 := y1*y1) (x2 := y2*y2) (x3 := y3*y3) (x4 := y4*y4) (x5 := y5*y5) (x6 := y6*y6)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
  simpa using h

theorem mainEstimate_5405130650_proved : mainEstimate_5405130650 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  left
  have h2l' : (2 : ℝ) ≤ y2 := by norm_num at h2l ⊢; linarith
  have hs8 := sqrt8_bounds
  have h4lo : (2.8284 : ℝ) ≤ y4 := by linarith
  have h5hi : y5 ≤ (2.8285 : ℝ) := by linarith
  have h1 : 2 ≤ y1 ∧ y1 ≤ 2.52 := ⟨h1l, h1h⟩
  have h2 : 2 ≤ y2 ∧ y2 ≤ 2.52 := ⟨h2l', h2h⟩
  have h3 : 2 ≤ y3 ∧ y3 ≤ 2.52 := ⟨h3l, h3h⟩
  have h4 : 2.8284 ≤ y4 ∧ y4 ≤ 3.01 := ⟨h4lo, h4h⟩
  -- Step 1: pin y5 -> 2.52 via S3
  have hpin5 : taum y1 y2 y3 y4 2.52 y6 ≤ taum y1 y2 y3 y4 y5 y6 := by
    refine taum_pin_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5l ?_ ?_
    · intro c hc
      refine ⟨delta_5405_pos h1 h2 h3 h4 ⟨hc.1, by linarith [hc.2]⟩ ⟨h6l, h6h⟩, ?_⟩
      exact upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1])
        (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])
    · intro c hc
      have hnum := num1_pos_S3 h2 h1 h3 ⟨hc.1.le, by linarith [hc.2]⟩ h4 ⟨h6l, h6h⟩
      rw [num1_sym23, xrr_sym y2 y1 y6] at hnum
      exact hnum
  -- Step 2: pin y6 -> 2 at y5 = 2.52 via S1
  have hpin6 : taum y1 y2 y3 y4 2.52 2 ≤ taum y1 y2 y3 y4 2.52 y6 := by
    refine taum_pin_y6 (by linarith) (by linarith) (by linarith) (by norm_num) h6l ?_ ?_
    · intro c hc
      refine ⟨delta_5405_pos h1 h2 h3 h4 ⟨by norm_num, by norm_num⟩ ⟨hc.1, by linarith [hc.2]⟩, ?_⟩
      exact upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1])
        (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])
    · intro c hc
      have hnum := num1_pos_S1 (y5 := 2.52) h3 h2 h1 ⟨hc.1.le, by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith, h4h⟩
      rw [num1_sym23, xrr_sym y2 y1 c, xrr_sym y3 y2 y4, xrr_sym y3 y1 2.52] at hnum
      exact hnum
  -- Step 3: evaluate Cert5405
  have hD := delta_5405_pos (y5 := 2.52) (y6 := 2) h1 h2 h3 h4 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hD' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4)
      (cqrToR ⟨63, 24⟩ * cqrToR ⟨63, 24⟩) (cqrToR ⟨2, 0⟩ * cqrToR ⟨2, 0⟩) := by
    have e5 : cqrToR ⟨63, 24⟩ = (2.52 : ℝ) := by norm_num [cqrToR]
    have e6 : cqrToR ⟨2, 0⟩ = (2 : ℝ) := by norm_num [cqrToR]
    rw [e5, e6]; exact hD
  obtain ⟨_, sq, hpos⟩ := checkTree_sound
    (fun _ sq => mk5405Dag4D ⟨63, 24⟩ ⟨2, 0⟩ ⟨-1, 9⟩ ⟨33, 499⟩ .plain .plain .plain sq)
    .none Cert5405.rootLo Cert5405.rootHi Cert5405.tree Cert5405.cert_ok
    ![y1, y2, y3, y4]
    (by intro i; fin_cases i <;> (dsimp [Cert5405.rootLo, Cert5405.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
    trivial
  obtain ⟨rs, hev⟩ := eval_mk5405Dag4D ⟨63, 24⟩ ⟨2, 0⟩ ⟨-1, 9⟩ ⟨33, 499⟩ .plain .plain .plain sq
    y1 y2 y3 y4 (by linarith) (by linarith) (by linarith) hD' trivial trivial trivial
  have hcert := hpos _ rs hev
  have e5 : cqrToR ⟨63, 24⟩ = (2.52 : ℝ) := by norm_num [cqrToR]
  have e6 : cqrToR ⟨2, 0⟩ = (2 : ℝ) := by norm_num [cqrToR]
  have ec4 : cqrToR ⟨-1, 9⟩ = (-0.1 : ℝ) := by norm_num [cqrToR]
  have eth : cqrToR ⟨33, 499⟩ = (0.066 : ℝ) := by norm_num [cqrToR]
  rw [e5, e6, ec4, eth] at hcert
  linarith

/-! ## 2. `mainEstimate_9563139965_d` (re-export from `Close9563d`) -/

theorem mainEstimate_9563139965_d_proved : mainEstimate_9563139965_d :=
  Kepler.Nli.T11Direct.Close9563d.mainEstimate_9563139965_d_proved

/-! ## 3. `mainEstimate_2314572187` -/

private theorem d4_2_44_pos {y1 y2 y3 y4 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.83 ≤ y4 ∧ y4 ≤ 3.915) :
    0 < deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) 4 4 (y4 * y4) := by
  have hchk : deltaX4BoxGtQ 0 4 (636 / 100) 4 (636 / 100) 4 (636 / 100) 4 4 4 4 8 16 = true := by decide +kernel
  have h := deltaX4_gt_of_boxQ hchk
    (x1 := y2*y2) (x2 := y3*y3) (x3 := y1*y1) (x4 := 4) (x5 := 4) (x6 := y4*y4)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
  simpa using h

private theorem d4_3_44_pos {y1 y2 y3 y4 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2.83 ≤ y4 ∧ y4 ≤ 3.915) :
    0 < deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) 4 (y4 * y4) 4 := by
  have hchk : deltaX4BoxGtQ 0 4 (636 / 100) 4 (636 / 100) 4 (636 / 100) 4 4 8 16 4 4 = true := by decide +kernel
  have h := deltaX4_gt_of_boxQ hchk
    (x1 := y3*y3) (x2 := y1*y1) (x3 := y2*y2) (x4 := 4) (x5 := y4*y4) (x6 := 4)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
  simpa using h

private theorem mainEstimate_2314572187_ord {y1 y2 y3 y4 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h23 : y2 ≤ y3)
    (h4 : 3.01 ≤ y4 ∧ y4 ≤ 3.915)
    (hD80 : 80 ≤ deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) 4 4) :
    taum y1 y2 y3 y4 2 2 >
      sol0 * (25 / 13 : ℝ) * (y1 - 2.52) +
        Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) 4 4) * muY_t11 y1 y2 y3 := by
  have hu4_gt : (3.01 : ℝ) < u4_2314 y1 y2 y3 := by unfold u4_2314; linarith
  have hy4_le_u4 : y4 ≤ u4_2314 y1 y2 y3 := by
    by_contra hlt; push Not at hlt
    have hd_u4 := delta_u4_2314_lt_80 h1 h2 h3
    have hneg_u4 : 0 < -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (u4_2314 y1 y2 y3 * u4_2314 y1 y2 y3) 4 4 := by
      have := deltaX4_44_neg (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3)
        (x4 := u4_2314 y1 y2 y3 * u4_2314 y1 y2 y3)
        (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      linarith
    have hneg_y4 : 0 < -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by
      have := deltaX4_44_neg (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x4 := y4 * y4)
        (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      linarith
    have hquad : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 -
        deltaX (y1 * y1) (y2 * y2) (y3 * y3) (u4_2314 y1 y2 y3 * u4_2314 y1 y2 y3) 4 4 =
        (y4 * y4 - u4_2314 y1 y2 y3 * u4_2314 y1 y2 y3) *
        (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 +
         deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (u4_2314 y1 y2 y3 * u4_2314 y1 y2 y3) 4 4) / 2 := by
      unfold deltaX deltaX4; ring
    have hsq_lt : u4_2314 y1 y2 y3 * u4_2314 y1 y2 y3 < y4 * y4 := by nlinarith
    nlinarith
  set t : ℝ := (y4 - 3.01) / (u4_2314 y1 y2 y3 - 3.01)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hy4_eq : (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01) = y4 := by
    dsimp [t]; field_simp [show u4_2314 y1 y2 y3 - 3.01 ≠ 0 by linarith]; ring
  obtain ⟨tag, sq, hpos⟩ := checkTree_sound mk2314Dag4D .ord23
    Cert2314.rootLo Cert2314.rootHi Cert2314.tree Cert2314.cert_ok
    ![y1, y2, y3, t]
    (by intro i; fin_cases i <;> (dsimp [Cert2314.rootLo, Cert2314.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
    (by intro _ _; exact h23)
  cases tag with
  | zero =>
    obtain ⟨rs, hev⟩ := eval_mk2314Dag4D_tag0 sq y1 y2 y3 t
    have hcert := hpos _ rs hev
    rw [hy4_eq] at hcert
    linarith
  | succ k =>
    have hD_pos : 0 < deltaX (y1*y1) (y2*y2) (y3*y3)
        (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4 := by
      rw [hy4_eq]; linarith
    have hsD_pos : 0 < Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := Real.sqrt_pos.mpr (by linarith)
    have hd1_neg : deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4 < 0 :=
      deltaX4_44_neg (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    have hd2_pos := d4_2_44_pos h1 h2 h3 ⟨by linarith, h4.2⟩
    have hd3_pos := d4_3_44_pos h1 h2 h3 ⟨by linarith, h4.2⟩
    have hm1 : dihModeOK .mobiusPos
        (deltaX4 (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)
        (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)) := by
      rw [hy4_eq]; simp only [dihModeOK]; nlinarith
    have hm2 : dihModeOK .mobiusNeg
        (deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))))
        (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)) := by
      rw [hy4_eq]; simp only [dihModeOK]; nlinarith
    have hm3 : dihModeOK .mobiusNeg
        (deltaX4 (y3*y3) (y1*y1) (y2*y2) 4 (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4)
        (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)) := by
      rw [hy4_eq]; simp only [dihModeOK]; nlinarith
    obtain ⟨rs, hev⟩ := eval_mk2314Dag4D_tag1 (k + 1) (Nat.succ_ne_zero k) sq y1 y2 y3 t
      (by linarith) (by linarith) (by linarith) hD_pos hm1 hm2 hm3
    have hcert := hpos _ rs hev
    rw [hy4_eq] at hcert
    linarith

theorem mainEstimate_2314572187_proved : mainEstimate_2314572187 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h1l' : (2 : ℝ) ≤ y1 := by norm_num at h1l ⊢; linarith
  have hy5 : y5 = 2 := by linarith
  have hy6 : y6 = 2 := by linarith
  subst hy5; subst hy6
  by_cases hD : deltaY y1 y2 y3 y4 2 2 < 80
  · exact Or.inr hD
  · left
    push Not at hD
    have hD' : 80 ≤ deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by
      unfold deltaY at hD; norm_num at hD ⊢; exact hD
    have htaud : yOfX taudX_t11 y1 y2 y3 y4 2 2 =
        sol0 * (25 / 13 : ℝ) * (y1 - 2.52) +
          Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) 4 4) * muY_t11 y1 y2 y3 := by
      unfold yOfX taudX_t11 flatTermX_t11 flatTerm_t11
      rw [Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith)]
      have h4 : (2 : ℝ) * 2 = 4 := by norm_num
      have h2h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
      have hden : (2 : ℝ) * h0 - 2 = 13 / 25 := by norm_num [h0]
      rw [h4, h2h0, show (2.52 : ℝ) - 2 = 13 / 25 by norm_num]; ring
    rw [htaud]
    rcases le_total y2 y3 with h23 | h32
    · exact mainEstimate_2314572187_ord ⟨h1l', h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ h23 ⟨h4l, h4h⟩ hD'
    · have hDs : 80 ≤ deltaX (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) 4 4 := by
        have : deltaX (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) 4 4 =
            deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by unfold deltaX; ring
        linarith
      have h := mainEstimate_2314572187_ord ⟨h1l', h1h⟩ ⟨h3l, h3h⟩ ⟨h2l, h2h⟩ h32 ⟨h4l, h4h⟩ hDs
      have hsw : taum y1 y3 y2 y4 2 2 = taum y1 y2 y3 y4 2 2 := taum_swap23 y1 y2 y3 y4 2 2
      have hmu : muY_t11 y1 y3 y2 = muY_t11 y1 y2 y3 := by unfold muY_t11; ring
      have hdx : deltaX (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) 4 4 =
          deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by unfold deltaX; ring
      rw [hsw, hmu, hdx] at h; exact h

/-! ## 4. Kernel-verified negative control for Batch A2b2 -/

/-- Impossible threshold `10` on `5405` must be rejected (`false`) by Lean's kernel. -/
theorem nc_a2b2_bad_5405 :
    checkTree (fun _ sq => mk5405Dag4D ⟨63, 24⟩ ⟨2, 0⟩ ⟨-1, 9⟩ ⟨10, 0⟩ .plain .plain .plain sq)
      .none Cert5405.rootLo Cert5405.rootHi
      (.leaf 0 [⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩] [⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩]
        ⟨⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩⟩) = false := by
  decide +kernel

end Kepler.Nli.T11Direct.CloseA2b2
