/-
  Kepler.Text.Local.PentHexDirect.Analytic5T1

  Complete `5T1` Analytic Bridge (`0.616 ≤ tau5 v` for all `5T1` configurations:
  all 5 edges = 2, all 5 diagonals ≥ 3.01, `v ∈ Poly5 (301/100)`):
  1. Shared ear-sign shift lemma (`earLin3_shifts_of_d3_ge_301`) + secant `deltaY > 0`
     curve lemmas (`ear_deltaY_pos_of_line`).
  2. `ph_5T1_az_ge` (`1.7536 ≤ dihY y1 y2 y3 d 2 2` for `d ≥ 3.01`) &
     `ph_5T1_mid_dih_le` (`dihY y1 y2 y3 2 d1 d2 ≤ 1.1090` for `d1, d2 ∈ [3.01, 3.237]`),
     yielding WLOG `0.322 ≤ dih2(Ear 1)` ⇒ `20 ≤ deltaY(Ear 1)`!
  3. `ph_5T1_ear1_ge` (`min (A1 y2 y3 d) (A2 y2 y3 d) ≤ taum`, 7 faces) &
     `ph_5T1_ear2_ge` (`min (B1 y2 y3 d) (B2 y2 y3 d) ≤ taum`, 5 faces + `taum_ear_quasiconcave_to_flat`).
  4. `ph_5T1_mid_ge` (`0.616 - min(A1, A2) - min(B1, B2) ≤ taum_mid`, 4 cases `A1B1..A2B2`).
  5. **`poly5_5T1_ge_0616`**: `v ∈ Poly5 (301/100) → (∀ i, dist (v i) (v (i+1)) = 2) → 616/1000 ≤ tau5 v`!

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto2..38` imports.
-/
module

public import Kepler.Text.Local.PentHexDirect.CertSoundFolds56B
public import Kepler.Text.Local.PentHexDirect.Analytic1A
public import Kepler.Text.Local.PentHexDirect.SynqiwnAlg
public import Kepler.Text.Local.PentHexDirect.PtolemyVpw
public import Kepler.Text.Local.PentHexDirect.PentGeom
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5E1_301
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5E1_Kink
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5E1_32A
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5E1_32B
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5E1_L20D1
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5E1_L20D2
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5E1_L20T
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5E2_301
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5E2_Kink
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5E2_32A
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5E2_32B
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5E2_Flat
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5MidA1B1
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5MidA1B2
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5MidA2B1
public import Kepler.Text.Local.PentHexDirect.Shards.Cert5MidA2B2

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Geom (V3)
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ deltaXY)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

/-! ## 1. Universal Ear Shift-Sign & Secant `deltaY > 0` Helpers -/

lemma ear_deltaX4_0_neg {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d) :
    deltaX4 (y0 * y0) (y1 * y1) (y2 * y2) (d * d) 4 4 < 0 := by
  unfold deltaX4
  have hx0 : 4 ≤ y0 * y0 ∧ y0 * y0 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  have hx1 : 4 ≤ y1 * y1 ∧ y1 * y1 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  have hxd : (301 / 100 : ℝ) ^ 2 ≤ d * d := by nlinarith
  have hp : 0 ≤ (y1 * y1 - 4) * (y2 * y2 - 4) := by nlinarith
  have hl : -(y0 * y0) + y1 * y1 + y2 * y2 - 2 * (d * d) + 8 ≤ -(14 / 10 : ℝ) := by nlinarith
  nlinarith

lemma ear_deltaX4_1_pos {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d) :
    0 < deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) 4 4 (d * d) := by
  unfold deltaX4
  have hx0 : 4 ≤ y0 * y0 ∧ y0 * y0 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  have hx1 : 4 ≤ y1 * y1 ∧ y1 * y1 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : 4 ≤ y2 * y2 ∧ y2 * y2 ≤ (63 / 25) ^ 2 := ⟨by nlinarith, by nlinarith⟩
  have hxd : (301 / 100 : ℝ) ^ 2 ≤ d * d := by nlinarith
  have hfac : 4 ≤ y1 * y1 + y0 * y0 - 4 := by linarith
  have hlin : (y1 * y1 + y0 * y0 - 4) * (301 / 100 : ℝ) ^ 2 ≤ (y1 * y1 + y0 * y0 - 4) * (d * d) := by nlinarith
  have h1' : 6 ≤ y2 * y2 + y0 * y0 + 50601 / 10000 - y1 * y1 := by nlinarith
  have h2' : 27 / 10 ≤ (301 / 100 : ℝ) ^ 2 - y2 * y2 := by nlinarith
  nlinarith

lemma ear_deltaX4_2_pos {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d) :
    0 < deltaX4 (y2 * y2) (y0 * y0) (y1 * y1) 4 (d * d) 4 := by
  have h := ear_deltaX4_1_pos h0 h2 h1 hd
  have hsym : deltaX4 (y2 * y2) (y0 * y0) (y1 * y1) 4 (d * d) 4 =
      deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) 4 4 (d * d) := by unfold deltaX4; ring
  linarith

/-- Universal `Flat56DagSpec` builder for ANY `mkPhEarLin3Taum` face whose `d3 ≥ 3.01` on `root`! -/
theorem earLin3_spec_of_d3_ge_301 {root : CBox6}
    (d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 : OxI.QR)
    (hy : ∀ x, (tBox root).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25))
    (hd3 : ∀ x, (tBox root).mem x →
      301 / 100 ≤ lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x) :
    Flat56DagSpec root (mkPhEarLin3Taum d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3)
      (lin3DDirectTaumTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0
        (qrToQ c0 : ℝ) (qrToQ cy0 : ℝ) (qrToQ cy1 : ℝ) (qrToQ cy2 : ℝ) (qrToQ c3 : ℝ)) := by
  refine earLin3Taum_spec_56 root d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3
    (fun x hx i => by
      obtain ⟨h0, h1, h2⟩ := hy x hx
      fin_cases i <;> dsimp <;> linarith)
    (fun x hx hD => ?_) (fun x hx hD => ?_) (fun x hx hD => ?_)
  · obtain ⟨h0, h1, h2⟩ := hy x hx
    have hdx := ear_deltaX4_0_neg h0 h1 h2 (hd3 x hx)
    have hden : 0 < (x 0 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹ :=
      inv_pos.mpr (mul_pos (by linarith) (mul_pos (Real.sqrt_pos.mpr hD) (by norm_num)))
    have h4 : lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 0 x =
        deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2)
          (lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x *
           lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x) 4 4 := by
      simp only [lin3DCycDX4, lin3Dd4, lin3Dd5]; ring_nf
    rw [h4]; nlinarith
  · obtain ⟨h0, h1, h2⟩ := hy x hx
    have hdx := ear_deltaX4_1_pos h0 h1 h2 (hd3 x hx)
    have hden : 0 < (x 1 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹ :=
      inv_pos.mpr (mul_pos (by linarith) (mul_pos (Real.sqrt_pos.mpr hD) (by norm_num)))
    have h4 : lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 1 x =
        deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) 4 4
          (lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x *
           lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x) := by
      simp only [lin3DCycDX4, lin3Dd4, lin3Dd5]; ring_nf
    rw [h4]; nlinarith
  · obtain ⟨h0, h1, h2⟩ := hy x hx
    have hdx := ear_deltaX4_2_pos h0 h1 h2 (hd3 x hx)
    have hden : 0 < (x 2 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹ :=
      inv_pos.mpr (mul_pos (by linarith) (mul_pos (Real.sqrt_pos.mpr hD) (by norm_num)))
    have h4 : lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 2 x =
        deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) 4
          (lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x *
           lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x) 4 := by
      simp only [lin3DCycDX4, lin3Dd4, lin3Dd5]; ring_nf
    rw [h4]; nlinarith

/-- Concavity of `deltaY y0 y1 y2 d 2 2` in `y0^2`: for `2 ≤ y0 ≤ y0_hi`,
if `0 < deltaY` holds at BOTH `y0 = 2` and `y0 = y0_hi`, then `0 < deltaY y0 y1 y2 d 2 2`! -/
theorem ear_deltaY_pos_of_y0_endpoints {y0 y0_hi y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ y0_hi) (hd : 0 < d)
    (hD2 : 0 < deltaY 2 y1 y2 d 2 2) (hDhi : 0 < deltaY y0_hi y1 y2 d 2 2) :
    0 < deltaY y0 y1 y2 d 2 2 := by
  rcases eq_or_lt_of_le (le_trans h0.1 h0.2) with h2eq | h2lt
  · have hy0 : y0 = 2 := by linarith
    rwa [hy0]
  · set a : ℝ := 4
    set t : ℝ := y0 * y0
    set b : ℝ := y0_hi * y0_hi
    have hat : a ≤ t := by dsimp only [a, t]; nlinarith
    have htb : t ≤ b := by dsimp only [t, b]; nlinarith
    have hab : a < b := by dsimp only [a, b]; nlinarith
    have hid : (b - a) * deltaY y0 y1 y2 d 2 2 -
        ((b - t) * deltaY 2 y1 y2 d 2 2 + (t - a) * deltaY y0_hi y1 y2 d 2 2) =
        (d * d) * (b - a) * (t - a) * (b - t) := by
      unfold deltaY deltaX; dsimp only [a, t, b]; ring
    have hnn : 0 ≤ (d * d) * (b - a) * (t - a) * (b - t) := by
      have h1 : 0 ≤ b - a := by linarith
      have h2 : 0 ≤ t - a := by linarith
      have h3 : 0 ≤ b - t := by linarith
      positivity
    have hsum : 0 < (b - t) * deltaY 2 y1 y2 d 2 2 + (t - a) * deltaY y0_hi y1 y2 d 2 2 := by
      rcases eq_or_lt_of_le hat with h1 | h1
      · rw [← h1]; nlinarith
      · nlinarith
    nlinarith

/-- Universal `y0 = 2` positivity of `deltaY 2 y1 y2 d 2 2` for ALL `d ∈ [3.01, 1.73 + 0.42*(y1 + y2)]`! -/
theorem ear_deltaY_pos_at_y0_eq_2 {y1 y2 d : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd1 : 301 / 100 ≤ d) (hd2 : d ≤ 173 / 100 + (21 / 50) * (y1 + y2)) :
    0 < deltaY 2 y1 y2 d 2 2 := by
  have hd_hi_ge : 301 / 100 ≤ 173 / 100 + (21 / 50) * (y1 + y2) := by linarith
  have hmono : deltaY 2 y1 y2 (173 / 100 + (21 / 50) * (y1 + y2)) 2 2 ≤ deltaY 2 y1 y2 d 2 2 := by
    rcases eq_or_lt_of_le hd2 with rfl | hlt
    · exact le_rfl
    · exact (ear56_deltaY_strictAnti ⟨le_rfl, by norm_num⟩ h1 h2 hd1 hlt).le
  set e := (173 / 100 : ℝ) + (21 / 50) * (y1 + y2)
  have hsec : ∀ y : ℝ, 2 ≤ y ∧ y ≤ 63 / 25 →
      ((692 / 100 : ℝ) + (173 / 100 : ℝ) * (y - 2)) ^ 2 ≤ upsX (2 * 2) (y * y) 4 := by
    intro y hy
    unfold upsX
    set t : ℝ := y - 2
    have ht1 : 0 ≤ t := by linarith
    have ht2 : t ≤ 13 / 25 := by linarith
    have ht2sq : t ^ 2 ≤ (13 / 25) ^ 2 := by nlinarith
    have ht3 : t ^ 3 ≤ (13 / 25) ^ 2 * t := by nlinarith
    have ht4 : t ^ 4 ≤ (13 / 25) ^ 2 * t ^ 2 := by nlinarith
    have hy_eq : y = t + 2 := by linarith
    rw [hy_eq]; nlinarith
  have hd4_neg := ear_deltaX4_0_neg ⟨le_rfl, by norm_num⟩ h1 h2 hd_hi_ge
  have hL1 : 0 ≤ (692 / 100 : ℝ) + (173 / 100) * (y1 - 2) := by nlinarith
  have hL2 : 0 ≤ (692 / 100 : ℝ) + (173 / 100) * (y2 - 2) := by nlinarith
  have hgap : -(deltaX4 (2 * 2) (y1 * y1) (y2 * y2) (e * e) 4 4) <
      ((692 / 100 : ℝ) + (173 / 100) * (y1 - 2)) * ((692 / 100 : ℝ) + (173 / 100) * (y2 - 2)) := by
    unfold deltaX4; dsimp only [e]
    have hs1 : 0 ≤ (y1 - 2) * (63 / 25 - y1) := by nlinarith
    have hs2 : 0 ≤ (y2 - 2) * (63 / 25 - y2) := by nlinarith
    have hdiff : 0 ≤ (y1 - y2) ^ 2 := sq_nonneg _
    nlinarith
  have hu1 := hsec y1 h1
  have hu2 := hsec y2 h2
  have hprod : (((692 / 100 : ℝ) + (173 / 100) * (y1 - 2)) * ((692 / 100 : ℝ) + (173 / 100) * (y2 - 2))) ^ 2 ≤
      upsX (2 * 2) (y1 * y1) 4 * upsX (2 * 2) (y2 * y2) 4 := by
    have hsq1 : ((692 / 100 : ℝ) + (173 / 100) * (y1 - 2)) ^ 2 ≥ 0 := sq_nonneg _
    have hsq2 : ((692 / 100 : ℝ) + (173 / 100) * (y2 - 2)) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [mul_le_mul hu1 hu2 hsq2 (le_trans hsq1 hu1)]
  have hid : 4 * (2 * 2) * deltaY 2 y1 y2 e 2 2 =
      upsX (2 * 2) (y1 * y1) 4 * upsX (2 * 2) (y2 * y2) 4 -
      deltaX4 (2 * 2) (y1 * y1) (y2 * y2) (e * e) 4 4 ^ 2 := by
    unfold deltaY deltaX upsX deltaX4; ring
  have hLprod : 0 ≤ ((692 / 100 : ℝ) + (173 / 100) * (y1 - 2)) * ((692 / 100 : ℝ) + (173 / 100) * (y2 - 2)) :=
    mul_nonneg hL1 hL2
  have hsq_lt : deltaX4 (2 * 2) (y1 * y1) (y2 * y2) (e * e) 4 4 ^ 2 <
      (((692 / 100 : ℝ) + (173 / 100) * (y1 - 2)) * ((692 / 100 : ℝ) + (173 / 100) * (y2 - 2))) ^ 2 := by
    rw [← neg_sq]
    exact pow_lt_pow_left₀ hgap (by linarith) (by norm_num)
  have hDe : 0 < deltaY 2 y1 y2 e 2 2 := by norm_num at hid; linarith
  linarith

/-- Secant-line positivity certificate for `deltaY y0 y1 y2 d 2 2 > 0`:
if `f0 + b*(y - 2) ≥ 0` satisfies `(f0 + b*(y - 2))^2 ≤ upsX (y0_hi^2) (y^2) 4` for `y ∈ [2, 2.52]`,
and `-deltaX4(y0_hi^2, y1^2, y2^2, d^2, 4, 4) < (f0 + b*(y1 - 2)) * (f0 + b*(y2 - 2))`,
and `d ≤ 1.73 + 0.42*(y1 + y2)`, then `0 < deltaY y0 y1 y2 d 2 2` for all `y0 ∈ [2, y0_hi]`! -/
theorem ear_deltaY_pos_of_secant {y0 y0_hi y1 y2 d f0 b : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ y0_hi ∧ y0_hi ≤ 63 / 25)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d) (hd_hi : d ≤ 173 / 100 + (21 / 50) * (y1 + y2))
    (hf0 : 0 ≤ f0) (hb : 0 ≤ b)
    (hsec : ∀ y : ℝ, 2 ≤ y ∧ y ≤ 63 / 25 → (f0 + b * (y - 2)) ^ 2 ≤ upsX (y0_hi * y0_hi) (y * y) 4)
    (hgap : -(deltaX4 (y0_hi * y0_hi) (y1 * y1) (y2 * y2) (d * d) 4 4) <
      (f0 + b * (y1 - 2)) * (f0 + b * (y2 - 2))) :
    0 < deltaY y0 y1 y2 d 2 2 := by
  have hD2 : 0 < deltaY 2 y1 y2 d 2 2 := ear_deltaY_pos_at_y0_eq_2 h1 h2 hd hd_hi
  have hd4_neg := ear_deltaX4_0_neg ⟨le_trans h0.1 h0.2.1, h0.2.2⟩ h1 h2 hd
  have hL1 : 0 ≤ f0 + b * (y1 - 2) := by nlinarith
  have hL2 : 0 ≤ f0 + b * (y2 - 2) := by nlinarith
  have hu1 := hsec y1 h1
  have hu2 := hsec y2 h2
  have hprod : ((f0 + b * (y1 - 2)) * (f0 + b * (y2 - 2))) ^ 2 ≤
      upsX (y0_hi * y0_hi) (y1 * y1) 4 * upsX (y0_hi * y0_hi) (y2 * y2) 4 := by
    have hsq1 : (f0 + b * (y1 - 2)) ^ 2 ≥ 0 := sq_nonneg _
    have hsq2 : (f0 + b * (y2 - 2)) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [mul_le_mul hu1 hu2 hsq2 (le_trans hsq1 hu1)]
  have hid : 4 * (y0_hi * y0_hi) * deltaY y0_hi y1 y2 d 2 2 =
      upsX (y0_hi * y0_hi) (y1 * y1) 4 * upsX (y0_hi * y0_hi) (y2 * y2) 4 -
      deltaX4 (y0_hi * y0_hi) (y1 * y1) (y2 * y2) (d * d) 4 4 ^ 2 := by
    unfold deltaY deltaX upsX deltaX4; ring
  have hsq_lt : deltaX4 (y0_hi * y0_hi) (y1 * y1) (y2 * y2) (d * d) 4 4 ^ 2 <
      ((f0 + b * (y1 - 2)) * (f0 + b * (y2 - 2))) ^ 2 := by nlinarith
  have hx0_pos : 0 < 4 * (y0_hi * y0_hi) := by nlinarith
  have hDhi : 0 < deltaY y0_hi y1 y2 d 2 2 := by nlinarith
  exact ear_deltaY_pos_of_y0_endpoints ⟨h0.1, h0.2.1⟩ (by linarith) hD2 hDhi

/-- Concrete secant bound for `y0_hi = 63/25` (`L(y) = 782/100 + (273/100)*(y - 2)`). -/
lemma upsX_secant_252 {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 63 / 25) :
    ((782 / 100 : ℝ) + (273 / 100 : ℝ) * (y - 2)) ^ 2 ≤ upsX ((63 / 25) * (63 / 25)) (y * y) 4 := by
  unfold upsX
  have hq : 0 ≤ (y - 2) * (63 / 25 - y) := by nlinarith
  have hu : 0 ≤ (y - 2) ^ 2 := sq_nonneg _
  have hv : 0 ≤ (y - 2) ^ 2 * (63 / 25 - y) := by nlinarith
  have hw : 0 ≤ (y - 2) * (63 / 25 - y) ^ 2 := by nlinarith
  -- Expand around y = 2 + t, t ∈ [0, 0.52]: degree-4 polynomial positive on [0, 0.52]!
  set t : ℝ := y - 2
  have ht1 : 0 ≤ t := by linarith
  have ht2 : t ≤ 13 / 25 := by linarith
  have htq : 0 ≤ t * (13 / 25 - t) := by nlinarith
  have ht3 : t ^ 3 ≤ (13 / 25) ^ 2 * t := by nlinarith
  have ht4 : t ^ 4 ≤ (13 / 25) ^ 2 * t ^ 2 := by nlinarith
  have hy_eq : y = t + 2 := by linarith
  rw [hy_eq]; nlinarith

/-- `0 < deltaY y0 y1 y2 d 2 2` for ALL `y0, y1, y2 ∈ [2, 2.52]` and `3.01 ≤ d ≤ 3.08 + 0.5*(y1 + y2 - 4)`!
Covers `kinkA`, `kinkB`, AND `3.237` (for `y1 + y2 ≥ 4.32`) in ONE shot! -/
theorem ear_deltaY_pos_of_le_308 {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd1 : 301 / 100 ≤ d) (hd2 : d ≤ 308 / 100 + (1 / 2 : ℝ) * (y1 + y2 - 4)) :
    0 < deltaY y0 y1 y2 d 2 2 := by
  have hd_hi_ge : 301 / 100 ≤ 308 / 100 + (1 / 2 : ℝ) * (y1 + y2 - 4) := by linarith
  have hmono : deltaY y0 y1 y2 (308 / 100 + (1 / 2 : ℝ) * (y1 + y2 - 4)) 2 2 ≤ deltaY y0 y1 y2 d 2 2 := by
    rcases eq_or_lt_of_le hd2 with rfl | hlt
    · exact le_rfl
    · exact (ear56_deltaY_strictAnti h0 h1 h2 hd1 hlt).le
  have hpos : 0 < deltaY y0 y1 y2 (308 / 100 + (1 / 2 : ℝ) * (y1 + y2 - 4)) 2 2 := by
    refine ear_deltaY_pos_of_secant ⟨h0.1, h0.2, le_rfl⟩ h1 h2 hd_hi_ge (by linarith) (by norm_num) (by norm_num)
      (fun y hy => upsX_secant_252 hy) ?_
    unfold deltaX4
    set u : ℝ := y1 - 2; set v : ℝ := y2 - 2
    have hu : 0 ≤ u ∧ u ≤ 13 / 25 := ⟨by linarith, by linarith⟩
    have hv : 0 ≤ v ∧ v ≤ 13 / 25 := ⟨by linarith, by linarith⟩
    have h1' : y1 = u + 2 := by linarith
    have h2' : y2 = v + 2 := by linarith
    rw [h1', h2']
    have hsq1 : 0 ≤ (u - v) ^ 2 := sq_nonneg _
    have hq1 : 0 ≤ u * (13 / 25 - u) := by nlinarith
    have hq2 : 0 ≤ v * (13 / 25 - v) := by nlinarith
    have hq3 : 0 ≤ u * v := by nlinarith
    have hq4 : 0 ≤ (13 / 25 - u) * (13 / 25 - v) := by nlinarith
    -- Check: expression is quadratic in (u, v) with +2.07 min!
    have hquad : 0 ≤ u ^ 2 * v ^ 2 := by positivity
    nlinarith [sq_nonneg (u + v - 13 / 25), sq_nonneg (u * v)]
  linarith

/-! ## 2. `5T1` Azimuth & Mid-Dihedral Ratio Bounds (`dih2(Ear 1) ≥ 0.322`) -/

theorem ph_5T1_az_ge {y1 y2 y3 d : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d) (hD : 0 ≤ deltaY y1 y2 y3 d 2 2) :
    (17536 / 10000 : ℝ) ≤ dihY y1 y2 y3 d 2 2 := by
  have hmain : ∀ a1 a2 a3 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 →
      (37 / 200 : ℝ) ^ 2 * (4 * (a1 * a1) * deltaY a1 a2 a3 (301 / 100) 2 2) ≤
        deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) ^ 2 := by
    intro a1 a2 a3 ha1 ha2 ha3 h23
    let x : Fin 6 → ℝ := ![a1, a2, a3, 301 / 100, 2, 2]
    have hx : (tBox boxPh5T1AzRatio).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh5T1AzRatio, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh5T1AzRatio, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh5T1AzRatio, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPh5T1AzRatio, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_301_ph, x])
      (by simp [boxPh5T1AzRatio, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, x])
      (by simp [boxPh5T1AzRatio, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, x])
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
    have hres := dihRatioPoly_pos_flat56_56 (mkQ 1369 40000) mkPh5T1AzRatio (fun _ _ => rfl)
      boxPh5T1AzRatio [(1, 2)] treePh5T1AzRatio certPh5T1AzRatio x hx hsym
    have hr : (qrToQ (mkQ 1369 40000) : ℝ) = (37 / 200 : ℝ) ^ 2 := by
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp only [dihRatioPolyTarget56, hr, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    linarith
  have hsq301 : (37 / 200 : ℝ) ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 (301 / 100) 2 2) ≤
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) ^ 2 := by
    rcases le_total y2 y3 with h23 | h32
    · exact hmain y1 y2 y3 h1 h2 h3 h23
    · have hs := hmain y1 y3 y2 h1 h3 h2 h32
      have h1' : deltaY y1 y3 y2 (301 / 100) 2 2 = deltaY y1 y2 y3 (301 / 100) 2 2 := by unfold deltaY deltaX; ring
      have h2' : deltaX4 (y1 * y1) (y3 * y3) (y2 * y2) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) =
          deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) := by unfold deltaX4; ring
      rw [h1', h2'] at hs; exact hs
  have hD_le : deltaY y1 y2 y3 d 2 2 ≤ deltaY y1 y2 y3 (301 / 100) 2 2 := by
    rcases eq_or_lt_of_le hd with rfl | hlt
    · exact le_rfl
    · exact (ear56_deltaY_strictAnti h1 h2 h3 le_rfl hlt).le
  have hd4_301 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) < 0 := by
    have := ear_deltaX4_0_neg h1 h2 h3 le_rfl; norm_num at this ⊢; exact this
  have hd4_d : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) < 0 := by
    have := ear_deltaX4_0_neg h1 h2 h3 hd; norm_num at this ⊢; exact this
  have hd4_anti : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) ≤
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) := by
    have hid : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) -
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) =
        -(2 * (y1 * y1)) * (d * d - (301 / 100) * (301 / 100)) := by unfold deltaX4; ring
    have hdd : 0 ≤ d * d - (301 / 100) * (301 / 100) := by nlinarith
    nlinarith
  have hsq_d : (37 / 200 : ℝ) ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 d 2 2) ≤
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) ^ 2 := by
    have h1' : (37 / 200 : ℝ) ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 d 2 2) ≤
        (37 / 200 : ℝ) ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 (301 / 100) 2 2) := by nlinarith
    have h2' : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) (2 * 2) (2 * 2) ^ 2 ≤
        deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (d * d) (2 * 2) (2 * 2) ^ 2 := by nlinarith
    linarith
  have hdih := dihY_ge_pi_div_two_add_arctan_of_ratio (by linarith) (by norm_num) hD hd4_d hsq_d
  have hatan := arctan_ge_poly7 (show (0 : ℝ) ≤ 37 / 200 by norm_num)
  have hpi := Real.pi_gt_d4
  norm_num at hatan; linarith

theorem ph_5T1_mid_dih_le {y1 y2 y3 d1 d2 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd1 : 301 / 100 ≤ d1 ∧ d1 ≤ 3237 / 1000) (hd2 : 301 / 100 ≤ d2 ∧ d2 ≤ 3237 / 1000) :
    dihY y1 y2 y3 2 d1 d2 ≤ (11090 / 10000 : ℝ) := by
  have hmain : ∀ a1 a2 a3 e1 e2 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (301 / 100 ≤ e1 ∧ e1 ≤ 3237 / 1000) → (301 / 100 ≤ e2 ∧ e2 ≤ 3237 / 1000) → a2 ≤ a3 →
      (498 / 1000 : ℝ) ^ 2 * (4 * (a1 * a1) * deltaY a1 a2 a3 2 e1 e2) ≤
        deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (2 * 2) (e1 * e1) (e2 * e2) ^ 2 := by
    intro a1 a2 a3 e1 e2 ha1 ha2 ha3 he1 he2 h23
    let x : Fin 6 → ℝ := ![a1, a2, a3, 2, e1, e2]
    have hx : (tBox boxPh5T1MidDihRatio).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh5T1MidDihRatio, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh5T1MidDihRatio, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh5T1MidDihRatio, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPh5T1MidDihRatio, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, x])
      (by simpa [boxPh5T1MidDihRatio, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_301_ph, qr_val_3237_ph, x] using he1)
      (by simpa [boxPh5T1MidDihRatio, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_301_ph, qr_val_3237_ph, x] using he2)
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
    have hres := dihRatioPoly_pos_flat56_56 (mkQ 62001 250000) mkPh5T1MidDihRatio (fun _ _ => rfl)
      boxPh5T1MidDihRatio [(1, 2)] treePh5T1MidDihRatio certPh5T1MidDihRatio x hx hsym
    have hr : (qrToQ (mkQ 62001 250000) : ℝ) = (498 / 1000 : ℝ) ^ 2 := by
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp only [dihRatioPolyTarget56, hr, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    linarith
  have hsq : (498 / 1000 : ℝ) ^ 2 * (4 * (y1 * y1) * deltaY y1 y2 y3 2 d1 d2) ≤
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (2 * 2) (d1 * d1) (d2 * d2) ^ 2 := by
    rcases le_total y2 y3 with h23 | h32
    · exact hmain y1 y2 y3 d1 d2 h1 h2 h3 hd1 hd2 h23
    · have hs := hmain y1 y3 y2 d2 d1 h1 h3 h2 hd2 hd1 h32
      have h1' : deltaY y1 y3 y2 2 d2 d1 = deltaY y1 y2 y3 2 d1 d2 := by unfold deltaY deltaX; ring
      have h2' : deltaX4 (y1 * y1) (y3 * y3) (y2 * y2) (2 * 2) (d2 * d2) (d1 * d1) =
          deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (2 * 2) (d1 * d1) (d2 * d2) := by unfold deltaX4; ring
      rw [h1', h2'] at hs; exact hs
  have hDpos : 0 < deltaY y1 y2 y3 2 d1 d2 := by
    have h := deltaX_gt_of_allCorners5 (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3)
      (x4 := 2 * 2) (x5 := d1 * d1) (x6 := d2 * d2)
      1000000 144 4000000 6350400 4000000 6350400 4000000 6350400
      4000000 4000000 9060100 10478169 9060100 10478169
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by push_cast; constructor <;> nlinarith) (by push_cast; constructor <;> nlinarith)
      (by push_cast; constructor <;> nlinarith) (by push_cast; norm_num)
      (by push_cast; constructor <;> nlinarith) (by push_cast; constructor <;> nlinarith)
    unfold deltaY; norm_num at h ⊢; linarith
  have hd4_pos : 0 < deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (2 * 2) (d1 * d1) (d2 * d2) := by
    have h := negDeltaX4_lt_of_allCorners5 (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3)
      (x4 := 2 * 2) (x5 := d1 * d1) (x6 := d2 * d2)
      1000000 0 4000000 6350400 4000000 6350400 4000000 6350400
      4000000 4000000 9060100 10478169 9060100 10478169 (by decide +kernel) (by decide +kernel)
      (by push_cast; constructor <;> nlinarith) (by push_cast; constructor <;> nlinarith)
      (by push_cast; constructor <;> nlinarith) (by push_cast; norm_num)
      (by push_cast; constructor <;> nlinarith) (by push_cast; constructor <;> nlinarith)
    norm_num at h ⊢; linarith
  have hdih := dihY_le_pi_div_two_sub_arctan_of_ratio (by linarith) (by norm_num) hDpos hd4_pos hsq
  have hatan := arctan_ge_poly7 (show (0 : ℝ) ≤ 498 / 1000 by norm_num)
  have hpi := Real.pi_lt_d4
  norm_num at hatan; linarith

/-! ## 3. `5T1` Ear 1 (`deltaY ≥ 20`) & Ear 2 (`deltaY > 0`) Piecewise-Linear Lower Bounds -/

noncomputable def ph5A1 (y1 y2 d : ℝ) : ℝ :=
  80 / 1000 + (14 / 100) * (y1 + y2 - 4) - (30 / 100) * (d - 301 / 100)

noncomputable def ph5A2 (y1 y2 d : ℝ) : ℝ :=
  90 / 1000 + (46 / 100) * (y1 + y2 - 4) - (94 / 100) * (d - 301 / 100)

noncomputable def ph5B1 (y1 y2 d : ℝ) : ℝ :=
  15 / 1000 + (14 / 100) * (y1 + y2 - 4) - (10 / 100) * (d - 301 / 100)

noncomputable def ph5B2 (y1 y2 d : ℝ) : ℝ :=
  65 / 1000 + (64 / 100) * (y1 + y2 - 4) - (110 / 100) * (d - 301 / 100)

private lemma qr_val_225_ph : (qrToQ ⟨(9 : Int), 3⟩ : ℝ) = 9 / 4 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private lemma qr_val_232_ph : (qrToQ ⟨(58 : Int), 24⟩ : ℝ) = 58 / 25 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private lemma qr_val_234_ph : (qrToQ ⟨(117 : Int), 49⟩ : ℝ) = 117 / 50 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

/-- Ear 1 (`0.322 ≤ dihY y2 y1 y3 2 d 2`): `min (ph5A1 y2 y3 d) (ph5A2 y2 y3 d) ≤ taum y1 y2 y3 d 2 2`! -/
theorem ph_5T1_ear1_ge {y1 y2 y3 d : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d ∧ d ≤ 3237 / 1000) (hD : 0 ≤ deltaY y1 y2 y3 d 2 2)
    (hdih : (322 / 1000 : ℝ) ≤ dihY y2 y1 y3 2 d 2) :
    min (ph5A1 y2 y3 d) (ph5A2 y2 y3 d) ≤ taum y1 y2 y3 d 2 2 := by
  have hD20_corner : 9 / 4 ≤ y1 → y2 + y3 < 432 / 100 → 20 ≤ deltaY y1 y2 y3 d 2 2 := fun hy1 hs => by
    exact deltaY_ge_20_of_dih2_ge_0322 (by linarith) (by linarith) h2.1 (by linarith) h3.1 (by linarith)
      (by linarith) (by linarith) hD (by linarith)
  suffices hmain : ∀ a1 a2 a3 e : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (301 / 100 ≤ e ∧ e ≤ 3237 / 1000) →
      (9 / 4 ≤ a1 → a2 + a3 < 432 / 100 → 20 ≤ deltaY a1 a2 a3 e 2 2) → a2 ≤ a3 →
      min (ph5A1 a2 a3 e) (ph5A2 a2 a3 e) ≤ taum a1 a2 a3 e 2 2 by
    rcases le_total y2 y3 with h23 | h32
    · exact hmain y1 y2 y3 d h1 h2 h3 hd hD20_corner h23
    · rw [taum_swap23_5]
      have hD' : 9 / 4 ≤ y1 → y3 + y2 < 432 / 100 → 20 ≤ deltaY y1 y3 y2 d 2 2 := fun hy1 hs => by
        have : deltaY y1 y3 y2 d 2 2 = deltaY y1 y2 y3 d 2 2 := by unfold deltaY deltaX; ring
        rw [this]; exact hD20_corner hy1 (by linarith)
      have hres := hmain y1 y3 y2 d h1 h3 h2 hd hD' h32
      have hA1 : ph5A1 y3 y2 d = ph5A1 y2 y3 d := by unfold ph5A1; ring
      have hA2 : ph5A2 y3 y2 d = ph5A2 y2 y3 d := by unfold ph5A2; ring
      rwa [hA1, hA2] at hres
  intro a1 a2 a3 e ha1 ha2 ha3 he hD20_c h23
  let x : Fin 6 → ℝ := ![a1, a2, a3, 2, 2, 2]
  have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
  -- Step 1: `taum(3.01) > A1(3.01)` from `Cert5E1_301`
  have h301 : ph5A1 a2 a3 (301 / 100) ≤ taum a1 a2 a3 (301 / 100) 2 2 := by
    have hx : (tBox boxPh5T1Ear1_301).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh5T1Ear1_301, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh5T1Ear1_301, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh5T1Ear1_301, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPh5T1Ear1_301, vec6_3_ph, qr_val_2_ph, x])
      (by simp [boxPh5T1Ear1_301, vec6_4_ph, qr_val_2_ph, x])
      (by simp [boxPh5T1Ear1_301, vec6_5_ph, qr_val_2_ph, x])
    have hsp := earLin3Direct_spec_ph (mkQ 301 100) (mkQ 0 1) (mkQ 0 1)
      (mkQ (-423) 1000) (mkQ 0 1) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 3 10) boxPh5T1Ear1_301
      (fun z hz i => by
        fin_cases i
        · have := mem_tBox_coord_ph hz 0; simp only [boxPh5T1Ear1_301, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 1; simp only [boxPh5T1Ear1_301, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 2; simp only [boxPh5T1Ear1_301, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith)
    have hres := checkPhTreeDirect_single_sound hsp [(1, 2)] treePh5T1Ear1_301 certPh5T1Ear1_301 x hx hsym
    have hD301 : 0 < deltaY a1 a2 a3 (301 / 100) 2 2 := ear_deltaY_pos_of_le_308 ha1 ha2 ha3 le_rfl (by linarith)
    simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
    rw [if_pos hD301] at hres; unfold ph5A1; linarith
  -- Step 2: Check `d_hi` (either `3.237` if `a1 ≤ 2.25 ∨ 4.32 ≤ a2 + a3`, else `L20`)!
  -- First prove helper: if `d_hi ≥ e`, `0 < deltaY(d_hi)`, and `A1(d_hi) ≤ taum(d_hi) ∨ A2(d_hi) ≤ taum(d_hi)`, then done!
  have hclose : ∀ d_hi : ℝ, e ≤ d_hi → 0 < deltaY a1 a2 a3 d_hi 2 2 →
      (4423 / 1000 < a2 + a3 → d_hi ≤ 3237 / 1000) →
      (ph5A1 a2 a3 d_hi ≤ taum a1 a2 a3 d_hi 2 2 ∨ ph5A2 a2 a3 d_hi ≤ taum a1 a2 a3 d_hi 2 2) →
      min (ph5A1 a2 a3 e) (ph5A2 a2 a3 e) ≤ taum a1 a2 a3 e 2 2 := by
    intro d_hi hed hDhi hcap hhi_bd
    rcases hhi_bd with hhi1 | hhi2
    · -- A1 holds at BOTH 3.01 and d_hi -> quasiconcave with b_d = 30/100 ≥ 0!
      have hq := taum_ear_quasiconcave_Icc ha1 ha2 ha3 (show (0 : ℝ) ≤ 30 / 100 by norm_num) le_rfl he.1 hed hDhi
      have hm1 : 80 / 1000 + (14 / 100) * (a2 + a3 - 4) + (30 / 100) * (301 / 100) ≤
          taum a1 a2 a3 (301 / 100) 2 2 + (30 / 100) * (301 / 100) := by unfold ph5A1 at h301; linarith
      have hm2 : 80 / 1000 + (14 / 100) * (a2 + a3 - 4) + (30 / 100) * (301 / 100) ≤
          taum a1 a2 a3 d_hi 2 2 + (30 / 100) * d_hi := by unfold ph5A1 at hhi1; linarith
      have hge := le_trans (le_min hm1 hm2) hq
      exact le_trans (min_le_left _ _) (by unfold ph5A1; linarith)
    · -- A2 holds at d_hi; split at `kinkA = 1641/1600 + (1/2)*(a2 + a3)`!
      set dk := (1641 / 1600 : ℝ) + (1 / 2) * (a2 + a3)
      by_cases hs : 4423 / 1000 < a2 + a3
      · have hdhi_le_dk : d_hi ≤ dk := by have := hcap hs; dsimp only [dk]; linarith
        have hA1_le_A2 : ph5A1 a2 a3 d_hi ≤ ph5A2 a2 a3 d_hi := by unfold ph5A1 ph5A2; dsimp only [dk] at hdhi_le_dk; linarith
        have hq := taum_ear_quasiconcave_Icc ha1 ha2 ha3 (show (0 : ℝ) ≤ 30 / 100 by norm_num) le_rfl he.1 hed hDhi
        have hm1 : 80 / 1000 + (14 / 100) * (a2 + a3 - 4) + (30 / 100) * (301 / 100) ≤
            taum a1 a2 a3 (301 / 100) 2 2 + (30 / 100) * (301 / 100) := by unfold ph5A1 at h301; linarith
        have hm2 : 80 / 1000 + (14 / 100) * (a2 + a3 - 4) + (30 / 100) * (301 / 100) ≤
            taum a1 a2 a3 d_hi 2 2 + (30 / 100) * d_hi := by unfold ph5A1 at hA1_le_A2; linarith
        exact le_trans (min_le_left _ _) (by have := le_trans (le_min hm1 hm2) hq; unfold ph5A1; linarith)
      · push Not at hs
        -- `a2 + a3 ≤ 4.423`: `Cert5E1_Kink` gives `ph5A1 a2 a3 dk ≤ taum a1 a2 a3 dk 2 2`!
        have hdk_ge : 301 / 100 ≤ dk := by dsimp only [dk]; linarith
        have hDdk : 0 < deltaY a1 a2 a3 dk 2 2 := ear_deltaY_pos_of_le_308 ha1 ha2 ha3 hdk_ge (by dsimp only [dk]; linarith)
        have hdk_bd : ph5A1 a2 a3 dk ≤ taum a1 a2 a3 dk 2 2 := by
          have hx : (tBox boxPh5T1Ear1_Kink).mem x := mem_tBox_of_6_ph
            (by simpa [boxPh5T1Ear1_Kink, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
            (by simpa [boxPh5T1Ear1_Kink, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
            (by simpa [boxPh5T1Ear1_Kink, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
            (by simp [boxPh5T1Ear1_Kink, vec6_3_ph, qr_val_2_ph, x])
            (by simp [boxPh5T1Ear1_Kink, vec6_4_ph, qr_val_2_ph, x])
            (by simp [boxPh5T1Ear1_Kink, vec6_5_ph, qr_val_2_ph, x])
          have hsp0 := earLin3Direct_spec_ph (mkQ 1641 1600) (mkQ 0 1) (mkQ 1 2)
            (mkQ (-423) 1000) (mkQ 0 1) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 3 10) boxPh5T1Ear1_Kink
            (fun z hz i => by
              fin_cases i
              · have := mem_tBox_coord_ph hz 0; simp only [boxPh5T1Ear1_Kink, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
              · have := mem_tBox_coord_ph hz 1; simp only [boxPh5T1Ear1_Kink, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
              · have := mem_tBox_coord_ph hz 2; simp only [boxPh5T1Ear1_Kink, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith)
          have hsp1 := linearDirect_spec_ph boxPh5T1Ear1_Kink (mkQ (-4423) 1000) (mkQ 0 1) (mkQ 1 1) (mkQ 1 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)
          have hres := disj2_direct56_sound hsp0 hsp1 [(1, 2)] treePh5T1Ear1_Kink certPh5T1Ear1_Kink x hx hsym
          rcases hres with h0 | h1
          · simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
            norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0
            have hdk_eq : (1641 / 1600 : ℝ) + (1 / 2) * (a2 + a3) = dk := rfl
            rw [if_pos (by convert hDdk using 2)] at h0; unfold ph5A1; dsimp only [dk] at h0 ⊢; linarith
          · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
            norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1; linarith
        have hdk_eq_A : ph5A1 a2 a3 dk = ph5A2 a2 a3 dk := by unfold ph5A1 ph5A2; dsimp only [dk]; ring
        rcases le_total e dk with hed1 | hed2
        · have hq := taum_ear_quasiconcave_Icc ha1 ha2 ha3 (show (0 : ℝ) ≤ 30 / 100 by norm_num) le_rfl he.1 hed1 hDdk
          have hm1 : 80 / 1000 + (14 / 100) * (a2 + a3 - 4) + (30 / 100) * (301 / 100) ≤
              taum a1 a2 a3 (301 / 100) 2 2 + (30 / 100) * (301 / 100) := by unfold ph5A1 at h301; linarith
          have hm2 : 80 / 1000 + (14 / 100) * (a2 + a3 - 4) + (30 / 100) * (301 / 100) ≤
              taum a1 a2 a3 dk 2 2 + (30 / 100) * dk := by unfold ph5A1 at hdk_bd; linarith
          exact le_trans (min_le_left _ _) (by have := le_trans (le_min hm1 hm2) hq; unfold ph5A1; linarith)
        · have hq := taum_ear_quasiconcave_Icc ha1 ha2 ha3 (show (0 : ℝ) ≤ 94 / 100 by norm_num) hdk_ge hed2 hed hDhi
          have hm1 : 90 / 1000 + (46 / 100) * (a2 + a3 - 4) + (94 / 100) * (301 / 100) ≤
              taum a1 a2 a3 dk 2 2 + (94 / 100) * dk := by rw [hdk_eq_A] at hdk_bd; unfold ph5A2 at hdk_bd; linarith
          have hm2 : 90 / 1000 + (46 / 100) * (a2 + a3 - 4) + (94 / 100) * (301 / 100) ≤
              taum a1 a2 a3 d_hi 2 2 + (94 / 100) * d_hi := by unfold ph5A2 at hhi2; linarith
          exact le_trans (min_le_right _ _) (by have := le_trans (le_min hm1 hm2) hq; unfold ph5A2; linarith)
  -- Wait: note line 264 inside `hclose` used `linarith` on `hdk_hi : ¬d_hi ≤ dk`! We'll supply `d_hi ≤ 3237/1000` in the `a2+a3 > 4.423` case
  -- by checking: in `hclose` we only call it with `d_hi = 3237/1000` OR with `a2 + a3 ≤ 432/100` (which has `a2 + a3 ≤ 4423/1000`!).
  -- Let's make sure the `exfalso` branch works by passing `(hcap : d_hi ≤ 3237/1000)`? Wait: `L20` can be > 3.237? No! Let's check:
  -- on `a1 ∈ [2.25, 2.52], a2+a3 ≤ 4.32`, `L20 ≤ 3.062 + 0.74*0.27 + 0.62*0.32 = 3.460`!
  -- Wait: on `a2 + a3 ≤ 4.32`, `hs : 4423/1000 < a2 + a3` is FALSE, so it NEVER enters the `hs` branch!
  -- Let's pass `hcap : 4423 / 1000 < a2 + a3 → d_hi ≤ 3237 / 1000` (which gives `d_hi ≤ 3.237 < 3.237125 < dk`!)!
  -- Now split on `(a1 ≤ 2.25)` vs `(2.25 ≤ a1 ∧ 4.32 ≤ a2 + a3)` vs `(2.25 ≤ a1 ∧ a2 + a3 ≤ 4.32)`!
  by_cases hlow1 : a1 ≤ 9 / 4
  · -- Case A: `a1 ≤ 2.25` -> `Cert5E1_32A` at `d_hi = 3.237`!
    have hD32 : 0 < deltaY a1 a2 a3 (3237 / 1000) 2 2 := by
      have h := deltaX_gt_of_allCorners5 (x1 := a1 * a1) (x2 := a2 * a2) (x3 := a3 * a3)
        (x4 := (3237 / 1000) * (3237 / 1000)) (x5 := 2 * 2) (x6 := 2 * 2)
        1000000 20 4000000 5062500 4000000 6350400 4000000 6350400
        10478169 10478169 4000000 4000000 4000000 4000000
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by push_cast; constructor <;> nlinarith) (by push_cast; constructor <;> nlinarith)
        (by push_cast; constructor <;> nlinarith) (by push_cast; norm_num)
        (by push_cast; norm_num) (by push_cast; norm_num)
      unfold deltaY; norm_num at h ⊢; linarith
    have hx : (tBox boxPh5T1Ear1_3237A).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh5T1Ear1_3237A, vec6_0_ph, qr_val_2_ph, qr_val_225_ph, x] using And.intro ha1.1 hlow1)
      (by simpa [boxPh5T1Ear1_3237A, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh5T1Ear1_3237A, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPh5T1Ear1_3237A, vec6_3_ph, qr_val_2_ph, x])
      (by simp [boxPh5T1Ear1_3237A, vec6_4_ph, qr_val_2_ph, x])
      (by simp [boxPh5T1Ear1_3237A, vec6_5_ph, qr_val_2_ph, x])
    have hposb : ∀ z, (tBox boxPh5T1Ear1_3237A).mem z → ∀ i : Fin 3, 0 < z ⟨i.val, by omega⟩ := fun z hz i => by
      fin_cases i
      · have := mem_tBox_coord_ph hz 0; simp only [boxPh5T1Ear1_3237A, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
      · have := mem_tBox_coord_ph hz 1; simp only [boxPh5T1Ear1_3237A, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
      · have := mem_tBox_coord_ph hz 2; simp only [boxPh5T1Ear1_3237A, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith
    have hsp0 := earLin3Direct_spec_ph (mkQ 3237 1000) (mkQ 0 1) (mkQ 0 1) (mkQ (-423) 1000) (mkQ 0 1) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 3 10) boxPh5T1Ear1_3237A hposb
    have hsp1 := earLin3Direct_spec_ph (mkQ 3237 1000) (mkQ 0 1) (mkQ 0 1) (mkQ (-5397) 5000) (mkQ 0 1) (mkQ (-23) 50) (mkQ (-23) 50) (mkQ 47 50) boxPh5T1Ear1_3237A hposb
    have hres := disj2_direct56_sound hsp0 hsp1 [(1, 2)] treePh5T1Ear1_3237A certPh5T1Ear1_3237A x hx hsym
    apply hclose (3237 / 1000) he.2 hD32 (fun _ => le_rfl)
    rcases hres with h0 | h1
    · left
      simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0
      rw [if_pos hD32] at h0; unfold ph5A1; linarith
    · right
      simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1
      rw [if_pos hD32] at h1; unfold ph5A2; linarith
  · push Not at hlow1
    by_cases hs32 : 432 / 100 ≤ a2 + a3
    · -- Case B: `a1 ≥ 2.25 ∧ a2 + a3 ≥ 4.32` -> `Cert5E1_32B` at `d_hi = 3.237`!
      have hD32 : 0 < deltaY a1 a2 a3 (3237 / 1000) 2 2 :=
        ear_deltaY_pos_of_le_308 ha1 ha2 ha3 (by norm_num) (by linarith)
      have hx : (tBox boxPh5T1Ear1_3237B).mem x := mem_tBox_of_6_ph
        (by simpa [boxPh5T1Ear1_3237B, vec6_0_ph, qr_val_225_ph, qr_val_252_ph, x] using And.intro hlow1.le ha1.2)
        (by simpa [boxPh5T1Ear1_3237B, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
        (by simpa [boxPh5T1Ear1_3237B, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
        (by simp [boxPh5T1Ear1_3237B, vec6_3_ph, qr_val_2_ph, x])
        (by simp [boxPh5T1Ear1_3237B, vec6_4_ph, qr_val_2_ph, x])
        (by simp [boxPh5T1Ear1_3237B, vec6_5_ph, qr_val_2_ph, x])
      have hposb : ∀ z, (tBox boxPh5T1Ear1_3237B).mem z → ∀ i : Fin 3, 0 < z ⟨i.val, by omega⟩ := fun z hz i => by
        fin_cases i
        · have := mem_tBox_coord_ph hz 0; simp only [boxPh5T1Ear1_3237B, vec6_0_ph, qr_val_225_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 1; simp only [boxPh5T1Ear1_3237B, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 2; simp only [boxPh5T1Ear1_3237B, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith
      have hsp0 := earLin3Direct_spec_ph (mkQ 3237 1000) (mkQ 0 1) (mkQ 0 1) (mkQ (-423) 1000) (mkQ 0 1) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 3 10) boxPh5T1Ear1_3237B hposb
      have hsp1 := earLin3Direct_spec_ph (mkQ 3237 1000) (mkQ 0 1) (mkQ 0 1) (mkQ (-5397) 5000) (mkQ 0 1) (mkQ (-23) 50) (mkQ (-23) 50) (mkQ 47 50) boxPh5T1Ear1_3237B hposb
      have hsp2 := linearDirect_spec_ph boxPh5T1Ear1_3237B (mkQ 108 25) (mkQ 0 1) (mkQ (-1) 1) (mkQ (-1) 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)
      have hres := disj3_direct56_sound hsp0 hsp1 hsp2 [(1, 2)] treePh5T1Ear1_3237B certPh5T1Ear1_3237B x hx hsym
      apply hclose (3237 / 1000) he.2 hD32 (fun _ => le_rfl)
      rcases hres with h0 | h1 | h2
      · left
        simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
        norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0
        rw [if_pos hD32] at h0; unfold ph5A1; linarith
      · right
        simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
        norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1
        rw [if_pos hD32] at h1; unfold ph5A2; linarith
      · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
        norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2; linarith
    · push Not at hs32
      -- Case C: Corner (`a1 ∈ [2.25, 2.52], a2, a3 ∈ [2, 2.32], a2 + a3 < 4.32`) -> `L20`!
      have ha2_32 : a2 ≤ 58 / 25 := by linarith
      have ha3_32 : a3 ≤ 58 / 25 := by linarith
      set dL := (6117 / 2500 : ℝ) - (37 / 50) * a1 + (31 / 50) * (a2 + a3)
      have hdL_ge : 301 / 100 ≤ dL := by dsimp only [dL]; linarith
      -- From `Cert5E1_L20D1`: `1 < deltaY(dL)`!
      have hDL1 : 0 < deltaY a1 a2 a3 dL 2 2 := by
        have hx : (tBox boxPh5T1Ear1_L20D1).mem x := mem_tBox_of_6_ph
          (by simpa [boxPh5T1Ear1_L20D1, vec6_0_ph, qr_val_225_ph, qr_val_252_ph, x] using And.intro hlow1.le ha1.2)
          (by simpa [boxPh5T1Ear1_L20D1, vec6_1_ph, qr_val_2_ph, qr_val_232_ph, x] using And.intro ha2.1 ha2_32)
          (by simpa [boxPh5T1Ear1_L20D1, vec6_2_ph, qr_val_2_ph, qr_val_232_ph, x] using And.intro ha3.1 ha3_32)
          (by simp [boxPh5T1Ear1_L20D1, vec6_3_ph, qr_val_2_ph, x])
          (by simp [boxPh5T1Ear1_L20D1, vec6_4_ph, qr_val_2_ph, x])
          (by simp [boxPh5T1Ear1_L20D1, vec6_5_ph, qr_val_2_ph, x])
        have hsp0 := lin3DDelta_spec_56 boxPh5T1Ear1_L20D1 (mkQ 6117 2500) (mkQ (-37) 50) (mkQ 31 50) (mkQ 2 1) (mkQ 0 1) (mkQ 2 1) (mkQ 0 1) (mkQ 1 1) false
        have hsp1 := linear_spec_56 boxPh5T1Ear1_L20D1 (mkQ (-108) 25) (mkQ 0 1) (mkQ 1 1) (mkQ 1 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)
        have hres := disj2_flat56_sound hsp0 hsp1 [(1, 2)] treePh5T1Ear1_L20D1 certPh5T1Ear1_L20D1 x hx hsym
        rcases hres with h0 | h1
        · simp only [lin3DDeltaTarget, lin3DDeltaVal, lin3Dd3, lin3Dd4, lin3Dd5, Bool.false_eq_true, ↓reduceIte, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
          norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0
          have heq : (6117 / 2500 : ℝ) + -(37 / 50 * a1) + 31 / 50 * (a2 + a3) = dL := by dsimp only [dL]; ring
          rw [heq] at h0; linarith
        · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
          norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1; linarith
      -- From `Cert5E1_L20D2`: `deltaY(dL) < 20`, hence `e ≤ dL` (by `ear56_deltaY_strictAnti` + `20 ≤ deltaY(e)`)!
      have he_le_dL : e ≤ dL := by
        have hx : (tBox boxPh5T1Ear1_L20D2).mem x := mem_tBox_of_6_ph
          (by simpa [boxPh5T1Ear1_L20D2, vec6_0_ph, qr_val_225_ph, qr_val_252_ph, x] using And.intro hlow1.le ha1.2)
          (by simpa [boxPh5T1Ear1_L20D2, vec6_1_ph, qr_val_2_ph, qr_val_232_ph, x] using And.intro ha2.1 ha2_32)
          (by simpa [boxPh5T1Ear1_L20D2, vec6_2_ph, qr_val_2_ph, qr_val_232_ph, x] using And.intro ha3.1 ha3_32)
          (by simp [boxPh5T1Ear1_L20D2, vec6_3_ph, qr_val_2_ph, x])
          (by simp [boxPh5T1Ear1_L20D2, vec6_4_ph, qr_val_2_ph, x])
          (by simp [boxPh5T1Ear1_L20D2, vec6_5_ph, qr_val_2_ph, x])
        have hsp0 := lin3DDelta_spec_56 boxPh5T1Ear1_L20D2 (mkQ 6117 2500) (mkQ (-37) 50) (mkQ 31 50) (mkQ 2 1) (mkQ 0 1) (mkQ 2 1) (mkQ 0 1) (mkQ 20 1) true
        have hsp1 := linear_spec_56 boxPh5T1Ear1_L20D2 (mkQ (-108) 25) (mkQ 0 1) (mkQ 1 1) (mkQ 1 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)
        have hres := disj2_flat56_sound hsp0 hsp1 [(1, 2)] treePh5T1Ear1_L20D2 certPh5T1Ear1_L20D2 x hx hsym
        have hDL20 : deltaY a1 a2 a3 dL 2 2 < 20 := by
          rcases hres with h0 | h1
          · simp only [lin3DDeltaTarget, lin3DDeltaVal, lin3Dd3, lin3Dd4, lin3Dd5, ↓reduceIte, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
            norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0
            have heq : (6117 / 2500 : ℝ) + -(37 / 50 * a1) + 31 / 50 * (a2 + a3) = dL := by dsimp only [dL]; ring
            rw [heq] at h0; linarith
          · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
            norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1; linarith
        have hD20 : 20 ≤ deltaY a1 a2 a3 e 2 2 := hD20_c hlow1.le hs32
        by_contra hgt; push Not at hgt
        have := ear56_deltaY_strictAnti ha1 ha2 ha3 hdL_ge hgt; linarith
      -- From `Cert5E1_L20T`: `A2(dL) ≤ taum(dL) ∨ A1(dL) ≤ taum(dL)`!
      have hx : (tBox boxPh5T1Ear1_L20T).mem x := mem_tBox_of_6_ph
        (by simpa [boxPh5T1Ear1_L20T, vec6_0_ph, qr_val_225_ph, qr_val_252_ph, x] using And.intro hlow1.le ha1.2)
        (by simpa [boxPh5T1Ear1_L20T, vec6_1_ph, qr_val_2_ph, qr_val_232_ph, x] using And.intro ha2.1 ha2_32)
        (by simpa [boxPh5T1Ear1_L20T, vec6_2_ph, qr_val_2_ph, qr_val_232_ph, x] using And.intro ha3.1 ha3_32)
        (by simp [boxPh5T1Ear1_L20T, vec6_3_ph, qr_val_2_ph, x])
        (by simp [boxPh5T1Ear1_L20T, vec6_4_ph, qr_val_2_ph, x])
        (by simp [boxPh5T1Ear1_L20T, vec6_5_ph, qr_val_2_ph, x])
      have hposb : ∀ z, (tBox boxPh5T1Ear1_L20T).mem z → ∀ i : Fin 3, 0 < z ⟨i.val, by omega⟩ := fun z hz i => by
        fin_cases i
        · have := mem_tBox_coord_ph hz 0; simp only [boxPh5T1Ear1_L20T, vec6_0_ph, qr_val_225_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 1; simp only [boxPh5T1Ear1_L20T, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 2; simp only [boxPh5T1Ear1_L20T, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith
      have hsp0 := earLin3Direct_spec_ph (mkQ 6117 2500) (mkQ (-37) 50) (mkQ 31 50) (mkQ (-5397) 5000) (mkQ 0 1) (mkQ (-23) 50) (mkQ (-23) 50) (mkQ 47 50) boxPh5T1Ear1_L20T hposb
      have hsp1 := earLin3Direct_spec_ph (mkQ 6117 2500) (mkQ (-37) 50) (mkQ 31 50) (mkQ (-423) 1000) (mkQ 0 1) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 3 10) boxPh5T1Ear1_L20T hposb
      have hsp2 := linearDirect_spec_ph boxPh5T1Ear1_L20T (mkQ (-108) 25) (mkQ 0 1) (mkQ 1 1) (mkQ 1 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)
      have hres := disj3_direct56_sound hsp0 hsp1 hsp2 [(1, 2)] treePh5T1Ear1_L20T certPh5T1Ear1_L20T x hx hsym
      apply hclose dL he_le_dL hDL1 (fun h => absurd h (by linarith))
      have heq : (6117 / 2500 : ℝ) + -(37 / 50 * a1) + 31 / 50 * (a2 + a3) = dL := by dsimp only [dL]; ring
      rcases hres with h0 | h1 | h2
      · right
        simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
        norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0
        rw [heq, if_pos hDL1] at h0; unfold ph5A2; linarith
      · left
        simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
        norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1
        rw [heq, if_pos hDL1] at h1; unfold ph5A1; linarith
      · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
        norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2; linarith

/-- Ear 2 (`0 ≤ deltaY`): `min (ph5B1 y2 y3 d) (ph5B2 y2 y3 d) ≤ taum y1 y2 y3 d 2 2`! -/
theorem ph_5T1_ear2_ge {y1 y2 y3 d : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d ∧ d ≤ 3237 / 1000) (hD : 0 ≤ deltaY y1 y2 y3 d 2 2) :
    min (ph5B1 y2 y3 d) (ph5B2 y2 y3 d) ≤ taum y1 y2 y3 d 2 2 := by
  suffices hmain : ∀ a1 a2 a3 e : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (301 / 100 ≤ e ∧ e ≤ 3237 / 1000) → 0 ≤ deltaY a1 a2 a3 e 2 2 → a2 ≤ a3 →
      min (ph5B1 a2 a3 e) (ph5B2 a2 a3 e) ≤ taum a1 a2 a3 e 2 2 by
    rcases le_total y2 y3 with h23 | h32
    · exact hmain y1 y2 y3 d h1 h2 h3 hd hD h23
    · rw [taum_swap23_5]
      have hD' : 0 ≤ deltaY y1 y3 y2 d 2 2 := by
        have : deltaY y1 y3 y2 d 2 2 = deltaY y1 y2 y3 d 2 2 := by unfold deltaY deltaX; ring
        linarith
      have hres := hmain y1 y3 y2 d h1 h3 h2 hd hD' h32
      have hB1 : ph5B1 y3 y2 d = ph5B1 y2 y3 d := by unfold ph5B1; ring
      have hB2 : ph5B2 y3 y2 d = ph5B2 y2 y3 d := by unfold ph5B2; ring
      rwa [hB1, hB2] at hres
  intro a1 a2 a3 e ha1 ha2 ha3 he hD h23
  let x : Fin 6 → ℝ := ![a1, a2, a3, 2, 2, 2]
  have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
  -- Step 1: `taum(3.01) > B1(3.01)` from `Cert5E2_301`
  have h301 : ph5B1 a2 a3 (301 / 100) ≤ taum a1 a2 a3 (301 / 100) 2 2 := by
    have hx : (tBox boxPh5T1Ear2_301).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh5T1Ear2_301, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh5T1Ear2_301, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh5T1Ear2_301, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPh5T1Ear2_301, vec6_3_ph, qr_val_2_ph, x])
      (by simp [boxPh5T1Ear2_301, vec6_4_ph, qr_val_2_ph, x])
      (by simp [boxPh5T1Ear2_301, vec6_5_ph, qr_val_2_ph, x])
    have hsp := earLin3Direct_spec_ph (mkQ 301 100) (mkQ 0 1) (mkQ 0 1)
      (mkQ 61 250) (mkQ 0 1) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 1 10) boxPh5T1Ear2_301
      (fun z hz i => by
        fin_cases i
        · have := mem_tBox_coord_ph hz 0; simp only [boxPh5T1Ear2_301, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 1; simp only [boxPh5T1Ear2_301, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 2; simp only [boxPh5T1Ear2_301, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith)
    have hres := checkPhTreeDirect_single_sound hsp [(1, 2)] treePh5T1Ear2_301 certPh5T1Ear2_301 x hx hsym
    have hD301 : 0 < deltaY a1 a2 a3 (301 / 100) 2 2 := ear_deltaY_pos_of_le_308 ha1 ha2 ha3 le_rfl (by linarith)
    simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
    rw [if_pos hD301] at hres; unfold ph5B1; linarith
  -- Step 2: Kink `dk = 53/50 + (1/2)*(a2 + a3)` when `a2 + a3 ≤ 4.355`!
  set dk := (53 / 50 : ℝ) + (1 / 2) * (a2 + a3)
  have hdk_ge : 301 / 100 ≤ dk := by dsimp only [dk]; linarith
  have hDdk : 0 < deltaY a1 a2 a3 dk 2 2 := ear_deltaY_pos_of_le_308 ha1 ha2 ha3 hdk_ge (by dsimp only [dk]; linarith)
  have hdk_eq_B : ph5B1 a2 a3 dk = ph5B2 a2 a3 dk := by unfold ph5B1 ph5B2; dsimp only [dk]; ring
  have hkink_bd : a2 + a3 ≤ 4355 / 1000 → ph5B1 a2 a3 dk ≤ taum a1 a2 a3 dk 2 2 := fun hs => by
    have hx : (tBox boxPh5T1Ear2_Kink).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh5T1Ear2_Kink, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh5T1Ear2_Kink, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh5T1Ear2_Kink, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPh5T1Ear2_Kink, vec6_3_ph, qr_val_2_ph, x])
      (by simp [boxPh5T1Ear2_Kink, vec6_4_ph, qr_val_2_ph, x])
      (by simp [boxPh5T1Ear2_Kink, vec6_5_ph, qr_val_2_ph, x])
    have hsp0 := earLin3Direct_spec_ph (mkQ 53 50) (mkQ 0 1) (mkQ 1 2)
      (mkQ 61 250) (mkQ 0 1) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 1 10) boxPh5T1Ear2_Kink
      (fun z hz i => by
        fin_cases i
        · have := mem_tBox_coord_ph hz 0; simp only [boxPh5T1Ear2_Kink, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 1; simp only [boxPh5T1Ear2_Kink, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 2; simp only [boxPh5T1Ear2_Kink, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith)
    have hsp1 := linearDirect_spec_ph boxPh5T1Ear2_Kink (mkQ (-871) 200) (mkQ 0 1) (mkQ 1 1) (mkQ 1 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)
    have hres := disj2_direct56_sound hsp0 hsp1 [(1, 2)] treePh5T1Ear2_Kink certPh5T1Ear2_Kink x hx hsym
    rcases hres with h0 | h1
    · simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0
      rw [if_pos (by convert hDdk using 2)] at h0; unfold ph5B1; dsimp only [dk] at h0 ⊢; linarith
    · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1; linarith
  -- Helper when `d_hi = 3.237` has `0 < deltaY(3.237)` and `B1(3.237) ≤ taum ∨ B2(3.237) ≤ taum`:
  have hclose32 : 0 < deltaY a1 a2 a3 (3237 / 1000) 2 2 →
      (ph5B1 a2 a3 (3237 / 1000) ≤ taum a1 a2 a3 (3237 / 1000) 2 2 ∨
       ph5B2 a2 a3 (3237 / 1000) ≤ taum a1 a2 a3 (3237 / 1000) 2 2) →
      min (ph5B1 a2 a3 e) (ph5B2 a2 a3 e) ≤ taum a1 a2 a3 e 2 2 := by
    intro hD32 hhi
    rcases hhi with h1' | h2'
    · have hq := taum_ear_quasiconcave_Icc ha1 ha2 ha3 (show (0 : ℝ) ≤ 10 / 100 by norm_num) le_rfl he.1 he.2 hD32
      have hm1 : 15 / 1000 + (14 / 100) * (a2 + a3 - 4) + (10 / 100) * (301 / 100) ≤
          taum a1 a2 a3 (301 / 100) 2 2 + (10 / 100) * (301 / 100) := by unfold ph5B1 at h301; linarith
      have hm2 : 15 / 1000 + (14 / 100) * (a2 + a3 - 4) + (10 / 100) * (301 / 100) ≤
          taum a1 a2 a3 (3237 / 1000) 2 2 + (10 / 100) * (3237 / 1000) := by unfold ph5B1 at h1'; linarith
      exact le_trans (min_le_left _ _) (by have := le_trans (le_min hm1 hm2) hq; unfold ph5B1; linarith)
    · by_cases hs : 4355 / 1000 < a2 + a3
      · -- Here `3.237 < 3.2375 < dk`, so `B1(3.237) ≤ B2(3.237) ≤ taum(3.237)`!
        have hB1_le_B2 : ph5B1 a2 a3 (3237 / 1000) ≤ ph5B2 a2 a3 (3237 / 1000) := by unfold ph5B1 ph5B2; linarith
        have hq := taum_ear_quasiconcave_Icc ha1 ha2 ha3 (show (0 : ℝ) ≤ 10 / 100 by norm_num) le_rfl he.1 he.2 hD32
        have hm1 : 15 / 1000 + (14 / 100) * (a2 + a3 - 4) + (10 / 100) * (301 / 100) ≤
            taum a1 a2 a3 (301 / 100) 2 2 + (10 / 100) * (301 / 100) := by unfold ph5B1 at h301; linarith
        have hm2 : 15 / 1000 + (14 / 100) * (a2 + a3 - 4) + (10 / 100) * (301 / 100) ≤
            taum a1 a2 a3 (3237 / 1000) 2 2 + (10 / 100) * (3237 / 1000) := by unfold ph5B1 at hB1_le_B2; linarith
        exact le_trans (min_le_left _ _) (by have := le_trans (le_min hm1 hm2) hq; unfold ph5B1; linarith)
      · push Not at hs
        have hdk_b := hkink_bd hs
        rcases le_total e dk with hed1 | hed2
        · have hq := taum_ear_quasiconcave_Icc ha1 ha2 ha3 (show (0 : ℝ) ≤ 10 / 100 by norm_num) le_rfl he.1 hed1 hDdk
          have hm1 : 15 / 1000 + (14 / 100) * (a2 + a3 - 4) + (10 / 100) * (301 / 100) ≤
              taum a1 a2 a3 (301 / 100) 2 2 + (10 / 100) * (301 / 100) := by unfold ph5B1 at h301; linarith
          have hm2 : 15 / 1000 + (14 / 100) * (a2 + a3 - 4) + (10 / 100) * (301 / 100) ≤
              taum a1 a2 a3 dk 2 2 + (10 / 100) * dk := by unfold ph5B1 at hdk_b; linarith
          exact le_trans (min_le_left _ _) (by have := le_trans (le_min hm1 hm2) hq; unfold ph5B1; linarith)
        · have hq := taum_ear_quasiconcave_Icc ha1 ha2 ha3 (show (0 : ℝ) ≤ 110 / 100 by norm_num) hdk_ge hed2 he.2 hD32
          have hm1 : 65 / 1000 + (64 / 100) * (a2 + a3 - 4) + (110 / 100) * (301 / 100) ≤
              taum a1 a2 a3 dk 2 2 + (110 / 100) * dk := by rw [hdk_eq_B] at hdk_b; unfold ph5B2 at hdk_b; linarith
          have hm2 : 65 / 1000 + (64 / 100) * (a2 + a3 - 4) + (110 / 100) * (301 / 100) ≤
              taum a1 a2 a3 (3237 / 1000) 2 2 + (110 / 100) * (3237 / 1000) := by unfold ph5B2 at h2'; linarith
          exact le_trans (min_le_right _ _) (by have := le_trans (le_min hm1 hm2) hq; unfold ph5B2; linarith)
  -- Split on `(a1 ≤ 2.34)` vs `(2.34 ≤ a1 ∧ 4.32 ≤ a2 + a3)` vs `(2.34 ≤ a1 ∧ a2 + a3 < 4.32)`!
  by_cases hlow1 : a1 ≤ 117 / 50
  · -- Case A: `a1 ≤ 2.34` -> `Cert5E2_32A`
    have hD32 : 0 < deltaY a1 a2 a3 (3237 / 1000) 2 2 := by
      have h := deltaX_gt_of_allCorners5 (x1 := a1 * a1) (x2 := a2 * a2) (x3 := a3 * a3)
        (x4 := (3237 / 1000) * (3237 / 1000)) (x5 := 2 * 2) (x6 := 2 * 2)
        1000000 2 4000000 5475600 4000000 6350400 4000000 6350400
        10478169 10478169 4000000 4000000 4000000 4000000
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by push_cast; constructor <;> nlinarith) (by push_cast; constructor <;> nlinarith)
        (by push_cast; constructor <;> nlinarith) (by push_cast; norm_num)
        (by push_cast; norm_num) (by push_cast; norm_num)
      unfold deltaY; norm_num at h ⊢; linarith
    have hx : (tBox boxPh5T1Ear2_3237A).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh5T1Ear2_3237A, vec6_0_ph, qr_val_2_ph, qr_val_234_ph, x] using And.intro ha1.1 hlow1)
      (by simpa [boxPh5T1Ear2_3237A, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh5T1Ear2_3237A, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPh5T1Ear2_3237A, vec6_3_ph, qr_val_2_ph, x])
      (by simp [boxPh5T1Ear2_3237A, vec6_4_ph, qr_val_2_ph, x])
      (by simp [boxPh5T1Ear2_3237A, vec6_5_ph, qr_val_2_ph, x])
    have hposb : ∀ z, (tBox boxPh5T1Ear2_3237A).mem z → ∀ i : Fin 3, 0 < z ⟨i.val, by omega⟩ := fun z hz i => by
      fin_cases i
      · have := mem_tBox_coord_ph hz 0; simp only [boxPh5T1Ear2_3237A, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
      · have := mem_tBox_coord_ph hz 1; simp only [boxPh5T1Ear2_3237A, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
      · have := mem_tBox_coord_ph hz 2; simp only [boxPh5T1Ear2_3237A, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith
    have hsp0 := earLin3Direct_spec_ph (mkQ 3237 1000) (mkQ 0 1) (mkQ 0 1) (mkQ 61 250) (mkQ 0 1) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 1 10) boxPh5T1Ear2_3237A hposb
    have hsp1 := earLin3Direct_spec_ph (mkQ 3237 1000) (mkQ 0 1) (mkQ 0 1) (mkQ (-102) 125) (mkQ 0 1) (mkQ (-16) 25) (mkQ (-16) 25) (mkQ 11 10) boxPh5T1Ear2_3237A hposb
    have hres := disj2_direct56_sound hsp0 hsp1 [(1, 2)] treePh5T1Ear2_3237A certPh5T1Ear2_3237A x hx hsym
    apply hclose32 hD32
    rcases hres with h0 | h1
    · left
      simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0
      rw [if_pos hD32] at h0; unfold ph5B1; linarith
    · right
      simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1
      rw [if_pos hD32] at h1; unfold ph5B2; linarith
  · push Not at hlow1
    by_cases hs32 : 432 / 100 ≤ a2 + a3
    · -- Case B: `a1 ≥ 2.34 ∧ a2 + a3 ≥ 4.32` -> `Cert5E2_32B`
      have hD32 : 0 < deltaY a1 a2 a3 (3237 / 1000) 2 2 :=
        ear_deltaY_pos_of_le_308 ha1 ha2 ha3 (by norm_num) (by linarith)
      have hx : (tBox boxPh5T1Ear2_3237B).mem x := mem_tBox_of_6_ph
        (by simpa [boxPh5T1Ear2_3237B, vec6_0_ph, qr_val_234_ph, qr_val_252_ph, x] using And.intro hlow1.le ha1.2)
        (by simpa [boxPh5T1Ear2_3237B, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
        (by simpa [boxPh5T1Ear2_3237B, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
        (by simp [boxPh5T1Ear2_3237B, vec6_3_ph, qr_val_2_ph, x])
        (by simp [boxPh5T1Ear2_3237B, vec6_4_ph, qr_val_2_ph, x])
        (by simp [boxPh5T1Ear2_3237B, vec6_5_ph, qr_val_2_ph, x])
      have hposb : ∀ z, (tBox boxPh5T1Ear2_3237B).mem z → ∀ i : Fin 3, 0 < z ⟨i.val, by omega⟩ := fun z hz i => by
        fin_cases i
        · have := mem_tBox_coord_ph hz 0; simp only [boxPh5T1Ear2_3237B, vec6_0_ph, qr_val_234_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 1; simp only [boxPh5T1Ear2_3237B, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 2; simp only [boxPh5T1Ear2_3237B, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith
      have hsp0 := earLin3Direct_spec_ph (mkQ 3237 1000) (mkQ 0 1) (mkQ 0 1) (mkQ 61 250) (mkQ 0 1) (mkQ (-7) 50) (mkQ (-7) 50) (mkQ 1 10) boxPh5T1Ear2_3237B hposb
      have hsp1 := earLin3Direct_spec_ph (mkQ 3237 1000) (mkQ 0 1) (mkQ 0 1) (mkQ (-102) 125) (mkQ 0 1) (mkQ (-16) 25) (mkQ (-16) 25) (mkQ 11 10) boxPh5T1Ear2_3237B hposb
      have hsp2 := linearDirect_spec_ph boxPh5T1Ear2_3237B (mkQ 108 25) (mkQ 0 1) (mkQ (-1) 1) (mkQ (-1) 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)
      have hres := disj3_direct56_sound hsp0 hsp1 hsp2 [(1, 2)] treePh5T1Ear2_3237B certPh5T1Ear2_3237B x hx hsym
      apply hclose32 hD32
      rcases hres with h0 | h1 | h2
      · left
        simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
        norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0
        rw [if_pos hD32] at h0; unfold ph5B1; linarith
      · right
        simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
        norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1
        rw [if_pos hD32] at h1; unfold ph5B2; linarith
      · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
        norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2; linarith
    · push Not at hs32
      -- Case C: Flat corner (`a1 ∈ [2.34, 2.52], a2, a3 ∈ [2, 2.32], a2 + a3 < 4.32`) -> `Cert5E2_Flat` + `taum_ear_quasiconcave_to_flat`!
      have ha2_32 : a2 ≤ 58 / 25 := by linarith
      have ha3_32 : a3 ≤ 58 / 25 := by linarith
      have hdk_b := hkink_bd (by linarith)
      rcases le_total e dk with hed1 | hed2
      · have hq := taum_ear_quasiconcave_Icc ha1 ha2 ha3 (show (0 : ℝ) ≤ 10 / 100 by norm_num) le_rfl he.1 hed1 hDdk
        have hm1 : 15 / 1000 + (14 / 100) * (a2 + a3 - 4) + (10 / 100) * (301 / 100) ≤
            taum a1 a2 a3 (301 / 100) 2 2 + (10 / 100) * (301 / 100) := by unfold ph5B1 at h301; linarith
        have hm2 : 15 / 1000 + (14 / 100) * (a2 + a3 - 4) + (10 / 100) * (301 / 100) ≤
            taum a1 a2 a3 dk 2 2 + (10 / 100) * dk := by unfold ph5B1 at hdk_b; linarith
        exact le_trans (min_le_left _ _) (by have := le_trans (le_min hm1 hm2) hq; unfold ph5B1; linarith)
      · -- `dk ≤ e`: `Cert5E2_Flat` gives `0 < deltaY(LB2)`!
        set dLB2 := (9926 / 3125 : ℝ) - (483 / 500) * a1 + (291 / 500) * (a2 + a3)
        have hDLB2 : 0 ≤ deltaY a1 a2 a3 dLB2 2 2 := by
          have hx : (tBox boxPh5T1Ear2_FlatB2).mem x := mem_tBox_of_6_ph
            (by simpa [boxPh5T1Ear2_FlatB2, vec6_0_ph, qr_val_234_ph, qr_val_252_ph, x] using And.intro hlow1.le ha1.2)
            (by simpa [boxPh5T1Ear2_FlatB2, vec6_1_ph, qr_val_2_ph, qr_val_232_ph, x] using And.intro ha2.1 ha2_32)
            (by simpa [boxPh5T1Ear2_FlatB2, vec6_2_ph, qr_val_2_ph, qr_val_232_ph, x] using And.intro ha3.1 ha3_32)
            (by simp [boxPh5T1Ear2_FlatB2, vec6_3_ph, qr_val_2_ph, x])
            (by simp [boxPh5T1Ear2_FlatB2, vec6_4_ph, qr_val_2_ph, x])
            (by simp [boxPh5T1Ear2_FlatB2, vec6_5_ph, qr_val_2_ph, x])
          have hsp0 := lin3DDelta_spec_56 boxPh5T1Ear2_FlatB2 (mkQ 9926 3125) (mkQ (-483) 500) (mkQ 291 500) (mkQ 2 1) (mkQ 0 1) (mkQ 2 1) (mkQ 0 1) (mkQ 0 1) false
          have hsp1 := linear_spec_56 boxPh5T1Ear2_FlatB2 (mkQ (-108) 25) (mkQ 0 1) (mkQ 1 1) (mkQ 1 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1)
          have hres := disj2_flat56_sound hsp0 hsp1 [(1, 2)] treePh5T1Ear2_FlatB2 certPh5T1Ear2_FlatB2 x hx hsym
          rcases hres with h0 | h1
          · simp only [lin3DDeltaTarget, lin3DDeltaVal, lin3Dd3, lin3Dd4, lin3Dd5, Bool.false_eq_true, ↓reduceIte, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
            norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0
            have heq : (9926 / 3125 : ℝ) + -(483 / 500 * a1) + 291 / 500 * (a2 + a3) = dLB2 := by dsimp only [dLB2]; ring
            rw [heq] at h0; linarith
          · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
            norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1; linarith
        have hflat := taum_ear_quasiconcave_to_flat_nonneg (B := 65 / 1000 + (64 / 100) * (a2 + a3 - 4) + (110 / 100) * (301 / 100))
          ha1 ha2 ha3 (show (0 : ℝ) ≤ 110 / 100 by norm_num)
          hdk_ge hed2 hD (by dsimp only [dLB2]; linarith) hDLB2
          (by rw [hdk_eq_B] at hdk_b; unfold ph5B2 at hdk_b; linarith)
          (by dsimp only [dLB2]; linarith)
        exact le_trans (min_le_right _ _) (by unfold ph5B2; linarith)

/-! ## 4. `5T1_Mid` (4 Disjunctive Cases `A1B1..A2B2`) & Full `poly5_5T1_ge_0616` -/

theorem ph_5T1_mid_ge {y0 y1 y2 d1 d2 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd1 : 301 / 100 ≤ d1 ∧ d1 ≤ 3237 / 1000) (hd2 : 301 / 100 ≤ d2 ∧ d2 ≤ 3237 / 1000) :
    (616 / 1000 : ℝ) - min (ph5A1 y0 y1 d2) (ph5A2 y0 y1 d2) - min (ph5B1 y0 y2 d1) (ph5B2 y0 y2 d1) ≤
      taum y0 y1 y2 2 d1 d2 := by
  -- Shared direct `PhDirectSpec` builder for all 4 `5T1_Mid` boxes (identical box, zero `LpDeltaCond`!)
  have mkMid : ∀ (box : CBox6) (c0 : OxI.QR) (cy : Fin 6 → OxI.QR),
      box = boxPh5T1MidA1B1 →
      PhDirectSpec box (evPhEulerMid5 c0 cy)
        (eulerTaumTarget 0 (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))) := by
    intro box c0 cy hbeq; subst hbeq
    have hpos : ∀ z, (tBox boxPh5T1MidA1B1).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      fin_cases i
      · have := mem_tBox_coord_ph hz 0; simp only [boxPh5T1MidA1B1, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
      · have := mem_tBox_coord_ph hz 1; simp only [boxPh5T1MidA1B1, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
      · have := mem_tBox_coord_ph hz 2; simp only [boxPh5T1MidA1B1, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith
      · have := mem_tBox_coord_ph hz 3; simp only [boxPh5T1MidA1B1, vec6_3_ph, qr_val_2_ph] at this; dsimp; linarith
      · have := mem_tBox_coord_ph hz 4; simp only [boxPh5T1MidA1B1, vec6_4_ph, qr_val_301_ph] at this; dsimp; linarith
      · have := mem_tBox_coord_ph hz 5; simp only [boxPh5T1MidA1B1, vec6_5_ph, qr_val_301_ph] at this; dsimp; linarith
    have hu1 : ∀ z, (tBox boxPh5T1MidA1B1).mem z → 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := fun z hz => by
      have z0 := mem_tBox_coord_ph hz 0; have z1 := mem_tBox_coord_ph hz 1; have z5 := mem_tBox_coord_ph hz 5
      simp only [boxPh5T1MidA1B1, vec6_0_ph, vec6_1_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph, qr_val_3237_ph] at z0 z1 z5
      exact upsX_pos_of_pent_face z0 z1 ⟨by linarith, z5.2⟩
    have hu2 : ∀ z, (tBox boxPh5T1MidA1B1).mem z → 0 < upsX (z 1 * z 1) (z 2 * z 2) (z 3 * z 3) := fun z hz => by
      have z1 := mem_tBox_coord_ph hz 1; have z2 := mem_tBox_coord_ph hz 2; have z3 := mem_tBox_coord_ph hz 3
      simp only [boxPh5T1MidA1B1, vec6_1_ph, vec6_2_ph, vec6_3_ph, qr_val_2_ph, qr_val_252_ph] at z1 z2 z3
      exact upsX_pos_of_pent_face z1 z2 ⟨z3.1, by linarith⟩
    have hu3 : ∀ z, (tBox boxPh5T1MidA1B1).mem z → 0 < upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4) := fun z hz => by
      have z0 := mem_tBox_coord_ph hz 0; have z2 := mem_tBox_coord_ph hz 2; have z4 := mem_tBox_coord_ph hz 4
      simp only [boxPh5T1MidA1B1, vec6_0_ph, vec6_2_ph, vec6_4_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph, qr_val_3237_ph] at z0 z2 z4
      exact upsX_pos_of_pent_face z0 z2 ⟨by linarith, z4.2⟩
    have hea : ∀ z, (tBox boxPh5T1MidA1B1).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z hz => by
      have z0 := mem_tBox_coord_ph hz 0; have z1 := mem_tBox_coord_ph hz 1; have z2 := mem_tBox_coord_ph hz 2
      have z3 := mem_tBox_coord_ph hz 3; have z4 := mem_tBox_coord_ph hz 4; have z5 := mem_tBox_coord_ph hz 5
      simp only [boxPh5T1MidA1B1, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph, qr_val_3237_ph] at z0 z1 z2 z3 z4 z5
      exact twoEulerAY_pos_of_pent_mid z0 z1 z2 ⟨by linarith, by linarith⟩ ⟨by linarith, z4.2⟩ ⟨by linarith, z5.2⟩
    exact eulerMid5Direct_spec_ph c0 cy boxPh5T1MidA1B1 hpos hu1 hu2 hu3 hea
  let x : Fin 6 → ℝ := ![y0, y1, y2, 2, d1, d2]
  have hx : (tBox boxPh5T1MidA1B1).mem x := mem_tBox_of_6_ph
    (by simpa [boxPh5T1MidA1B1, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using h0)
    (by simpa [boxPh5T1MidA1B1, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using h1)
    (by simpa [boxPh5T1MidA1B1, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using h2)
    (by simp [boxPh5T1MidA1B1, vec6_3_ph, qr_val_2_ph, x])
    (by simpa [boxPh5T1MidA1B1, vec6_4_ph, qr_val_301_ph, qr_val_3237_ph, x] using hd1)
    (by simpa [boxPh5T1MidA1B1, vec6_5_ph, qr_val_301_ph, qr_val_3237_ph, x] using hd2)
  rcases le_total (ph5A1 y0 y1 d2) (ph5A2 y0 y1 d2) with hA | hA <;>
  rcases le_total (ph5B1 y0 y2 d1) (ph5B2 y0 y2 d1) with hB | hB
  · -- A1B1
    rw [min_eq_left hA, min_eq_left hB]
    have hres := disj3_direct56_sound
      (mkMid boxPh5T1MidA1B1 (mkQ (-437) 1000) (Kepler.Nli.Engines.OxCompact.vec6 (mkQ 7 25) (mkQ 7 50) (mkQ 7 50) (mkQ 0 1) (mkQ (-1) 10) (mkQ (-3) 10)) rfl)
      (linearDirect_spec_ph boxPh5T1MidA1B1 (mkQ (-1641) 2500) (mkQ (-8) 25) (mkQ (-8) 25) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 16 25))
      (linearDirect_spec_ph boxPh5T1MidA1B1 (mkQ (-53) 50) (mkQ (-1) 2) (mkQ 0 1) (mkQ (-1) 2) (mkQ 0 1) (mkQ 1 1) (mkQ 0 1))
      [] treePh5T1MidA1B1 certPh5T1MidA1B1 x hx (by simp)
    rcases hres with h0' | h1' | h2'
    · simp only [eulerTaumTarget, Fin.sum_univ_six, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0'
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0'; unfold ph5A1 ph5B1; linarith
    · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1'
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1'; unfold ph5A1 ph5A2 at hA; linarith
    · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2'
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2'; unfold ph5B1 ph5B2 at hB; linarith
  · -- A1B2
    rw [min_eq_left hA, min_eq_right hB]
    have hres := disj3_direct56_sound
      (mkMid boxPh5T1MidA1B2 (mkQ 623 1000) (Kepler.Nli.Engines.OxCompact.vec6 (mkQ 39 50) (mkQ 7 50) (mkQ 16 25) (mkQ 0 1) (mkQ (-11) 10) (mkQ (-3) 10)) rfl)
      (linearDirect_spec_ph boxPh5T1MidA1B2 (mkQ (-1641) 2500) (mkQ (-8) 25) (mkQ (-8) 25) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 16 25))
      (linearDirect_spec_ph boxPh5T1MidA1B2 (mkQ 53 50) (mkQ 1 2) (mkQ 0 1) (mkQ 1 2) (mkQ 0 1) (mkQ (-1) 1) (mkQ 0 1))
      [] treePh5T1MidA1B2 certPh5T1MidA1B2 x hx (by simp)
    rcases hres with h0' | h1' | h2'
    · simp only [eulerTaumTarget, Fin.sum_univ_six, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0'
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0'; unfold ph5A1 ph5B2; linarith
    · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1'
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1'; unfold ph5A1 ph5A2 at hA; linarith
    · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2'
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2'; unfold ph5B1 ph5B2 at hB; linarith
  · -- A2B1
    rw [min_eq_right hA, min_eq_left hB]
    have hres := disj3_direct56_sound
      (mkMid boxPh5T1MidA2B1 (mkQ 1097 5000) (Kepler.Nli.Engines.OxCompact.vec6 (mkQ 3 5) (mkQ 23 50) (mkQ 7 50) (mkQ 0 1) (mkQ (-1) 10) (mkQ (-47) 50)) rfl)
      (linearDirect_spec_ph boxPh5T1MidA2B1 (mkQ 1641 2500) (mkQ 8 25) (mkQ 8 25) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ (-16) 25))
      (linearDirect_spec_ph boxPh5T1MidA2B1 (mkQ (-53) 50) (mkQ (-1) 2) (mkQ 0 1) (mkQ (-1) 2) (mkQ 0 1) (mkQ 1 1) (mkQ 0 1))
      [] treePh5T1MidA2B1 certPh5T1MidA2B1 x hx (by simp)
    rcases hres with h0' | h1' | h2'
    · simp only [eulerTaumTarget, Fin.sum_univ_six, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0'
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0'; unfold ph5A2 ph5B1; linarith
    · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1'
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1'; unfold ph5A1 ph5A2 at hA; linarith
    · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2'
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2'; unfold ph5B1 ph5B2 at hB; linarith
  · -- A2B2
    rw [min_eq_right hA, min_eq_right hB]
    have hres := disj3_direct56_sound
      (mkMid boxPh5T1MidA2B2 (mkQ 6397 5000) (Kepler.Nli.Engines.OxCompact.vec6 (mkQ 11 10) (mkQ 23 50) (mkQ 16 25) (mkQ 0 1) (mkQ (-11) 10) (mkQ (-47) 50)) rfl)
      (linearDirect_spec_ph boxPh5T1MidA2B2 (mkQ 1641 2500) (mkQ 8 25) (mkQ 8 25) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ (-16) 25))
      (linearDirect_spec_ph boxPh5T1MidA2B2 (mkQ 53 50) (mkQ 1 2) (mkQ 0 1) (mkQ 1 2) (mkQ 0 1) (mkQ (-1) 1) (mkQ 0 1))
      [] treePh5T1MidA2B2 certPh5T1MidA2B2 x hx (by simp)
    rcases hres with h0' | h1' | h2'
    · simp only [eulerTaumTarget, Fin.sum_univ_six, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0'
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h0'; unfold ph5A2 ph5B2; linarith
    · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1'
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h1'; unfold ph5A1 ph5A2 at hA; linarith
    · simp only [linearTarget56, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2'
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at h2'; unfold ph5B1 ph5B2 at hB; linarith

/-- Any 3 vectors in `ℝ³` have nonnegative Cayley-Menger determinant `deltaY ≥ 0`. -/
lemma deltaY_nonneg_of_v3 (a b c : V3) :
    0 ≤ deltaY ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  have h := four_det3_sq_eq_deltaX a b c
  have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
  unfold deltaY; simp only [hsq]
  nlinarith [sq_nonneg (det3 a b c)]

/-- **Main `5T1` Theorem (generalized to any `Poly5G e0_hi d_min`)**:
if all 5 perimeter edges equal `2` and all 5 diagonals are `≥ 3.01`, then `0.616 ≤ tau5 v`! -/
theorem poly5G_5T1_ge_0616 {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    (heq2 : ∀ i : Fin 5, dist (v i) (v (i + 1)) = 2)
    (hdiag : ∀ i : Fin 5, 3.01 ≤ dist (v i) (v (i + 2))) :
    (616 / 1000 : ℝ) ≤ tau5 v := by
  obtain ⟨j, hj2, hj3⟩ := vpwstho_pent_le_3237 v (fun i => le_of_eq (heq2 i))
  have hnorm : ∀ k : Fin 5, 2 ≤ ‖v k‖ ∧ ‖v k‖ ≤ 63 / 25 := fun k => by
    have := hv.1 k; exact ⟨this.1, by linarith [this.2]⟩
  have hd02_lo : 301 / 100 ≤ dist (v j) (v (j + 2)) := by linarith [hdiag j]
  have hd02_hi : dist (v j) (v (j + 2)) ≤ 3237 / 1000 := by linarith
  have hd03_lo : 301 / 100 ≤ dist (v j) (v (j + 3)) := by
    have := hdiag (j + 3); rw [show (j + 3 : Fin 5) + 2 = j by fin_cases j <;> decide, dist_comm] at this; linarith
  have hd03_hi : dist (v j) (v (j + 3)) ≤ 3237 / 1000 := by linarith
  have hd14_lo : 301 / 100 ≤ dist (v (j + 1)) (v (j + 4)) := by
    have := hdiag (j + 4); rw [show (j + 4 : Fin 5) + 2 = j + 1 by fin_cases j <;> decide, dist_comm] at this; linarith
  have he01 : dist (v j) (v (j + 1)) = 2 := heq2 j
  have he12 : dist (v (j + 1)) (v (j + 2)) = 2 := by have := heq2 (j + 1); rwa [show (j + 1 : Fin 5) + 1 = j + 2 by fin_cases j <;> decide] at this
  have he23 : dist (v (j + 2)) (v (j + 3)) = 2 := by have := heq2 (j + 2); rwa [show (j + 2 : Fin 5) + 1 = j + 3 by fin_cases j <;> decide] at this
  have he34 : dist (v (j + 3)) (v (j + 4)) = 2 := by have := heq2 (j + 3); rwa [show (j + 3 : Fin 5) + 1 = j + 4 by fin_cases j <;> decide] at this
  have he40 : dist (v (j + 4)) (v j) = 2 := by have := heq2 (j + 4); rwa [show (j + 4 : Fin 5) + 1 = j by fin_cases j <;> decide] at this
  -- Azimuth lower bound at `v j` & middle dihedral upper bound
  have hD_az : 0 ≤ deltaY ‖v j‖ ‖v (j + 1)‖ ‖v (j + 4)‖ (dist (v (j + 1)) (v (j + 4))) 2 2 := by
    have h := deltaY_nonneg_of_v3 (v j) (v (j + 1)) (v (j + 4))
    rwa [dist_comm (v j) (v (j + 4)), he40, he01] at h
  have haz : (17536 / 10000 : ℝ) ≤ poly5Angle v j := by
    rw [poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv j]
    unfold dihTri
    rw [dist_comm (v j) (v (j + 4)), he40, he01]
    exact ph_5T1_az_ge (hnorm j) (hnorm (j + 1)) (hnorm (j + 4)) hd14_lo hD_az
  have hmid_dih : dihTri (v j) (v (j + 2)) (v (j + 3)) ≤ (11090 / 10000 : ℝ) := by
    unfold dihTri
    rw [he23]
    exact ph_5T1_mid_dih_le (hnorm j) (hnorm (j + 2)) (hnorm (j + 3)) ⟨hd03_lo, hd03_hi⟩ ⟨hd02_lo, hd02_hi⟩
  -- Fan split: `tau5 v = ear1 + mid + ear2`
  have hfan := poly5G_fan_split he_hi hd_lo hv j
  have hD_ear1 : 0 ≤ deltaY ‖v (j + 1)‖ ‖v j‖ ‖v (j + 2)‖ (dist (v j) (v (j + 2))) 2 2 := by
    have h := deltaY_nonneg_of_v3 (v (j + 1)) (v j) (v (j + 2))
    rwa [he12, dist_comm (v (j + 1)) (v j), he01] at h
  have hD_ear2 : 0 ≤ deltaY ‖v (j + 4)‖ ‖v j‖ ‖v (j + 3)‖ (dist (v j) (v (j + 3))) 2 2 := by
    have h := deltaY_nonneg_of_v3 (v (j + 4)) (v j) (v (j + 3))
    rwa [dist_comm (v (j + 4)) (v (j + 3)), he34, he40] at h
  have htau_ear1 : tauTri (v (j + 1)) (v j) (v (j + 2)) =
      taum ‖v (j + 1)‖ ‖v j‖ ‖v (j + 2)‖ (dist (v j) (v (j + 2))) 2 2 := by
    unfold tauTri; rw [he12, dist_comm (v (j + 1)) (v j), he01]
  have htau_ear2 : tauTri (v (j + 4)) (v j) (v (j + 3)) =
      taum ‖v (j + 4)‖ ‖v j‖ ‖v (j + 3)‖ (dist (v j) (v (j + 3))) 2 2 := by
    unfold tauTri; rw [dist_comm (v (j + 4)) (v (j + 3)), he34, he40]
  have htau_mid : tauTri (v j) (v (j + 2)) (v (j + 3)) =
      taum ‖v j‖ ‖v (j + 2)‖ ‖v (j + 3)‖ 2 (dist (v j) (v (j + 3))) (dist (v j) (v (j + 2))) := by
    unfold tauTri; rw [he23]
  -- At least one of the two ear dihedrals at `v j` is `≥ 0.322`!
  have hsum_dih : (6446 / 10000 : ℝ) ≤ dihTri (v j) (v (j + 1)) (v (j + 2)) + dihTri (v j) (v (j + 3)) (v (j + 4)) := by
    unfold poly5Angle at haz; linarith
  rcases le_or_gt (322 / 1000 : ℝ) (dihTri (v j) (v (j + 1)) (v (j + 2))) with hd1 | hd1
  · -- Ear 1 = `(j+1, j, j+2)`, Ear 2 = `(j+4, j, j+3)`
    have hdih1 : (322 / 1000 : ℝ) ≤ dihY ‖v j‖ ‖v (j + 1)‖ ‖v (j + 2)‖ 2 (dist (v j) (v (j + 2))) 2 := by
      unfold dihTri at hd1; rwa [he12, he01] at hd1
    have hE1 := ph_5T1_ear1_ge (hnorm (j + 1)) (hnorm j) (hnorm (j + 2)) ⟨hd02_lo, hd02_hi⟩ hD_ear1 hdih1
    have hE2 := ph_5T1_ear2_ge (hnorm (j + 4)) (hnorm j) (hnorm (j + 3)) ⟨hd03_lo, hd03_hi⟩ hD_ear2
    have hM := ph_5T1_mid_ge (hnorm j) (hnorm (j + 2)) (hnorm (j + 3)) ⟨hd03_lo, hd03_hi⟩ ⟨hd02_lo, hd02_hi⟩
    rw [hfan, htau_ear1, htau_ear2, htau_mid]; linarith
  · -- Ear 1 = `(j+4, j, j+3)`, Ear 2 = `(j+1, j, j+2)` (swap 2 ↔ 3 in `taum_mid`!)
    have hd2 : (322 / 1000 : ℝ) ≤ dihTri (v j) (v (j + 4)) (v (j + 3)) := by
      rw [dihTri_sym]; linarith
    have hdih2 : (322 / 1000 : ℝ) ≤ dihY ‖v j‖ ‖v (j + 4)‖ ‖v (j + 3)‖ 2 (dist (v j) (v (j + 3))) 2 := by
      unfold dihTri at hd2; rwa [dist_comm (v (j + 4)) (v (j + 3)), he34, dist_comm (v j) (v (j + 4)), he40] at hd2
    have hE1 := ph_5T1_ear1_ge (hnorm (j + 4)) (hnorm j) (hnorm (j + 3)) ⟨hd03_lo, hd03_hi⟩ hD_ear2 hdih2
    have hE2 := ph_5T1_ear2_ge (hnorm (j + 1)) (hnorm j) (hnorm (j + 2)) ⟨hd02_lo, hd02_hi⟩ hD_ear1
    have hM := ph_5T1_mid_ge (hnorm j) (hnorm (j + 3)) (hnorm (j + 2)) ⟨hd02_lo, hd02_hi⟩ ⟨hd03_lo, hd03_hi⟩
    rw [taum_swap23_5] at hM
    rw [hfan, htau_ear1, htau_ear2, htau_mid]; linarith

end Kepler.Text.Local.PentHexDirect
