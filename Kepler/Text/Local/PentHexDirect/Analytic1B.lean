/-
  Kepler.Text.Local.PentHexDirect.Analytic1B

  Analytic Bridge for `lagNum1` (`cDih = 11/80`) and ALL FOUR `1B` Lagrange Bounds
  across `std5`, `pent_diag`, `pent_pro`, and `std6` (`cDih = 11/80, r1 = -2/25`):
  - `ph_1BQStd_ge`     (`≥ 105/1000  = 0.1050`)
  - `ph_1BQCut_ge`     (`≥ 1285/10000 = 0.1285`)
  - `ph_1BQCutDiag_ge` (`≥ 1465/10000 = 0.1465`)
  - `ph_1BQProCut_ge`  (`≥ 152/1000  = 0.1520`)

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto*` imports.
-/
module

public import Kepler.Text.Local.PentHexDirect.Analytic1A
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1BQStd
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1BQCut
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1BQCutDiag
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1BQProCut

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ deltaXY)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

/-- Certified `num1 > 0` for `cDih = 11/80`, `y4 = 3.01`, `y5, y6 ∈ [2, 3.01]`. -/
theorem ph_lagNum1_pos {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 2 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < num1 ((1 / 2 : ℝ) * rho y1 + 11 / 80) ((1 / 2 : ℝ) * rho y2 - 11 / 80)
      ((1 / 2 : ℝ) * rho y3 - 11 / 80) (xrr y2 y3 (301 / 100)) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  have hmain : ∀ a1 a2 a3 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 301 / 100) → (2 ≤ a6 ∧ a6 ≤ 301 / 100) → a2 ≤ a3 →
      0 < num1 ((1 / 2 : ℝ) * rho a1 + 11 / 80) ((1 / 2 : ℝ) * rho a2 - 11 / 80)
        ((1 / 2 : ℝ) * rho a3 - 11 / 80) (xrr a2 a3 (301 / 100)) (xrr a1 a3 a5) (xrr a1 a2 a6) := by
    intro a1 a2 a3 a5 a6 ha1 ha2 ha3 ha5 ha6 h23
    let x : Fin 6 → ℝ := ![a1, a2, a3, 301 / 100, a5, a6]
    have hx : (tBox boxPhLagNum1).mem x := mem_tBox_of_6_ph
      (by simpa [boxPhLagNum1, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPhLagNum1, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPhLagNum1, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPhLagNum1, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_301_ph, x])
      (by simpa [boxPhLagNum1, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_301_ph, x] using ha5)
      (by simpa [boxPhLagNum1, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_301_ph, x] using ha6)
    have hpos : ∀ z, (tBox boxPhLagNum1).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      have hi := mem_tBox_coord_ph hz i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp only [boxPhLagNum1, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at hi; linarith
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
    have hres := lagrangeNum1_pos_flat56_5 (mkQ 11 80) mkPhLagNum1 (fun _ _ => rfl)
      boxPhLagNum1 [(1, 2)] treePhLagNum1 hpos certPhLagNum1 x hx hsym
    have hcd : (qrToQ (mkQ 11 80) : ℝ) = 11 / 80 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simpa only [lagrangeNum1Target5, hcd, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hres
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y5 y6 h1 h2 h3 h5 h6 h23
  · have hsw := hmain y1 y3 y2 y6 y5 h1 h3 h2 h6 h5 h32
    have hxrr_sym : xrr y3 y2 (301 / 100) = xrr y2 y3 (301 / 100) := by unfold xrr; ring
    rw [hxrr_sym] at hsw
    have hnum_sym : num1 ((1 / 2 : ℝ) * rho y1 + 11 / 80) ((1 / 2 : ℝ) * rho y3 - 11 / 80)
        ((1 / 2 : ℝ) * rho y2 - 11 / 80) (xrr y2 y3 (301 / 100)) (xrr y1 y2 y6) (xrr y1 y3 y5) =
        num1 ((1 / 2 : ℝ) * rho y1 + 11 / 80) ((1 / 2 : ℝ) * rho y2 - 11 / 80)
        ((1 / 2 : ℝ) * rho y3 - 11 / 80) (xrr y2 y3 (301 / 100)) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
      unfold num1; ring
    linarith

theorem ph_1BQStd_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (105 / 1000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  have hmain : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (301 / 100 ≤ a4) → (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      0 ≤ deltaY a1 a2 a3 a4 a5 a6 → a2 ≤ a3 →
      (105 / 1000 : ℝ) ≤ lagrangeF56 a1 a2 a3 a4 a5 a6 := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 haD h23
    have hpos : ∀ z, (tBox boxPh1BQStd).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      have hi := mem_tBox_coord_ph hz i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp only [boxPh1BQStd, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at hi; linarith
    let x : Fin 6 → ℝ := ![a1, a2, a3, 301 / 100, a5, a6]
    have hx : (tBox boxPh1BQStd).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh1BQStd, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh1BQStd, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh1BQStd, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPh1BQStd, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_301_ph, x])
      (by simpa [boxPh1BQStd, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha5)
      (by simpa [boxPh1BQStd, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha6)
    have hu1 : ∀ z, (tBox boxPh1BQStd).mem z → 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1BQStd, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph] at h0 h1 h5
      exact upsX_pos_of_pent_face h0 h1 ⟨h5.1, by linarith⟩
    have hu2 : ∀ z, (tBox boxPh1BQStd).mem z → 0 < upsX (z 1 * z 1) (z 2 * z 2) (z 3 * z 3) := fun z hz => by
      have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2; have h3 := mem_tBox_coord_ph hz 3
      simp only [boxPh1BQStd, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h1 h2 h3
      exact upsX_pos_of_pent_face h1 h2 ⟨by linarith, by linarith⟩
    have hu3 : ∀ z, (tBox boxPh1BQStd).mem z → 0 < upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h2 := mem_tBox_coord_ph hz 2; have h4 := mem_tBox_coord_ph hz 4
      simp only [boxPh1BQStd, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph] at h0 h2 h4
      exact upsX_pos_of_pent_face h0 h2 ⟨h4.1, by linarith⟩
    have hea : ∀ z, (tBox boxPh1BQStd).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2
      have h3 := mem_tBox_coord_ph hz 3; have h4 := mem_tBox_coord_ph hz 4; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1BQStd, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h1 h2 h3 h4 h5
      exact twoEulerAY_pos_of_pent_ear h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
    have hres := lagrangeDirect_pos_ph (mkQ 11 80) (mkQ (-2) 25) (mkQ (-105) 1000)
      cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQStd
      ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
      boxPh1BQStd [(1, 2)] treePh1BQStd hpos hu1 hu2 hu3 hea certPh1BQStd x hx hsym
    have hcd : (qrToQ (mkQ 11 80) : ℝ) = 11 / 80 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hr1 : (qrToQ (mkQ (-2) 25) : ℝ) = -(2 / 25 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hc0 : (qrToQ (mkQ (-105) 1000) : ℝ) = -(105 / 1000 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp only [hcd, hr1, hc0, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    have hF0 : (105 / 1000 : ℝ) ≤ lagrangeF56 a1 a2 a3 (301 / 100) a5 a6 := by unfold lagrangeF56; linarith
    have hD0 : 0 < deltaY a1 a2 a3 (301 / 100) a5 a6 :=
      deltaY_pos_1AEar_full_ph ha1 ha2 ha3 ⟨by norm_num, le_rfl⟩ ha5 ha6
    exact lagrangeF56_ge_of_y4_lo ha1 ha2 ha3 (by norm_num) ha4 ⟨ha5.1, by linarith⟩ ⟨ha6.1, by linarith⟩ hD0 haD
      (ph_lagNum1_pos ha1 ha2 ha3 ⟨ha5.1, by linarith⟩ ⟨ha6.1, by linarith⟩) hF0 (by norm_num)
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 hD h23
  · rw [lagrangeF56_swap23]
    have hD' : 0 ≤ deltaY y1 y3 y2 y4 y6 y5 := by
      have : deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
      linarith
    exact hmain y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 hD' h32

theorem ph_1BQCut_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (1285 / 10000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  have hpos : ∀ z, (tBox boxPh1BQCut).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
    have hi := mem_tBox_coord_ph hz i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [boxPh1BQCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at hi; linarith
  let x : Fin 6 → ℝ := ![y1, y2, y3, 301 / 100, y5, y6]
  have hx : (tBox boxPh1BQCut).mem x := mem_tBox_of_6_ph
    (by simpa [boxPh1BQCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h1)
    (by simpa [boxPh1BQCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h2)
    (by simpa [boxPh1BQCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h3)
    (by simp [boxPh1BQCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_301_ph, x])
    (by simpa [boxPh1BQCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h5)
    (by simpa [boxPh1BQCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using h6)
  have hu1 : ∀ z, (tBox boxPh1BQCut).mem z → 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := fun z hz => by
    have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h5 := mem_tBox_coord_ph hz 5
    simp only [boxPh1BQCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h1 h5
    exact upsX_pos_of_pent_face h0 h1 ⟨by linarith, by linarith⟩
  have hu2 : ∀ z, (tBox boxPh1BQCut).mem z → 0 < upsX (z 1 * z 1) (z 2 * z 2) (z 3 * z 3) := fun z hz => by
    have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2; have h3 := mem_tBox_coord_ph hz 3
    simp only [boxPh1BQCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h1 h2 h3
    exact upsX_pos_of_pent_face h1 h2 ⟨by linarith, by linarith⟩
  have hu3 : ∀ z, (tBox boxPh1BQCut).mem z → 0 < upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4) := fun z hz => by
    have h0 := mem_tBox_coord_ph hz 0; have h2 := mem_tBox_coord_ph hz 2; have h4 := mem_tBox_coord_ph hz 4
    simp only [boxPh1BQCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph] at h0 h2 h4
    exact upsX_pos_of_pent_face h0 h2 ⟨h4.1, by linarith⟩
  have hea : ∀ z, (tBox boxPh1BQCut).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z hz => by
    have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2
    have h3 := mem_tBox_coord_ph hz 3; have h4 := mem_tBox_coord_ph hz 4; have h5 := mem_tBox_coord_ph hz 5
    simp only [boxPh1BQCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h1 h2 h3 h4 h5
    exact twoEulerAY_pos_of_pent_ear h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, h5.2⟩
  have hres := lagrangeDirect_pos_ph (mkQ 11 80) (mkQ (-2) 25) (mkQ (-1285) 10000)
    cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCut
    ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
    boxPh1BQCut [] treePh1BQCut hpos hu1 hu2 hu3 hea certPh1BQCut x hx (by simp)
  have hcd : (qrToQ (mkQ 11 80) : ℝ) = 11 / 80 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hr1 : (qrToQ (mkQ (-2) 25) : ℝ) = -(2 / 25 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hc0 : (qrToQ (mkQ (-1285) 10000) : ℝ) = -(1285 / 10000 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simp only [hcd, hr1, hc0, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
  have hF0 : (1285 / 10000 : ℝ) ≤ lagrangeF56 y1 y2 y3 (301 / 100) y5 y6 := by unfold lagrangeF56; linarith
  have hD0 : 0 < deltaY y1 y2 y3 (301 / 100) y5 y6 := by
    have hrot : deltaY y1 y2 y3 (301 / 100) y5 y6 = deltaY y2 y3 y1 y5 y6 (301 / 100) := by unfold deltaY deltaX; ring
    rw [hrot]; exact deltaY_pos_1AMid_full_ph h2 h3 h1 h5 h6 ⟨by norm_num, le_rfl⟩
  exact lagrangeF56_ge_of_y4_lo h1 h2 h3 (by norm_num) h4 ⟨h5.1, by linarith⟩ ⟨by linarith, h6.2⟩ hD0 hD
    (ph_lagNum1_pos h1 h2 h3 ⟨h5.1, by linarith⟩ ⟨by linarith, h6.2⟩) hF0 (by norm_num)

theorem ph_1BQCutDiag_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 7071 / 2500 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (1465 / 10000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  have hpos : ∀ z, (tBox boxPh1BQCutDiag).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
    have hi := mem_tBox_coord_ph hz i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [boxPh1BQCutDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_28284_ph, qr_val_301_ph] at hi; linarith
  let x : Fin 6 → ℝ := ![y1, y2, y3, 301 / 100, y5, y6]
  have hx : (tBox boxPh1BQCutDiag).mem x := mem_tBox_of_6_ph
    (by simpa [boxPh1BQCutDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h1)
    (by simpa [boxPh1BQCutDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h2)
    (by simpa [boxPh1BQCutDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h3)
    (by simp [boxPh1BQCutDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_301_ph, x])
    (by simpa [boxPh1BQCutDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h5)
    (by simpa [boxPh1BQCutDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_28284_ph, qr_val_301_ph, x] using h6)
  have hu1 : ∀ z, (tBox boxPh1BQCutDiag).mem z → 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := fun z hz => by
    have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h5 := mem_tBox_coord_ph hz 5
    simp only [boxPh1BQCutDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_28284_ph, qr_val_301_ph] at h0 h1 h5
    exact upsX_pos_of_pent_face h0 h1 ⟨by linarith, by linarith⟩
  have hu2 : ∀ z, (tBox boxPh1BQCutDiag).mem z → 0 < upsX (z 1 * z 1) (z 2 * z 2) (z 3 * z 3) := fun z hz => by
    have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2; have h3 := mem_tBox_coord_ph hz 3
    simp only [boxPh1BQCutDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h1 h2 h3
    exact upsX_pos_of_pent_face h1 h2 ⟨by linarith, by linarith⟩
  have hu3 : ∀ z, (tBox boxPh1BQCutDiag).mem z → 0 < upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4) := fun z hz => by
    have h0 := mem_tBox_coord_ph hz 0; have h2 := mem_tBox_coord_ph hz 2; have h4 := mem_tBox_coord_ph hz 4
    simp only [boxPh1BQCutDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph] at h0 h2 h4
    exact upsX_pos_of_pent_face h0 h2 ⟨h4.1, by linarith⟩
  have hea : ∀ z, (tBox boxPh1BQCutDiag).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z hz => by
    have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2
    have h3 := mem_tBox_coord_ph hz 3; have h4 := mem_tBox_coord_ph hz 4; have h5 := mem_tBox_coord_ph hz 5
    simp only [boxPh1BQCutDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_28284_ph, qr_val_301_ph] at h0 h1 h2 h3 h4 h5
    exact twoEulerAY_pos_of_pent_ear h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, h5.2⟩
  have hres := lagrangeDirect_pos_ph (mkQ 11 80) (mkQ (-2) 25) (mkQ (-1465) 10000)
    cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQCutDiag
    ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
    boxPh1BQCutDiag [] treePh1BQCutDiag hpos hu1 hu2 hu3 hea certPh1BQCutDiag x hx (by simp)
  have hcd : (qrToQ (mkQ 11 80) : ℝ) = 11 / 80 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hr1 : (qrToQ (mkQ (-2) 25) : ℝ) = -(2 / 25 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hc0 : (qrToQ (mkQ (-1465) 10000) : ℝ) = -(1465 / 10000 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simp only [hcd, hr1, hc0, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
  have hF0 : (1465 / 10000 : ℝ) ≤ lagrangeF56 y1 y2 y3 (301 / 100) y5 y6 := by unfold lagrangeF56; linarith
  have hD0 : 0 < deltaY y1 y2 y3 (301 / 100) y5 y6 := by
    have hrot : deltaY y1 y2 y3 (301 / 100) y5 y6 = deltaY y2 y3 y1 y5 y6 (301 / 100) := by unfold deltaY deltaX; ring
    rw [hrot]; exact deltaY_pos_1AMid_full_ph h2 h3 h1 h5 ⟨by linarith, h6.2⟩ ⟨by norm_num, le_rfl⟩
  exact lagrangeF56_ge_of_y4_lo h1 h2 h3 (by norm_num) h4 ⟨h5.1, by linarith⟩ ⟨by linarith, h6.2⟩ hD0 hD
    (ph_lagNum1_pos h1 h2 h3 ⟨h5.1, by linarith⟩ ⟨by linarith, h6.2⟩) hF0 (by norm_num)

theorem ph_1BQProCut_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (152 / 1000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  have hmain : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (301 / 100 ≤ a4) → (63 / 25 ≤ a5 ∧ a5 ≤ 301 / 100) → (63 / 25 ≤ a6 ∧ a6 ≤ 301 / 100) →
      0 ≤ deltaY a1 a2 a3 a4 a5 a6 → a2 ≤ a3 →
      (152 / 1000 : ℝ) ≤ lagrangeF56 a1 a2 a3 a4 a5 a6 := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 haD h23
    have hpos : ∀ z, (tBox boxPh1BQProCut).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      have hi := mem_tBox_coord_ph hz i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp only [boxPh1BQProCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at hi; linarith
    let x : Fin 6 → ℝ := ![a1, a2, a3, 301 / 100, a5, a6]
    have hx : (tBox boxPh1BQProCut).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh1BQProCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh1BQProCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh1BQProCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPh1BQProCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_301_ph, x])
      (by simpa [boxPh1BQProCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using ha5)
      (by simpa [boxPh1BQProCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using ha6)
    have hu1 : ∀ z, (tBox boxPh1BQProCut).mem z → 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1BQProCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h1 h5
      exact upsX_pos_of_pent_face h0 h1 ⟨by linarith, by linarith⟩
    have hu2 : ∀ z, (tBox boxPh1BQProCut).mem z → 0 < upsX (z 1 * z 1) (z 2 * z 2) (z 3 * z 3) := fun z hz => by
      have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2; have h3 := mem_tBox_coord_ph hz 3
      simp only [boxPh1BQProCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h1 h2 h3
      exact upsX_pos_of_pent_face h1 h2 ⟨by linarith, by linarith⟩
    have hu3 : ∀ z, (tBox boxPh1BQProCut).mem z → 0 < upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h2 := mem_tBox_coord_ph hz 2; have h4 := mem_tBox_coord_ph hz 4
      simp only [boxPh1BQProCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h2 h4
      exact upsX_pos_of_pent_face h0 h2 ⟨by linarith, by linarith⟩
    have hea : ∀ z, (tBox boxPh1BQProCut).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2
      have h3 := mem_tBox_coord_ph hz 3; have h4 := mem_tBox_coord_ph hz 4; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1BQProCut, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h1 h2 h3 h4 h5
      exact twoEulerAY_pos_of_pent_ear h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, h4.2⟩ ⟨by linarith, h5.2⟩
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
    have hres := lagrangeDirect_pos_ph (mkQ 11 80) (mkQ (-2) 25) (mkQ (-152) 1000)
      cHalfSubPhLag cTwoDihPhLag cR1PhLag c0EffPh1BQProCut
      ph_siMem_halfSubLag ph_siMem_twoDihLag (V2Sound.siMem_packQR56 _) (ph_siMem_c0EffLagPh _)
      boxPh1BQProCut [(1, 2)] treePh1BQProCut hpos hu1 hu2 hu3 hea certPh1BQProCut x hx hsym
    have hcd : (qrToQ (mkQ 11 80) : ℝ) = 11 / 80 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hr1 : (qrToQ (mkQ (-2) 25) : ℝ) = -(2 / 25 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hc0 : (qrToQ (mkQ (-152) 1000) : ℝ) = -(152 / 1000 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp only [hcd, hr1, hc0, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    have hF0 : (152 / 1000 : ℝ) ≤ lagrangeF56 a1 a2 a3 (301 / 100) a5 a6 := by unfold lagrangeF56; linarith
    have hD0 : 0 < deltaY a1 a2 a3 (301 / 100) a5 a6 :=
      deltaY_pos_1AMidPro_full_ph ha1 ha2 ha3 ⟨by norm_num, le_rfl⟩ ha5 ha6
    exact lagrangeF56_ge_of_y4_lo ha1 ha2 ha3 (by norm_num) ha4 ⟨by linarith, ha5.2⟩ ⟨by linarith, ha6.2⟩ hD0 haD
      (ph_lagNum1_pos ha1 ha2 ha3 ⟨by linarith, ha5.2⟩ ⟨by linarith, ha6.2⟩) hF0 (by norm_num)
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 hD h23
  · rw [lagrangeF56_swap23]
    have hD' : 0 ≤ deltaY y1 y3 y2 y4 y6 y5 := by
      have : deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
      linarith
    exact hmain y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 hD' h32

theorem ph_1BQCut_sym_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (1285 / 10000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  rw [← lagrangeF56_swap23]
  have hD' : 0 ≤ deltaY y1 y3 y2 y4 y6 y5 := by
    have : deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    linarith
  exact ph_1BQCut_ge h1 h3 h2 h4 h6 h5 hD'

theorem ph_1BQCutDiag_sym_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 301 / 100 ≤ y4) (h5 : 7071 / 2500 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (1465 / 10000 : ℝ) ≤ lagrangeF56 y1 y2 y3 y4 y5 y6 := by
  rw [← lagrangeF56_swap23]
  have hD' : 0 ≤ deltaY y1 y3 y2 y4 y6 y5 := by
    have : deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    linarith
  exact ph_1BQCutDiag_ge h1 h3 h2 h4 h6 h5 hD'

end Kepler.Text.Local.PentHexDirect
