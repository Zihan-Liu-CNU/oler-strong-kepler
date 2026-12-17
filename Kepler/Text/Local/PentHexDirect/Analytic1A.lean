/-
  Kepler.Text.Local.PentHexDirect.Analytic1A

  Analytic Bridge for Shared Derivatives (`dy5`, `dy4`, `dy4_pro`) and ALL FIVE `1A` Bounds
  across `std5`, `pent_diag`, `pent_pro`, and `std6`:
  - `ph_1AEar_ge`     (`≥ 103/1000  = 0.1030`)
  - `ph_1AEarDiag_ge` (`≥ 1135/10000 = 0.1135`)
  - `ph_1AMid_ge`     (`≥ 2759/10000 = 0.2759`)
  - `ph_1AMidDiag_ge` (`≥ 43/100    = 0.4300`)
  - `ph_1AMidPro_ge`  (`≥ 44/100    = 0.4400`)

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto*` imports.
-/
module

public import Kepler.Text.Local.PentHexDirect.CertSoundFolds56A
public import Kepler.Text.Local.PentHexDirect.CertSoundDirect56
public import Kepler.Text.Local.PentHexDirect.Shards.CertSmall
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1AEar
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1AEarDiag
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1AMid
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1AMidDiag
public import Kepler.Text.Local.PentHexDirect.Shards.Cert1AMidPro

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

/-! ## 1. Shared Box-Membership & 64-Corner `LpDeltaCond` Builders -/

theorem mem_tBox_of_6_ph {b : CBox6} {x : Fin 6 → ℝ}
    (h0 : (qrToQ (b.lo 0) : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ (b.hi 0) : ℝ))
    (h1 : (qrToQ (b.lo 1) : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ (b.hi 1) : ℝ))
    (h2 : (qrToQ (b.lo 2) : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ (b.hi 2) : ℝ))
    (h3 : (qrToQ (b.lo 3) : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ (b.hi 3) : ℝ))
    (h4 : (qrToQ (b.lo 4) : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ (b.hi 4) : ℝ))
    (h5 : (qrToQ (b.lo 5) : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ (b.hi 5) : ℝ)) :
    (tBox b).mem x := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

lemma mem_tBox_coord_ph {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (i : Fin 6) :
    (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ) := hx i

lemma vec6_0_ph (a b c d e f : OxI.QR) : Kepler.Nli.Engines.OxCompact.vec6 a b c d e f 0 = a := rfl
lemma vec6_1_ph (a b c d e f : OxI.QR) : Kepler.Nli.Engines.OxCompact.vec6 a b c d e f 1 = b := rfl
lemma vec6_2_ph (a b c d e f : OxI.QR) : Kepler.Nli.Engines.OxCompact.vec6 a b c d e f 2 = c := rfl
lemma vec6_3_ph (a b c d e f : OxI.QR) : Kepler.Nli.Engines.OxCompact.vec6 a b c d e f 3 = d := rfl
lemma vec6_4_ph (a b c d e f : OxI.QR) : Kepler.Nli.Engines.OxCompact.vec6 a b c d e f 4 = e := rfl
lemma vec6_5_ph (a b c d e f : OxI.QR) : Kepler.Nli.Engines.OxCompact.vec6 a b c d e f 5 = f := rfl

lemma qr_val_2_ph : (qrToQ ⟨(2 : Int), 0⟩ : ℝ) = 2 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
lemma qr_val_252_ph : (qrToQ ⟨(63 : Int), 24⟩ : ℝ) = 63 / 25 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
lemma qr_val_28284_ph : (qrToQ ⟨(7071 : Int), 2499⟩ : ℝ) = 7071 / 2500 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
lemma qr_val_301_ph : (qrToQ ⟨(301 : Int), 99⟩ : ℝ) = 301 / 100 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
lemma qr_val_3237_ph : (qrToQ ⟨(3237 : Int), 999⟩ : ℝ) = 3237 / 1000 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

lemma mem_std_y_ph {x : ℝ} (h : 2 ≤ x ∧ x ≤ 63 / 25) :
    ((40000 : ℤ) : ℝ) / (10000 : ℤ) ≤ x * x ∧ x * x ≤ ((63504 : ℤ) : ℝ) / (10000 : ℤ) := by
  push_cast; constructor <;> nlinarith

lemma mem_eq2_4_ph {x : ℝ} (h : 2 ≤ x ∧ x ≤ 2) :
    ((40000 : ℤ) : ℝ) / (10000 : ℤ) ≤ x * x ∧ x * x ≤ ((40000 : ℤ) : ℝ) / (10000 : ℤ) := by
  push_cast; constructor <;> nlinarith

lemma mem_eq252_4_ph {x : ℝ} (h : 63 / 25 ≤ x ∧ x ≤ 63 / 25) :
    ((63504 : ℤ) : ℝ) / (10000 : ℤ) ≤ x * x ∧ x * x ≤ ((63504 : ℤ) : ℝ) / (10000 : ℤ) := by
  push_cast; constructor <;> nlinarith

lemma mem_d252_301_4_ph {x : ℝ} (h : 63 / 25 ≤ x ∧ x ≤ 301 / 100) :
    ((63504 : ℤ) : ℝ) / (10000 : ℤ) ≤ x * x ∧ x * x ≤ ((90601 : ℤ) : ℝ) / (10000 : ℤ) := by
  push_cast; constructor <;> nlinarith

lemma mem_d28284_301_4_ph {x : ℝ} (h : 7071 / 2500 ≤ x ∧ x ≤ 301 / 100) :
    ((79998 : ℤ) : ℝ) / (10000 : ℤ) ≤ x * x ∧ x * x ≤ ((90601 : ℤ) : ℝ) / (10000 : ℤ) := by
  push_cast; constructor <;> nlinarith

lemma mem_eq301_4_ph {x : ℝ} (h : 301 / 100 ≤ x ∧ x ≤ 301 / 100) :
    ((90601 : ℤ) : ℝ) / (10000 : ℤ) ≤ x * x ∧ x * x ≤ ((90601 : ℤ) : ℝ) / (10000 : ℤ) := by
  push_cast; constructor <;> nlinarith

lemma shift_hi_of_d4_lt_ph {y d4 D B : ℝ}
    (hy : 0 < y) (hD : 0 < D) (hd4 : d4 < B) (hB : B ≤ y * (Real.sqrt D * 2)) :
    -1 < -d4 * (y * (Real.sqrt D * 2))⁻¹ := by
  have hden : 0 < y * (Real.sqrt D * 2) := by positivity
  rw [← div_eq_mul_inv, lt_div_iff₀ hden]; linarith

lemma shift_lo_of_neg_d4_lt_ph {y d4 D B : ℝ}
    (hy : 0 < y) (hD : 0 < D) (hnd4 : -d4 < B) (hB : B ≤ y * (Real.sqrt D * 2)) :
    -d4 * (y * (Real.sqrt D * 2))⁻¹ < 1 := by
  have hden : 0 < y * (Real.sqrt D * 2) := by positivity
  rw [← div_eq_mul_inv, div_lt_iff₀ hden]; linarith

theorem mk_lpCond_quad5_ph {root : CBox6} (D cD m0 B0 B1 B2 : ℤ)
    (l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℤ)
    (hD : 0 < D) (hcD : 0 < cD)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5)
    (hy_ge2 : ∀ x, (tBox root).mem x → 2 ≤ x 0 ∧ 2 ≤ x 1 ∧ 2 ≤ x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5)
    (hsq : ∀ x, (tBox root).mem x →
      ((l0 : ℝ) / D ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ (h0 : ℝ) / D) ∧
      ((l1 : ℝ) / D ≤ x 1 * x 1 ∧ x 1 * x 1 ≤ (h1 : ℝ) / D) ∧
      ((l2 : ℝ) / D ≤ x 2 * x 2 ∧ x 2 * x 2 ≤ (h2 : ℝ) / D) ∧
      ((l3 : ℝ) / D ≤ x 3 * x 3 ∧ x 3 * x 3 ≤ (h3 : ℝ) / D) ∧
      ((l4 : ℝ) / D ≤ x 4 * x 4 ∧ x 4 * x 4 ≤ (h4 : ℝ) / D) ∧
      ((l5 : ℝ) / D ≤ x 5 * x 5 ∧ x 5 * x 5 ≤ (h5 : ℝ) / D))
    (hchkD : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (cD * D * D * D < deltaXZ5 a1 a2 a3 a4 a5 a6))
      l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 = true)
    (hchk0 : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (d4TanZ5 m0 a1 a2 a3 a4 a5 a6 < B0 * D * D))
      l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 = true)
    (hchk1 : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (-deltaX4Z5 a1 a2 a3 a4 a5 a6 < B1 * D * D))
      l1 h1 l2 h2 l0 h0 l4 h4 l5 h5 l3 h3 = true)
    (hchk2 : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (-deltaX4Z5 a1 a2 a3 a4 a5 a6 < B2 * D * D))
      l2 h2 l0 h0 l1 h1 l5 h5 l3 h3 l4 h4 = true)
    (hB0 : (B0 : ℝ) ≤ 4 * Real.sqrt (cD : ℝ))
    (hB1 : (B1 : ℝ) ≤ 4 * Real.sqrt (cD : ℝ))
    (hB2 : (B2 : ℝ) ≤ 4 * Real.sqrt (cD : ℝ)) :
    LpDeltaCondQuad5 root where
  coord_pos := fun x hx i => by
    obtain ⟨hy0, hy1, hy2, hy3, hy4, hy5⟩ := hy_ge2 x hx
    match i with
    | 0 => linarith | 1 => linarith | 2 => linarith | 3 => exact hy3 | 4 => exact hy4 | 5 => exact hy5
  delta_pos := fun x hx => by
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hsq x hx
    have h := deltaX_gt_of_allCorners5 D cD l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hl0 hl1 hl2 hl3 hl4 hl5 hchkD s0 s1 s2 s3 s4 s5
    exact lt_trans (by exact_mod_cast hcD) h
  shift_hi_0 := fun x hx => by
    obtain ⟨hy0, _, _, _, _, _⟩ := hy_ge2 x hx
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hsq x hx
    have hDgt := deltaX_gt_of_allCorners5 D cD l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hl0 hl1 hl2 hl3 hl4 hl5 hchkD s0 s1 s2 s3 s4 s5
    have hd4 := deltaX4_lt_of_allCorners5 D m0 B0 l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hchk0 s0 s1 s2 s3 s4 s5
    have hsq_le : Real.sqrt (cD : ℝ) ≤ Real.sqrt (deltaXY x) := Real.sqrt_le_sqrt hDgt.le
    have hDpos : 0 < deltaXY x := lt_trans (by exact_mod_cast hcD) hDgt
    exact shift_hi_of_d4_lt_ph (by linarith) hDpos hd4 (by nlinarith [Real.sqrt_nonneg (cD : ℝ)])
  shift_lo_1 := fun x hx => by
    obtain ⟨_, hy1, _, _, _, _⟩ := hy_ge2 x hx
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hsq x hx
    have hDgt := deltaX_gt_of_allCorners5 D cD l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hl0 hl1 hl2 hl3 hl4 hl5 hchkD s0 s1 s2 s3 s4 s5
    have hnd4 := negDeltaX4_lt_of_allCorners5 D B1 l1 h1 l2 h2 l0 h0 l4 h4 l5 h5 l3 h3 hD hchk1 s1 s2 s0 s4 s5 s3
    have hsq_le : Real.sqrt (cD : ℝ) ≤ Real.sqrt (deltaXY x) := Real.sqrt_le_sqrt hDgt.le
    have hDpos : 0 < deltaXY x := lt_trans (by exact_mod_cast hcD) hDgt
    exact shift_lo_of_neg_d4_lt_ph (by linarith) hDpos hnd4 (by nlinarith [Real.sqrt_nonneg (cD : ℝ)])
  shift_lo_2 := fun x hx => by
    obtain ⟨_, _, hy2, _, _, _⟩ := hy_ge2 x hx
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hsq x hx
    have hDgt := deltaX_gt_of_allCorners5 D cD l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hl0 hl1 hl2 hl3 hl4 hl5 hchkD s0 s1 s2 s3 s4 s5
    have hnd4 := negDeltaX4_lt_of_allCorners5 D B2 l2 h2 l0 h0 l1 h1 l5 h5 l3 h3 l4 h4 hD hchk2 s2 s0 s1 s5 s3 s4
    have hsq_le : Real.sqrt (cD : ℝ) ≤ Real.sqrt (deltaXY x) := Real.sqrt_le_sqrt hDgt.le
    have hDpos : 0 < deltaXY x := lt_trans (by exact_mod_cast hcD) hDgt
    exact shift_lo_of_neg_d4_lt_ph (by linarith) hDpos hnd4 (by nlinarith [Real.sqrt_nonneg (cD : ℝ)])

theorem mk_lpCond_sigLe1_ph {root : CBox6} (D cD B0 : ℤ)
    (l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 : ℤ)
    (hD : 0 < D) (hcD : 0 < cD)
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hl4 : 0 ≤ l4) (hl5 : 0 ≤ l5)
    (hy_ge2 : ∀ x, (tBox root).mem x → 2 ≤ x 0 ∧ 2 ≤ x 1 ∧ 2 ≤ x 2 ∧ 0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5)
    (hsq : ∀ x, (tBox root).mem x →
      ((l0 : ℝ) / D ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ (h0 : ℝ) / D) ∧
      ((l1 : ℝ) / D ≤ x 1 * x 1 ∧ x 1 * x 1 ≤ (h1 : ℝ) / D) ∧
      ((l2 : ℝ) / D ≤ x 2 * x 2 ∧ x 2 * x 2 ≤ (h2 : ℝ) / D) ∧
      ((l3 : ℝ) / D ≤ x 3 * x 3 ∧ x 3 * x 3 ≤ (h3 : ℝ) / D) ∧
      ((l4 : ℝ) / D ≤ x 4 * x 4 ∧ x 4 * x 4 ≤ (h4 : ℝ) / D) ∧
      ((l5 : ℝ) / D ≤ x 5 * x 5 ∧ x 5 * x 5 ≤ (h5 : ℝ) / D))
    (hchkD : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (cD * D * D * D < deltaXZ5 a1 a2 a3 a4 a5 a6))
      l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 = true)
    (hchk0 : allCorners6_5 (fun a1 a2 a3 a4 a5 a6 => decide (-deltaX4Z5 a1 a2 a3 a4 a5 a6 < B0 * D * D))
      l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 = true)
    (hB0 : (B0 : ℝ) ≤ 4 * Real.sqrt (cD : ℝ)) :
    LpDeltaCondSigLe1 root where
  coord_pos := fun x hx i => by
    obtain ⟨hy0, hy1, hy2, hy3, hy4, hy5⟩ := hy_ge2 x hx
    match i with
    | 0 => linarith | 1 => linarith | 2 => linarith | 3 => exact hy3 | 4 => exact hy4 | 5 => exact hy5
  delta_pos := fun x hx => by
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hsq x hx
    have h := deltaX_gt_of_allCorners5 D cD l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hl0 hl1 hl2 hl3 hl4 hl5 hchkD s0 s1 s2 s3 s4 s5
    exact lt_trans (by exact_mod_cast hcD) h
  shift_lo_0 := fun x hx => by
    obtain ⟨hy0, _, _, _, _, _⟩ := hy_ge2 x hx
    obtain ⟨s0, s1, s2, s3, s4, s5⟩ := hsq x hx
    have hDgt := deltaX_gt_of_allCorners5 D cD l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hl0 hl1 hl2 hl3 hl4 hl5 hchkD s0 s1 s2 s3 s4 s5
    have hnd4 := negDeltaX4_lt_of_allCorners5 D B0 l0 h0 l1 h1 l2 h2 l3 h3 l4 h4 l5 h5 hD hchk0 s0 s1 s2 s3 s4 s5
    have hsq_le : Real.sqrt (cD : ℝ) ≤ Real.sqrt (deltaXY x) := Real.sqrt_le_sqrt hDgt.le
    have hDpos : 0 < deltaXY x := lt_trans (by exact_mod_cast hcD) hDgt
    exact shift_lo_of_neg_d4_lt_ph (by linarith) hDpos hnd4 (by nlinarith [Real.sqrt_nonneg (cD : ℝ)])

/-! ## 2. Full 6D `deltaY > 0` & Certified `dy5` / `dy4` / `dy4_pro` Bounds -/

theorem deltaY_pos_1AEar_full_ph {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have h := deltaX_gt_of_allCorners5 10000 25 40000 63504 40000 63504 40000 63504 63504 90601 40000 63504 40000 63504
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (mem_std_y_ph h1) (mem_std_y_ph h2) (mem_std_y_ph h3) (mem_d252_301_4_ph h4) (mem_std_y_ph h5) (mem_std_y_ph h6)
  norm_num at h; unfold deltaY; linarith

theorem deltaY_pos_1AMid_full_ph {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have h := deltaX_gt_of_allCorners5 10000 100 40000 63504 40000 63504 40000 63504 40000 63504 63504 90601 63504 90601
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (mem_std_y_ph h1) (mem_std_y_ph h2) (mem_std_y_ph h3) (mem_std_y_ph h4) (mem_d252_301_4_ph h5) (mem_d252_301_4_ph h6)
  norm_num at h; unfold deltaY; linarith

theorem deltaY_pos_1AMidPro_full_ph {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have h := deltaX_gt_of_allCorners5 10000 144 40000 63504 40000 63504 40000 63504 63504 90601 63504 90601 63504 90601
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (mem_std_y_ph h1) (mem_std_y_ph h2) (mem_std_y_ph h3) (mem_d252_301_4_ph h4) (mem_d252_301_4_ph h5) (mem_d252_301_4_ph h6)
  norm_num at h; unfold deltaY; linarith

theorem ph_dy5_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 y4) := by
  let x : Fin 6 → ℝ := ![y1, y2, y3, y4, y5, y6]
  have hx : (tBox boxPhDy5).mem x := mem_tBox_of_6_ph
    (by simpa [boxPhDy5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h1)
    (by simpa [boxPhDy5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h2)
    (by simpa [boxPhDy5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h3)
    (by simpa [boxPhDy5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using h4)
    (by simpa [boxPhDy5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h5)
    (by simpa [boxPhDy5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using h6)
  have hpos : ∀ z, (tBox boxPhDy5).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
    have hi := mem_tBox_coord_ph hz i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [boxPhDy5, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at hi; linarith
  have hres := cleanDeriv_pos_flat56_5 1 false (mkQ 0 1) mkPhDy5 (fun _ _ => rfl)
    boxPhDy5 [] treePhDy5 hpos certPhDy5 x hx (by simp)
  have h0q : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  simpa only [cleanDerivTarget, h0q, Bool.false_eq_true, ↓reduceIte, Fin.val_one, Fin.val_zero,
    add_zero, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hres

theorem ph_dy4_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  have hmain : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a4 ∧ a4 ≤ 63 / 25) → (63 / 25 ≤ a5 ∧ a5 ≤ 301 / 100) → (63 / 25 ≤ a6 ∧ a6 ≤ 301 / 100) →
      a2 ≤ a3 →
      0 < num1 (rho a1) (rho a2) (rho a3) (xrr a2 a3 a4) (xrr a1 a3 a5) (xrr a1 a2 a6) := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 h23
    let x : Fin 6 → ℝ := ![a1, a2, a3, a4, a5, a6]
    have hx : (tBox boxPhDy4).mem x := mem_tBox_of_6_ph
      (by simpa [boxPhDy4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPhDy4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPhDy4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simpa [boxPhDy4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha4)
      (by simpa [boxPhDy4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using ha5)
      (by simpa [boxPhDy4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using ha6)
    have hpos : ∀ z, (tBox boxPhDy4).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      have hi := mem_tBox_coord_ph hz i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp only [boxPhDy4, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at hi; linarith
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
    have hres := cleanDeriv_pos_flat56_5 0 false (mkQ 0 1) mkPhDy4 (fun _ _ => rfl)
      boxPhDy4 [(1, 2)] treePhDy4 hpos certPhDy4 x hx hsym
    have h0q : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simpa only [cleanDerivTarget, h0q, Bool.false_eq_true, ↓reduceIte, Fin.val_zero,
      add_zero, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hres
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h23
  · have hsw := hmain y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 h32
    have hxrr_sym : xrr y3 y2 y4 = xrr y2 y3 y4 := by unfold xrr; ring
    rw [hxrr_sym] at hsw
    have hnum_sym : num1 (rho y1) (rho y3) (rho y2) (xrr y2 y3 y4) (xrr y1 y2 y6) (xrr y1 y3 y5) =
        num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by unfold num1; ring
    linarith

theorem ph_dy4_pro_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    0 < num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
  have hmain : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (63 / 25 ≤ a4 ∧ a4 ≤ 301 / 100) → (63 / 25 ≤ a5 ∧ a5 ≤ 301 / 100) → (63 / 25 ≤ a6 ∧ a6 ≤ 301 / 100) →
      a2 ≤ a3 →
      0 < num1 (rho a1) (rho a2) (rho a3) (xrr a2 a3 a4) (xrr a1 a3 a5) (xrr a1 a2 a6) := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 h23
    let x : Fin 6 → ℝ := ![a1, a2, a3, a4, a5, a6]
    have hx : (tBox boxPhDy4Pro).mem x := mem_tBox_of_6_ph
      (by simpa [boxPhDy4Pro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPhDy4Pro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPhDy4Pro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simpa [boxPhDy4Pro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using ha4)
      (by simpa [boxPhDy4Pro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using ha5)
      (by simpa [boxPhDy4Pro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using ha6)
    have hpos : ∀ z, (tBox boxPhDy4Pro).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      have hi := mem_tBox_coord_ph hz i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp only [boxPhDy4Pro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at hi; linarith
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
    have hres := cleanDeriv_pos_flat56_5 0 false (mkQ 0 1) mkPhDy4 (fun _ _ => rfl)
      boxPhDy4Pro [(1, 2)] treePhDy4Pro hpos certPhDy4Pro x hx hsym
    have h0q : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simpa only [cleanDerivTarget, h0q, Bool.false_eq_true, ↓reduceIte, Fin.val_zero,
      add_zero, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hres
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h23
  · have hsw := hmain y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 h32
    have hxrr_sym : xrr y3 y2 y4 = xrr y2 y3 y4 := by unfold xrr; ring
    rw [hxrr_sym] at hsw
    have hnum_sym : num1 (rho y1) (rho y3) (rho y2) (xrr y2 y3 y4) (xrr y1 y2 y6) (xrr y1 y3 y5) =
        num1 (rho y1) (rho y2) (rho y3) (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) := by unfold num1; ring
    linarith

/-! ## 3. All Five Certified `1A` Lower Bounds -/

private lemma eulerTaum_zero_eq (c0 : ℝ) (x : Fin 6 → ℝ) :
    eulerTaumTarget 0 c0 (fun _ => 0) x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + c0 := by
  unfold eulerTaumTarget; simp

private theorem ph_1AEar_base_ge {y1 y2 y3 y4 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) :
    (103 / 1000 : ℝ) ≤ taum y1 y2 y3 y4 2 2 := by
  have hmain : ∀ a1 a2 a3 a4 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (63 / 25 ≤ a4 ∧ a4 ≤ 301 / 100) → a2 ≤ a3 → (103 / 1000 : ℝ) ≤ taum a1 a2 a3 a4 2 2 := by
    intro a1 a2 a3 a4 ha1 ha2 ha3 ha4 h23
    have hpos : ∀ z, (tBox boxPh1AEar).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      have hi := mem_tBox_coord_ph hz i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp only [boxPh1AEar, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at hi; linarith
    let x : Fin 6 → ℝ := ![a1, a2, a3, a4, 2, 2]
    have hx : (tBox boxPh1AEar).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh1AEar, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh1AEar, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh1AEar, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simpa [boxPh1AEar, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using ha4)
      (by simp [boxPh1AEar, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, x])
      (by simp [boxPh1AEar, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, x])
    have hu1 : ∀ z, (tBox boxPh1AEar).mem z → 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1AEar, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph] at h0 h1 h5
      exact upsX_pos_of_pent_face h0 h1 ⟨h5.1, by linarith⟩
    have hu2 : ∀ z, (tBox boxPh1AEar).mem z → 0 < upsX (z 1 * z 1) (z 2 * z 2) (z 3 * z 3) := fun z hz => by
      have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2; have h3 := mem_tBox_coord_ph hz 3
      simp only [boxPh1AEar, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h1 h2 h3
      exact upsX_pos_of_pent_face h1 h2 ⟨by linarith, by linarith⟩
    have hu3 : ∀ z, (tBox boxPh1AEar).mem z → 0 < upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h2 := mem_tBox_coord_ph hz 2; have h4 := mem_tBox_coord_ph hz 4
      simp only [boxPh1AEar, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph] at h0 h2 h4
      exact upsX_pos_of_pent_face h0 h2 ⟨h4.1, by linarith⟩
    have hea : ∀ z, (tBox boxPh1AEar).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2
      have h3 := mem_tBox_coord_ph hz 3; have h4 := mem_tBox_coord_ph hz 4; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1AEar, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h1 h2 h3 h4 h5
      exact twoEulerAY_pos_of_pent_ear h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
    have hres := euler1ADirect_pos_ph (mkQ (-103) 1000) c0EffPh1AEar
      (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) ph_siMem_sol0)
      boxPh1AEar [(1, 2)] treePh1AEar hpos hu1 hu2 hu3 hea certPh1AEar x hx hsym
    have hc0 : (qrToQ (mkQ (-103) 1000) : ℝ) = -(103 / 1000 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    rw [hc0] at hres
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres; linarith
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y4 h1 h2 h3 h4 h23
  · rw [taum_swap23_5]; exact hmain y1 y3 y2 y4 h1 h3 h2 h4 h32

theorem ph_1AEar_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (103 / 1000 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 := by
  have hbase := ph_1AEar_base_ge h1 h2 h3 h4
  have hstep1 : taum y1 y2 y3 y4 2 2 ≤ taum y1 y2 y3 y4 y5 2 :=
    taum_mono_y5_5 y1 y2 y3 y4 2 y5 2 (by linarith) (by linarith) (by linarith) (by norm_num) h5.1
      (fun t ht => deltaY_pos_1AEar_full_ph h1 h2 h3 h4 ⟨ht.1, le_trans ht.2 h5.2⟩ ⟨le_rfl, by norm_num⟩)
      (fun t ht => upsX_pos_of_pent_face h3 h1 ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => ph_dy5_pos h1 h2 h3 h4 ⟨ht.1, le_trans ht.2 h5.2⟩ ⟨le_rfl, by norm_num⟩)
  have hstep2 : taum y1 y2 y3 y4 y5 2 ≤ taum y1 y2 y3 y4 y5 y6 := by
    rw [← taum_swap23_5 y1 y2 y3 y4 y5 2, ← taum_swap23_5 y1 y2 y3 y4 y5 y6]
    exact taum_mono_y5_5 y1 y3 y2 y4 2 y6 y5 (by linarith) (by linarith) (by linarith) (by norm_num) h6.1
      (fun t ht => deltaY_pos_1AEar_full_ph h1 h3 h2 h4 ⟨ht.1, le_trans ht.2 h6.2⟩ h5)
      (fun t ht => upsX_pos_of_pent_face h2 h1 ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => ph_dy5_pos h1 h3 h2 h4 ⟨ht.1, le_trans ht.2 h6.2⟩ h5)
  linarith

private theorem ph_1AEarDiag_base_ge {y1 y2 y3 y4 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 7071 / 2500 ≤ y4 ∧ y4 ≤ 301 / 100) :
    (1135 / 10000 : ℝ) ≤ taum y1 y2 y3 y4 2 2 := by
  have hmain : ∀ a1 a2 a3 a4 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (7071 / 2500 ≤ a4 ∧ a4 ≤ 301 / 100) → a2 ≤ a3 → (1135 / 10000 : ℝ) ≤ taum a1 a2 a3 a4 2 2 := by
    intro a1 a2 a3 a4 ha1 ha2 ha3 ha4 h23
    have hpos : ∀ z, (tBox boxPh1AEarDiag).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      have hi := mem_tBox_coord_ph hz i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp only [boxPh1AEarDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_28284_ph, qr_val_301_ph] at hi; linarith
    let x : Fin 6 → ℝ := ![a1, a2, a3, a4, 2, 2]
    have hx : (tBox boxPh1AEarDiag).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh1AEarDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh1AEarDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh1AEarDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simpa [boxPh1AEarDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_28284_ph, qr_val_301_ph, x] using ha4)
      (by simp [boxPh1AEarDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, x])
      (by simp [boxPh1AEarDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, x])
    have hu1 : ∀ z, (tBox boxPh1AEarDiag).mem z → 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1AEarDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph] at h0 h1 h5
      exact upsX_pos_of_pent_face h0 h1 ⟨h5.1, by linarith⟩
    have hu2 : ∀ z, (tBox boxPh1AEarDiag).mem z → 0 < upsX (z 1 * z 1) (z 2 * z 2) (z 3 * z 3) := fun z hz => by
      have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2; have h3 := mem_tBox_coord_ph hz 3
      simp only [boxPh1AEarDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_28284_ph, qr_val_301_ph] at h1 h2 h3
      exact upsX_pos_of_pent_face h1 h2 ⟨by linarith, by linarith⟩
    have hu3 : ∀ z, (tBox boxPh1AEarDiag).mem z → 0 < upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h2 := mem_tBox_coord_ph hz 2; have h4 := mem_tBox_coord_ph hz 4
      simp only [boxPh1AEarDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph] at h0 h2 h4
      exact upsX_pos_of_pent_face h0 h2 ⟨h4.1, by linarith⟩
    have hea : ∀ z, (tBox boxPh1AEarDiag).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2
      have h3 := mem_tBox_coord_ph hz 3; have h4 := mem_tBox_coord_ph hz 4; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1AEarDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_28284_ph, qr_val_301_ph] at h0 h1 h2 h3 h4 h5
      exact twoEulerAY_pos_of_pent_ear h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
    have hres := euler1ADirect_pos_ph (mkQ (-1135) 10000) c0EffPh1AEarDiag
      (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) ph_siMem_sol0)
      boxPh1AEarDiag [(1, 2)] treePh1AEarDiag hpos hu1 hu2 hu3 hea certPh1AEarDiag x hx hsym
    have hc0 : (qrToQ (mkQ (-1135) 10000) : ℝ) = -(1135 / 10000 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    rw [hc0] at hres
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres; linarith
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y4 h1 h2 h3 h4 h23
  · rw [taum_swap23_5]; exact hmain y1 y3 y2 y4 h1 h3 h2 h4 h32

theorem ph_1AEarDiag_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 7071 / 2500 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (1135 / 10000 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 := by
  have h4' : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100 := ⟨by linarith, h4.2⟩
  have hbase := ph_1AEarDiag_base_ge h1 h2 h3 h4
  have hstep1 : taum y1 y2 y3 y4 2 2 ≤ taum y1 y2 y3 y4 y5 2 :=
    taum_mono_y5_5 y1 y2 y3 y4 2 y5 2 (by linarith) (by linarith) (by linarith) (by norm_num) h5.1
      (fun t ht => deltaY_pos_1AEar_full_ph h1 h2 h3 h4' ⟨ht.1, le_trans ht.2 h5.2⟩ ⟨le_rfl, by norm_num⟩)
      (fun t ht => upsX_pos_of_pent_face h3 h1 ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => ph_dy5_pos h1 h2 h3 h4' ⟨ht.1, le_trans ht.2 h5.2⟩ ⟨le_rfl, by norm_num⟩)
  have hstep2 : taum y1 y2 y3 y4 y5 2 ≤ taum y1 y2 y3 y4 y5 y6 := by
    rw [← taum_swap23_5 y1 y2 y3 y4 y5 2, ← taum_swap23_5 y1 y2 y3 y4 y5 y6]
    exact taum_mono_y5_5 y1 y3 y2 y4 2 y6 y5 (by linarith) (by linarith) (by linarith) (by norm_num) h6.1
      (fun t ht => deltaY_pos_1AEar_full_ph h1 h3 h2 h4' ⟨ht.1, le_trans ht.2 h6.2⟩ h5)
      (fun t ht => upsX_pos_of_pent_face h2 h1 ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => ph_dy5_pos h1 h3 h2 h4' ⟨ht.1, le_trans ht.2 h6.2⟩ h5)
  linarith

private theorem ph_1AMid_base_ge {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    (2759 / 10000 : ℝ) ≤ taum y1 y2 y3 2 y5 y6 := by
  have hmain : ∀ a1 a2 a3 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (63 / 25 ≤ a5 ∧ a5 ≤ 301 / 100) → (63 / 25 ≤ a6 ∧ a6 ≤ 301 / 100) → a2 ≤ a3 →
      (2759 / 10000 : ℝ) ≤ taum a1 a2 a3 2 a5 a6 := by
    intro a1 a2 a3 a5 a6 ha1 ha2 ha3 ha5 ha6 h23
    have hpos : ∀ z, (tBox boxPh1AMid).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      have hi := mem_tBox_coord_ph hz i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp only [boxPh1AMid, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at hi; linarith
    let x : Fin 6 → ℝ := ![a1, a2, a3, 2, a5, a6]
    have hx : (tBox boxPh1AMid).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh1AMid, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh1AMid, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh1AMid, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPh1AMid, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, x])
      (by simpa [boxPh1AMid, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using ha5)
      (by simpa [boxPh1AMid, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using ha6)
    have hu1 : ∀ z, (tBox boxPh1AMid).mem z → 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1AMid, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h1 h5
      exact upsX_pos_of_pent_face h0 h1 ⟨by linarith, by linarith⟩
    have hu2 : ∀ z, (tBox boxPh1AMid).mem z → 0 < upsX (z 1 * z 1) (z 2 * z 2) (z 3 * z 3) := fun z hz => by
      have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2; have h3 := mem_tBox_coord_ph hz 3
      simp only [boxPh1AMid, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph] at h1 h2 h3
      exact upsX_pos_of_pent_face h1 h2 ⟨h3.1, by linarith⟩
    have hu3 : ∀ z, (tBox boxPh1AMid).mem z → 0 < upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h2 := mem_tBox_coord_ph hz 2; have h4 := mem_tBox_coord_ph hz 4
      simp only [boxPh1AMid, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h2 h4
      exact upsX_pos_of_pent_face h0 h2 ⟨by linarith, by linarith⟩
    have hea : ∀ z, (tBox boxPh1AMid).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2
      have h3 := mem_tBox_coord_ph hz 3; have h4 := mem_tBox_coord_ph hz 4; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1AMid, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h1 h2 h3 h4 h5
      exact twoEulerAY_pos_of_pent_mid h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
    have hres := euler1ADirect_pos_ph (mkQ (-2759) 10000) c0EffPh1AMid
      (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) ph_siMem_sol0)
      boxPh1AMid [(1, 2)] treePh1AMid hpos hu1 hu2 hu3 hea certPh1AMid x hx hsym
    have hc0 : (qrToQ (mkQ (-2759) 10000) : ℝ) = -(2759 / 10000 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    rw [hc0] at hres
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres; linarith
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y5 y6 h1 h2 h3 h5 h6 h23
  · rw [taum_swap23_5]; exact hmain y1 y3 y2 y6 y5 h1 h3 h2 h6 h5 h32

theorem ph_1AMid_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    (2759 / 10000 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 := by
  have hbase := ph_1AMid_base_ge h1 h2 h3 h5 h6
  have hmono := taum_mono_y4_5 y1 y2 y3 2 y4 y5 y6 (by linarith) (by linarith) (by linarith) (by norm_num) h4.1
    (fun t ht => deltaY_pos_1AMid_full_ph h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5 h6)
    (fun t ht => upsX_pos_of_pent_face h2 h3 ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => ph_dy4_pos h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5 h6)
  linarith

private theorem ph_1AMidDiag_base_ge {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 7071 / 2500 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 7071 / 2500 ≤ y6 ∧ y6 ≤ 301 / 100) :
    (43 / 100 : ℝ) ≤ taum y1 y2 y3 2 y5 y6 := by
  have hmain : ∀ a1 a2 a3 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (7071 / 2500 ≤ a5 ∧ a5 ≤ 301 / 100) → (7071 / 2500 ≤ a6 ∧ a6 ≤ 301 / 100) → a2 ≤ a3 →
      (43 / 100 : ℝ) ≤ taum a1 a2 a3 2 a5 a6 := by
    intro a1 a2 a3 a5 a6 ha1 ha2 ha3 ha5 ha6 h23
    have hpos : ∀ z, (tBox boxPh1AMidDiag).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      have hi := mem_tBox_coord_ph hz i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp only [boxPh1AMidDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_28284_ph, qr_val_301_ph] at hi; linarith
    let x : Fin 6 → ℝ := ![a1, a2, a3, 2, a5, a6]
    have hx : (tBox boxPh1AMidDiag).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh1AMidDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh1AMidDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh1AMidDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPh1AMidDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, x])
      (by simpa [boxPh1AMidDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_28284_ph, qr_val_301_ph, x] using ha5)
      (by simpa [boxPh1AMidDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_28284_ph, qr_val_301_ph, x] using ha6)
    have hu1 : ∀ z, (tBox boxPh1AMidDiag).mem z → 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1AMidDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_28284_ph, qr_val_301_ph] at h0 h1 h5
      exact upsX_pos_of_pent_face h0 h1 ⟨by linarith, by linarith⟩
    have hu2 : ∀ z, (tBox boxPh1AMidDiag).mem z → 0 < upsX (z 1 * z 1) (z 2 * z 2) (z 3 * z 3) := fun z hz => by
      have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2; have h3 := mem_tBox_coord_ph hz 3
      simp only [boxPh1AMidDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph] at h1 h2 h3
      exact upsX_pos_of_pent_face h1 h2 ⟨h3.1, by linarith⟩
    have hu3 : ∀ z, (tBox boxPh1AMidDiag).mem z → 0 < upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h2 := mem_tBox_coord_ph hz 2; have h4 := mem_tBox_coord_ph hz 4
      simp only [boxPh1AMidDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_28284_ph, qr_val_301_ph] at h0 h2 h4
      exact upsX_pos_of_pent_face h0 h2 ⟨by linarith, by linarith⟩
    have hea : ∀ z, (tBox boxPh1AMidDiag).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2
      have h3 := mem_tBox_coord_ph hz 3; have h4 := mem_tBox_coord_ph hz 4; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1AMidDiag, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_28284_ph, qr_val_301_ph] at h0 h1 h2 h3 h4 h5
      exact twoEulerAY_pos_of_pent_mid h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
    have hres := euler1ADirect_pos_ph (mkQ (-43) 100) c0EffPh1AMidDiag
      (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) ph_siMem_sol0)
      boxPh1AMidDiag [(1, 2)] treePh1AMidDiag hpos hu1 hu2 hu3 hea certPh1AMidDiag x hx hsym
    have hc0 : (qrToQ (mkQ (-43) 100) : ℝ) = -(43 / 100 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    rw [hc0] at hres
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres; linarith
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y5 y6 h1 h2 h3 h5 h6 h23
  · rw [taum_swap23_5]; exact hmain y1 y3 y2 y6 y5 h1 h3 h2 h6 h5 h32

theorem ph_1AMidDiag_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 7071 / 2500 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 7071 / 2500 ≤ y6 ∧ y6 ≤ 301 / 100) :
    (43 / 100 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 := by
  have h5' : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100 := ⟨by linarith, h5.2⟩
  have h6' : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100 := ⟨by linarith, h6.2⟩
  have hbase := ph_1AMidDiag_base_ge h1 h2 h3 h5 h6
  have hmono := taum_mono_y4_5 y1 y2 y3 2 y4 y5 y6 (by linarith) (by linarith) (by linarith) (by norm_num) h4.1
    (fun t ht => deltaY_pos_1AMid_full_ph h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5' h6')
    (fun t ht => upsX_pos_of_pent_face h2 h3 ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => ph_dy4_pos h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5' h6')
  linarith

private theorem ph_1AMidPro_base_ge {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    (44 / 100 : ℝ) ≤ taum y1 y2 y3 (63 / 25) y5 y6 := by
  have hmain : ∀ a1 a2 a3 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (63 / 25 ≤ a5 ∧ a5 ≤ 301 / 100) → (63 / 25 ≤ a6 ∧ a6 ≤ 301 / 100) → a2 ≤ a3 →
      (44 / 100 : ℝ) ≤ taum a1 a2 a3 (63 / 25) a5 a6 := by
    intro a1 a2 a3 a5 a6 ha1 ha2 ha3 ha5 ha6 h23
    have hpos : ∀ z, (tBox boxPh1AMidPro).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      have hi := mem_tBox_coord_ph hz i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp only [boxPh1AMidPro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at hi; linarith
    let x : Fin 6 → ℝ := ![a1, a2, a3, 63 / 25, a5, a6]
    have hx : (tBox boxPh1AMidPro).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh1AMidPro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh1AMidPro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simpa [boxPh1AMidPro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, x] using ha3)
      (by simp [boxPh1AMidPro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, x])
      (by simpa [boxPh1AMidPro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using ha5)
      (by simpa [boxPh1AMidPro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_252_ph, qr_val_301_ph, x] using ha6)
    have hu1 : ∀ z, (tBox boxPh1AMidPro).mem z → 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1AMidPro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h1 h5
      exact upsX_pos_of_pent_face h0 h1 ⟨by linarith, by linarith⟩
    have hu2 : ∀ z, (tBox boxPh1AMidPro).mem z → 0 < upsX (z 1 * z 1) (z 2 * z 2) (z 3 * z 3) := fun z hz => by
      have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2; have h3 := mem_tBox_coord_ph hz 3
      simp only [boxPh1AMidPro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph] at h1 h2 h3
      exact upsX_pos_of_pent_face h1 h2 ⟨by linarith, by linarith⟩
    have hu3 : ∀ z, (tBox boxPh1AMidPro).mem z → 0 < upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h2 := mem_tBox_coord_ph hz 2; have h4 := mem_tBox_coord_ph hz 4
      simp only [boxPh1AMidPro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h2 h4
      exact upsX_pos_of_pent_face h0 h2 ⟨by linarith, by linarith⟩
    have hea : ∀ z, (tBox boxPh1AMidPro).mem z → 0 < twoEulerAY (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z hz => by
      have h0 := mem_tBox_coord_ph hz 0; have h1 := mem_tBox_coord_ph hz 1; have h2 := mem_tBox_coord_ph hz 2
      have h3 := mem_tBox_coord_ph hz 3; have h4 := mem_tBox_coord_ph hz 4; have h5 := mem_tBox_coord_ph hz 5
      simp only [boxPh1AMidPro, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_252_ph, qr_val_301_ph] at h0 h1 h2 h3 h4 h5
      exact twoEulerAY_pos_of_pent_mid h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23
    have hres := euler1ADirect_pos_ph (mkQ (-44) 100) c0EffPh1AMidPro
      (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) ph_siMem_sol0)
      boxPh1AMidPro [(1, 2)] treePh1AMidPro hpos hu1 hu2 hu3 hea certPh1AMidPro x hx hsym
    have hc0 : (qrToQ (mkQ (-44) 100) : ℝ) = -(44 / 100 : ℝ) := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    rw [hc0] at hres
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres; linarith
  rcases le_total y2 y3 with h23 | h32
  · exact hmain y1 y2 y3 y5 y6 h1 h2 h3 h5 h6 h23
  · rw [taum_swap23_5]; exact hmain y1 y3 y2 y6 y5 h1 h3 h2 h6 h5 h32

theorem ph_1AMidPro_ge {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100) (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 301 / 100) :
    (44 / 100 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 := by
  have hbase := ph_1AMidPro_base_ge h1 h2 h3 h5 h6
  have hmono := taum_mono_y4_5 y1 y2 y3 (63 / 25) y4 y5 y6 (by linarith) (by linarith) (by linarith) (by norm_num) h4.1
    (fun t ht => deltaY_pos_1AMidPro_full_ph h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5 h6)
    (fun t ht => upsX_pos_of_pent_face h2 h3 ⟨by linarith [ht.1], by linarith [ht.2, h4.2]⟩)
    (fun t ht => ph_dy4_pro_pos h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5 h6)
  linarith

end Kepler.Text.Local.PentHexDirect
