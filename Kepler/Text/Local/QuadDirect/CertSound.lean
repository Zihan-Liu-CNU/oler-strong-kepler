/-
Kepler.Text.Local.QuadDirect.CertSound — Concrete 11-Certificate Real Inequalities for Pilot B4b.

Instantiates all 11 pure-kernel `Flat56` certificates (`CertSmall`, `CertIneq2`, `CertIneq4a`,
`CertIneq4b`, `CertIneq5`, `CertIneq3`) into 6 clean real-variable inequalities:
  1. `taum_nonneg_std3`     (`0 ≤ taum` on `[2, 63/25]^6`)
  2. `taum_ge_std4_lo`      (`103/1000 ≤ taum` for `y4 ∈ [63/25, 3]`)
  3. `taum_ge_qpro_std_lo`  (`0 ≤ taum + S` for `y4 ∈ [7071/2500, 61/20]`, std edges)
  4. `taum_ge_qpro_pro_lo`  (`0 ≤ taum - S` for `y4 ∈ [7071/2500, 61/20]`, 1 pro edge)
  5. `lagrangeF_ge_qdiag`   (`467/4000 ≤ lagrangeF` for ALL `y4 ≥ 3` with `0 ≤ deltaY`)
  6. `lagrangeF_ge_qpro_hi` (`487/4000 ≤ lagrangeF` for ALL `y4 ≥ 61/20` with `0 ≤ deltaY`, 1 pro edge)
plus 2 pure-kernel negative controls (`neg_ctl_bad_box`, `neg_ctl_unsplit_root`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Text.Local.QuadDirect.CertCore
public import Kepler.Text.Local.QuadDirect.CertCoreQuad
public import Kepler.Text.Local.QuadDirect.CertSoundAnalytic
public import Kepler.Text.Local.QuadDirect.CertSoundFolds
public import Kepler.Text.Local.QuadDirect.CertSoundDirect
public import Kepler.Text.Local.QuadDirect.CertSmall
public import Kepler.Text.Local.QuadDirect.Shards.CertIneq2
public import Kepler.Text.Local.QuadDirect.Shards.CertIneq4a
public import Kepler.Text.Local.QuadDirect.Shards.CertIneq4b
public import Kepler.Text.Local.QuadDirect.Shards.CertIneq5
public import Kepler.Text.Local.QuadDirect.Shards.CertIneq3

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000

/-! ## 1. Helper: Box Membership & Squared Bounds -/

private theorem sq_bounds_of_y {y l h : ℝ} (hl : 0 ≤ l) (hlo : l ≤ y) (hhi : y ≤ h) :
    l * l ≤ y * y ∧ y * y ≤ h * h :=
  ⟨by nlinarith, by nlinarith⟩

private theorem tBox_mem_mk6 {b : CBox6} {x : Fin 6 → ℝ}
    (h0 : (qrToQ (b.lo 0) : ℝ) ≤ x 0 ∧ x 0 ≤ (qrToQ (b.hi 0) : ℝ))
    (h1 : (qrToQ (b.lo 1) : ℝ) ≤ x 1 ∧ x 1 ≤ (qrToQ (b.hi 1) : ℝ))
    (h2 : (qrToQ (b.lo 2) : ℝ) ≤ x 2 ∧ x 2 ≤ (qrToQ (b.hi 2) : ℝ))
    (h3 : (qrToQ (b.lo 3) : ℝ) ≤ x 3 ∧ x 3 ≤ (qrToQ (b.hi 3) : ℝ))
    (h4 : (qrToQ (b.lo 4) : ℝ) ≤ x 4 ∧ x 4 ≤ (qrToQ (b.hi 4) : ℝ))
    (h5 : (qrToQ (b.lo 5) : ℝ) ≤ x 5 ∧ x 5 ≤ (qrToQ (b.hi 5) : ℝ)) :
    (tBox b).mem x := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private theorem qr_val_2 : (qrToQ ⟨(2 : Int), 0⟩ : ℝ) = 2 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_3 : (qrToQ ⟨(3 : Int), 0⟩ : ℝ) = 3 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_63_24 : (qrToQ ⟨(63 : Int), 24⟩ : ℝ) = 63 / 25 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_61_19 : (qrToQ ⟨(61 : Int), 19⟩ : ℝ) = 61 / 20 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_7071 : (qrToQ ⟨(7071 : Int), 2499⟩ : ℝ) = 7071 / 2500 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_5657 : (qrToQ ⟨(5657 : Int), 1999⟩ : ℝ) = 5657 / 2000 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem tqr_val_2 : ((Kepler.OxIslandBridge.tQR ⟨(2 : Int), 0⟩).toQ : ℝ) = 2 := qr_val_2
private theorem tqr_val_3 : ((Kepler.OxIslandBridge.tQR ⟨(3 : Int), 0⟩).toQ : ℝ) = 3 := qr_val_3
private theorem tqr_val_63_24 : ((Kepler.OxIslandBridge.tQR ⟨(63 : Int), 24⟩).toQ : ℝ) = 63 / 25 := qr_val_63_24
private theorem tqr_val_61_19 : ((Kepler.OxIslandBridge.tQR ⟨(61 : Int), 19⟩).toQ : ℝ) = 61 / 20 := qr_val_61_19
private theorem tqr_val_7071 : ((Kepler.OxIslandBridge.tQR ⟨(7071 : Int), 2499⟩).toQ : ℝ) = 7071 / 2500 := qr_val_7071
private theorem tqr_val_5657 : ((Kepler.OxIslandBridge.tQR ⟨(5657 : Int), 1999⟩).toQ : ℝ) = 5657 / 2000 := qr_val_5657

/-! ## 2. 64-Corner Preconditions for All 7 Certificate Boxes -/

private theorem deltaY_gt_std3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (127 : ℝ) < deltaY y1 y2 y3 y4 y5 y6 := by
  have h := deltaX_gt_of_allCorners 10000 127 40000 63504 40000 63504 40000 63504 40000 63504 40000 63504 40000 63504
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
    (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x4 := y4 * y4) (x5 := y5 * y5) (x6 := y6 * y6)
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
  unfold deltaY; simpa using h

private theorem deltaY_gt_lo_box {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 5657 / 2000) :
    (20 : ℝ) < deltaY y1 y2 y3 y4 y5 y6 := by
  have h := deltaX_gt_of_allCorners 10000 20 40000 63504 40000 63504 40000 63504 63504 93025 40000 63504 40000 80005
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
    (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x4 := y4 * y4) (x5 := y5 * y5) (x6 := y6 * y6)
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
  unfold deltaY; simpa using h

private theorem deltaY_gt_qdiag_box {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 3) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (37 : ℝ) < deltaY y1 y2 y3 y4 y5 y6 := by
  have h := deltaX_gt_of_allCorners 10000 37 40000 63504 40000 63504 40000 63504 63504 90000 40000 63504 40000 63504
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
    (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x4 := y4 * y4) (x5 := y5 * y5) (x6 := y6 * y6)
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
  unfold deltaY; simpa using h

private theorem deltaY_gt_qpro_box {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 7071 / 2500 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 63 / 25 ≤ y6 ∧ y6 ≤ 5657 / 2000) :
    (137 : ℝ) < deltaY y1 y2 y3 y4 y5 y6 := by
  have h := deltaX_gt_of_allCorners 10000 137 40000 63504 40000 63504 40000 63504 79998 93025 40000 63504 63504 80005
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel)
    (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x4 := y4 * y4) (x5 := y5 * y5) (x6 := y6 * y6)
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
  unfold deltaY; simpa using h

private theorem div_lt_one_of_bound {a b B : ℝ} (hb : 0 < b) (ha : a < B) (hBb : B ≤ b) :
    a * b⁻¹ < 1 := by
  rw [← div_eq_mul_inv, div_lt_one hb]; linarith

private theorem neg_one_lt_neg_div_of_bound {a b B : ℝ} (hb : 0 < b) (ha : a < B) (hBb : B ≤ b) :
    -1 < -a * b⁻¹ := by
  rw [← div_eq_mul_inv, lt_div_iff₀ hb]; linarith

private theorem two_y_sqrt_ge {y d c B : ℝ} (hy : 2 ≤ y) (hd : c < d) (hB : 0 ≤ B) (hBc : B * B ≤ 16 * c) :
    B ≤ y * (Real.sqrt d * 2) := by
  have h1 : 4 * Real.sqrt c ≤ y * (Real.sqrt d * 2) := by
    have hsq : Real.sqrt c ≤ Real.sqrt d := Real.sqrt_le_sqrt hd.le
    nlinarith [Real.sqrt_nonneg c]
  have h2 : B ≤ 4 * Real.sqrt c := by
    have hsq : (B / 4) ≤ Real.sqrt c := by
      rw [Real.le_sqrt (by linarith) (by nlinarith)]
      nlinarith
    linarith
  linarith

private theorem cond_dirty_y1_std3 : LpDeltaCond box_dirty_y1_std3 := by
  have hcoords : ∀ x, (tBox box_dirty_y1_std3).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      (x 3 = 2) ∧ (x 4 = 2) ∧ (x 5 = 2) := by
    intro x hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
    simp only [tBox, box_dirty_y1_std3, vec6, tqr_val_2, tqr_val_63_24] at h0 h1 h2 h3 h4 h5
    exact ⟨h0, h1, h2, by linarith, by linarith, by linarith⟩
  have hD : ∀ x, (tBox box_dirty_y1_std3).mem x → (127 : ℝ) < deltaXY x := by
    intro x hx
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hcoords x hx
    exact deltaY_gt_std3 h0 h1 h2 (y4 := x 3) ⟨by linarith, by linarith⟩ (y5 := x 4) ⟨by linarith, by linarith⟩ (y6 := x 5) ⟨by linarith, by linarith⟩
  have hd4_lt : ∀ a1 a2 a3 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (2 * 2) (2 * 2) (2 * 2) < (40 : ℝ) ∧
      -deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (2 * 2) (2 * 2) (2 * 2) < (40 : ℝ) := by
    intro a1 a2 a3 h1 h2 h3
    constructor
    · exact deltaX4_lt_of_allCorners 10000 51752 40 40000 63504 40000 63504 40000 63504 40000 40000 40000 40000 40000 40000
        (by norm_num) (by decide +kernel)
        ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    · exact negDeltaX4_lt_of_allCorners 10000 40 40000 63504 40000 63504 40000 63504 40000 40000 40000 40000 40000 40000
        (by norm_num) (by decide +kernel)
        ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  refine ⟨fun x hx i => ?_, fun x hx => lt_trans (by norm_num) (hD x hx), ?_, ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hcoords x hx
    fin_cases i <;> simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5] <;> linarith
  · intro x hx k hk
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hcoords x hx
    have hDx := hD x hx
    have hsq : 0 < Real.sqrt (deltaXY x) := Real.sqrt_pos.mpr (by linarith)
    match k with
    | 0 =>
      dsimp [cycPerm]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; rw [h3, h4, h5]
      exact div_lt_one_of_bound (mul_pos (by linarith) (by positivity)) (hd4_lt _ _ _ h0 h1 h2).2
        (two_y_sqrt_ge h0.1 hDx (by norm_num) (by norm_num))
    | 1 =>
      dsimp [cycPerm]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; rw [h3, h4, h5]
      exact div_lt_one_of_bound (mul_pos (by linarith) (by positivity)) (hd4_lt _ _ _ h1 h2 h0).2
        (two_y_sqrt_ge h1.1 hDx (by norm_num) (by norm_num))
    | 2 =>
      dsimp [cycPerm]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; rw [h3, h4, h5]
      exact div_lt_one_of_bound (mul_pos (by linarith) (by positivity)) (hd4_lt _ _ _ h2 h0 h1).2
        (two_y_sqrt_ge h2.1 hDx (by norm_num) (by norm_num))
    | _ + 3 => omega
  · intro x hx k hk
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hcoords x hx
    have hDx := hD x hx
    have hsq : 0 < Real.sqrt (deltaXY x) := Real.sqrt_pos.mpr (by linarith)
    match k with
    | 0 =>
      dsimp [cycPerm]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; rw [h3, h4, h5]
      exact neg_one_lt_neg_div_of_bound (mul_pos (by linarith) (by positivity)) (hd4_lt _ _ _ h0 h1 h2).1
        (two_y_sqrt_ge h0.1 hDx (by norm_num) (by norm_num))
    | 1 =>
      dsimp [cycPerm]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; rw [h3, h4, h5]
      exact neg_one_lt_neg_div_of_bound (mul_pos (by linarith) (by positivity)) (hd4_lt _ _ _ h1 h2 h0).1
        (two_y_sqrt_ge h1.1 hDx (by norm_num) (by norm_num))
    | 2 =>
      dsimp [cycPerm]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; rw [h3, h4, h5]
      exact neg_one_lt_neg_div_of_bound (mul_pos (by linarith) (by positivity)) (hd4_lt _ _ _ h2 h0 h1).1
        (two_y_sqrt_ge h2.1 hDx (by norm_num) (by norm_num))
    | _ + 3 => omega

private theorem qr_val_zero : (qrToQ ⟨(0 : Int), 0⟩ : ℝ) = 0 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private theorem qr_val_half : (qrToQ ⟨(1 : Int), 1⟩ : ℝ) = 1 / 2 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

private theorem siMem_halfSubQuadLag :
    V2Sound.siMem cHalfSubQuadLag ((1 / 2 : ℝ) - (qrToQ ⟨(7 : Int), 39⟩ : ℝ)) := by
  have heq : (1 / 2 : ℝ) - (qrToQ ⟨(7 : Int), 39⟩ : ℝ) = (qrToQ ⟨(13 : Int), 39⟩ : ℝ) := by
    norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  rw [heq]; exact V2Sound.siMem_packQR56 ⟨13, 39⟩

private theorem siMem_twoDihQuadLag :
    V2Sound.siMem cTwoDihQuadLag (2 * (qrToQ ⟨(7 : Int), 39⟩ : ℝ)) := by
  have heq : 2 * (qrToQ ⟨(7 : Int), 39⟩ : ℝ) = (qrToQ ⟨(7 : Int), 19⟩ : ℝ) := by
    norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  rw [heq]; exact V2Sound.siMem_packQR56 ⟨7, 19⟩

private theorem siMem_c0EffLag (c0 : OxI.QR) :
    V2Sound.siMem
      (siAdd (siSub (siSub .zero (siMul56 qSiSol0 (siPackQR56 ⟨1, 1⟩)))
                    (siMul56 qSiPi (siPackQR56 ⟨7, 39⟩)))
             (siPackQR56 c0))
      (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ ⟨(7 : Int), 39⟩ : ℝ) + (qrToQ c0 : ℝ)) := by
  have h := V2Sound.siMem_add
    (V2Sound.siMem_sub
      (V2Sound.siMem_sub V2Sound.siMem_zero
        (V2Sound.siMem_mul56 q_siMem_sol0 (V2Sound.siMem_packQR56 ⟨1, 1⟩)))
      (V2Sound.siMem_mul56 q_siMem_pi (V2Sound.siMem_packQR56 ⟨7, 39⟩)))
    (V2Sound.siMem_packQR56 c0)
  have hhalf : (V2Sound.qrToQ ⟨(1 : Int), 1⟩ : ℝ) = 1 / 2 := by
    norm_num [V2Sound.qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  rw [hhalf, zero_sub] at h; exact h

/-! ## 3. The Six Certified Real-Variable Inequalities -/

/-- **Ineq 1 (`std3`)**: `0 ≤ taum y1 y2 y3 y4 y5 y6` on `[2, 63/25]^6`. -/
theorem taum_nonneg_std3 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 ≤ taum y1 y2 y3 y4 y5 y6 := by
  have hclean4 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a4 ∧ a4 ≤ 63 / 25) → (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      0 < num1 (rho a1) (rho a2) (rho a3) (xrr a2 a3 a4) (xrr a1 a3 a5) (xrr a1 a2 a6) := by
    intro a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
    have hres := cleanDeriv_pos_flat56 0 false ⟨0, 0⟩ mkCleanY4 (fun _ _ => rfl)
      box_clean_y4_std3 [] tree_clean_y4_std3
      (fun x hx i => by
        have hi := hx i; fin_cases i <;> (simp only [tBox, box_clean_y4_std3, vec6, tqr_val_2, tqr_val_63_24] at hi; linarith))
      cert_clean_y4_std3 (vec6 a1 a2 a3 a4 a5 a6)
      (tBox_mem_mk6 (by simpa [box_clean_y4_std3, vec6, qr_val_2, qr_val_63_24] using h1)
                    (by simpa [box_clean_y4_std3, vec6, qr_val_2, qr_val_63_24] using h2)
                    (by simpa [box_clean_y4_std3, vec6, qr_val_2, qr_val_63_24] using h3)
                    (by simpa [box_clean_y4_std3, vec6, qr_val_2, qr_val_63_24] using h4)
                    (by simpa [box_clean_y4_std3, vec6, qr_val_2, qr_val_63_24] using h5)
                    (by simpa [box_clean_y4_std3, vec6, qr_val_2, qr_val_63_24] using h6))
      (by simp)
    have h0 : (qrToQ ⟨(0 : Int), 0⟩ : ℝ) = 0 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp [cleanDerivTarget, vec6, h0] at hres; exact hres
  have hpin4 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a4 ∧ a4 ≤ 63 / 25) → (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      taum a1 a2 a3 2 a5 a6 ≤ taum a1 a2 a3 a4 a5 a6 := by
    intro a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
    exact taum_mono_y4 a1 a2 a3 2 a4 a5 a6 (by linarith) (by linarith) (by linarith) (by norm_num) h4.1
      (fun t ht => lt_trans (by norm_num) (deltaY_gt_std3 h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5 h6))
      (fun t ht => upsX_pos_of_quad_face h2 h3 ⟨ht.1, by linarith [ht.2, h4.2]⟩)
      (fun t ht => hclean4 a1 a2 a3 t a5 a6 h1 h2 h3 ⟨ht.1, le_trans ht.2 h4.2⟩ h5 h6)
  have h4 := hpin4 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h5 : taum y1 y2 y3 2 2 y6 ≤ taum y1 y2 y3 2 y5 y6 := by
    rw [← taum_cyc y1 y2 y3 2 2 y6, ← taum_cyc y1 y2 y3 2 y5 y6]
    exact hpin4 y2 y3 y1 y5 y6 2 hy2 hy3 hy1 hy5 hy6 ⟨le_rfl, by norm_num⟩
  have h6 : taum y1 y2 y3 2 2 2 ≤ taum y1 y2 y3 2 2 y6 := by
    rw [← taum_cyc y1 y2 y3 2 2 2, ← taum_cyc y2 y3 y1 2 2 2,
        ← taum_cyc y1 y2 y3 2 2 y6, ← taum_cyc y2 y3 y1 2 y6 2]
    exact hpin4 y3 y1 y2 y6 2 2 hy3 hy1 hy2 hy6 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩
  -- Pin y1, y2, y3 to 2 via `cert_dirty_y1_std3` + `taum_swap23` + `taum_cyc`
  have hpin1_ord : ∀ a1 a2 a3 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 →
      taum 2 a2 a3 2 2 2 ≤ taum a1 a2 a3 2 2 2 := by
    intro a1 a2 a3 h1 h2 h3 h23
    have hmono := taumCombo_monoOn_y1_alg 0 2 a1 a2 a3 2 2 2 (by linarith) (by linarith) (by norm_num)
      (fun t ht => ⟨lt_trans (by norm_num) (deltaY_gt_std3 ⟨ht.1, le_trans ht.2 h1.2⟩ h2 h3 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩),
                    upsX_pos_of_quad_face ⟨ht.1, le_trans ht.2 h1.2⟩ h2 ⟨le_rfl, by norm_num⟩,
                    upsX_pos_of_quad_face ⟨ht.1, le_trans ht.2 h1.2⟩ h3 ⟨le_rfl, by norm_num⟩⟩)
      (fun t ht => by
        have hres := dirtyDeriv_pos_flat56 0 false ⟨0, 0⟩ mkDirtyY1 (fun _ _ => rfl)
          box_dirty_y1_std3 [(1, 2)] tree_dirty_y1_std3 cond_dirty_y1_std3 cert_dirty_y1_std3
          (vec6 t a2 a3 2 2 2)
          (tBox_mem_mk6 (by simpa [box_dirty_y1_std3, vec6, qr_val_2, qr_val_63_24] using ⟨ht.1, le_trans ht.2 h1.2⟩)
                        (by simpa [box_dirty_y1_std3, vec6, qr_val_2, qr_val_63_24] using h2)
                        (by simpa [box_dirty_y1_std3, vec6, qr_val_2, qr_val_63_24] using h3)
                        (by simp [box_dirty_y1_std3, vec6, qr_val_2])
                        (by simp [box_dirty_y1_std3, vec6, qr_val_2])
                        (by simp [box_dirty_y1_std3, vec6, qr_val_2]))
          (by intro p hp; simp at hp; subst hp; exact h23)
        have h0 : (qrToQ ⟨(0 : Int), 0⟩ : ℝ) = 0 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
        simpa only [dirtyDerivTarget, vec6, h0, Bool.false_eq_true, ↓reduceIte] using hres)
    have hle := hmono ⟨le_rfl, h1.1⟩ ⟨h1.1, le_rfl⟩ h1.1
    simpa using hle
  have hpin1 : ∀ a1 a2 a3 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      taum 2 a2 a3 2 2 2 ≤ taum a1 a2 a3 2 2 2 := by
    intro a1 a2 a3 h1 h2 h3
    rcases le_total a2 a3 with h23 | h32
    · exact hpin1_ord a1 a2 a3 h1 h2 h3 h23
    · rw [← taum_swap23 2 a2 a3 2 2 2, ← taum_swap23 a1 a2 a3 2 2 2]
      exact hpin1_ord a1 a3 a2 h1 h3 h2 h32
  have s1 := hpin1 y1 y2 y3 hy1 hy2 hy3
  have s2 : taum 2 2 y3 2 2 2 ≤ taum 2 y2 y3 2 2 2 := by
    rw [← taum_cyc 2 2 y3 2 2 2, ← taum_cyc 2 y2 y3 2 2 2]
    exact hpin1 y2 y3 2 hy2 hy3 ⟨le_rfl, by norm_num⟩
  have s3 : taum 2 2 2 2 2 2 ≤ taum 2 2 y3 2 2 2 := by
    rw [← taum_cyc 2 2 2 2 2 2, ← taum_cyc 2 2 2 2 2 2,
        ← taum_cyc 2 2 y3 2 2 2, ← taum_cyc 2 y3 2 2 2 2]
    exact hpin1 y3 2 2 hy3 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩
  linarith [taum_regular_zero]

/-- Helper: pin `y5` down to `2` on `[2, 63/25]^3 × [63/25, 61/20] × [2, 63/25] × [2, 5657/2000]`. -/
private theorem taum_pin_y5_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 5657 / 2000) :
    taum y1 y2 y3 y4 2 y6 ≤ taum y1 y2 y3 y4 y5 y6 := by
  exact taum_mono_y5 y1 y2 y3 y4 2 y5 y6 (by linarith) (by linarith) (by linarith) (by norm_num) hy5.1
    (fun t ht => lt_trans (by norm_num) (deltaY_gt_lo_box hy1 hy2 hy3 hy4 ⟨ht.1, le_trans ht.2 hy5.2⟩ hy6))
    (fun t ht => upsX_pos_of_quad_face hy3 hy1 ⟨ht.1, by linarith [ht.2, hy5.2]⟩)
    (fun t ht => by
      have hres := cleanDeriv_pos_flat56 1 false ⟨0, 0⟩ mkCleanY5 (fun _ _ => rfl)
        box_clean_y5_lo [] tree_clean_y5_lo
        (fun x hx i => by
          have hi := hx i; fin_cases i <;> (simp only [tBox, box_clean_y5_lo, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_5657] at hi; linarith))
        cert_clean_y5_lo (vec6 y1 y2 y3 y4 t y6)
        (tBox_mem_mk6 (by simpa [box_clean_y5_lo, vec6, qr_val_2, qr_val_63_24] using hy1)
                      (by simpa [box_clean_y5_lo, vec6, qr_val_2, qr_val_63_24] using hy2)
                      (by simpa [box_clean_y5_lo, vec6, qr_val_2, qr_val_63_24] using hy3)
                      (by simpa [box_clean_y5_lo, vec6, qr_val_63_24, qr_val_61_19] using hy4)
                      (by simpa [box_clean_y5_lo, vec6, qr_val_2, qr_val_63_24] using ⟨ht.1, le_trans ht.2 hy5.2⟩)
                      (by simpa [box_clean_y5_lo, vec6, qr_val_2, qr_val_5657] using hy6))
        (by simp)
      have h0 : (qrToQ ⟨(0 : Int), 0⟩ : ℝ) = 0 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
      simp [cleanDerivTarget, vec6, h0] at hres; exact hres)

/-- Helper: pin `y6` down to `p ∈ [2, y6]` when `y5 = 2`. -/
private theorem taum_pin_y6_lo {y1 y2 y3 y4 p y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 61 / 20) (hp : 2 ≤ p) (hpy6 : p ≤ y6) (hy6 : y6 ≤ 5657 / 2000) :
    taum y1 y2 y3 y4 2 p ≤ taum y1 y2 y3 y4 2 y6 := by
  exact taum_mono_y6 y1 y2 y3 y4 2 p y6 (by linarith) (by linarith) (by linarith) (by linarith) hpy6
    (fun t ht => lt_trans (by norm_num) (deltaY_gt_lo_box hy1 hy2 hy3 hy4 ⟨le_rfl, by norm_num⟩ ⟨le_trans hp ht.1, le_trans ht.2 hy6⟩))
    (fun t ht => upsX_pos_of_quad_face hy1 hy2 ⟨le_trans hp ht.1, by linarith [ht.2, hy6]⟩)
    (fun t ht => by
      have hres := cleanDeriv_pos_flat56 2 false ⟨0, 0⟩ mkCleanY6 (fun _ _ => rfl)
        box_clean_y6_lo [] tree_clean_y6_lo
        (fun x hx i => by
          have hi := hx i; fin_cases i <;> (simp only [tBox, box_clean_y6_lo, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_5657] at hi; linarith))
        cert_clean_y6_lo (vec6 y1 y2 y3 y4 2 t)
        (tBox_mem_mk6 (by simpa [box_clean_y6_lo, vec6, qr_val_2, qr_val_63_24] using hy1)
                      (by simpa [box_clean_y6_lo, vec6, qr_val_2, qr_val_63_24] using hy2)
                      (by simpa [box_clean_y6_lo, vec6, qr_val_2, qr_val_63_24] using hy3)
                      (by simpa [box_clean_y6_lo, vec6, qr_val_63_24, qr_val_61_19] using hy4)
                      (by simp [box_clean_y6_lo, vec6, qr_val_2])
                      (by simpa [box_clean_y6_lo, vec6, qr_val_2, qr_val_5657] using ⟨le_trans hp ht.1, le_trans ht.2 hy6⟩))
        (by simp)
      have h0 : (qrToQ ⟨(0 : Int), 0⟩ : ℝ) = 0 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
      simp [cleanDerivTarget, vec6, h0] at hres; exact hres)

/-- **Ineq 2 (`std4` low-diag)**: `103/1000 ≤ taum` for `y4 ∈ [63/25, 3]`, std edges. -/
theorem taum_ge_std4_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 63 / 25 ≤ y4 ∧ y4 ≤ 3) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (103 / 1000 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 := by
  have h5 := taum_pin_y5_lo hy1 hy2 hy3 ⟨hy4.1, by linarith⟩ hy5 ⟨hy6.1, by linarith⟩
  have h6 := taum_pin_y6_lo hy1 hy2 hy3 ⟨hy4.1, by linarith⟩ le_rfl hy6.1 (by linarith)
  suffices hbase : ∀ a2 a3 : ℝ, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 →
      (103 / 1000 : ℝ) ≤ taum y1 a2 a3 y4 2 2 by
    rcases le_total y2 y3 with h23 | h32
    · exact le_trans (hbase y2 y3 hy2 hy3 h23) (le_trans h6 h5)
    · rw [← taum_swap23 y1 y2 y3 y4 2 2] at h6
      exact le_trans (hbase y3 y2 hy3 hy2 h32) (le_trans h6 h5)
  intro a2 a3 ha2 ha3 h23
  have hres := eulerTaum_pos_direct_quad ⟨-103, 999⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
    c0EffIneq2 .zero .zero .zero
    (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) q_siMem_sol0)
    (by rw [qr_val_zero]; exact V2Sound.siMem_zero)
    (by rw [qr_val_zero]; exact V2Sound.siMem_zero)
    (by rw [qr_val_zero]; exact V2Sound.siMem_zero)
    box_ineq2_std4_lo [(1, 2)] tree_ineq2_std4_lo
    (fun x hx i => by
      have hi := hx i; fin_cases i <;>
        (simp only [tBox, box_ineq2_std4_lo, vec6, tqr_val_2, tqr_val_3, tqr_val_63_24] at hi; linarith))
    (fun x hx => by
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4' := hx 4; have h5' := hx 5
      simp only [tBox, box_ineq2_std4_lo, vec6, tqr_val_2, tqr_val_3, tqr_val_63_24] at h0 h1 h2 h3 h4' h5'
      exact lt_trans (by norm_num) (deltaY_gt_qdiag_box h0 h1 h2 h3 (y5 := x 4) ⟨by linarith, by linarith⟩ (y6 := x 5) ⟨by linarith, by linarith⟩))
    (fun x hx => by
      have h0 := hx 0; have h1 := hx 1; have h5' := hx 5
      simp only [tBox, box_ineq2_std4_lo, vec6, tqr_val_2, tqr_val_63_24] at h0 h1 h5'
      exact upsX_pos_of_quad_face h0 h1 ⟨h5'.1, by linarith⟩)
    (fun x hx => by
      have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      simp only [tBox, box_ineq2_std4_lo, vec6, tqr_val_2, tqr_val_3, tqr_val_63_24] at h1 h2 h3
      exact upsX_pos_of_quad_face h1 h2 ⟨by linarith, by linarith⟩)
    (fun x hx => by
      have h0 := hx 0; have h2 := hx 2; have h4' := hx 4
      simp only [tBox, box_ineq2_std4_lo, vec6, tqr_val_2, tqr_val_63_24] at h0 h2 h4'
      exact upsX_pos_of_quad_face h0 h2 ⟨h4'.1, by linarith⟩)
    (fun x hx => by
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4' := hx 4; have h5' := hx 5
      simp only [tBox, box_ineq2_std4_lo, vec6, tqr_val_2, tqr_val_3, tqr_val_63_24] at h0 h1 h2 h3 h4' h5'
      exact twoEulerAY_pos_of_quad h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
    cert_ineq2_std4_lo (vec6 y1 a2 a3 y4 2 2)
    (tBox_mem_mk6 (by simpa [box_ineq2_std4_lo, vec6, qr_val_2, qr_val_63_24] using hy1)
                  (by simpa [box_ineq2_std4_lo, vec6, qr_val_2, qr_val_63_24] using ha2)
                  (by simpa [box_ineq2_std4_lo, vec6, qr_val_2, qr_val_63_24] using ha3)
                  (by simpa [box_ineq2_std4_lo, vec6, qr_val_63_24, qr_val_3] using hy4)
                  (by simp [box_ineq2_std4_lo, vec6, qr_val_2])
                  (by simp [box_ineq2_std4_lo, vec6, qr_val_2]))
    (by intro p hp; simp at hp; subst hp; exact h23)
  simp only [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
  norm_num at hres
  linarith

/-- **Ineq 4a (`quad_pro` std half, low-diag)**: `taum + S ≥ 0.120` via exact separator. -/
theorem taum_ge_qpro_std_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 7071 / 2500 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    (0 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 - 159408 / 1000000 - (3 / 40) * (y2 + y3) + (3 / 25) * y4 := by
  have h5 := taum_pin_y5_lo hy1 hy2 hy3 ⟨by linarith, hy4.2⟩ hy5 ⟨hy6.1, by linarith⟩
  have h6 := taum_pin_y6_lo hy1 hy2 hy3 ⟨by linarith, hy4.2⟩ le_rfl hy6.1 (by linarith)
  suffices hbase : ∀ a2 a3 : ℝ, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 →
      (0 : ℝ) ≤ taum y1 a2 a3 y4 2 2 - 159408 / 1000000 - (3 / 40) * (a2 + a3) + (3 / 25) * y4 by
    rcases le_total y2 y3 with h23 | h32
    · linarith [hbase y2 y3 hy2 hy3 h23]
    · rw [← taum_swap23 y1 y2 y3 y4 2 2] at h6
      linarith [hbase y3 y2 hy3 hy2 h32]
  intro a2 a3 ha2 ha3 h23
  have hres := eulerTaum_pos_direct_quad ⟨-159408, 999999⟩ ⟨-3, 39⟩ ⟨-3, 39⟩ ⟨3, 24⟩
    c0EffIneq4a (siPackQR56 ⟨-3, 39⟩) (siPackQR56 ⟨-3, 39⟩) (siPackQR56 ⟨3, 24⟩)
    (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) q_siMem_sol0)
    (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _)
    box_ineq4a_qpro_std [(1, 2)] tree_ineq4a_qpro_std
    (fun x hx i => by
      have hi := hx i; fin_cases i <;>
        (simp only [tBox, box_ineq4a_qpro_std, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_7071] at hi; linarith))
    (fun x hx => by
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4' := hx 4; have h5' := hx 5
      simp only [tBox, box_ineq4a_qpro_std, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_7071] at h0 h1 h2 h3 h4' h5'
      exact lt_trans (by norm_num) (deltaY_gt_lo_box h0 h1 h2 ⟨by linarith, h3.2⟩ (y5 := x 4) ⟨by linarith, by linarith⟩ (y6 := x 5) ⟨by linarith, by linarith⟩))
    (fun x hx => by
      have h0 := hx 0; have h1 := hx 1; have h5' := hx 5
      simp only [tBox, box_ineq4a_qpro_std, vec6, tqr_val_2, tqr_val_63_24] at h0 h1 h5'
      exact upsX_pos_of_quad_face h0 h1 ⟨h5'.1, by linarith⟩)
    (fun x hx => by
      have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      simp only [tBox, box_ineq4a_qpro_std, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_7071] at h1 h2 h3
      exact upsX_pos_of_quad_face h1 h2 ⟨by linarith, h3.2⟩)
    (fun x hx => by
      have h0 := hx 0; have h2 := hx 2; have h4' := hx 4
      simp only [tBox, box_ineq4a_qpro_std, vec6, tqr_val_2, tqr_val_63_24] at h0 h2 h4'
      exact upsX_pos_of_quad_face h0 h2 ⟨h4'.1, by linarith⟩)
    (fun x hx => by
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4' := hx 4; have h5' := hx 5
      simp only [tBox, box_ineq4a_qpro_std, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_7071] at h0 h1 h2 h3 h4' h5'
      exact twoEulerAY_pos_of_quad h0 h1 h2 ⟨by linarith, h3.2⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
    cert_ineq4a_qpro_std (vec6 y1 a2 a3 y4 2 2)
    (tBox_mem_mk6 (by simpa [box_ineq4a_qpro_std, vec6, qr_val_2, qr_val_63_24] using hy1)
                  (by simpa [box_ineq4a_qpro_std, vec6, qr_val_2, qr_val_63_24] using ha2)
                  (by simpa [box_ineq4a_qpro_std, vec6, qr_val_2, qr_val_63_24] using ha3)
                  (by simpa [box_ineq4a_qpro_std, vec6, qr_val_7071, qr_val_61_19] using hy4)
                  (by simp [box_ineq4a_qpro_std, vec6, qr_val_2])
                  (by simp [box_ineq4a_qpro_std, vec6, qr_val_2]))
    (by intro p hp; simp at hp; subst hp; exact h23)
  simp only [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
  norm_num at hres
  linarith

/-- **Ineq 4b (`quad_pro` pro half, low-diag)**: `taum - S ≥ 0.357` (pro edge in `y6`). -/
theorem taum_ge_qpro_pro_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 7071 / 2500 ≤ y4 ∧ y4 ≤ 61 / 20) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 63 / 25 ≤ y6 ∧ y6 ≤ 5657 / 2000) :
    (0 : ℝ) ≤ taum y1 y2 y3 y4 y5 y6 - 317592 / 1000000 + (3 / 40) * (y2 + y3) - (3 / 25) * y4 := by
  have h5 := taum_pin_y5_lo hy1 hy2 hy3 ⟨by linarith, hy4.2⟩ hy5 ⟨by linarith, hy6.2⟩
  have h6 := taum_pin_y6_lo hy1 hy2 hy3 ⟨by linarith, hy4.2⟩ (by norm_num) hy6.1 hy6.2
  have hres := eulerTaum_pos_direct_quad ⟨-317592, 999999⟩ ⟨3, 39⟩ ⟨3, 39⟩ ⟨-3, 24⟩
    c0EffIneq4b (siPackQR56 ⟨3, 39⟩) (siPackQR56 ⟨3, 39⟩) (siPackQR56 ⟨-3, 24⟩)
    (V2Sound.siMem_sub (V2Sound.siMem_packQR56 _) q_siMem_sol0)
    (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _) (V2Sound.siMem_packQR56 _)
    box_ineq4b_qpro_pro [] tree_ineq4b_qpro_pro
    (fun x hx i => by
      have hi := hx i; fin_cases i <;>
        (simp only [tBox, box_ineq4b_qpro_pro, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_7071] at hi; linarith))
    (fun x hx => by
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4' := hx 4; have h5' := hx 5
      simp only [tBox, box_ineq4b_qpro_pro, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_7071] at h0 h1 h2 h3 h4' h5'
      exact lt_trans (by norm_num) (deltaY_gt_qpro_box h0 h1 h2 h3 (y5 := x 4) ⟨by linarith, by linarith⟩ (y6 := x 5) ⟨by linarith, by linarith⟩))
    (fun x hx => by
      have h0 := hx 0; have h1 := hx 1; have h5' := hx 5
      simp only [tBox, box_ineq4b_qpro_pro, vec6, tqr_val_2, tqr_val_63_24] at h0 h1 h5'
      exact upsX_pos_of_quad_face h0 h1 ⟨by linarith, by linarith⟩)
    (fun x hx => by
      have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      simp only [tBox, box_ineq4b_qpro_pro, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_7071] at h1 h2 h3
      exact upsX_pos_of_quad_face h1 h2 ⟨by linarith, h3.2⟩)
    (fun x hx => by
      have h0 := hx 0; have h2 := hx 2; have h4' := hx 4
      simp only [tBox, box_ineq4b_qpro_pro, vec6, tqr_val_2, tqr_val_63_24] at h0 h2 h4'
      exact upsX_pos_of_quad_face h0 h2 ⟨h4'.1, by linarith⟩)
    (fun x hx => by
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4' := hx 4; have h5' := hx 5
      simp only [tBox, box_ineq4b_qpro_pro, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_7071] at h0 h1 h2 h3 h4' h5'
      exact twoEulerAY_pos_of_quad h0 h1 h2 ⟨by linarith, h3.2⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
    cert_ineq4b_qpro_pro (vec6 y1 y2 y3 y4 2 (63 / 25))
    (tBox_mem_mk6 (by simpa [box_ineq4b_qpro_pro, vec6, qr_val_2, qr_val_63_24] using hy1)
                  (by simpa [box_ineq4b_qpro_pro, vec6, qr_val_2, qr_val_63_24] using hy2)
                  (by simpa [box_ineq4b_qpro_pro, vec6, qr_val_2, qr_val_63_24] using hy3)
                  (by simpa [box_ineq4b_qpro_pro, vec6, qr_val_7071, qr_val_61_19] using hy4)
                  (by simp [box_ineq4b_qpro_pro, vec6, qr_val_2])
                  (by simp [box_ineq4b_qpro_pro, vec6, qr_val_63_24]))
    (by simp)
  simp only [vec6, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
  norm_num at hres
  linarith

/-- **Ineq 3 (`quad_diag` all-`y4 ≥ 3`)**: `467/4000 ≤ lagrangeF` for ALL `y4 ≥ 3` with `0 ≤ deltaY`! -/
theorem lagrangeF_ge_qdiag {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 3 ≤ y4) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (467 / 4000 : ℝ) ≤ lagrangeF y1 y2 y3 y4 y5 y6 := by
  have hD0 : 0 < deltaY y1 y2 y3 3 y5 y6 :=
    lt_trans (by norm_num) (deltaY_gt_qdiag_box hy1 hy2 hy3 ⟨by norm_num, le_rfl⟩ hy5 hy6)
  have hnum0 : 0 < num1 ((1 / 2 : ℝ) * rho y1 + 7 / 40) ((1 / 2 : ℝ) * rho y2 - 7 / 40)
      ((1 / 2 : ℝ) * rho y3 - 7 / 40) (xrr y2 y3 3) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    have hres := lagrangeNum1_pos_flat56 ⟨7, 39⟩ mkLagNum1 (fun _ _ => rfl)
      box_num1_lag_300 [] tree_num1_lag_300
      (fun x hx i => by
        have hi := hx i; fin_cases i <;> (simp only [tBox, box_num1_lag_300, vec6, tqr_val_2, tqr_val_3, tqr_val_63_24] at hi; linarith))
      cert_num1_lag_300 (vec6 y1 y2 y3 3 y5 y6)
      (tBox_mem_mk6 (by simpa [box_num1_lag_300, vec6, qr_val_2, qr_val_63_24] using hy1)
                    (by simpa [box_num1_lag_300, vec6, qr_val_2, qr_val_63_24] using hy2)
                    (by simpa [box_num1_lag_300, vec6, qr_val_2, qr_val_63_24] using hy3)
                    (by simp [box_num1_lag_300, vec6, qr_val_3])
                    (by simpa [box_num1_lag_300, vec6, qr_val_2, qr_val_63_24] using hy5)
                    (by simpa [box_num1_lag_300, vec6, qr_val_2, qr_val_63_24] using hy6))
      (by simp)
    have hq : (qrToQ ⟨(7 : Int), 39⟩ : ℝ) = 7 / 40 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simpa only [lagrangeNum1Target, vec6, hq] using hres
  have hF0_ord : ∀ a2 a3 a5 a6 : ℝ,
      (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      (467 / 4000 : ℝ) ≤ lagrangeF y1 a2 a3 3 a5 a6 := by
    intro a2 a3 a5 a6 ha2 ha3 h23 ha5 ha6
    have hres := lagrangeTaum_pos_direct_quad ⟨7, 39⟩ ⟨-3, 19⟩ ⟨-467, 3999⟩
      cHalfSubQuadLag cTwoDihQuadLag cR1QuadLag c0EffIneq3
      siMem_halfSubQuadLag siMem_twoDihQuadLag (V2Sound.siMem_packQR56 _) (siMem_c0EffLag ⟨-467, 3999⟩)
      box_ineq3_qdiag [(1, 2)] tree_ineq3_qdiag
      (fun x hx i => by
        have hi := hx i; fin_cases i <;>
          (simp only [tBox, box_ineq3_qdiag, vec6, tqr_val_2, tqr_val_3, tqr_val_63_24] at hi; linarith))
      (fun x hx => by
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4' := hx 4; have h5' := hx 5
        simp only [tBox, box_ineq3_qdiag, vec6, tqr_val_2, tqr_val_3, tqr_val_63_24] at h0 h1 h2 h3 h4' h5'
        exact lt_trans (by norm_num) (deltaY_gt_qdiag_box h0 h1 h2 (y4 := x 3) ⟨by linarith, by linarith⟩ h4' h5'))
      (fun x hx => by
        have h0 := hx 0; have h1 := hx 1; have h5' := hx 5
        simp only [tBox, box_ineq3_qdiag, vec6, tqr_val_2, tqr_val_63_24] at h0 h1 h5'
        exact upsX_pos_of_quad_face h0 h1 ⟨h5'.1, by linarith⟩)
      (fun x hx => by
        have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
        simp only [tBox, box_ineq3_qdiag, vec6, tqr_val_2, tqr_val_3, tqr_val_63_24] at h1 h2 h3
        exact upsX_pos_of_quad_face h1 h2 ⟨by linarith, by linarith⟩)
      (fun x hx => by
        have h0 := hx 0; have h2 := hx 2; have h4' := hx 4
        simp only [tBox, box_ineq3_qdiag, vec6, tqr_val_2, tqr_val_63_24] at h0 h2 h4'
        exact upsX_pos_of_quad_face h0 h2 ⟨h4'.1, by linarith⟩)
      (fun x hx => by
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4' := hx 4; have h5' := hx 5
        simp only [tBox, box_ineq3_qdiag, vec6, tqr_val_2, tqr_val_3, tqr_val_63_24] at h0 h1 h2 h3 h4' h5'
        exact twoEulerAY_pos_of_quad h0 h1 h2 ⟨by linarith, by linarith⟩ ⟨by linarith, h4'.2⟩ ⟨by linarith, by linarith⟩)
      cert_ineq3_qdiag (vec6 y1 a2 a3 3 a5 a6)
      (tBox_mem_mk6 (by simpa [box_ineq3_qdiag, vec6, qr_val_2, qr_val_63_24] using hy1)
                    (by simpa [box_ineq3_qdiag, vec6, qr_val_2, qr_val_63_24] using ha2)
                    (by simpa [box_ineq3_qdiag, vec6, qr_val_2, qr_val_63_24] using ha3)
                    (by simp [box_ineq3_qdiag, vec6, qr_val_3])
                    (by simpa [box_ineq3_qdiag, vec6, qr_val_2, qr_val_63_24] using ha5)
                    (by simpa [box_ineq3_qdiag, vec6, qr_val_2, qr_val_63_24] using ha6))
      (by intro p hp; simp at hp; subst hp; exact h23)
    have hq1 : (qrToQ ⟨(7 : Int), 39⟩ : ℝ) = 7 / 40 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hq2 : (qrToQ ⟨(-3 : Int), 19⟩ : ℝ) = -3 / 20 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hq3 : (qrToQ ⟨(-467 : Int), 3999⟩ : ℝ) = -467 / 4000 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp only [vec6, hq1, hq2, hq3] at hres
    unfold lagrangeF; linarith
  have hF0 : (467 / 4000 : ℝ) ≤ lagrangeF y1 y2 y3 3 y5 y6 := by
    rcases le_total y2 y3 with h23 | h32
    · exact hF0_ord y2 y3 y5 y6 hy2 hy3 h23 hy5 hy6
    · rw [← lagrangeF_swap23 y1 y2 y3 3 y5 y6]
      exact hF0_ord y3 y2 y6 y5 hy3 hy2 h32 hy6 hy5
  exact lagrangeF_ge_of_y4_lo hy1 hy2 hy3 ⟨le_rfl, by norm_num⟩ hy4 hy5 ⟨hy6.1, by linarith⟩
    hD0 hD hnum0 hF0 (by norm_num)

/-- **Ineq 5 (`quad_pro` high-diag, all-`y4 ≥ 61/20`)**: `487/4000 ≤ lagrangeF` (pro edge in `y6`). -/
theorem lagrangeF_ge_qpro_hi {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hy2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hy3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (hy4 : 61 / 20 ≤ y4) (hy5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (hy6 : 63 / 25 ≤ y6 ∧ y6 ≤ 5657 / 2000)
    (hD : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    (487 / 4000 : ℝ) ≤ lagrangeF y1 y2 y3 y4 y5 y6 := by
  have hD0 : 0 < deltaY y1 y2 y3 (61 / 20) y5 y6 :=
    lt_trans (by norm_num) (deltaY_gt_qpro_box hy1 hy2 hy3 ⟨by norm_num, le_rfl⟩ hy5 hy6)
  have hnum0 : 0 < num1 ((1 / 2 : ℝ) * rho y1 + 7 / 40) ((1 / 2 : ℝ) * rho y2 - 7 / 40)
      ((1 / 2 : ℝ) * rho y3 - 7 / 40) (xrr y2 y3 (61 / 20)) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    have hres := lagrangeNum1_pos_flat56 ⟨7, 39⟩ mkLagNum1 (fun _ _ => rfl)
      box_num1_lag_305 [] tree_num1_lag_305
      (fun x hx i => by
        have hi := hx i; fin_cases i <;> (simp only [tBox, box_num1_lag_305, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_5657] at hi; linarith))
      cert_num1_lag_305 (vec6 y1 y2 y3 (61 / 20) y5 y6)
      (tBox_mem_mk6 (by simpa [box_num1_lag_305, vec6, qr_val_2, qr_val_63_24] using hy1)
                    (by simpa [box_num1_lag_305, vec6, qr_val_2, qr_val_63_24] using hy2)
                    (by simpa [box_num1_lag_305, vec6, qr_val_2, qr_val_63_24] using hy3)
                    (by simp [box_num1_lag_305, vec6, qr_val_61_19])
                    (by simpa [box_num1_lag_305, vec6, qr_val_2, qr_val_63_24] using hy5)
                    (by simpa [box_num1_lag_305, vec6, qr_val_63_24, qr_val_5657] using hy6))
      (by simp)
    have hq : (qrToQ ⟨(7 : Int), 39⟩ : ℝ) = 7 / 40 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simpa only [lagrangeNum1Target, vec6, hq] using hres
  have hF0 : (487 / 4000 : ℝ) ≤ lagrangeF y1 y2 y3 (61 / 20) y5 y6 := by
    have hres := lagrangeTaum_pos_direct_quad ⟨7, 39⟩ ⟨-3, 19⟩ ⟨-487, 3999⟩
      cHalfSubQuadLag cTwoDihQuadLag cR1QuadLag c0EffIneq5
      siMem_halfSubQuadLag siMem_twoDihQuadLag (V2Sound.siMem_packQR56 _) (siMem_c0EffLag ⟨-487, 3999⟩)
      box_ineq5_qpro_hi [] tree_ineq5_qpro_hi
      (fun x hx i => by
        have hi := hx i; fin_cases i <;>
          (simp only [tBox, box_ineq5_qpro_hi, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_5657] at hi; linarith))
      (fun x hx => by
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4' := hx 4; have h5' := hx 5
        simp only [tBox, box_ineq5_qpro_hi, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_5657] at h0 h1 h2 h3 h4' h5'
        exact lt_trans (by norm_num) (deltaY_gt_qpro_box h0 h1 h2 (y4 := x 3) ⟨by linarith, by linarith⟩ h4' h5'))
      (fun x hx => by
        have h0 := hx 0; have h1 := hx 1; have h5' := hx 5
        simp only [tBox, box_ineq5_qpro_hi, vec6, tqr_val_2, tqr_val_63_24, tqr_val_5657] at h0 h1 h5'
        exact upsX_pos_of_quad_face h0 h1 ⟨by linarith, by linarith⟩)
      (fun x hx => by
        have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
        simp only [tBox, box_ineq5_qpro_hi, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19] at h1 h2 h3
        exact upsX_pos_of_quad_face h1 h2 ⟨by linarith, h3.2⟩)
      (fun x hx => by
        have h0 := hx 0; have h2 := hx 2; have h4' := hx 4
        simp only [tBox, box_ineq5_qpro_hi, vec6, tqr_val_2, tqr_val_63_24] at h0 h2 h4'
        exact upsX_pos_of_quad_face h0 h2 ⟨h4'.1, by linarith⟩)
      (fun x hx => by
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4' := hx 4; have h5' := hx 5
        simp only [tBox, box_ineq5_qpro_hi, vec6, tqr_val_2, tqr_val_63_24, tqr_val_61_19, tqr_val_5657] at h0 h1 h2 h3 h4' h5'
        exact twoEulerAY_pos_of_quad h0 h1 h2 ⟨by linarith, h3.2⟩ ⟨by linarith, h4'.2⟩ ⟨by linarith, h5'.2⟩)
      cert_ineq5_qpro_hi (vec6 y1 y2 y3 (61 / 20) y5 y6)
      (tBox_mem_mk6 (by simpa [box_ineq5_qpro_hi, vec6, qr_val_2, qr_val_63_24] using hy1)
                    (by simpa [box_ineq5_qpro_hi, vec6, qr_val_2, qr_val_63_24] using hy2)
                    (by simpa [box_ineq5_qpro_hi, vec6, qr_val_2, qr_val_63_24] using hy3)
                    (by simp [box_ineq5_qpro_hi, vec6, qr_val_61_19])
                    (by simpa [box_ineq5_qpro_hi, vec6, qr_val_2, qr_val_63_24] using hy5)
                    (by simpa [box_ineq5_qpro_hi, vec6, qr_val_63_24, qr_val_5657] using hy6))
      (by simp)
    have hq1 : (qrToQ ⟨(7 : Int), 39⟩ : ℝ) = 7 / 40 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hq2 : (qrToQ ⟨(-3 : Int), 19⟩ : ℝ) = -3 / 20 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    have hq3 : (qrToQ ⟨(-487 : Int), 3999⟩ : ℝ) = -487 / 4000 := by norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
    simp only [vec6, hq1, hq2, hq3] at hres
    unfold lagrangeF; linarith
  exact lagrangeF_ge_of_y4_lo hy1 hy2 hy3 ⟨by norm_num, le_rfl⟩ hy4 hy5 ⟨by linarith, hy6.2⟩
    hD0 hD hnum0 hF0 (by norm_num)

/-! ## 4. Pure-Kernel Negative Controls (`= false := by decide +kernel`) -/

/-- Negative control 1: unsplit root `k2t` on `box_ineq2_std4_lo` MUST be rejected (`false`). -/
theorem neg_ctl_unsplit_root :
    checkLpTreeFlat56 [mkIneq2G] none [(1, 2)] box_ineq2_std4_lo (.k2t 0 []) = false := by
  decide +kernel

/-- Negative control 2: invalid `tagsOkQuad` tag (`t0 = 1`) MUST be rejected (`false`). -/
theorem neg_ctl_bad_tag :
    checkLpTreeFlat56 [mkIneq2G] none [(1, 2)] box_ineq2_std4_lo (.k2t 1 []) = false := by
  decide +kernel

end Kepler.Text.Local.QuadDirect
