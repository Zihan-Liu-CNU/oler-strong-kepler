/-
  Kepler.Text.Local.PentHexDirect.Analytic6T1

  Complete `6T1` Analytic Bridge (`0.712 ≤ tau6 v` for all `6T1` configurations:
  all 6 perimeter edges = 2, all 6 short diagonals ≥ 3.01, `v ∈ Poly6 (301/100)`):
  1. `ph_6T1_ear_le_351_044`: `0 ≤ deltaY y0 y1 y2 d 2 2 → d ≤ 7/4 + (11/25)*(y1 + y2)`.
  2. `ph_6T1_mid_delta_pos_301` (`CertSmall6` C00/C10/C11 + concavity) &
     `ph_6T1_mid_delta_pos_of_le_173` (10-line pure cosine-law `deltaY > 0` for all bucket lower bounds).
  3. `ph_6T1_mid_dy4_pos` (`CertSmall6` Dy4 LL/LH/HH) & `ph_6T1_mid_mono_y4_nonneg` (with left-continuity
     at degenerate `deltaY = 0` boundary!) → 3-step collapse `(d4, d5, d6) → (d4_lo, d5_lo, d6_lo)`.
  4. `ph_6T1_ear_bucket` (`Fin 5` buckets via `Cert6Ear{0,B0,B1,B2,B3}` + secants + `taum_ear_quasiconcave_to_flat_nonneg`).
  5. `ph_6T1_mid_bucket` (`S_3` sorting + 35 ordered triples from `Cert6MidAll`).
  6. **`poly6_6T1_ge_0712`**: `v ∈ Poly6 (301/100) → (∀ i, dist (v i) (v (i+1)) = 2) → 712/1000 ≤ tau6 v`!

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto2..38` imports.
-/
module

public import Kepler.Text.Local.PentHexDirect.CertSoundFolds56B
public import Kepler.Text.Local.PentHexDirect.Analytic5T1
public import Kepler.Text.Local.PentHexDirect.Poly6Base
public import Kepler.Text.Local.PentHexDirect.Shards.CertSmall6
public import Kepler.Text.Local.PentHexDirect.Shards.Cert6Ear0
public import Kepler.Text.Local.PentHexDirect.Shards.Cert6EarB0
public import Kepler.Text.Local.PentHexDirect.Shards.Cert6EarB1
public import Kepler.Text.Local.PentHexDirect.Shards.Cert6EarB2
public import Kepler.Text.Local.PentHexDirect.Shards.Cert6EarB3
public import Kepler.Text.Local.PentHexDirect.Shards.Cert6MidAll

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Geom (V3)
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ deltaXY)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

private lemma qr_val_226_ph : (qrToQ ⟨(113 : Int), 49⟩ : ℝ) = 113 / 50 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private lemma qr_val_236_ph : (qrToQ ⟨(59 : Int), 24⟩ : ℝ) = 59 / 25 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private lemma qr_val_220_ph : (qrToQ ⟨(11 : Int), 4⟩ : ℝ) = 11 / 5 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private lemma qr_val_208_ph : (qrToQ ⟨(52 : Int), 24⟩ : ℝ) = 52 / 25 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private lemma qr_val_374_ph : (qrToQ ⟨(187 : Int), 49⟩ : ℝ) = 187 / 50 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private lemma qr_val_386_ph : (qrToQ ⟨(193 : Int), 49⟩ : ℝ) = 193 / 50 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
private lemma qr_val_397_ph : (qrToQ ⟨(397 : Int), 99⟩ : ℝ) = 397 / 100 := by
  norm_num [qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]

/-! ## 1. Ear Infeasibility Bound (`d ≤ 7/4 + 11/25 * (y1 + y2)`) & Bucket Specs -/

noncomputable def ear6Hi (a b : ℝ) : ℝ := (7 / 4 : ℝ) + (11 / 25) * (a + b)

/-- Any realizable `6T1` ear `(y0, y1, y2, d, 2, 2)` with `3.01 ≤ d` satisfies `d ≤ 7/4 + 11/25 * (y1 + y2)`. -/
theorem ph_6T1_ear_le_hi {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (_hd : 301 / 100 ≤ d) (hD : 0 ≤ deltaY y0 y1 y2 d 2 2) :
    d ≤ ear6Hi y1 y2 := by
  have hneg_ord : ∀ a0 a1 a2 : ℝ, (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) →
      (2 ≤ a2 ∧ a2 ≤ 63 / 25) → a1 ≤ a2 → deltaY a0 a1 a2 (ear6Hi a1 a2) 2 2 < 0 := by
    intro a0 a1 a2 ha0 ha1 ha2 h12
    let x : Fin 6 → ℝ := ![a0, a1, a2, 2, 2, 2]
    have hx : (tBox boxPh6T1EarInfeas).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh6T1EarInfeas, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha0)
      (by simpa [boxPh6T1EarInfeas, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh6T1EarInfeas, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simp [boxPh6T1EarInfeas, vec6_3_ph, qr_val_2_ph, x])
      (by simp [boxPh6T1EarInfeas, vec6_4_ph, qr_val_2_ph, x])
      (by simp [boxPh6T1EarInfeas, vec6_5_ph, qr_val_2_ph, x])
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h12
    have hsp := lin3DDelta_spec_56 boxPh6T1EarInfeas (mkQ 7 4) (mkQ 0 1) (mkQ 11 25)
      (mkQ 2 1) (mkQ 0 1) (mkQ 2 1) (mkQ 0 1) (mkQ 0 1) true
    have hres := checkLpTreeFlat56_single_sound _ _ none boxPh6T1EarInfeas hsp.1 hsp.2
      [(1, 2)] treePh6T1EarInfeas certPh6T1EarInfeas x hx hsym trivial
    simp only [lin3DDeltaTarget, lin3DDeltaVal, lin3Dd3, lin3Dd4, lin3Dd5, ↓reduceIte, x,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
    have heq : (7 / 4 : ℝ) + 11 / 25 * (a1 + a2) = ear6Hi a1 a2 := by unfold ear6Hi; ring
    rw [heq] at hres; linarith
  have hneg : deltaY y0 y1 y2 (ear6Hi y1 y2) 2 2 < 0 := by
    rcases le_total y1 y2 with h12 | h21
    · exact hneg_ord y0 y1 y2 h0 h1 h2 h12
    · have hs := hneg_ord y0 y2 y1 h0 h2 h1 h21
      have h1' : ear6Hi y2 y1 = ear6Hi y1 y2 := by unfold ear6Hi; ring
      have h2' : deltaY y0 y2 y1 (ear6Hi y1 y2) 2 2 = deltaY y0 y1 y2 (ear6Hi y1 y2) 2 2 := by
        unfold deltaY deltaX; ring
      rw [h1', h2'] at hs; exact hs
  by_contra hgt; push Not at hgt
  have hge : 301 / 100 ≤ ear6Hi y1 y2 := by unfold ear6Hi; linarith
  have := ear56_deltaY_strictAnti h0 h1 h2 hge hgt
  linarith

/-! ## 2. Middle-Triangle `deltaY > 0` Bounds & Concavity Helpers -/

/-- Pure 1D quadratic concavity of `deltaX` in `x4`: for `a ≤ t ≤ b` with `0 < x1`,
`min (deltaX ... a ...) (deltaX ... b ...) ≤ deltaX ... t ...`, strictly if `a < t < b` or one endpoint is `>`. -/
private lemma deltaX_concave_x4 {x1 x2 x3 a t b x5 x6 : ℝ} (hx1 : 0 < x1) (hat : a ≤ t) (htb : t ≤ b) :
    (b - t) * deltaX x1 x2 x3 a x5 x6 + (t - a) * deltaX x1 x2 x3 b x5 x6 ≤
      (b - a) * deltaX x1 x2 x3 t x5 x6 := by
  have hid : (b - a) * deltaX x1 x2 x3 t x5 x6 -
      ((b - t) * deltaX x1 x2 x3 a x5 x6 + (t - a) * deltaX x1 x2 x3 b x5 x6) =
      x1 * (b - a) * (t - a) * (b - t) := by unfold deltaX; ring
  have hnn : 0 ≤ x1 * (b - a) * (t - a) * (b - t) := by
    have hba : 0 ≤ b - a := by linarith
    have hta : 0 ≤ t - a := by linarith
    have hbt : 0 ≤ b - t := by linarith
    positivity
  linarith

private lemma deltaY_pos_of_endpoints_y4 {y0 y1 y2 a t b d5 d6 : ℝ}
    (hy0 : 0 < y0) (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hDa : 0 < deltaY y0 y1 y2 a d5 d6) (hDb : 0 < deltaY y0 y1 y2 b d5 d6) :
    0 < deltaY y0 y1 y2 t d5 d6 := by
  rcases eq_or_lt_of_le (le_trans hat htb) with rfl | hab
  · have hta : t = a := le_antisymm htb hat; rwa [hta]
  · have hxa : a * a ≤ t * t := by nlinarith
    have hxb : t * t ≤ b * b := by nlinarith
    have hlt : a * a < b * b := by nlinarith
    have hc := deltaX_concave_x4 (x1 := y0 * y0) (x2 := y1 * y1) (x3 := y2 * y2)
      (x5 := d5 * d5) (x6 := d6 * d6) (by positivity) hxa hxb
    unfold deltaY at hDa hDb ⊢
    have hsum : 0 < (b * b - t * t) * deltaX (y0 * y0) (y1 * y1) (y2 * y2) (a * a) (d5 * d5) (d6 * d6) +
        (t * t - a * a) * deltaX (y0 * y0) (y1 * y1) (y2 * y2) (b * b) (d5 * d5) (d6 * d6) := by
      rcases eq_or_lt_of_le hxa with h1 | h1
      · rw [← h1]; nlinarith
      · nlinarith
    nlinarith

private lemma deltaY_pos_of_lo_pos_hi_nonneg_y4 {y0 y1 y2 a t b d5 d6 : ℝ}
    (hy0 : 0 < y0) (ha : 0 ≤ a) (hat : a ≤ t) (htb : t < b)
    (hDa : 0 < deltaY y0 y1 y2 a d5 d6) (hDb : 0 ≤ deltaY y0 y1 y2 b d5 d6) :
    0 < deltaY y0 y1 y2 t d5 d6 := by
  have hxa : a * a ≤ t * t := by nlinarith
  have hxb : t * t < b * b := by nlinarith
  have hlt : a * a < b * b := by linarith
  have hc := deltaX_concave_x4 (x1 := y0 * y0) (x2 := y1 * y1) (x3 := y2 * y2)
    (x5 := d5 * d5) (x6 := d6 * d6) (by positivity) hxa hxb.le
  unfold deltaY at hDa hDb ⊢
  have h1 : 0 < (b * b - t * t) * deltaX (y0 * y0) (y1 * y1) (y2 * y2) (a * a) (d5 * d5) (d6 * d6) :=
    mul_pos (by linarith) hDa
  have h2 : 0 ≤ (t * t - a * a) * deltaX (y0 * y0) (y1 * y1) (y2 * y2) (b * b) (d5 * d5) (d6 * d6) :=
    mul_nonneg (by linarith) hDb
  nlinarith

/-- At `d4 = 3.01`, `0 < deltaY y0 y1 y2 (301/100) d5 d6` for ALL `d5 ∈ [3.01, ear6Hi y0 y2]`,
`d6 ∈ [3.01, ear6Hi y0 y1]` (from `CertSmall6` C00/C10/C11 + concavity in `d5, d6`)! -/
theorem ph_6T1_mid_delta_pos_301 {y0 y1 y2 d5 d6 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd5 : 301 / 100 ≤ d5 ∧ d5 ≤ ear6Hi y0 y2) (hd6 : 301 / 100 ≤ d6 ∧ d6 ≤ ear6Hi y0 y1) :
    0 < deltaY y0 y1 y2 (301 / 100) d5 d6 := by
  -- Corner (0, 0): `(3.01, 3.01)`
  have hC00 : ∀ a0 a1 a2 : ℝ, (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      0 < deltaY a0 a1 a2 (301 / 100) (301 / 100) (301 / 100) := by
    have hord : ∀ a0 a1 a2 : ℝ, (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
        a1 ≤ a2 → 0 < deltaY a0 a1 a2 (301 / 100) (301 / 100) (301 / 100) := by
      intro a0 a1 a2 ha0 ha1 ha2 h12
      let x : Fin 6 → ℝ := ![a0, a1, a2, 2, 2, 2]
      have hx : (tBox boxPh6T1DeltaC00).mem x := mem_tBox_of_6_ph
        (by simpa [boxPh6T1DeltaC00, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha0)
        (by simpa [boxPh6T1DeltaC00, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
        (by simpa [boxPh6T1DeltaC00, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
        (by simp [boxPh6T1DeltaC00, vec6_3_ph, qr_val_2_ph, x])
        (by simp [boxPh6T1DeltaC00, vec6_4_ph, qr_val_2_ph, x])
        (by simp [boxPh6T1DeltaC00, vec6_5_ph, qr_val_2_ph, x])
      have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
        intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h12
      have hsp := lin3DDelta_spec_56 boxPh6T1DeltaC00 (mkQ 301 100) (mkQ 0 1) (mkQ 0 1)
        (mkQ 301 100) (mkQ 0 1) (mkQ 301 100) (mkQ 0 1) (mkQ 0 1) false
      have hres := checkLpTreeFlat56_single_sound _ _ none boxPh6T1DeltaC00 hsp.1 hsp.2
        [(1, 2)] treePh6T1DeltaC00 certPh6T1DeltaC00 x hx hsym trivial
      simp only [lin3DDeltaTarget, lin3DDeltaVal, lin3Dd3, lin3Dd4, lin3Dd5, Bool.false_eq_true, ↓reduceIte,
        x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres; linarith
    intro a0 a1 a2 ha0 ha1 ha2
    rcases le_total a1 a2 with h12 | h21
    · exact hord a0 a1 a2 ha0 ha1 ha2 h12
    · have hs := hord a0 a2 a1 ha0 ha2 ha1 h21
      have : deltaY a0 a2 a1 (301 / 100) (301 / 100) (301 / 100) = deltaY a0 a1 a2 (301 / 100) (301 / 100) (301 / 100) := by
        unfold deltaY deltaX; ring
      linarith
  -- Corner (1, 0): `(ear6Hi a0 a2, 3.01)`
  have hC10 : ∀ a0 a1 a2 : ℝ, (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      0 < deltaY a0 a1 a2 (301 / 100) (ear6Hi a0 a2) (301 / 100) := by
    intro a0 a1 a2 ha0 ha1 ha2
    let x : Fin 6 → ℝ := ![a0, a1, a2, 2, 2, 2]
    have hx : (tBox boxPh6T1DeltaC10).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh6T1DeltaC10, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha0)
      (by simpa [boxPh6T1DeltaC10, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh6T1DeltaC10, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simp [boxPh6T1DeltaC10, vec6_3_ph, qr_val_2_ph, x])
      (by simp [boxPh6T1DeltaC10, vec6_4_ph, qr_val_2_ph, x])
      (by simp [boxPh6T1DeltaC10, vec6_5_ph, qr_val_2_ph, x])
    have hsp := lin3DDelta_spec_56 boxPh6T1DeltaC10 (mkQ 301 100) (mkQ 0 1) (mkQ 0 1)
      (mkQ 7 4) (mkQ 11 25) (mkQ 301 100) (mkQ 0 1) (mkQ 0 1) false
    have hres := checkLpTreeFlat56_single_sound _ _ none boxPh6T1DeltaC10 hsp.1 hsp.2
      [] treePh6T1DeltaC10 certPh6T1DeltaC10 x hx (by simp) trivial
    simp only [lin3DDeltaTarget, lin3DDeltaVal, lin3Dd3, lin3Dd4, lin3Dd5, Bool.false_eq_true, ↓reduceIte,
      x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
    have heq : (7 / 4 : ℝ) + 11 / 25 * (a0 + a2) = ear6Hi a0 a2 := by unfold ear6Hi; ring
    rw [heq] at hres; linarith
  -- Corner (0, 1): `(3.01, ear6Hi y0 y1)` by `y1 ↔ y2` symmetry from `hC10`!
  have hC01 : 0 < deltaY y0 y1 y2 (301 / 100) (301 / 100) (ear6Hi y0 y1) := by
    have hs := hC10 y0 y2 y1 h0 h2 h1
    have : deltaY y0 y2 y1 (301 / 100) (ear6Hi y0 y1) (301 / 100) = deltaY y0 y1 y2 (301 / 100) (301 / 100) (ear6Hi y0 y1) := by
      unfold deltaY deltaX; ring
    linarith
  -- Corner (1, 1): `(ear6Hi y0 y2, ear6Hi y0 y1)`
  have hC11 : 0 < deltaY y0 y1 y2 (301 / 100) (ear6Hi y0 y2) (ear6Hi y0 y1) := by
    have hord : ∀ a0 a1 a2 : ℝ, (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
        a1 ≤ a2 → 0 < deltaY a0 a1 a2 (301 / 100) (ear6Hi a0 a2) (ear6Hi a0 a1) := by
      intro a0 a1 a2 ha0 ha1 ha2 h12
      let x : Fin 6 → ℝ := ![a0, a1, a2, 2, 2, 2]
      have hx : (tBox boxPh6T1DeltaC11).mem x := mem_tBox_of_6_ph
        (by simpa [boxPh6T1DeltaC11, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha0)
        (by simpa [boxPh6T1DeltaC11, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
        (by simpa [boxPh6T1DeltaC11, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
        (by simp [boxPh6T1DeltaC11, vec6_3_ph, qr_val_2_ph, x])
        (by simp [boxPh6T1DeltaC11, vec6_4_ph, qr_val_2_ph, x])
        (by simp [boxPh6T1DeltaC11, vec6_5_ph, qr_val_2_ph, x])
      have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
        intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h12
      have hsp := lin3DDelta_spec_56 boxPh6T1DeltaC11 (mkQ 301 100) (mkQ 0 1) (mkQ 0 1)
        (mkQ 7 4) (mkQ 11 25) (mkQ 7 4) (mkQ 11 25) (mkQ 0 1) false
      have hres := checkLpTreeFlat56_single_sound _ _ none boxPh6T1DeltaC11 hsp.1 hsp.2
        [(1, 2)] treePh6T1DeltaC11 certPh6T1DeltaC11 x hx hsym trivial
      simp only [lin3DDeltaTarget, lin3DDeltaVal, lin3Dd3, lin3Dd4, lin3Dd5, Bool.false_eq_true, ↓reduceIte,
        x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
      have he1 : (7 / 4 : ℝ) + 11 / 25 * (a0 + a2) = ear6Hi a0 a2 := by unfold ear6Hi; ring
      have he2 : (7 / 4 : ℝ) + 11 / 25 * (a0 + a1) = ear6Hi a0 a1 := by unfold ear6Hi; ring
      rw [he1, he2] at hres; linarith
    rcases le_total y1 y2 with h12 | h21
    · exact hord y0 y1 y2 h0 h1 h2 h12
    · have hs := hord y0 y2 y1 h0 h2 h1 h21
      have : deltaY y0 y2 y1 (301 / 100) (ear6Hi y0 y1) (ear6Hi y0 y2) =
          deltaY y0 y1 y2 (301 / 100) (ear6Hi y0 y2) (ear6Hi y0 y1) := by unfold deltaY deltaX; ring
      linarith
  -- Interpolate in `d5` at `d6 = 3.01` and `d6 = ear6Hi y0 y1`, then in `d6`!
  have hD_d5_0 : 0 < deltaY y0 y1 y2 (301 / 100) d5 (301 / 100) := by
    have hperm : ∀ e : ℝ, deltaY y1 y2 y0 e (301 / 100) (301 / 100) = deltaY y0 y1 y2 (301 / 100) e (301 / 100) :=
      fun e => by unfold deltaY deltaX; ring
    rw [← hperm d5]
    exact deltaY_pos_of_endpoints_y4 (by linarith) (by norm_num) hd5.1 hd5.2
      (by rw [hperm]; exact hC00 y0 y1 y2 h0 h1 h2) (by rw [hperm]; exact hC10 y0 y1 y2 h0 h1 h2)
  have hD_d5_1 : 0 < deltaY y0 y1 y2 (301 / 100) d5 (ear6Hi y0 y1) := by
    have hperm : ∀ e : ℝ, deltaY y1 y2 y0 e (ear6Hi y0 y1) (301 / 100) = deltaY y0 y1 y2 (301 / 100) e (ear6Hi y0 y1) :=
      fun e => by unfold deltaY deltaX; ring
    rw [← hperm d5]
    exact deltaY_pos_of_endpoints_y4 (by linarith) (by norm_num) hd5.1 hd5.2
      (by rw [hperm]; exact hC01) (by rw [hperm]; exact hC11)
  have hperm6 : ∀ e : ℝ, deltaY y2 y0 y1 e (301 / 100) d5 = deltaY y0 y1 y2 (301 / 100) d5 e :=
    fun e => by unfold deltaY deltaX; ring
  rw [← hperm6 d6]
  exact deltaY_pos_of_endpoints_y4 (by linarith) (by norm_num) hd6.1 hd6.2
    (by rw [hperm6]; exact hD_d5_0) (by rw [hperm6]; exact hD_d5_1)

/-- **Pure Cosine-Law `deltaY > 0` for ALL `6T1` Bucket Lower Bounds**:
when `d4 ∈ [3.01, 1.73 + 0.42*(y1+y2)]`, `d5 ∈ [3.01, 1.73 + 0.42*(y0+y2)]`, `d6 ∈ [3.01, 1.73 + 0.42*(y0+y1)]`,
each face cosine satisfies `|c_k| ≤ 46/100`, hence `1 - c1^2 - c2^2 - c3^2 + 2*c1*c2*c3 > 0.17 > 0`! -/
theorem ph_6T1_mid_delta_pos_of_le_173 {y0 y1 y2 d4 d5 d6 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd4 : 301 / 100 ≤ d4 ∧ d4 ≤ 173 / 100 + (21 / 50) * (y1 + y2))
    (hd5 : 301 / 100 ≤ d5 ∧ d5 ≤ 173 / 100 + (21 / 50) * (y0 + y2))
    (hd6 : 301 / 100 ≤ d6 ∧ d6 ≤ 173 / 100 + (21 / 50) * (y0 + y1)) :
    0 < deltaY y0 y1 y2 d4 d5 d6 := by
  have hcos : ∀ a b d : ℝ, (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) →
      (301 / 100 ≤ d ∧ d ≤ 173 / 100 + (21 / 50) * (a + b)) →
      |(a * a + b * b - d * d) / (2 * a * b)| ≤ 46 / 100 := by
    intro a b d ha hb hd
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    have hlo : -(46 / 100 : ℝ) * (2 * a * b) ≤ a * a + b * b - d * d := by
      have hsq : d * d ≤ (173 / 100 + (21 / 50) * (a + b)) ^ 2 := by nlinarith
      have hquad : 0 ≤ (27 / 100 : ℝ) * (a - b) ^ 2 := by positivity
      have hs : 4 ≤ a + b := by linarith
      nlinarith
    have hhi : a * a + b * b - d * d ≤ (46 / 100 : ℝ) * (2 * a * b) := by
      have hsq : (301 / 100 : ℝ) ^ 2 ≤ d * d := by nlinarith
      have hdiff : (a - b) ^ 2 ≤ (52 / 100 : ℝ) ^ 2 := by nlinarith
      nlinarith
    exact ⟨hlo, hhi⟩
  set c1 := (y1 * y1 + y2 * y2 - d4 * d4) / (2 * y1 * y2)
  set c2 := (y0 * y0 + y2 * y2 - d5 * d5) / (2 * y0 * y2)
  set c3 := (y0 * y0 + y1 * y1 - d6 * d6) / (2 * y0 * y1)
  have hc1 := hcos y1 y2 d4 h1 h2 hd4
  have hc2 := hcos y0 y2 d5 h0 h2 hd5
  have hc3 := hcos y0 y1 d6 h0 h1 hd6
  have hid : deltaY y0 y1 y2 d4 d5 d6 =
      4 * (y0 * y1 * y2) ^ 2 * (1 - c1 ^ 2 - c2 ^ 2 - c3 ^ 2 + 2 * c1 * c2 * c3) := by
    have hy0 : y0 ≠ 0 := by linarith
    have hy1 : y1 ≠ 0 := by linarith
    have hy2 : y2 ≠ 0 := by linarith
    unfold deltaY deltaX; dsimp only [c1, c2, c3]; field_simp; ring
  have h1sq : c1 ^ 2 ≤ (46 / 100 : ℝ) ^ 2 := by nlinarith [abs_le.mp hc1]
  have h2sq : c2 ^ 2 ≤ (46 / 100 : ℝ) ^ 2 := by nlinarith [abs_le.mp hc2]
  have h3sq : c3 ^ 2 ≤ (46 / 100 : ℝ) ^ 2 := by nlinarith [abs_le.mp hc3]
  have hprod : -(46 / 100 : ℝ) ^ 3 ≤ c1 * c2 * c3 := by
    have hab : |c1 * c2 * c3| ≤ (46 / 100 : ℝ) ^ 3 := by
      rw [abs_mul, abs_mul]
      calc |c1| * |c2| * |c3| ≤ (46 / 100) * (46 / 100) * (46 / 100) := by
            gcongr
        _ = (46 / 100 : ℝ) ^ 3 := by ring
    exact (abs_le.mp hab).1
  rw [hid]
  have hy0p : 0 < y0 := by linarith
  have hy1p : 0 < y1 := by linarith
  have hy2p : 0 < y2 := by linarith
  exact mul_pos (by positivity) (by linarith)

/-! ## 3. Middle-Triangle `∂taum/∂d4 > 0` & 3-Step Monotonicity (Including `deltaY = 0` Limit) -/

/-- `0 < num1` on the entire `6T1` middle-triangle domain (`CertSmall6` Dy4 LL/LH/HH + `y1 ↔ y2` symmetry)! -/
theorem ph_6T1_mid_dy4_pos {y0 y1 y2 d4 d5 d6 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd4 : 301 / 100 ≤ d4 ∧ d4 ≤ ear6Hi y1 y2)
    (hd5 : 301 / 100 ≤ d5 ∧ d5 ≤ 397 / 100)
    (hd6 : 301 / 100 ≤ d6 ∧ d6 ≤ 397 / 100) :
    0 < num1 (rho y0) (rho y1) (rho y2) (xrr y1 y2 d4) (xrr y0 y2 d5) (xrr y0 y1 d6) := by
  suffices hord : ∀ a0 a1 a2 e4 e5 e6 : ℝ,
      (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      (301 / 100 ≤ e4 ∧ e4 ≤ ear6Hi a1 a2) →
      (301 / 100 ≤ e5 ∧ e5 ≤ 397 / 100) → (301 / 100 ≤ e6 ∧ e6 ≤ 397 / 100) → a1 ≤ a2 →
      0 < num1 (rho a0) (rho a1) (rho a2) (xrr a1 a2 e4) (xrr a0 a2 e5) (xrr a0 a1 e6) by
    rcases le_total y1 y2 with h12 | h21
    · exact hord y0 y1 y2 d4 d5 d6 h0 h1 h2 hd4 hd5 hd6 h12
    · have hs := hord y0 y2 y1 d4 d6 d5 h0 h2 h1
        ⟨hd4.1, by unfold ear6Hi at hd4 ⊢; linarith [hd4.2]⟩ hd6 hd5 h21
      have heq : num1 (rho y0) (rho y2) (rho y1) (xrr y2 y1 d4) (xrr y0 y1 d6) (xrr y0 y2 d5) =
          num1 (rho y0) (rho y1) (rho y2) (xrr y1 y2 d4) (xrr y0 y2 d5) (xrr y0 y1 d6) := by
        unfold num1 xrr; ring
      rwa [heq] at hs
  intro a0 a1 a2 e4 e5 e6 ha0 ha1 ha2 he4 he5 he6 h12
  let x : Fin 6 → ℝ := ![a0, a1, a2, e4, e5, e6]
  have h0q : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  by_cases ha2_low : a2 ≤ 113 / 50
  · -- LL: `a1 ≤ a2 ≤ 2.26`, `e4 ≤ 3.74`
    have ha1_low : a1 ≤ 113 / 50 := le_trans h12 ha2_low
    have he4_hi : e4 ≤ 187 / 50 := by unfold ear6Hi at he4; linarith [he4.2]
    have hx : (tBox boxPh6T1Dy4LL).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh6T1Dy4LL, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha0)
      (by simpa [boxPh6T1Dy4LL, vec6_1_ph, qr_val_2_ph, qr_val_226_ph, x] using And.intro ha1.1 ha1_low)
      (by simpa [boxPh6T1Dy4LL, vec6_2_ph, qr_val_2_ph, qr_val_226_ph, x] using And.intro ha2.1 ha2_low)
      (by simpa [boxPh6T1Dy4LL, vec6_3_ph, qr_val_301_ph, qr_val_374_ph, x] using And.intro he4.1 he4_hi)
      (by simpa [boxPh6T1Dy4LL, vec6_4_ph, qr_val_301_ph, qr_val_397_ph, x] using he5)
      (by simpa [boxPh6T1Dy4LL, vec6_5_ph, qr_val_301_ph, qr_val_397_ph, x] using he6)
    have hpos : ∀ z, (tBox boxPh6T1Dy4LL).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      have hi := mem_tBox_coord_ph hz i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp only [boxPh6T1Dy4LL, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_301_ph] at hi; linarith
    have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h12
    have hres := cleanDeriv_pos_flat56_5 0 false (mkQ 0 1) mkPhDy4 (fun _ _ => rfl)
      boxPh6T1Dy4LL [(1, 2)] treePh6T1Dy4LL hpos certPh6T1Dy4LL x hx hsym
    simpa only [cleanDerivTarget, h0q, Bool.false_eq_true, ↓reduceIte, Fin.val_zero,
      add_zero, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hres
  · push Not at ha2_low
    by_cases ha1_low : a1 ≤ 113 / 50
    · -- LH: `a1 ≤ 2.26 ≤ a2`, `e4 ≤ 3.86`
      have he4_hi : e4 ≤ 193 / 50 := by unfold ear6Hi at he4; linarith [he4.2]
      have hx : (tBox boxPh6T1Dy4LH).mem x := mem_tBox_of_6_ph
        (by simpa [boxPh6T1Dy4LH, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha0)
        (by simpa [boxPh6T1Dy4LH, vec6_1_ph, qr_val_2_ph, qr_val_226_ph, x] using And.intro ha1.1 ha1_low)
        (by simpa [boxPh6T1Dy4LH, vec6_2_ph, qr_val_226_ph, qr_val_252_ph, x] using And.intro ha2_low.le ha2.2)
        (by simpa [boxPh6T1Dy4LH, vec6_3_ph, qr_val_301_ph, qr_val_386_ph, x] using And.intro he4.1 he4_hi)
        (by simpa [boxPh6T1Dy4LH, vec6_4_ph, qr_val_301_ph, qr_val_397_ph, x] using he5)
        (by simpa [boxPh6T1Dy4LH, vec6_5_ph, qr_val_301_ph, qr_val_397_ph, x] using he6)
      have hpos : ∀ z, (tBox boxPh6T1Dy4LH).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
        have hi := mem_tBox_coord_ph hz i
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 =>
          simp only [boxPh6T1Dy4LH, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_226_ph, qr_val_301_ph] at hi; linarith
      have hres := cleanDeriv_pos_flat56_5 0 false (mkQ 0 1) mkPhDy4 (fun _ _ => rfl)
        boxPh6T1Dy4LH [] treePh6T1Dy4LH hpos certPh6T1Dy4LH x hx (by simp)
      simpa only [cleanDerivTarget, h0q, Bool.false_eq_true, ↓reduceIte, Fin.val_zero,
        add_zero, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hres
    · push Not at ha1_low
      -- HH: `2.26 ≤ a1 ≤ a2`, `e4 ≤ 3.97`
      have he4_hi : e4 ≤ 397 / 100 := by unfold ear6Hi at he4; linarith [he4.2]
      have hx : (tBox boxPh6T1Dy4HH).mem x := mem_tBox_of_6_ph
        (by simpa [boxPh6T1Dy4HH, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha0)
        (by simpa [boxPh6T1Dy4HH, vec6_1_ph, qr_val_226_ph, qr_val_252_ph, x] using And.intro ha1_low.le ha1.2)
        (by simpa [boxPh6T1Dy4HH, vec6_2_ph, qr_val_226_ph, qr_val_252_ph, x] using And.intro ha2_low.le ha2.2)
        (by simpa [boxPh6T1Dy4HH, vec6_3_ph, qr_val_301_ph, qr_val_397_ph, x] using And.intro he4.1 he4_hi)
        (by simpa [boxPh6T1Dy4HH, vec6_4_ph, qr_val_301_ph, qr_val_397_ph, x] using he5)
        (by simpa [boxPh6T1Dy4HH, vec6_5_ph, qr_val_301_ph, qr_val_397_ph, x] using he6)
      have hpos : ∀ z, (tBox boxPh6T1Dy4HH).mem z → ∀ i : Fin 6, 0 < z i := fun z hz i => by
        have hi := mem_tBox_coord_ph hz i
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 =>
          simp only [boxPh6T1Dy4HH, vec6_0_ph, vec6_1_ph, vec6_2_ph, vec6_3_ph, vec6_4_ph, vec6_5_ph, qr_val_2_ph, qr_val_226_ph, qr_val_301_ph] at hi; linarith
      have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
        intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h12
      have hres := cleanDeriv_pos_flat56_5 0 false (mkQ 0 1) mkPhDy4 (fun _ _ => rfl)
        boxPh6T1Dy4HH [(1, 2)] treePh6T1Dy4HH hpos certPh6T1Dy4HH x hx hsym
      simpa only [cleanDerivTarget, h0q, Bool.false_eq_true, ↓reduceIte, Fin.val_zero,
        add_zero, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hres

private lemma upsX_pos_of_ear6Hi {a b d : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25)
    (hd : 301 / 100 ≤ d ∧ d ≤ ear6Hi a b) :
    0 < upsX (a * a) (b * b) (d * d) := by
  have hfac : upsX (a * a) (b * b) (d * d) =
      (a + b + d) * (a + b - d) * (a - b + d) * (b - a + d) := by unfold upsX; ring
  rw [hfac]
  have h1 : 0 < a + b + d := by linarith
  have h2 : 0 < a + b - d := by unfold ear6Hi at hd; linarith [hd.2]
  have h3 : 0 < a - b + d := by linarith
  have h4 : 0 < b - a + d := by linarith
  positivity

/-- Left-continuity of `dihY` at a non-degenerate `deltaY = 0` boundary (`deltaX4 ≠ 0`)! -/
private lemma tendsto_dihY_at_deltaY_zero {g : ℝ → ℝ} {a b c d5 d6 q : ℝ}
    (ha : 0 < a) (hg_cont : Continuous g) (hg_eq : g q = q)
    (hD0 : deltaY a b c q d5 d6 = 0)
    (hDpos : ∀ᶠ s in nhdsWithin q (Set.Iio q), 0 < deltaY a b c (g s) d5 d6)
    (hu1 : 0 < upsX (a * a) (b * b) (d6 * d6)) (hu2 : 0 < upsX (a * a) (c * c) (d5 * d5)) :
    Filter.Tendsto (fun s => dihY a b c (g s) d5 d6) (nhdsWithin q (Set.Iio q))
      (nhds (dihY a b c q d5 d6)) := by
  have hrad_ne : deltaX4 (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6) ≠ 0 := by
    have hid := four_x1_deltaX_add_deltaX4_sq (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6)
    have hΔ0 : deltaX (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6) = 0 := hD0
    rw [hΔ0] at hid
    intro h0; rw [h0] at hid; nlinarith [mul_pos hu1 hu2]
  have hcontD : Continuous (fun s => Real.sqrt (4 * (a * a) * deltaY a b c (g s) d5 d6)) := by
    unfold deltaY deltaX; fun_prop
  have hcontN : Continuous (fun s => -(deltaX4 (a * a) (b * b) (c * c) (g s * g s) (d5 * d5) (d6 * d6))) := by
    unfold deltaX4; fun_prop
  have hD_tends : Filter.Tendsto (fun s => Real.sqrt (4 * (a * a) * deltaY a b c (g s) d5 d6))
      (nhdsWithin q (Set.Iio q)) (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have ht := (hcontD.continuousAt (x := q)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio q))
      rwa [hg_eq, hD0, mul_zero, Real.sqrt_zero] at ht
    · filter_upwards [hDpos] with s hs; exact Real.sqrt_pos.mpr (by positivity)
  rcases lt_or_gt_of_ne hrad_ne with hd4_neg | hd4_pos
  · -- `deltaX4 < 0`: `-deltaX4 > 0`, limit = `π/2 + π/2 = π`!
    have hval : dihY a b c q d5 d6 = Real.pi := by
      unfold dihY dihXf
      have hΔ : deltaX (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6) = 0 := hD0
      rw [hΔ, mul_zero, Real.sqrt_zero]; unfold atn2
      have h1 : ¬ |-(deltaX4 (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6))| < (0 : ℝ) := not_lt.mpr (abs_nonneg _)
      have h2 : (0 : ℝ) < -(deltaX4 (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6)) := by linarith
      simp only [h1, h2, ↓reduceIte, zero_div, Real.arctan_zero, sub_zero]; ring
    rw [hval]
    have hNt : Filter.Tendsto (fun s => -(deltaX4 (a * a) (b * b) (c * c) (g s * g s) (d5 * d5) (d6 * d6)))
        (nhdsWithin q (Set.Iio q)) (nhds (-(deltaX4 (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6)))) := by
      have ht := (hcontN.continuousAt (x := q)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio q))
      rwa [hg_eq] at ht
    have hdiv : Filter.Tendsto
        (fun s => -(deltaX4 (a * a) (b * b) (c * c) (g s * g s) (d5 * d5) (d6 * d6)) *
          (Real.sqrt (4 * (a * a) * deltaY a b c (g s) d5 d6))⁻¹)
        (nhdsWithin q (Set.Iio q)) Filter.atTop :=
      Filter.Tendsto.pos_mul_atTop (by linarith) hNt (tendsto_inv_nhdsGT_zero.comp hD_tends)
    have hatan : Filter.Tendsto
        (fun s => Real.pi / 2 + Real.arctan (-(deltaX4 (a * a) (b * b) (c * c) (g s * g s) (d5 * d5) (d6 * d6)) *
          (Real.sqrt (4 * (a * a) * deltaY a b c (g s) d5 d6))⁻¹))
        (nhdsWithin q (Set.Iio q)) (nhds (Real.pi / 2 + Real.pi / 2)) :=
      tendsto_const_nhds.add ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv)
    have hpi : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
    rw [hpi] at hatan
    refine hatan.congr' ?_
    filter_upwards [hDpos] with s hs
    unfold dihY dihXf
    have hrad_pos : 0 < Real.sqrt (4 * (a * a) * deltaY a b c (g s) d5 d6) := Real.sqrt_pos.mpr (by positivity)
    rw [← div_eq_mul_inv]
    exact congrArg (Real.pi / 2 + ·) (atn2_eq_arctan hrad_pos).symm
  · -- `deltaX4 > 0`: `-deltaX4 < 0`, limit = `π/2 - π/2 = 0`!
    have hval : dihY a b c q d5 d6 = 0 := by
      unfold dihY dihXf
      have hΔ : deltaX (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6) = 0 := hD0
      rw [hΔ, mul_zero, Real.sqrt_zero]; unfold atn2
      have h1 : ¬ |-(deltaX4 (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6))| < (0 : ℝ) := not_lt.mpr (abs_nonneg _)
      have h2 : ¬ (0 : ℝ) < -(deltaX4 (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6)) := not_lt.mpr (by linarith)
      have h3 : -(deltaX4 (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6)) < 0 := by linarith
      simp only [h1, h2, h3, ↓reduceIte, zero_div, Real.arctan_zero, sub_zero]; ring
    rw [hval]
    have hNt : Filter.Tendsto (fun s => -(deltaX4 (a * a) (b * b) (c * c) (g s * g s) (d5 * d5) (d6 * d6)))
        (nhdsWithin q (Set.Iio q)) (nhds (-(deltaX4 (a * a) (b * b) (c * c) (q * q) (d5 * d5) (d6 * d6)))) := by
      have ht := (hcontN.continuousAt (x := q)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio q))
      rwa [hg_eq] at ht
    have hdiv : Filter.Tendsto
        (fun s => -(deltaX4 (a * a) (b * b) (c * c) (g s * g s) (d5 * d5) (d6 * d6)) *
          (Real.sqrt (4 * (a * a) * deltaY a b c (g s) d5 d6))⁻¹)
        (nhdsWithin q (Set.Iio q)) Filter.atBot :=
      Filter.Tendsto.neg_mul_atTop (by linarith) hNt (tendsto_inv_nhdsGT_zero.comp hD_tends)
    have hatan : Filter.Tendsto
        (fun s => Real.pi / 2 + Real.arctan (-(deltaX4 (a * a) (b * b) (c * c) (g s * g s) (d5 * d5) (d6 * d6)) *
          (Real.sqrt (4 * (a * a) * deltaY a b c (g s) d5 d6))⁻¹))
        (nhdsWithin q (Set.Iio q)) (nhds (Real.pi / 2 + -(Real.pi / 2))) :=
      tendsto_const_nhds.add ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv)
    have h0' : Real.pi / 2 + -(Real.pi / 2) = 0 := by ring
    rw [h0'] at hatan
    refine hatan.congr' ?_
    filter_upwards [hDpos] with s hs
    unfold dihY dihXf
    have hrad_pos : 0 < Real.sqrt (4 * (a * a) * deltaY a b c (g s) d5 d6) := Real.sqrt_pos.mpr (by positivity)
    rw [← div_eq_mul_inv]
    exact congrArg (Real.pi / 2 + ·) (atn2_eq_arctan hrad_pos).symm

/-- Single-axis collapse `d4 → d4_lo` on the `6T1` middle triangle, even when `deltaY = 0` at `d4`! -/
theorem ph_6T1_mid_collapse_y4 {y0 y1 y2 d4_lo d4 d5 d6 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd4_lo : 301 / 100 ≤ d4_lo) (hd4_le : d4_lo ≤ d4) (hd4_hi : d4 ≤ ear6Hi y1 y2)
    (hd5 : 301 / 100 ≤ d5 ∧ d5 ≤ ear6Hi y0 y2) (hd6 : 301 / 100 ≤ d6 ∧ d6 ≤ ear6Hi y0 y1)
    (hD : 0 ≤ deltaY y0 y1 y2 d4 d5 d6) :
    taum y0 y1 y2 d4_lo d5 d6 ≤ taum y0 y1 y2 d4 d5 d6 ∧ 0 ≤ deltaY y0 y1 y2 d4_lo d5 d6 := by
  rcases eq_or_lt_of_le hd4_le with rfl | hlt
  · exact ⟨le_rfl, hD⟩
  · have hD301 : 0 < deltaY y0 y1 y2 (301 / 100) d5 d6 := ph_6T1_mid_delta_pos_301 h0 h1 h2 hd5 hd6
    have hD_open : ∀ t, d4_lo ≤ t → t < d4 → 0 < deltaY y0 y1 y2 t d5 d6 := fun t ht1 ht2 =>
      deltaY_pos_of_lo_pos_hi_nonneg_y4 (by linarith) (by norm_num) (le_trans hd4_lo ht1) ht2 hD301 hD
    have hD_lo : 0 ≤ deltaY y0 y1 y2 d4_lo d5 d6 := (hD_open d4_lo le_rfl hlt).le
    have hd5_397 : 301 / 100 ≤ d5 ∧ d5 ≤ 397 / 100 := ⟨hd5.1, by unfold ear6Hi at hd5; linarith [hd5.2]⟩
    have hd6_397 : 301 / 100 ≤ d6 ∧ d6 ≤ 397 / 100 := ⟨hd6.1, by unfold ear6Hi at hd6; linarith [hd6.2]⟩
    have hstep_lt : ∀ s, d4_lo ≤ s → s < d4 → taum y0 y1 y2 d4_lo d5 d6 ≤ taum y0 y1 y2 s d5 d6 := fun s hs1 hs2 =>
      taum_mono_y4_5 y0 y1 y2 d4_lo s d5 d6 (by linarith) (by linarith) (by linarith) (by linarith) hs1
        (fun t ht => hD_open t ht.1 (lt_of_le_of_lt ht.2 hs2))
        (fun t ht => upsX_pos_of_ear6Hi h1 h2 ⟨le_trans hd4_lo ht.1, le_trans ht.2 (le_trans hs2.le hd4_hi)⟩)
        (fun t ht => ph_6T1_mid_dy4_pos h0 h1 h2 ⟨le_trans hd4_lo ht.1, le_trans ht.2 (le_trans hs2.le hd4_hi)⟩ hd5_397 hd6_397)
    rcases eq_or_lt_of_le hD with hD0 | hDpos
    · -- Degenerate boundary `deltaY(d4) = 0`: take left limit `s ↑ d4`!
      have hD0' : deltaY y0 y1 y2 d4 d5 d6 = 0 := hD0.symm
      have hev : ∀ᶠ s in nhdsWithin d4 (Set.Iio d4), d4_lo < s ∧ s < d4 := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with s hs; exact hs
      have hDpos_ev : ∀ᶠ s in nhdsWithin d4 (Set.Iio d4), 0 < deltaY y0 y1 y2 s d5 d6 := by
        filter_upwards [hev] with s hs; exact hD_open s hs.1.le hs.2
      have h1_t : Filter.Tendsto (fun s => dihY y0 y1 y2 s d5 d6) (nhdsWithin d4 (Set.Iio d4))
          (nhds (dihY y0 y1 y2 d4 d5 d6)) :=
        tendsto_dihY_at_deltaY_zero (by linarith) continuous_id rfl hD0' hDpos_ev
          (upsX_pos_of_ear6Hi h0 h1 hd6) (upsX_pos_of_ear6Hi h0 h2 hd5)
      -- For `dihY y1 y2 y0 d5 d6 s` and `dihY y2 y0 y1 d6 s d5`: `s` varies in slot 6 or slot 5;
      -- both satisfy the same `deltaY = 0` limit via `dihY` continuous in `(d5, d6)`!
      have h2_t : Filter.Tendsto (fun s => dihY y1 y2 y0 d5 d6 s) (nhdsWithin d4 (Set.Iio d4))
          (nhds (dihY y1 y2 y0 d5 d6 d4)) := by
        have hy1p : 0 < y1 := by linarith
        have hu1 := upsX_pos_of_ear6Hi h1 h2 ⟨le_trans hd4_lo hlt.le, hd4_hi⟩
        have hu2 := upsX_pos_of_ear6Hi h1 h0 ⟨hd6.1, by unfold ear6Hi at hd6 ⊢; linarith [hd6.2]⟩
        have hΔeq : ∀ s, deltaY y1 y2 y0 d5 d6 s = deltaY y0 y1 y2 s d5 d6 := fun s => by unfold deltaY deltaX; ring
        have hd4_ne : deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (d4 * d4) ≠ 0 := by
          have hid := four_x1_deltaX_add_deltaX4_sq (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (d4 * d4)
          have hΔ0 : deltaX (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (d4 * d4) = 0 := by
            change deltaY y1 y2 y0 d5 d6 d4 = 0; rw [hΔeq, hD0']
          rw [hΔ0] at hid; intro h0'; rw [h0'] at hid
          have hu2' : 0 < upsX (y1 * y1) (y0 * y0) (d6 * d6) := by unfold upsX at hu2 ⊢; linarith
          nlinarith [mul_pos hu1 hu2']
        have hcontD : Continuous (fun s => Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y0 d5 d6 s)) := by
          unfold deltaY deltaX; fun_prop
        have hcontN : Continuous (fun s => -(deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (s * s))) := by
          unfold deltaX4; fun_prop
        have hNt : Filter.Tendsto (fun s => -(deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (s * s)))
            (nhdsWithin d4 (Set.Iio d4)) (nhds (-(deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (d4 * d4)))) :=
          (hcontN.continuousAt (x := d4)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio d4))
        have hDt : Filter.Tendsto (fun s => Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y0 d5 d6 s))
            (nhdsWithin d4 (Set.Iio d4)) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have ht := (hcontD.continuousAt (x := d4)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio d4))
            rwa [hΔeq d4, hD0', mul_zero, Real.sqrt_zero] at ht
          · filter_upwards [hDpos_ev] with s hs; rw [hΔeq s]; exact Real.sqrt_pos.mpr (by positivity)
        rcases lt_or_gt_of_ne hd4_ne with hn | hp
        · have hval : dihY y1 y2 y0 d5 d6 d4 = Real.pi := by
            unfold dihY dihXf
            have hΔ : deltaX (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (d4 * d4) = 0 := by
              change deltaY y1 y2 y0 d5 d6 d4 = 0; rw [hΔeq, hD0']
            rw [hΔ, mul_zero, Real.sqrt_zero]; unfold atn2
            have h1' : ¬ |-(deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (d4 * d4))| < (0 : ℝ) := not_lt.mpr (abs_nonneg _)
            have h2' : (0 : ℝ) < -(deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (d4 * d4)) := by linarith
            simp only [h1', h2', ↓reduceIte, zero_div, Real.arctan_zero, sub_zero]; ring
          rw [hval]
          have hdiv := Filter.Tendsto.pos_mul_atTop (by linarith) hNt (tendsto_inv_nhdsGT_zero.comp hDt)
          have hatan : Filter.Tendsto (fun s => Real.pi / 2 + Real.arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (s * s)) *
              (Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y0 d5 d6 s))⁻¹)) (nhdsWithin d4 (Set.Iio d4)) (nhds Real.pi) := by
            simpa [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] using
              (tendsto_const_nhds (x := Real.pi / 2)).add ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv)
          refine hatan.congr' ?_
          filter_upwards [hDpos_ev] with s hs
          unfold dihY dihXf
          have hrad : 0 < Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y0 d5 d6 s) := by rw [hΔeq s]; exact Real.sqrt_pos.mpr (by positivity)
          rw [← div_eq_mul_inv]
          exact congrArg (Real.pi / 2 + ·) (atn2_eq_arctan hrad).symm
        · have hval : dihY y1 y2 y0 d5 d6 d4 = 0 := by
            unfold dihY dihXf
            have hΔ : deltaX (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (d4 * d4) = 0 := by
              change deltaY y1 y2 y0 d5 d6 d4 = 0; rw [hΔeq, hD0']
            rw [hΔ, mul_zero, Real.sqrt_zero]; unfold atn2
            have h1' : ¬ |-(deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (d4 * d4))| < (0 : ℝ) := not_lt.mpr (abs_nonneg _)
            have h2' : ¬ (0 : ℝ) < -(deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (d4 * d4)) := not_lt.mpr (by linarith)
            have h3' : -(deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (d4 * d4)) < 0 := by linarith
            simp only [h1', h2', h3', ↓reduceIte, zero_div, Real.arctan_zero, sub_zero]; ring
          rw [hval]
          have hdiv := Filter.Tendsto.neg_mul_atTop (by linarith) hNt (tendsto_inv_nhdsGT_zero.comp hDt)
          have hatan : Filter.Tendsto (fun s => Real.pi / 2 + Real.arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y0 * y0) (d5 * d5) (d6 * d6) (s * s)) *
              (Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y0 d5 d6 s))⁻¹)) (nhdsWithin d4 (Set.Iio d4)) (nhds 0) := by
            simpa [show Real.pi / 2 + -(Real.pi / 2) = 0 by ring] using
              (tendsto_const_nhds (x := Real.pi / 2)).add ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv)
          refine hatan.congr' ?_
          filter_upwards [hDpos_ev] with s hs
          unfold dihY dihXf
          have hrad : 0 < Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y0 d5 d6 s) := by rw [hΔeq s]; exact Real.sqrt_pos.mpr (by positivity)
          rw [← div_eq_mul_inv]
          exact congrArg (Real.pi / 2 + ·) (atn2_eq_arctan hrad).symm
      have h3_t : Filter.Tendsto (fun s => dihY y2 y0 y1 d6 s d5) (nhdsWithin d4 (Set.Iio d4))
          (nhds (dihY y2 y0 y1 d6 d4 d5)) := by
        have hy2p : 0 < y2 := by linarith
        have hsw : ∀ s, dihY y2 y0 y1 d6 s d5 = dihY y2 y1 y0 d6 d5 s := fun s => by
          rw [dihY_swap23_5]
        simp_rw [hsw]
        have hu1 := upsX_pos_of_ear6Hi h2 h1 ⟨le_trans hd4_lo hlt.le, by unfold ear6Hi at hd4_hi ⊢; linarith⟩
        have hu2 := upsX_pos_of_ear6Hi h2 h0 ⟨hd5.1, by unfold ear6Hi at hd5 ⊢; linarith [hd5.2]⟩
        have hΔeq : ∀ s, deltaY y2 y1 y0 d6 d5 s = deltaY y0 y1 y2 s d5 d6 := fun s => by unfold deltaY deltaX; ring
        have hd4_ne : deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (d4 * d4) ≠ 0 := by
          have hid := four_x1_deltaX_add_deltaX4_sq (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (d4 * d4)
          have hΔ0 : deltaX (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (d4 * d4) = 0 := by
            change deltaY y2 y1 y0 d6 d5 d4 = 0; rw [hΔeq, hD0']
          rw [hΔ0] at hid; intro h0'; rw [h0'] at hid
          nlinarith [mul_pos hu1 hu2]
        have hcontD : Continuous (fun s => Real.sqrt (4 * (y2 * y2) * deltaY y2 y1 y0 d6 d5 s)) := by
          unfold deltaY deltaX; fun_prop
        have hcontN : Continuous (fun s => -(deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (s * s))) := by
          unfold deltaX4; fun_prop
        have hNt : Filter.Tendsto (fun s => -(deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (s * s)))
            (nhdsWithin d4 (Set.Iio d4)) (nhds (-(deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (d4 * d4)))) :=
          (hcontN.continuousAt (x := d4)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio d4))
        have hDt : Filter.Tendsto (fun s => Real.sqrt (4 * (y2 * y2) * deltaY y2 y1 y0 d6 d5 s))
            (nhdsWithin d4 (Set.Iio d4)) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have ht := (hcontD.continuousAt (x := d4)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio d4))
            rwa [hΔeq d4, hD0', mul_zero, Real.sqrt_zero] at ht
          · filter_upwards [hDpos_ev] with s hs; rw [hΔeq s]; exact Real.sqrt_pos.mpr (by positivity)
        rcases lt_or_gt_of_ne hd4_ne with hn | hp
        · have hval : dihY y2 y1 y0 d6 d5 d4 = Real.pi := by
            unfold dihY dihXf
            have hΔ : deltaX (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (d4 * d4) = 0 := by
              change deltaY y2 y1 y0 d6 d5 d4 = 0; rw [hΔeq, hD0']
            rw [hΔ, mul_zero, Real.sqrt_zero]; unfold atn2
            have h1' : ¬ |-(deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (d4 * d4))| < (0 : ℝ) := not_lt.mpr (abs_nonneg _)
            have h2' : (0 : ℝ) < -(deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (d4 * d4)) := by linarith
            simp only [h1', h2', ↓reduceIte, zero_div, Real.arctan_zero, sub_zero]; ring
          rw [hval]
          have hdiv := Filter.Tendsto.pos_mul_atTop (by linarith) hNt (tendsto_inv_nhdsGT_zero.comp hDt)
          have hatan : Filter.Tendsto (fun s => Real.pi / 2 + Real.arctan (-(deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (s * s)) *
              (Real.sqrt (4 * (y2 * y2) * deltaY y2 y1 y0 d6 d5 s))⁻¹)) (nhdsWithin d4 (Set.Iio d4)) (nhds Real.pi) := by
            simpa [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] using
              (tendsto_const_nhds (x := Real.pi / 2)).add ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv)
          refine hatan.congr' ?_
          filter_upwards [hDpos_ev] with s hs
          unfold dihY dihXf
          have hrad : 0 < Real.sqrt (4 * (y2 * y2) * deltaY y2 y1 y0 d6 d5 s) := by rw [hΔeq s]; exact Real.sqrt_pos.mpr (by positivity)
          rw [← div_eq_mul_inv]
          exact congrArg (Real.pi / 2 + ·) (atn2_eq_arctan hrad).symm
        · have hval : dihY y2 y1 y0 d6 d5 d4 = 0 := by
            unfold dihY dihXf
            have hΔ : deltaX (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (d4 * d4) = 0 := by
              change deltaY y2 y1 y0 d6 d5 d4 = 0; rw [hΔeq, hD0']
            rw [hΔ, mul_zero, Real.sqrt_zero]; unfold atn2
            have h1' : ¬ |-(deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (d4 * d4))| < (0 : ℝ) := not_lt.mpr (abs_nonneg _)
            have h2' : ¬ (0 : ℝ) < -(deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (d4 * d4)) := not_lt.mpr (by linarith)
            have h3' : -(deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (d4 * d4)) < 0 := by linarith
            simp only [h1', h2', h3', ↓reduceIte, zero_div, Real.arctan_zero, sub_zero]; ring
          rw [hval]
          have hdiv := Filter.Tendsto.neg_mul_atTop (by linarith) hNt (tendsto_inv_nhdsGT_zero.comp hDt)
          have hatan : Filter.Tendsto (fun s => Real.pi / 2 + Real.arctan (-(deltaX4 (y2 * y2) (y1 * y1) (y0 * y0) (d6 * d6) (d5 * d5) (s * s)) *
              (Real.sqrt (4 * (y2 * y2) * deltaY y2 y1 y0 d6 d5 s))⁻¹)) (nhdsWithin d4 (Set.Iio d4)) (nhds 0) := by
            simpa [show Real.pi / 2 + -(Real.pi / 2) = 0 by ring] using
              (tendsto_const_nhds (x := Real.pi / 2)).add ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv)
          refine hatan.congr' ?_
          filter_upwards [hDpos_ev] with s hs
          unfold dihY dihXf
          have hrad : 0 < Real.sqrt (4 * (y2 * y2) * deltaY y2 y1 y0 d6 d5 s) := by rw [hΔeq s]; exact Real.sqrt_pos.mpr (by positivity)
          rw [← div_eq_mul_inv]
          exact congrArg (Real.pi / 2 + ·) (atn2_eq_arctan hrad).symm
      have htau_t : Filter.Tendsto (fun s => taum y0 y1 y2 s d5 d6) (nhdsWithin d4 (Set.Iio d4))
          (nhds (taum y0 y1 y2 d4 d5 d6)) := by
        simp_rw [taum_eq_rho_dihY]
        exact (((tendsto_const_nhds.mul h1_t).add (tendsto_const_nhds.mul h2_t)).add
          (tendsto_const_nhds.mul h3_t)).sub tendsto_const_nhds
      have hge_ev : ∀ᶠ s in nhdsWithin d4 (Set.Iio d4), taum y0 y1 y2 d4_lo d5 d6 ≤ taum y0 y1 y2 s d5 d6 := by
        filter_upwards [hev] with s hs; exact hstep_lt s hs.1.le hs.2
      exact ⟨ge_of_tendsto htau_t hge_ev, hD_lo⟩
    · -- Interior `0 < deltaY(d4)`: direct `taum_mono_y4_5`!
      refine ⟨taum_mono_y4_5 y0 y1 y2 d4_lo d4 d5 d6 (by linarith) (by linarith) (by linarith) (by linarith) hd4_le
        (fun t ht => by
          rcases eq_or_lt_of_le ht.2 with rfl | hlt'
          · exact hDpos
          · exact hD_open t ht.1 hlt')
        (fun t ht => upsX_pos_of_ear6Hi h1 h2 ⟨le_trans hd4_lo ht.1, le_trans ht.2 hd4_hi⟩)
        (fun t ht => ph_6T1_mid_dy4_pos h0 h1 h2 ⟨le_trans hd4_lo ht.1, le_trans ht.2 hd4_hi⟩ hd5_397 hd6_397),
        hD_lo⟩

/-- Full 3-step collapse `(d4, d5, d6) → (d4_lo, d5_lo, d6_lo)` on the `6T1` middle triangle! -/
theorem ph_6T1_mid_collapse3 {y0 y1 y2 d4_lo d4 d5_lo d5 d6_lo d6 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd4 : 301 / 100 ≤ d4_lo ∧ d4_lo ≤ d4 ∧ d4 ≤ ear6Hi y1 y2)
    (hd5 : 301 / 100 ≤ d5_lo ∧ d5_lo ≤ d5 ∧ d5 ≤ ear6Hi y0 y2)
    (hd6 : 301 / 100 ≤ d6_lo ∧ d6_lo ≤ d6 ∧ d6 ≤ ear6Hi y0 y1)
    (hD : 0 ≤ deltaY y0 y1 y2 d4 d5 d6) :
    taum y0 y1 y2 d4_lo d5_lo d6_lo ≤ taum y0 y1 y2 d4 d5 d6 := by
  have ⟨hs1, hD1⟩ := ph_6T1_mid_collapse_y4 h0 h1 h2 hd4.1 hd4.2.1 hd4.2.2
    ⟨le_trans hd5.1 hd5.2.1, hd5.2.2⟩ ⟨le_trans hd6.1 hd6.2.1, hd6.2.2⟩ hD
  -- Step 2: rotate `(y0, y1, y2, d4_lo, d5, d6) → (y1, y2, y0, d5, d6, d4_lo)`
  have hD1' : 0 ≤ deltaY y1 y2 y0 d5 d6 d4_lo := by
    have : deltaY y1 y2 y0 d5 d6 d4_lo = deltaY y0 y1 y2 d4_lo d5 d6 := by unfold deltaY deltaX; ring
    linarith
  have ⟨hs2, hD2⟩ := ph_6T1_mid_collapse_y4 h1 h2 h0 hd5.1 hd5.2.1
    (by unfold ear6Hi at hd5 ⊢; linarith [hd5.2.2])
    ⟨le_trans hd6.1 hd6.2.1, by unfold ear6Hi at hd6 ⊢; linarith [hd6.2.2]⟩
    ⟨hd4.1, le_trans hd4.2.1 hd4.2.2⟩ hD1'
  rw [taum_cyc_5 y0 y1 y2 d4_lo d5_lo d6, taum_cyc_5 y0 y1 y2 d4_lo d5 d6] at hs2
  -- Step 3: rotate `(y1, y2, y0, d5_lo, d6, d4_lo) → (y2, y0, y1, d6, d4_lo, d5_lo)`
  have hD2' : 0 ≤ deltaY y2 y0 y1 d6 d4_lo d5_lo := by
    have : deltaY y2 y0 y1 d6 d4_lo d5_lo = deltaY y1 y2 y0 d5_lo d6 d4_lo := by unfold deltaY deltaX; ring
    linarith
  have ⟨hs3, _⟩ := ph_6T1_mid_collapse_y4 h2 h0 h1 hd6.1 hd6.2.1 hd6.2.2
    ⟨hd4.1, by unfold ear6Hi at hd4 ⊢; linarith [hd4.2.1, hd4.2.2]⟩
    ⟨hd5.1, by unfold ear6Hi at hd5 ⊢; linarith [hd5.2.1, hd5.2.2]⟩ hD2'
  rw [taum_cyc_5 y1 y2 y0 d5_lo d6_lo d4_lo, taum_cyc_5 y0 y1 y2 d4_lo d5_lo d6_lo,
      taum_cyc_5 y1 y2 y0 d5_lo d6 d4_lo, taum_cyc_5 y0 y1 y2 d4_lo d5_lo d6] at hs3
  linarith

/-! ## 4. 5-Bucket Ear Lower Bounds (`ph_6T1_ear_bucket`) -/

noncomputable def bk6Lo (b : Fin 5) (a c : ℝ) : ℝ :=
  match b with
  | 0 => 301 / 100
  | 1 => 71 / 50 + (21 / 50) * (a + c)
  | 2 => 77 / 50 + (21 / 50) * (a + c)
  | 3 => 33 / 20 + (21 / 50) * (a + c)
  | 4 => 173 / 100 + (21 / 50) * (a + c)

noncomputable def bk6Lb (b : Fin 5) : ℝ :=
  match b with
  | 0 => 1 / 25
  | 1 => -(7 / 40)
  | 2 => -(69 / 200)
  | 3 => -(59 / 125)
  | 4 => -(69 / 125)

private lemma bk6Lo_comm (b : Fin 5) (a c : ℝ) : bk6Lo b c a = bk6Lo b a c := by
  fin_cases b <;> simp [bk6Lo] <;> ring

private lemma bk6Lo_bounds (b : Fin 5) {a c : ℝ} (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hc : 2 ≤ c ∧ c ≤ 63 / 25) :
    301 / 100 ≤ bk6Lo b a c ∧ bk6Lo b a c ≤ 173 / 100 + (21 / 50) * (a + c) := by
  fin_cases b <;> (dsimp only [bk6Lo]; constructor <;> linarith)

/-- Secant `0 < deltaY` helpers for the 4 curved ear bucket boundaries `B0..B3`! -/
private lemma ear6_deltaY_pos_B0 {y0 y1 y2 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) :
    0 < deltaY y0 y1 y2 (71 / 50 + (21 / 50) * (y1 + y2)) 2 2 := by
  refine ear_deltaY_pos_of_secant (y0_hi := 63 / 25) (f0 := 782 / 100) (b := 273 / 100)
    ⟨h0.1, h0.2, le_rfl⟩ h1 h2 (by linarith) (by linarith) (by norm_num) (by norm_num)
    (fun y hy => upsX_secant_252 hy) ?_
  unfold deltaX4
  have hs1 : 0 ≤ (y1 - 2) * (63 / 25 - y1) := by nlinarith
  have hs2 : 0 ≤ (y2 - 2) * (63 / 25 - y2) := by nlinarith
  have hdiff : 0 ≤ (y1 - y2) ^ 2 := sq_nonneg _
  nlinarith

private lemma ear6_deltaY_pos_B1 {y0 y1 y2 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 59 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) :
    0 < deltaY y0 y1 y2 (77 / 50 + (21 / 50) * (y1 + y2)) 2 2 := by
  refine ear_deltaY_pos_of_secant (y0_hi := 59 / 25) (f0 := 762 / 100) (b := 240 / 100)
    ⟨h0.1, h0.2, by norm_num⟩ h1 h2 (by linarith) (by linarith) (by norm_num) (by norm_num)
    (fun y hy => by
      unfold upsX
      set t : ℝ := y - 2
      have ht1 : 0 ≤ t := by linarith
      have ht2 : t ≤ 13 / 25 := by linarith
      have ht2sq : t ^ 2 ≤ (13 / 25) ^ 2 := by nlinarith
      have ht3 : t ^ 3 ≤ (13 / 25) ^ 2 * t := by nlinarith
      have ht4 : t ^ 4 ≤ (13 / 25) ^ 2 * t ^ 2 := by nlinarith
      have hy_eq : y = t + 2 := by linarith
      rw [hy_eq]; nlinarith) ?_
  unfold deltaX4
  have hs1 : 0 ≤ (y1 - 2) * (63 / 25 - y1) := by nlinarith
  have hs2 : 0 ≤ (y2 - 2) * (63 / 25 - y2) := by nlinarith
  have hdiff : 0 ≤ (y1 - y2) ^ 2 := sq_nonneg _
  nlinarith

private lemma ear6_deltaY_pos_B2 {y0 y1 y2 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 11 / 5) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) :
    0 < deltaY y0 y1 y2 (33 / 20 + (21 / 50) * (y1 + y2)) 2 2 := by
  refine ear_deltaY_pos_of_secant (y0_hi := 11 / 5) (f0 := 734 / 100) (b := 209 / 100)
    ⟨h0.1, h0.2, by norm_num⟩ h1 h2 (by linarith) (by linarith) (by norm_num) (by norm_num)
    (fun y hy => by
      unfold upsX
      set t : ℝ := y - 2
      have ht1 : 0 ≤ t := by linarith
      have ht2 : t ≤ 13 / 25 := by linarith
      have ht2sq : t ^ 2 ≤ (13 / 25) ^ 2 := by nlinarith
      have ht3 : t ^ 3 ≤ (13 / 25) ^ 2 * t := by nlinarith
      have ht4 : t ^ 4 ≤ (13 / 25) ^ 2 * t ^ 2 := by nlinarith
      have hy_eq : y = t + 2 := by linarith
      rw [hy_eq]; nlinarith) ?_
  unfold deltaX4
  have hs1 : 0 ≤ (y1 - 2) * (63 / 25 - y1) := by nlinarith
  have hs2 : 0 ≤ (y2 - 2) * (63 / 25 - y2) := by nlinarith
  have hdiff : 0 ≤ (y1 - y2) ^ 2 := sq_nonneg _
  nlinarith

private lemma ear6_deltaY_pos_B3 {y0 y1 y2 : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 52 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) :
    0 < deltaY y0 y1 y2 (173 / 100 + (21 / 50) * (y1 + y2)) 2 2 := by
  refine ear_deltaY_pos_of_secant (y0_hi := 52 / 25) (f0 := 710 / 100) (b := 187 / 100)
    ⟨h0.1, h0.2, by norm_num⟩ h1 h2 (by linarith) le_rfl (by norm_num) (by norm_num)
    (fun y hy => by
      unfold upsX
      set t : ℝ := y - 2
      have ht1 : 0 ≤ t := by linarith
      have ht2 : t ≤ 13 / 25 := by linarith
      have ht2sq : t ^ 2 ≤ (13 / 25) ^ 2 := by nlinarith
      have ht3 : t ^ 3 ≤ (13 / 25) ^ 2 * t := by nlinarith
      have ht4 : t ^ 4 ≤ (13 / 25) ^ 2 * t ^ 2 := by nlinarith
      have hy_eq : y = t + 2 := by linarith
      rw [hy_eq]; nlinarith) ?_
  unfold deltaX4
  have hs1 : 0 ≤ (y1 - 2) * (63 / 25 - y1) := by nlinarith
  have hs2 : 0 ≤ (y2 - 2) * (63 / 25 - y2) := by nlinarith
  have hdiff : 0 ≤ (y1 - y2) ^ 2 := sq_nonneg _
  nlinarith

/-- **Unified 5-Bucket Ear Classification & Lower Bound**:
for ANY `6T1` ear `(y0, y1, y2, d, 2, 2)` with `3.01 ≤ d` and `0 ≤ deltaY`,
there exists a bucket `b : Fin 5` such that `bk6Lo b y1 y2 ≤ d` AND `bk6Lb b ≤ taum y0 y1 y2 d 2 2`! -/
theorem ph_6T1_ear_bucket {y0 y1 y2 d : ℝ}
    (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hd : 301 / 100 ≤ d) (hD : 0 ≤ deltaY y0 y1 y2 d 2 2) :
    ∃ b : Fin 5, bk6Lo b y1 y2 ≤ d ∧ bk6Lb b ≤ taum y0 y1 y2 d 2 2 := by
  suffices hord : ∀ a0 a1 a2 e : ℝ,
      (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      301 / 100 ≤ e → 0 ≤ deltaY a0 a1 a2 e 2 2 → a1 ≤ a2 →
      ∃ b : Fin 5, bk6Lo b a1 a2 ≤ e ∧ bk6Lb b ≤ taum a0 a1 a2 e 2 2 by
    rcases le_total y1 y2 with h12 | h21
    · exact hord y0 y1 y2 d h0 h1 h2 hd hD h12
    · have hD' : 0 ≤ deltaY y0 y2 y1 d 2 2 := by
        have : deltaY y0 y2 y1 d 2 2 = deltaY y0 y1 y2 d 2 2 := by unfold deltaY deltaX; ring
        linarith
      obtain ⟨b, hlo, hlb⟩ := hord y0 y2 y1 d h0 h2 h1 hd hD' h21
      rw [bk6Lo_comm] at hlo
      rw [taum_swap23_5] at hlb
      exact ⟨b, hlo, hlb⟩
  intro a0 a1 a2 e ha0 ha1 ha2 he hD h12
  let x : Fin 6 → ℝ := ![a0, a1, a2, 2, 2, 2]
  have hsym : ∀ p ∈ ([(1, 2)] : List (Fin 6 × Fin 6)), x p.1 ≤ x p.2 := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h12
  set dB0 := (71 / 50 : ℝ) + (21 / 50) * (a1 + a2)
  set dB1 := (77 / 50 : ℝ) + (21 / 50) * (a1 + a2)
  set dB2 := (33 / 20 : ℝ) + (21 / 50) * (a1 + a2)
  set dB3 := (173 / 100 : ℝ) + (21 / 50) * (a1 + a2)
  have hDB0 : 0 < deltaY a0 a1 a2 dB0 2 2 := ear6_deltaY_pos_B0 ha0 ha1 ha2
  -- Anchor `taum(dB0) ≥ 1/25` (holds for ALL `a0 ∈ [2, 2.52]`!)
  have hB0_bd : (1 / 25 : ℝ) ≤ taum a0 a1 a2 dB0 2 2 := by
    have hx : (tBox boxPh6T1EarB0).mem x := mem_tBox_of_6_ph
      (by simpa [boxPh6T1EarB0, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha0)
      (by simpa [boxPh6T1EarB0, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
      (by simpa [boxPh6T1EarB0, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
      (by simp [boxPh6T1EarB0, vec6_3_ph, qr_val_2_ph, x])
      (by simp [boxPh6T1EarB0, vec6_4_ph, qr_val_2_ph, x])
      (by simp [boxPh6T1EarB0, vec6_5_ph, qr_val_2_ph, x])
    have hsp := earLin3Direct_spec_ph (mkQ 71 50) (mkQ 0 1) (mkQ 21 50)
      (mkQ (-1) 25) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) boxPh6T1EarB0
      (fun z hz i => by
        fin_cases i
        · have := mem_tBox_coord_ph hz 0; simp only [boxPh6T1EarB0, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 1; simp only [boxPh6T1EarB0, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
        · have := mem_tBox_coord_ph hz 2; simp only [boxPh6T1EarB0, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith)
    have hres := checkPhTreeDirect_single_sound hsp [(1, 2)] treePh6T1EarB0 certPh6T1EarB0 x hx hsym
    simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
    norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
    have heq : (71 / 50 : ℝ) + 21 / 50 * (a1 + a2) = dB0 := rfl
    rw [heq, if_pos hDB0] at hres; linarith
  by_cases hc0 : e ≤ dB0
  · -- Bucket 0: `e ∈ [3.01, dB0]`
    have h301_bd : (1 / 25 : ℝ) ≤ taum a0 a1 a2 (301 / 100) 2 2 := by
      have hx : (tBox boxPh6T1EarD301).mem x := mem_tBox_of_6_ph
        (by simpa [boxPh6T1EarD301, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using ha0)
        (by simpa [boxPh6T1EarD301, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
        (by simpa [boxPh6T1EarD301, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
        (by simp [boxPh6T1EarD301, vec6_3_ph, qr_val_2_ph, x])
        (by simp [boxPh6T1EarD301, vec6_4_ph, qr_val_2_ph, x])
        (by simp [boxPh6T1EarD301, vec6_5_ph, qr_val_2_ph, x])
      have hsp := earLin3Direct_spec_ph (mkQ 301 100) (mkQ 0 1) (mkQ 0 1)
        (mkQ (-1) 25) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) boxPh6T1EarD301
        (fun z hz i => by
          fin_cases i
          · have := mem_tBox_coord_ph hz 0; simp only [boxPh6T1EarD301, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
          · have := mem_tBox_coord_ph hz 1; simp only [boxPh6T1EarD301, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
          · have := mem_tBox_coord_ph hz 2; simp only [boxPh6T1EarD301, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith)
      have hres := checkPhTreeDirect_single_sound hsp [(1, 2)] treePh6T1EarD301 certPh6T1EarD301 x hx hsym
      have hD301 : 0 < deltaY a0 a1 a2 (301 / 100) 2 2 := ear_deltaY_pos_of_le_308 ha0 ha1 ha2 le_rfl (by linarith)
      simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
      norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
      rw [if_pos hD301] at hres; linarith
    have hq := taum_ear_quasiconcave_Icc ha0 ha1 ha2 (le_refl 0) le_rfl he hc0 hDB0
    simp only [zero_mul, add_zero] at hq
    exact ⟨0, he, le_trans (le_min h301_bd hB0_bd) hq⟩
  · push Not at hc0
    by_cases hc1 : e ≤ dB1
    · -- Bucket 1: `dB0 < e ≤ dB1`
      refine ⟨1, hc0.le, ?_⟩
      by_cases hy0 : a0 ≤ 59 / 25
      · have hDB1 := ear6_deltaY_pos_B1 ⟨ha0.1, hy0⟩ ha1 ha2
        have hB1_bd : -(7 / 40 : ℝ) ≤ taum a0 a1 a2 dB1 2 2 := by
          have hx : (tBox boxPh6T1EarB1).mem x := mem_tBox_of_6_ph
            (by simpa [boxPh6T1EarB1, vec6_0_ph, qr_val_2_ph, qr_val_236_ph, x] using And.intro ha0.1 hy0)
            (by simpa [boxPh6T1EarB1, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
            (by simpa [boxPh6T1EarB1, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
            (by simp [boxPh6T1EarB1, vec6_3_ph, qr_val_2_ph, x])
            (by simp [boxPh6T1EarB1, vec6_4_ph, qr_val_2_ph, x])
            (by simp [boxPh6T1EarB1, vec6_5_ph, qr_val_2_ph, x])
          have hsp := earLin3Direct_spec_ph (mkQ 77 50) (mkQ 0 1) (mkQ 21 50)
            (mkQ 7 40) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) boxPh6T1EarB1
            (fun z hz i => by
              fin_cases i
              · have := mem_tBox_coord_ph hz 0; simp only [boxPh6T1EarB1, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
              · have := mem_tBox_coord_ph hz 1; simp only [boxPh6T1EarB1, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
              · have := mem_tBox_coord_ph hz 2; simp only [boxPh6T1EarB1, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith)
          have hres := checkPhTreeDirect_single_sound hsp [(1, 2)] treePh6T1EarB1 certPh6T1EarB1 x hx hsym
          simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
          norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
          have heq : (77 / 50 : ℝ) + 21 / 50 * (a1 + a2) = dB1 := rfl
          rw [heq, if_pos hDB1] at hres; linarith
        have hq := taum_ear_quasiconcave_Icc ha0 ha1 ha2 (le_refl 0) (by dsimp only [dB0]; linarith) hc0.le hc1 hDB1
        simp only [zero_mul, add_zero] at hq
        simpa [bk6Lb] using le_trans (le_min (by linarith) hB1_bd) hq
      · push Not at hy0
        have hq := taum_ear_quasiconcave_to_flat_nonneg (B := -(7 / 40)) ha0 ha1 ha2 (le_refl 0)
          (by dsimp only [dB0]; linarith) hc0.le hD (by dsimp only [dB0]; linarith) hDB0.le
          (by simp only [zero_mul, add_zero]; linarith) (by simp only [zero_mul, add_zero]; linarith)
        simpa [bk6Lb] using hq
    · push Not at hc1
      by_cases hc2 : e ≤ dB2
      · -- Bucket 2: `dB1 < e ≤ dB2`
        refine ⟨2, hc1.le, ?_⟩
        by_cases hy0 : a0 ≤ 11 / 5
        · have hDB2 := ear6_deltaY_pos_B2 ⟨ha0.1, hy0⟩ ha1 ha2
          have hB2_bd : -(69 / 200 : ℝ) ≤ taum a0 a1 a2 dB2 2 2 := by
            have hx : (tBox boxPh6T1EarB2).mem x := mem_tBox_of_6_ph
              (by simpa [boxPh6T1EarB2, vec6_0_ph, qr_val_2_ph, qr_val_220_ph, x] using And.intro ha0.1 hy0)
              (by simpa [boxPh6T1EarB2, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
              (by simpa [boxPh6T1EarB2, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
              (by simp [boxPh6T1EarB2, vec6_3_ph, qr_val_2_ph, x])
              (by simp [boxPh6T1EarB2, vec6_4_ph, qr_val_2_ph, x])
              (by simp [boxPh6T1EarB2, vec6_5_ph, qr_val_2_ph, x])
            have hsp := earLin3Direct_spec_ph (mkQ 33 20) (mkQ 0 1) (mkQ 21 50)
              (mkQ 69 200) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) boxPh6T1EarB2
              (fun z hz i => by
                fin_cases i
                · have := mem_tBox_coord_ph hz 0; simp only [boxPh6T1EarB2, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
                · have := mem_tBox_coord_ph hz 1; simp only [boxPh6T1EarB2, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
                · have := mem_tBox_coord_ph hz 2; simp only [boxPh6T1EarB2, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith)
            have hres := checkPhTreeDirect_single_sound hsp [(1, 2)] treePh6T1EarB2 certPh6T1EarB2 x hx hsym
            simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
            norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
            have heq : (33 / 20 : ℝ) + 21 / 50 * (a1 + a2) = dB2 := rfl
            rw [heq, if_pos hDB2] at hres; linarith
          have hq := taum_ear_quasiconcave_Icc ha0 ha1 ha2 (le_refl 0) (by dsimp only [dB0]; linarith) hc0.le hc2 hDB2
          simp only [zero_mul, add_zero] at hq
          simpa [bk6Lb] using le_trans (le_min (by linarith) hB2_bd) hq
        · push Not at hy0
          have hq := taum_ear_quasiconcave_to_flat_nonneg (B := -(69 / 200)) ha0 ha1 ha2 (le_refl 0)
            (by dsimp only [dB0]; linarith) hc0.le hD (by dsimp only [dB0]; linarith) hDB0.le
            (by simp only [zero_mul, add_zero]; linarith) (by simp only [zero_mul, add_zero]; linarith)
          simpa [bk6Lb] using hq
      · push Not at hc2
        by_cases hc3 : e ≤ dB3
        · -- Bucket 3: `dB2 < e ≤ dB3`
          refine ⟨3, hc2.le, ?_⟩
          by_cases hy0 : a0 ≤ 52 / 25
          · have hDB3 := ear6_deltaY_pos_B3 ⟨ha0.1, hy0⟩ ha1 ha2
            have hB3_bd : -(59 / 125 : ℝ) ≤ taum a0 a1 a2 dB3 2 2 := by
              have hx : (tBox boxPh6T1EarB3).mem x := mem_tBox_of_6_ph
                (by simpa [boxPh6T1EarB3, vec6_0_ph, qr_val_2_ph, qr_val_208_ph, x] using And.intro ha0.1 hy0)
                (by simpa [boxPh6T1EarB3, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using ha1)
                (by simpa [boxPh6T1EarB3, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using ha2)
                (by simp [boxPh6T1EarB3, vec6_3_ph, qr_val_2_ph, x])
                (by simp [boxPh6T1EarB3, vec6_4_ph, qr_val_2_ph, x])
                (by simp [boxPh6T1EarB3, vec6_5_ph, qr_val_2_ph, x])
              have hsp := earLin3Direct_spec_ph (mkQ 173 100) (mkQ 0 1) (mkQ 21 50)
                (mkQ 59 125) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) boxPh6T1EarB3
                (fun z hz i => by
                  fin_cases i
                  · have := mem_tBox_coord_ph hz 0; simp only [boxPh6T1EarB3, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
                  · have := mem_tBox_coord_ph hz 1; simp only [boxPh6T1EarB3, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
                  · have := mem_tBox_coord_ph hz 2; simp only [boxPh6T1EarB3, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith)
              have hres := checkPhTreeDirect_single_sound hsp [(1, 2)] treePh6T1EarB3 certPh6T1EarB3 x hx hsym
              simp only [lin3DDirectTaumTarget, lin3Dd3, lin3Dd4, lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hres
              norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ] at hres
              have heq : (173 / 100 : ℝ) + 21 / 50 * (a1 + a2) = dB3 := rfl
              rw [heq, if_pos hDB3] at hres; linarith
            have hq := taum_ear_quasiconcave_Icc ha0 ha1 ha2 (le_refl 0) (by dsimp only [dB0]; linarith) hc0.le hc3 hDB3
            simp only [zero_mul, add_zero] at hq
            simpa [bk6Lb] using le_trans (le_min (by linarith) hB3_bd) hq
          · push Not at hy0
            have hq := taum_ear_quasiconcave_to_flat_nonneg (B := -(59 / 125)) ha0 ha1 ha2 (le_refl 0)
              (by dsimp only [dB0]; linarith) hc0.le hD (by dsimp only [dB0]; linarith) hDB0.le
              (by simp only [zero_mul, add_zero]; linarith) (by simp only [zero_mul, add_zero]; linarith)
            simpa [bk6Lb] using hq
        · push Not at hc3
          -- Bucket 4: `dB3 < e` (flat bound `-0.5513 > -0.552` works for ALL `a0 ∈ [2, 2.52]`!)
          refine ⟨4, hc3.le, ?_⟩
          have hq := taum_ear_quasiconcave_to_flat_nonneg (B := -(69 / 125)) ha0 ha1 ha2 (le_refl 0)
            (by dsimp only [dB0]; linarith) hc0.le hD (by dsimp only [dB0]; linarith) hDB0.le
            (by simp only [zero_mul, add_zero]; linarith) (by simp only [zero_mul, add_zero]; linarith)
          simpa [bk6Lb] using hq

/-! ## 5. 35 Ordered `6T1_Mid` Bucket Certs + `S_3` Sorting -/

private lemma bk6Spec_eq_bk6Lo (b : Fin 5) (a c : ℝ) :
    (qrToQ (bk6Spec b.val).2.1 : ℝ) + (qrToQ (bk6Spec b.val).2.2 : ℝ) * (a + c) = bk6Lo b a c := by
  fin_cases b <;> (simp only [bk6Spec, bk6Lo, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ])

private lemma mid6T1_eval_one (b0 b1 b2 : Fin 5) (cGoal : OxI.QR) (symPairs : List (Fin 6 × Fin 6))
    (box : CBox6) (tree : LpTreeL2Plus)
    (hbeq : box = boxPh6T1Mid_000)
    (hchk : checkPhTreeDirect [evPh6T1Mid b0.val b1.val b2.val cGoal] symPairs box tree = true)
    (hc : (qrToQ cGoal : ℝ) = -(712 / 1000 : ℝ) + bk6Lb b0 + bk6Lb b1 + bk6Lb b2)
    {y0 y1 y2 : ℝ} (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hsym : ∀ p ∈ symPairs, (![y0, y1, y2, (2 : ℝ), 2, 2] : Fin 6 → ℝ) p.1 ≤ (![y0, y1, y2, (2 : ℝ), 2, 2] : Fin 6 → ℝ) p.2) :
    (712 / 1000 : ℝ) - bk6Lb b0 - bk6Lb b1 - bk6Lb b2 ≤
      taum y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b1 y0 y2) (bk6Lo b2 y0 y1) := by
  subst hbeq
  let x : Fin 6 → ℝ := ![y0, y1, y2, 2, 2, 2]
  have hx : (tBox boxPh6T1Mid_000).mem x := mem_tBox_of_6_ph
    (by simpa [boxPh6T1Mid_000, vec6_0_ph, qr_val_2_ph, qr_val_252_ph, x] using h0)
    (by simpa [boxPh6T1Mid_000, vec6_1_ph, qr_val_2_ph, qr_val_252_ph, x] using h1)
    (by simpa [boxPh6T1Mid_000, vec6_2_ph, qr_val_2_ph, qr_val_252_ph, x] using h2)
    (by simp [boxPh6T1Mid_000, vec6_3_ph, qr_val_2_ph, x])
    (by simp [boxPh6T1Mid_000, vec6_4_ph, qr_val_2_ph, x])
    (by simp [boxPh6T1Mid_000, vec6_5_ph, qr_val_2_ph, x])
  have hpos : ∀ z, (tBox boxPh6T1Mid_000).mem z → ∀ i : Fin 3, 0 < z ⟨i.val, by omega⟩ := fun z hz i => by
    fin_cases i
    · have := mem_tBox_coord_ph hz 0; simp only [boxPh6T1Mid_000, vec6_0_ph, qr_val_2_ph] at this; dsimp; linarith
    · have := mem_tBox_coord_ph hz 1; simp only [boxPh6T1Mid_000, vec6_1_ph, qr_val_2_ph] at this; dsimp; linarith
    · have := mem_tBox_coord_ph hz 2; simp only [boxPh6T1Mid_000, vec6_2_ph, qr_val_2_ph] at this; dsimp; linarith
  have hres := mid6T1_pos_direct56 b0.val b1.val b2.val cGoal boxPh6T1Mid_000 symPairs tree hpos hchk x hx hsym
  have hd3 : lin3Dd3 (qrToQ (bk6Spec b0.val).2.1 : ℝ) 0 (qrToQ (bk6Spec b0.val).2.2 : ℝ) x = bk6Lo b0 y1 y2 := by
    simp only [lin3Dd3, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero]
    exact bk6Spec_eq_bk6Lo b0 y1 y2
  have hd4 : lin3Dd4 (qrToQ (bk6Spec b1.val).2.1 : ℝ) (qrToQ (bk6Spec b1.val).2.2 : ℝ) x = bk6Lo b1 y0 y2 := by
    simp only [lin3Dd4, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact bk6Spec_eq_bk6Lo b1 y0 y2
  have hd5 : lin3Dd5 (qrToQ (bk6Spec b2.val).2.1 : ℝ) (qrToQ (bk6Spec b2.val).2.2 : ℝ) x = bk6Lo b2 y0 y1 := by
    simp only [lin3Dd5, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact bk6Spec_eq_bk6Lo b2 y0 y1
  have hDpos : 0 < deltaY y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b1 y0 y2) (bk6Lo b2 y0 y1) :=
    ph_6T1_mid_delta_pos_of_le_173 h0 h1 h2 (bk6Lo_bounds b0 h1 h2) (bk6Lo_bounds b1 h0 h2) (bk6Lo_bounds b2 h0 h1)
  simp only [lin3DDirectTaumTarget, hd3, hd4, hd5, hc, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_mul, add_zero] at hres
  rw [if_pos hDpos] at hres
  linarith

/-- Symmetric `S_3` wrapper for `b0 = b1 = b2`: sorts `(y0, y1, y2)` into `y0' ≤ y1' ≤ y2'`. -/
private lemma mid6T1_eval_eq3 (b : Fin 5) (cGoal : OxI.QR) (box : CBox6) (tree : LpTreeL2Plus)
    (hbeq : box = boxPh6T1Mid_000)
    (hchk : checkPhTreeDirect [evPh6T1Mid b.val b.val b.val cGoal] [(0, 1), (1, 2)] box tree = true)
    (hc : (qrToQ cGoal : ℝ) = -(712 / 1000 : ℝ) + bk6Lb b + bk6Lb b + bk6Lb b)
    {y0 y1 y2 : ℝ} (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) :
    (712 / 1000 : ℝ) - bk6Lb b - bk6Lb b - bk6Lb b ≤
      taum y0 y1 y2 (bk6Lo b y1 y2) (bk6Lo b y0 y2) (bk6Lo b y0 y1) := by
  have hgo : ∀ a0 a1 a2 : ℝ, (2 ≤ a0 ∧ a0 ≤ 63 / 25) → (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      a0 ≤ a1 → a1 ≤ a2 → (712 / 1000 : ℝ) - bk6Lb b - bk6Lb b - bk6Lb b ≤
        taum a0 a1 a2 (bk6Lo b a1 a2) (bk6Lo b a0 a2) (bk6Lo b a0 a1) := fun a0 a1 a2 ha0 ha1 ha2 h01 h12 =>
    mid6T1_eval_one b b b cGoal [(0, 1), (1, 2)] box tree hbeq hchk hc ha0 ha1 ha2 (by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simpa)
  have hsw12 : ∀ a0 a1 a2 : ℝ, taum a0 a2 a1 (bk6Lo b a2 a1) (bk6Lo b a0 a1) (bk6Lo b a0 a2) =
      taum a0 a1 a2 (bk6Lo b a1 a2) (bk6Lo b a0 a2) (bk6Lo b a0 a1) := fun a0 a1 a2 => by
    rw [bk6Lo_comm b a1 a2, taum_swap23_5]
  have hcyc : ∀ a0 a1 a2 : ℝ, taum a1 a2 a0 (bk6Lo b a2 a0) (bk6Lo b a1 a0) (bk6Lo b a1 a2) =
      taum a0 a1 a2 (bk6Lo b a1 a2) (bk6Lo b a0 a2) (bk6Lo b a0 a1) := fun a0 a1 a2 => by
    rw [bk6Lo_comm b a0 a2, bk6Lo_comm b a0 a1, taum_cyc_5]
  rcases le_total y0 y1 with h01 | h10
  · rcases le_total y1 y2 with h12 | h21
    · exact hgo y0 y1 y2 h0 h1 h2 h01 h12
    · rcases le_total y0 y2 with h02 | h20
      · rw [← hsw12]; exact hgo y0 y2 y1 h0 h2 h1 h02 h21
      · rw [← hcyc, ← hcyc]; exact hgo y2 y0 y1 h2 h0 h1 h20 h01
  · rcases le_total y0 y2 with h02 | h20
    · rw [← hcyc, ← hsw12]; exact hgo y1 y0 y2 h1 h0 h2 h10 h02
    · rcases le_total y1 y2 with h12 | h21
      · rw [← hcyc]; exact hgo y1 y2 y0 h1 h2 h0 h12 h20
      · rw [← hcyc, ← hcyc, ← hsw12]; exact hgo y2 y1 y0 h2 h1 h0 h21 h10

/-- Symmetric wrapper for `b0 = b1` (`symPairs = [(0, 1)]`). -/
private lemma mid6T1_eval_eq01 (b0 b2 : Fin 5) (cGoal : OxI.QR) (box : CBox6) (tree : LpTreeL2Plus)
    (hbeq : box = boxPh6T1Mid_000)
    (hchk : checkPhTreeDirect [evPh6T1Mid b0.val b0.val b2.val cGoal] [(0, 1)] box tree = true)
    (hc : (qrToQ cGoal : ℝ) = -(712 / 1000 : ℝ) + bk6Lb b0 + bk6Lb b0 + bk6Lb b2)
    {y0 y1 y2 : ℝ} (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) :
    (712 / 1000 : ℝ) - bk6Lb b0 - bk6Lb b0 - bk6Lb b2 ≤
      taum y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b0 y0 y2) (bk6Lo b2 y0 y1) := by
  rcases le_total y0 y1 with h01 | h10
  · exact mid6T1_eval_one b0 b0 b2 cGoal [(0, 1)] box tree hbeq hchk hc h0 h1 h2 (by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; simpa)
  · have hs := mid6T1_eval_one b0 b0 b2 cGoal [(0, 1)] box tree hbeq hchk hc h1 h0 h2 (by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; simpa)
    have hsw : taum y1 y0 y2 (bk6Lo b0 y0 y2) (bk6Lo b0 y1 y2) (bk6Lo b2 y1 y0) =
        taum y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b0 y0 y2) (bk6Lo b2 y0 y1) := by
      rw [bk6Lo_comm b2 y0 y1, ← taum_cyc_5 y0 y1 y2, ← taum_swap23_5 y1 y2 y0, taum_cyc_5 y2 y1 y0]
    rwa [hsw] at hs

/-- Symmetric wrapper for `b1 = b2` (`symPairs = [(1, 2)]`). -/
private lemma mid6T1_eval_eq12 (b0 b1 : Fin 5) (cGoal : OxI.QR) (box : CBox6) (tree : LpTreeL2Plus)
    (hbeq : box = boxPh6T1Mid_000)
    (hchk : checkPhTreeDirect [evPh6T1Mid b0.val b1.val b1.val cGoal] [(1, 2)] box tree = true)
    (hc : (qrToQ cGoal : ℝ) = -(712 / 1000 : ℝ) + bk6Lb b0 + bk6Lb b1 + bk6Lb b1)
    {y0 y1 y2 : ℝ} (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) :
    (712 / 1000 : ℝ) - bk6Lb b0 - bk6Lb b1 - bk6Lb b1 ≤
      taum y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b1 y0 y2) (bk6Lo b1 y0 y1) := by
  rcases le_total y1 y2 with h12 | h21
  · exact mid6T1_eval_one b0 b1 b1 cGoal [(1, 2)] box tree hbeq hchk hc h0 h1 h2 (by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; simpa)
  · have hs := mid6T1_eval_one b0 b1 b1 cGoal [(1, 2)] box tree hbeq hchk hc h0 h2 h1 (by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; simpa)
    have hsw : taum y0 y2 y1 (bk6Lo b0 y2 y1) (bk6Lo b1 y0 y1) (bk6Lo b1 y0 y2) =
        taum y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b1 y0 y2) (bk6Lo b1 y0 y1) := by
      rw [bk6Lo_comm b0 y1 y2, taum_swap23_5]
    rwa [hsw] at hs

/-- All 35 ordered bucket triples `b0 ≤ b1 ≤ b2`! -/
private lemma ph_6T1_mid_ordered (b0 b1 b2 : Fin 5) (h01 : b0 ≤ b1) (h12 : b1 ≤ b2)
    {y0 y1 y2 : ℝ} (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) :
    (712 / 1000 : ℝ) - bk6Lb b0 - bk6Lb b1 - bk6Lb b2 ≤
      taum y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b1 y0 y2) (bk6Lo b2 y0 y1) := by
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
  · exact mid6T1_eval_eq3 0 _ _ _ rfl certPh6T1Mid_000 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_eq01 0 1 _ _ _ rfl certPh6T1Mid_001 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_eq01 0 2 _ _ _ rfl certPh6T1Mid_002 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_eq01 0 3 _ _ _ rfl certPh6T1Mid_003 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_eq01 0 4 _ _ _ rfl certPh6T1Mid_004 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq12 0 1 _ _ _ rfl certPh6T1Mid_011 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_one 0 1 2 _ [] _ _ rfl certPh6T1Mid_012 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2 (by simp)
  · exact mid6T1_eval_one 0 1 3 _ [] _ _ rfl certPh6T1Mid_013 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2 (by simp)
  · exact mid6T1_eval_one 0 1 4 _ [] _ _ rfl certPh6T1Mid_014 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2 (by simp)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq12 0 2 _ _ _ rfl certPh6T1Mid_022 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_one 0 2 3 _ [] _ _ rfl certPh6T1Mid_023 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2 (by simp)
  · exact mid6T1_eval_one 0 2 4 _ [] _ _ rfl certPh6T1Mid_024 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2 (by simp)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq12 0 3 _ _ _ rfl certPh6T1Mid_033 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_one 0 3 4 _ [] _ _ rfl certPh6T1Mid_034 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2 (by simp)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq12 0 4 _ _ _ rfl certPh6T1Mid_044 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq3 1 _ _ _ rfl certPh6T1Mid_111 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_eq01 1 2 _ _ _ rfl certPh6T1Mid_112 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_eq01 1 3 _ _ _ rfl certPh6T1Mid_113 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_eq01 1 4 _ _ _ rfl certPh6T1Mid_114 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq12 1 2 _ _ _ rfl certPh6T1Mid_122 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_one 1 2 3 _ [] _ _ rfl certPh6T1Mid_123 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2 (by simp)
  · exact mid6T1_eval_one 1 2 4 _ [] _ _ rfl certPh6T1Mid_124 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2 (by simp)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq12 1 3 _ _ _ rfl certPh6T1Mid_133 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_one 1 3 4 _ [] _ _ rfl certPh6T1Mid_134 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2 (by simp)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq12 1 4 _ _ _ rfl certPh6T1Mid_144 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq3 2 _ _ _ rfl certPh6T1Mid_222 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_eq01 2 3 _ _ _ rfl certPh6T1Mid_223 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_eq01 2 4 _ _ _ rfl certPh6T1Mid_224 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq12 2 3 _ _ _ rfl certPh6T1Mid_233 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_one 2 3 4 _ [] _ _ rfl certPh6T1Mid_234 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2 (by simp)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq12 2 4 _ _ _ rfl certPh6T1Mid_244 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq3 3 _ _ _ rfl certPh6T1Mid_333 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact mid6T1_eval_eq01 3 4 _ _ _ rfl certPh6T1Mid_334 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq12 3 4 _ _ _ rfl certPh6T1Mid_344 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact mid6T1_eval_eq3 4 _ _ _ rfl certPh6T1Mid_444 (by norm_num [bk6Lb, mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]) h0 h1 h2

/-- Arbitrary unordered `(b0, b1, b2) : Fin 5` via `S_3` sorting! -/
theorem ph_6T1_mid_bucket (b0 b1 b2 : Fin 5)
    {y0 y1 y2 : ℝ} (h0 : 2 ≤ y0 ∧ y0 ≤ 63 / 25) (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) :
    (712 / 1000 : ℝ) - bk6Lb b0 - bk6Lb b1 - bk6Lb b2 ≤
      taum y0 y1 y2 (bk6Lo b0 y1 y2) (bk6Lo b1 y0 y2) (bk6Lo b2 y0 y1) := by
  have hsw12 : ∀ (c0 c1 c2 : Fin 5) (a0 a1 a2 : ℝ),
      taum a0 a2 a1 (bk6Lo c0 a2 a1) (bk6Lo c2 a0 a1) (bk6Lo c1 a0 a2) =
      taum a0 a1 a2 (bk6Lo c0 a1 a2) (bk6Lo c1 a0 a2) (bk6Lo c2 a0 a1) := fun c0 c1 c2 a0 a1 a2 => by
    rw [bk6Lo_comm c0 a1 a2, taum_swap23_5]
  have hcyc : ∀ (c0 c1 c2 : Fin 5) (a0 a1 a2 : ℝ),
      taum a1 a2 a0 (bk6Lo c1 a2 a0) (bk6Lo c2 a1 a0) (bk6Lo c0 a1 a2) =
      taum a0 a1 a2 (bk6Lo c0 a1 a2) (bk6Lo c1 a0 a2) (bk6Lo c2 a0 a1) := fun c0 c1 c2 a0 a1 a2 => by
    rw [bk6Lo_comm c1 a0 a2, bk6Lo_comm c2 a0 a1, taum_cyc_5]
  rcases le_total b0 b1 with h01 | h10
  · rcases le_total b1 b2 with h12 | h21
    · exact ph_6T1_mid_ordered b0 b1 b2 h01 h12 h0 h1 h2
    · rcases le_total b0 b2 with h02 | h20
      · have h := ph_6T1_mid_ordered b0 b2 b1 h02 h21 h0 h2 h1
        rw [hsw12] at h; linarith
      · have h := ph_6T1_mid_ordered b2 b0 b1 h20 h01 h2 h0 h1
        rw [hcyc b1 b2 b0 y1 y2 y0, hcyc b0 b1 b2 y0 y1 y2] at h; linarith
  · rcases le_total b0 b2 with h02 | h20
    · have h := ph_6T1_mid_ordered b1 b0 b2 h10 h02 h1 h0 h2
      rw [hsw12 b1 b2 b0 y1 y2 y0, hcyc b0 b1 b2 y0 y1 y2] at h; linarith
    · rcases le_total b1 b2 with h12 | h21
      · have h := ph_6T1_mid_ordered b1 b2 b0 h12 h20 h1 h2 h0
        rw [hcyc b0 b1 b2 y0 y1 y2] at h; linarith
      · have h := ph_6T1_mid_ordered b2 b1 b0 h21 h10 h2 h1 h0
        rw [hsw12 b2 b0 b1 y2 y0 y1, hcyc b1 b2 b0 y1 y2 y0, hcyc b0 b1 b2 y0 y1 y2] at h; linarith

/-! ## 6. Main `6T1` Theorem (`poly6_6T1_ge_0712`) -/

/-- **Main `6T1` Theorem**: on `v ∈ Poly6 d_min` (`2 ≤ d_min`), if all 6 perimeter edges equal `2`
and all 6 short diagonals are `≥ 3.01`, then `0.712 ≤ tau6 v`! -/
theorem poly6_6T1_ge_0712 {d_min : ℝ} (hd_lo : 2 ≤ d_min) {v : Fin 6 → V3}
    (hv : v ∈ Poly6 d_min)
    (heq2 : ∀ i : Fin 6, dist (v i) (v (i + 1)) = 2)
    (hdiag2 : ∀ i : Fin 6, 3.01 ≤ dist (v i) (v (i + 2))) :
    (712 / 1000 : ℝ) ≤ tau6 v := by
  have hnorm : ∀ k : Fin 6, 2 ≤ ‖v k‖ ∧ ‖v k‖ ≤ 63 / 25 := fun k => by
    have := hv.1 k; exact ⟨this.1, by linarith [this.2]⟩
  have he01 : dist (v 0) (v 1) = 2 := heq2 0
  have he12 : dist (v 1) (v 2) = 2 := heq2 1
  have he23 : dist (v 2) (v 3) = 2 := heq2 2
  have he34 : dist (v 3) (v 4) = 2 := heq2 3
  have he45 : dist (v 4) (v 5) = 2 := heq2 4
  have he50 : dist (v 5) (v 0) = 2 := heq2 5
  have hd02 : 301 / 100 ≤ dist (v 0) (v 2) := by have := hdiag2 0; simp only [zero_add] at this; linarith
  have hd24 : 301 / 100 ≤ dist (v 2) (v 4) := by have := hdiag2 2; simp only [Fin.reduceAdd] at this; linarith
  have hd40 : 301 / 100 ≤ dist (v 4) (v 0) := by have := hdiag2 4; simp only [Fin.reduceAdd] at this; linarith
  -- Nonnegative `deltaY` on all 3 ears + central triangle `(0, 2, 4)`
  have hDe0 : 0 ≤ deltaY ‖v 1‖ ‖v 0‖ ‖v 2‖ (dist (v 0) (v 2)) 2 2 := by
    have h := deltaY_nonneg_of_v3 (v 1) (v 0) (v 2); rwa [he12, dist_comm (v 1) (v 0), he01] at h
  have hDe1 : 0 ≤ deltaY ‖v 3‖ ‖v 2‖ ‖v 4‖ (dist (v 2) (v 4)) 2 2 := by
    have h := deltaY_nonneg_of_v3 (v 3) (v 2) (v 4); rwa [he34, dist_comm (v 3) (v 2), he23] at h
  have hDe2 : 0 ≤ deltaY ‖v 5‖ ‖v 4‖ ‖v 0‖ (dist (v 4) (v 0)) 2 2 := by
    have h := deltaY_nonneg_of_v3 (v 5) (v 4) (v 0); rwa [he50, dist_comm (v 5) (v 4), he45] at h
  have hDmid : 0 ≤ deltaY ‖v 0‖ ‖v 2‖ ‖v 4‖ (dist (v 2) (v 4)) (dist (v 0) (v 4)) (dist (v 0) (v 2)) :=
    deltaY_nonneg_of_v3 (v 0) (v 2) (v 4)
  -- Ear upper bounds `d ≤ ear6Hi`
  have hd02_hi : dist (v 0) (v 2) ≤ ear6Hi ‖v 0‖ ‖v 2‖ := ph_6T1_ear_le_hi (hnorm 1) (hnorm 0) (hnorm 2) hd02 hDe0
  have hd24_hi : dist (v 2) (v 4) ≤ ear6Hi ‖v 2‖ ‖v 4‖ := ph_6T1_ear_le_hi (hnorm 3) (hnorm 2) (hnorm 4) hd24 hDe1
  have hd40_hi : dist (v 4) (v 0) ≤ ear6Hi ‖v 4‖ ‖v 0‖ := ph_6T1_ear_le_hi (hnorm 5) (hnorm 4) (hnorm 0) hd40 hDe2
  -- Bucket the 3 ears: `b0` for `(2, 4)`, `b1` for `(0, 4)`, `b2` for `(0, 2)`
  obtain ⟨b0, hb0_lo, hb0_tau⟩ := ph_6T1_ear_bucket (hnorm 3) (hnorm 2) (hnorm 4) hd24 hDe1
  obtain ⟨b1, hb1_lo, hb1_tau⟩ := ph_6T1_ear_bucket (hnorm 5) (hnorm 4) (hnorm 0) hd40 hDe2
  obtain ⟨b2, hb2_lo, hb2_tau⟩ := ph_6T1_ear_bucket (hnorm 1) (hnorm 0) (hnorm 2) hd02 hDe0
  -- Collapse the central triangle `(0, 2, 4)` down to `(bk6Lo b0, bk6Lo b1, bk6Lo b2)`
  have hcol := ph_6T1_mid_collapse3 (hnorm 0) (hnorm 2) (hnorm 4)
    ⟨(bk6Lo_bounds b0 (hnorm 2) (hnorm 4)).1, hb0_lo, hd24_hi⟩
    ⟨(bk6Lo_bounds b1 (hnorm 0) (hnorm 4)).1, by rw [bk6Lo_comm, dist_comm]; exact hb1_lo,
      by rw [dist_comm]; unfold ear6Hi at hd40_hi ⊢; linarith⟩
    ⟨(bk6Lo_bounds b2 (hnorm 0) (hnorm 2)).1, hb2_lo, hd02_hi⟩
    hDmid
  have hmid := ph_6T1_mid_bucket b0 b1 b2 (hnorm 0) (hnorm 2) (hnorm 4)
  -- Assemble via `poly6_6T1_split`!
  have hsplit := poly6_6T1_split hd_lo hv
  have ht0 : tauTri (v 1) (v 0) (v 2) = taum ‖v 1‖ ‖v 0‖ ‖v 2‖ (dist (v 0) (v 2)) 2 2 := by
    unfold tauTri; rw [he12, dist_comm (v 1) (v 0), he01]
  have ht1 : tauTri (v 3) (v 2) (v 4) = taum ‖v 3‖ ‖v 2‖ ‖v 4‖ (dist (v 2) (v 4)) 2 2 := by
    unfold tauTri; rw [he34, dist_comm (v 3) (v 2), he23]
  have ht2 : tauTri (v 5) (v 4) (v 0) = taum ‖v 5‖ ‖v 4‖ ‖v 0‖ (dist (v 4) (v 0)) 2 2 := by
    unfold tauTri; rw [he50, dist_comm (v 5) (v 4), he45]
  have ht3 : tauTri (v 0) (v 2) (v 4) =
      taum ‖v 0‖ ‖v 2‖ ‖v 4‖ (dist (v 2) (v 4)) (dist (v 0) (v 4)) (dist (v 0) (v 2)) := rfl
  rw [hsplit, ht0, ht1, ht2, ht3]
  linarith

end Kepler.Text.Local.PentHexDirect
