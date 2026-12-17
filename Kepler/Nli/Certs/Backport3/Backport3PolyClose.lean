/-
Kepler.Nli.Backport3.Backport3PolyClose — Exact-type BernPoly replacements for:
1. `LP_5735387903` (`lpIneqStatement_090` + `CertifiedIneqHolds "5735387903"`):
   1-leaf 6D BernPoly replacing 17 files / 16.44 MiB / 4,377 LOC (`C5735387903`).
2. `NliBanks2` (`bank_BIXPCGW6652007036a2`, `bank_BIXPCGW1738910218a2`,
   `bank_BIXPCGW7080972881a2`, `bank_TSKAJXYTADIAMB`):
   7 BernPoly leaves replacing 11.99 MiB / 1,165 LOC.
3. Three W0 `deltaY > 0` lemmas (`deltaY_pos_of_252`, `deltaY_pos_of_301`, `deltaY_pos_of_s8`)
   replacing `Kepler.Nli.Slim.DeltaXCorners`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Backport3.Backport3PolyCore
public import Kepler.Nli.Certs.Tier1Diet.BernPolyHelpersSound
public import Kepler.LP.StaticBridge.LpIneqProps
public import Kepler.Text.Packing.PA21.Tsk034Capstone

public import Kepler.Nli.Banks.Rest.NliBanks17

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Nli.Backport3.Backport3PolyClose

open Kepler.Text
open Kepler.Assembly
open Kepler.Nli.T11Direct.BernBoxCore
open Kepler.Nli.T11Direct.BernBoxSound
open Kepler.Nli.Tier1Diet.BernPolyHelpersCore
open Kepler.Nli.Tier1Diet.BernPolyHelpersSound
open Kepler.Nli.Backport3.Backport3PolyCore

/-! ## 1. Polynomial evaluation and half-angle `arctan` bridges -/

private theorem c_evalPoly_pRhoX {n : Nat} (x1 x2 x3 x4 x5 x6 : Poly n) (t : Fin n → ℝ) :
    evalPoly (pRhoX x1 x2 x3 x4 x5 x6) t =
      rhoX (evalPoly x1 t) (evalPoly x2 t) (evalPoly x3 t)
        (evalPoly x4 t) (evalPoly x5 t) (evalPoly x6 t) := by
  unfold pRhoX rhoX
  simp only [c_evalPoly_add, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq]
  norm_num; ring

private theorem arctan_half_angle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.arctan (2 * r / (1 - r * r)) = 2 * Real.arctan r := by
  have hrr : r * r < 1 := by nlinarith
  have hadd := Real.arctan_add hrr
  have heq : (r + r) / (1 - r * r) = 2 * r / (1 - r * r) := by ring
  rw [heq] at hadd
  linarith

private theorem dihY_gt_of_tan2_half {y1 y2 y3 y4 y5 y6 c r θ : ℝ}
    (hy1 : 0 < y1) (hc : 0 < c)
    (htan : delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 <
      c * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6))
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcq : c ≤ (2 * r / (1 - r * r)) * (2 * r / (1 - r * r)))
    (hθ : θ ≤ Real.pi / 2 - 2 * (r - r ^ 3 / 3 + r ^ 5 / 5 - r ^ 7 / 7 + r ^ 9 / 9 - r ^ 11 / 11 + r ^ 13 / 13)) :
    θ < dihY y1 y2 y3 y4 y5 y6 := by
  have hd : 0 < deltaY y1 y2 y3 y4 y5 y6 := by
    have hnn : 0 ≤ delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 := mul_self_nonneg _
    have hch : 0 < c * (4 * (y1 * y1)) := by positivity
    nlinarith
  rw [dihY_eq_pi_div_two_sub_arctan hy1 hd]
  set s := Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s * s = 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 := Real.mul_self_sqrt (by positivity)
  set q := 2 * r / (1 - r * r)
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (by nlinarith)
  have hlt : delta4Y y1 y2 y3 y4 y5 y6 < q * s := by
    have h1 : delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 < (q * s) * (q * s) := by
      have : (q * s) * (q * s) = (q * q) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by
        rw [← hs_sq]; ring
      nlinarith
    nlinarith [mul_nonneg hq0 hs_pos.le]
  have hdiv : delta4Y y1 y2 y3 y4 y5 y6 / s < q := (div_lt_iff₀ hs_pos).mpr hlt
  have ha1 := Real.arctan_strictMono hdiv
  have ha2 : Real.arctan q = 2 * Real.arctan r := arctan_half_angle hr0 hr1
  have ha3 := arctan_le_poly13 hr0
  linarith

private theorem dihY_lt_of_d4_pos_or_tan2_half {y1 y2 y3 y4 y5 y6 c r θ : ℝ}
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hdisj : 0 < delta4Y y1 y2 y3 y4 y5 y6 ∨
      delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 <
        c * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6))
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcq : c ≤ (2 * r / (1 - r * r)) * (2 * r / (1 - r * r)))
    (hpi : Real.pi / 2 < θ)
    (hθ : Real.pi / 2 + 2 * (r - r ^ 3 / 3 + r ^ 5 / 5 - r ^ 7 / 7 + r ^ 9 / 9 - r ^ 11 / 11 + r ^ 13 / 13) ≤ θ) :
    dihY y1 y2 y3 y4 y5 y6 < θ := by
  rw [dihY_eq_pi_div_two_sub_arctan hy1 hd]
  set s := Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s * s = 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 := Real.mul_self_sqrt (by positivity)
  rcases hdisj with hd4 | htan
  · have hpos : 0 < Real.arctan (delta4Y y1 y2 y3 y4 y5 y6 / s) :=
      Real.arctan_pos.mpr (div_pos hd4 hs_pos)
    linarith
  · set q := 2 * r / (1 - r * r)
    have hq0 : 0 ≤ q := div_nonneg (by linarith) (by nlinarith)
    have hlt : -(delta4Y y1 y2 y3 y4 y5 y6) < q * s := by
      have h1 : (-(delta4Y y1 y2 y3 y4 y5 y6)) * (-(delta4Y y1 y2 y3 y4 y5 y6)) < (q * s) * (q * s) := by
        have : (q * s) * (q * s) = (q * q) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by
          rw [← hs_sq]; ring
        nlinarith
      nlinarith [mul_nonneg hq0 hs_pos.le]
    have hdiv : -(delta4Y y1 y2 y3 y4 y5 y6) / s < q := (div_lt_iff₀ hs_pos).mpr hlt
    have ha1 := Real.arctan_strictMono hdiv
    have hneg : -(delta4Y y1 y2 y3 y4 y5 y6) / s = -(delta4Y y1 y2 y3 y4 y5 y6 / s) := by ring
    rw [hneg, Real.arctan_neg] at ha1
    have ha2 : Real.arctan q = 2 * Real.arctan r := arctan_half_angle hr0 hr1
    have ha3 := arctan_le_poly13 hr0
    linarith

/-! ## 2. W0 `deltaY > 0` lemmas (replaces `Kepler.Nli.Slim.DeltaXCorners`) -/

theorem deltaY_pos_of_252 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have hx1 : (4 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx4 : (4 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 6 → ℝ := ![
    (625 * (y1 * y1) - 2500) / 1469, (625 * (y2 * y2) - 2500) / 1469,
    (625 * (y3 * y3) - 2500) / 1469, (625 * (y4 * y4) - 2500) / 1469,
    (625 * (y5 * y5) - 2500) / 1469, (625 * (y6 * y6) - 2500) / 1469]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> linarith
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_W0_d252 degs_W0_d252 tree_W0_d252 hdegs_W0_d252 hcert_W0_d252 t ht
  simp only [ps_W0_d252, List.mem_singleton] at hp; subst hp
  have hev : evalPoly p_W0_d252 t = (625 ^ 3 : ℝ) * deltaY y1 y2 y3 y4 y5 y6 := by
    simp only [p_W0_d252, c_evalPoly_pDeltaX, c_evalPoly_pLin, t, deltaY, deltaX,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  rw [hev] at hpos; nlinarith [show (0 : ℝ) < 625 ^ 3 by positivity]

theorem deltaY_pos_of_301 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 301 / 100) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have hx1 : (40000 : ℝ) / 10000 ≤ y1 * y1 ∧ y1 * y1 ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : (40000 : ℝ) / 10000 ≤ y2 * y2 ∧ y2 * y2 ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : (40000 : ℝ) / 10000 ≤ y3 * y3 ∧ y3 * y3 ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hx4 : (40000 : ℝ) / 10000 ≤ y4 * y4 ∧ y4 * y4 ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (63504 : ℝ) / 10000 ≤ y5 * y5 ∧ y5 * y5 ≤ 90601 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : (40000 : ℝ) / 10000 ≤ y6 * y6 ∧ y6 * y6 ≤ 63504 / 10000 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 6 → ℝ := ![
    (10000 * (y1 * y1) - 40000) / 23504, (10000 * (y2 * y2) - 40000) / 23504,
    (10000 * (y3 * y3) - 40000) / 23504, (10000 * (y4 * y4) - 40000) / 23504,
    (10000 * (y5 * y5) - 63504) / 27097, (10000 * (y6 * y6) - 40000) / 23504]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> linarith
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_W0_d301 degs_W0_d301 tree_W0_d301 hdegs_W0_d301 hcert_W0_d301 t ht
  simp only [ps_W0_d301, List.mem_singleton] at hp; subst hp
  have hev : evalPoly p_W0_d301 t = (10000 ^ 3 : ℝ) * deltaY y1 y2 y3 y4 y5 y6 := by
    simp only [p_W0_d301, c_evalPoly_pDeltaX, c_evalPoly_pLin, t, deltaY, deltaX,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  rw [hev] at hpos; nlinarith [show (0 : ℝ) < 10000 ^ 3 by positivity]

theorem deltaY_pos_of_s8 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ Real.sqrt 8)
    (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have hs8sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8nn : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have hx1 : (4 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx4 : (3969 : ℝ) / 625 ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (3969 : ℝ) / 625 ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 6 → ℝ := ![
    (625 * (y1 * y1) - 2500) / 1469, (625 * (y2 * y2) - 2500) / 1469,
    (625 * (y3 * y3) - 2500) / 1469, (625 * (y4 * y4) - 3969) / 1031,
    (625 * (y5 * y5) - 3969) / 1031, (625 * (y6 * y6) - 2500) / 1469]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> linarith
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_W0_ds8 degs_W0_ds8 tree_W0_ds8 hdegs_W0_ds8 hcert_W0_ds8 t ht
  simp only [ps_W0_ds8, List.mem_singleton] at hp; subst hp
  have hev : evalPoly p_W0_ds8 t = (625 ^ 3 : ℝ) * deltaY y1 y2 y3 y4 y5 y6 := by
    simp only [p_W0_ds8, c_evalPoly_pDeltaX, c_evalPoly_pLin, t, deltaY, deltaX,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  rw [hev] at hpos; nlinarith [show (0 : ℝ) < 625 ^ 3 by positivity]

/-! ## 3. LP #090 `5735387903` (1-leaf 6D BernPoly!) -/

theorem lpStmt_5735387903 : lpIneqStatement_090 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have hx1 : (4 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx4 : (4 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 3969 / 625 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 6 → ℝ := ![
    (625 * (y1 * y1) - 2500) / 1469, (625 * (y2 * y2) - 2500) / 1469,
    (625 * (y3 * y3) - 2500) / 1469, (625 * (y4 * y4) - 2500) / 1469,
    (625 * (y5 * y5) - 2500) / 1469, (625 * (y6 * y6) - 2500) / 1469]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> linarith
  obtain ⟨p, hp, hpos⟩ := checkBoxTree_sound ps_LP5735 degs_LP5735 tree_LP5735 hdegs_LP5735 hcert_LP5735 t ht
  simp only [ps_LP5735, List.mem_singleton] at hp; subst hp
  have hev : evalPoly p_LP5735_0 t =
      (10000 * 625 ^ 4 : ℝ) *
        ((7643 / 10000 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) -
          delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6) := by
    simp only [p_LP5735_0, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq,
      c_evalPoly_pLin, c_evalPoly_pDeltaX, c_evalPoly_pDeltaX4, t, deltaY, delta4Y, yOfX,
      deltaX, deltaX4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  rw [hev] at hpos
  have htan : delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 <
      (7643 / 10000 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by
    nlinarith [show (0 : ℝ) < (10000 * 625 ^ 4 : ℝ) by positivity]
  have hpi := Real.pi_gt_d6
  exact dihY_gt_of_tan2_half (c := 7643 / 10000) (r := 751 / 2000) (θ := (0.852 : ℝ))
    (by linarith) (by norm_num) htan (by norm_num) (by norm_num) (by norm_num) (by linarith)

theorem nliLp_5735387903 : lpIneqProp "5735387903" := by
  unfold lpIneqProp
  rw [if_pos (by decide : "5735387903" ∈ lpIneqIds)]
  exact lpStmt_5735387903

/-! ## 4. `NliBanks2` Replacement (`BIX6652`, `BIX1738`, `BIX7080`, `TADIAMB`) -/

private theorem bix_delta_pos {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ Real.sqrt 8) (h3l : 2 ≤ y3) (h3h : y3 ≤ Real.sqrt 8)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ Real.sqrt 8) (h5l : 2 ≤ y5) (h5h : y5 ≤ Real.sqrt 8)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ Real.sqrt 8) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have hm := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : 2 * hplus = (2.6508 : ℝ) := by unfold hplus; norm_num
  have hs8sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8nn : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have hx1 : (6068 : ℝ) / 1000 ≤ y1 * y1 ∧ y1 * y1 ≤ 7027 / 1000 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx4 : (4 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 6 → ℝ := ![
    (1000 * (y1 * y1) - 6068) / 959, (1000 * (y2 * y2) - 4000) / 4000,
    (1000 * (y3 * y3) - 4000) / 4000, (1000 * (y4 * y4) - 4000) / 4000,
    (1000 * (y5 * y5) - 4000) / 4000, (1000 * (y6 * y6) - 4000) / 4000]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> linarith
  obtain ⟨p, hp', hpos⟩ := checkBoxTree_sound ps_BIX6652_delta degs_BIX6652_delta tree_BIX6652_delta hdegs_BIX6652_delta hcert_BIX6652_delta t ht
  simp only [ps_BIX6652_delta, List.mem_singleton] at hp'; subst hp'
  have hev : evalPoly p_BIX6652_delta t = (1000 ^ 3 : ℝ) * deltaY y1 y2 y3 y4 y5 y6 := by
    simp only [p_BIX6652_delta, c_evalPoly_pDeltaX, c_evalPoly_pLin, t, deltaY, deltaX,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  rw [hev] at hpos; nlinarith [show (0 : ℝ) < 1000 ^ 3 by positivity]

theorem nliRestBIXPCGW6652007036a2 : bank_BIXPCGW6652007036a2 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hm := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : 2 * hplus = (2.6508 : ℝ) := by unfold hplus; norm_num
  have hs8sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8nn : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have hx1 : (6068 : ℝ) / 1000 ≤ y1 * y1 ∧ y1 * y1 ≤ 7027 / 1000 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx4 : (4 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 6 → ℝ := ![
    (1000 * (y1 * y1) - 6068) / 959, (1000 * (y2 * y2) - 4000) / 4000,
    (1000 * (y3 * y3) - 4000) / 4000, (1000 * (y4 * y4) - 4000) / 4000,
    (1000 * (y5 * y5) - 4000) / 4000, (1000 * (y6 * y6) - 4000) / 4000]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> linarith
  obtain ⟨p, hp', hpos⟩ := checkBoxTree_sound ps_BIX6652_dih degs_BIX6652_dih tree_BIX6652_dih hdegs_BIX6652_dih hcert_BIX6652_dih t ht
  simp only [ps_BIX6652_dih, List.mem_singleton] at hp'; subst hp'
  have hev : evalPoly p_BIX6652_dih t =
      (1000 ^ 4 : ℝ) *
        (4 * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) -
          delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6) := by
    simp only [p_BIX6652_dih, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq,
      c_evalPoly_pLin, c_evalPoly_pDeltaX, c_evalPoly_pDeltaX4, t, deltaY, delta4Y, yOfX,
      deltaX, deltaX4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  rw [hev] at hpos
  have htan : delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 <
      4 * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by
    nlinarith [show (0 : ℝ) < (1000 ^ 4 : ℝ) by positivity]
  have hd := bix_delta_pos h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hpi := Real.pi_lt_d6
  exact dihY_lt_of_d4_pos_or_tan2_half (c := 4) (r := 619 / 1000) (θ := (2.8 : ℝ))
    (by linarith) hd (Or.inr htan) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)

theorem nliRestBIXPCGW1738910218a2 : bank_BIXPCGW1738910218a2 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hm := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : 2 * hplus = (2.6508 : ℝ) := by unfold hplus; norm_num
  have hs8sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8nn : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have h4s8 : y4 ≤ Real.sqrt 8 := by
    have : (2.6508 : ℝ) ≤ Real.sqrt 8 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hx1 : (6068 : ℝ) / 1000 ≤ y1 * y1 ∧ y1 * y1 ≤ 7027 / 1000 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx4 : (4 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 7027 / 1000 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 6 → ℝ := ![
    (1000 * (y1 * y1) - 6068) / 959, (1000 * (y2 * y2) - 4000) / 4000,
    (1000 * (y3 * y3) - 4000) / 4000, (1000 * (y4 * y4) - 4000) / 3027,
    (1000 * (y5 * y5) - 4000) / 4000, (1000 * (y6 * y6) - 4000) / 4000]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> linarith
  obtain ⟨p, hp', hpos⟩ := checkBoxTree_sound ps_BIX1738 degs_BIX1738 tree_BIX1738 hdegs_BIX1738 hcert_BIX1738 t ht
  simp only [ps_BIX1738, List.mem_cons, List.not_mem_nil, or_false] at hp'
  have hdisj : 0 < delta4Y y1 y2 y3 y4 y5 y6 ∨
      delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 <
        (73 / 100 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by
    rcases hp' with rfl | rfl
    · left
      have hev : evalPoly p_BIX1738_d4 t = (1000 ^ 4 : ℝ) * delta4Y y1 y2 y3 y4 y5 y6 := by
        simp only [p_BIX1738_d4, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pLin, c_evalPoly_pDeltaX4,
          t, delta4Y, yOfX, deltaX4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num; ring
      rw [hev] at hpos; nlinarith [show (0 : ℝ) < (1000 ^ 4 : ℝ) by positivity]
    · right
      have hev : evalPoly p_BIX1738_tan t =
          (100 * 1000 ^ 4 : ℝ) *
            ((73 / 100 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) -
              delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6) := by
        simp only [p_BIX1738_tan, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq,
          c_evalPoly_pLin, c_evalPoly_pDeltaX, c_evalPoly_pDeltaX4, t, deltaY, delta4Y, yOfX,
          deltaX, deltaX4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num; ring
      rw [hev] at hpos; nlinarith [show (0 : ℝ) < (100 * 1000 ^ 4 : ℝ) by positivity]
  have hd := bix_delta_pos h1l h1h h2l h2h h3l h3h h4l h4s8 h5l h5h h6l h6h
  have hpi := Real.pi_lt_d6
  exact dihY_lt_of_d4_pos_or_tan2_half (c := 73 / 100) (r := 37 / 100) (θ := (2.3 : ℝ))
    (by linarith) hd hdisj (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)

theorem nliRestBIXPCGW7080972881a2 : bank_BIXPCGW7080972881a2 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hm := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : 2 * hplus = (2.6508 : ℝ) := by unfold hplus; norm_num
  have hs8sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8nn : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have h2ge2 : (2 : ℝ) ≤ y2 := by linarith
  have hx1 : (6068 : ℝ) / 1000 ≤ y1 * y1 ∧ y1 * y1 ≤ 7027 / 1000 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : (6068 : ℝ) / 1000 ≤ y2 * y2 ∧ y2 * y2 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx4 : (4 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 6 → ℝ := ![
    (1000 * (y1 * y1) - 6068) / 959, (1000 * (y2 * y2) - 6068) / 1932,
    (1000 * (y3 * y3) - 4000) / 4000, (1000 * (y4 * y4) - 4000) / 4000,
    (1000 * (y5 * y5) - 4000) / 4000, (1000 * (y6 * y6) - 4000) / 4000]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> linarith
  obtain ⟨p, hp', hpos⟩ := checkBoxTree_sound ps_BIX7080 degs_BIX7080 tree_BIX7080 hdegs_BIX7080 hcert_BIX7080 t ht
  simp only [ps_BIX7080, List.mem_cons, List.not_mem_nil, or_false] at hp'
  have hdisj : 0 < delta4Y y1 y2 y3 y4 y5 y6 ∨
      delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6 <
        (73 / 100 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) := by
    rcases hp' with rfl | rfl
    · left
      have hev : evalPoly p_BIX7080_d4 t = (1000 ^ 4 : ℝ) * delta4Y y1 y2 y3 y4 y5 y6 := by
        simp only [p_BIX7080_d4, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pLin, c_evalPoly_pDeltaX4,
          t, delta4Y, yOfX, deltaX4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num; ring
      rw [hev] at hpos; nlinarith [show (0 : ℝ) < (1000 ^ 4 : ℝ) by positivity]
    · right
      have hev : evalPoly p_BIX7080_tan t =
          (100 * 1000 ^ 4 : ℝ) *
            ((73 / 100 : ℝ) * (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) -
              delta4Y y1 y2 y3 y4 y5 y6 * delta4Y y1 y2 y3 y4 y5 y6) := by
        simp only [p_BIX7080_tan, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pSq,
          c_evalPoly_pLin, c_evalPoly_pDeltaX, c_evalPoly_pDeltaX4, t, deltaY, delta4Y, yOfX,
          deltaX, deltaX4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num; ring
      rw [hev] at hpos; nlinarith [show (0 : ℝ) < (100 * 1000 ^ 4 : ℝ) by positivity]
  have hd := bix_delta_pos h1l h1h h2ge2 h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hpi := Real.pi_lt_d6
  exact dihY_lt_of_d4_pos_or_tan2_half (c := 73 / 100) (r := 37 / 100) (θ := (2.3 : ℝ))
    (by linarith) hd hdisj (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)

theorem nliTskTADIAMB : bank_TSKAJXYTADIAMB := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hp : 2 * hplus = (2.6508 : ℝ) := by unfold hplus; norm_num
  have hs8sq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8nn : (0 : ℝ) ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
  have hx1 : (7026 : ℝ) / 1000 ≤ y1 * y1 ∧ y1 * y1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : (7026 : ℝ) / 1000 ≤ y2 * y2 ∧ y2 * y2 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx4 : (4 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
  let t : Fin 6 → ℝ := ![
    (1000 * (y1 * y1) - 7026) / 974, (1000 * (y2 * y2) - 7026) / 974,
    (1000 * (y3 * y3) - 4000) / 4000, (1000 * (y4 * y4) - 4000) / 4000,
    (1000 * (y5 * y5) - 4000) / 4000, (1000 * (y6 * y6) - 4000) / 4000]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i <;> dsimp [t] <;> constructor <;> linarith
  have hdel : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    obtain ⟨p, hp', hpos⟩ := checkBoxTree_sound ps_TADIAMB_delta degs_TADIAMB_delta tree_TADIAMB_delta hdegs_TADIAMB_delta hcert_TADIAMB_delta t ht
    simp only [ps_TADIAMB_delta, List.mem_singleton] at hp'; subst hp'
    have hev : evalPoly p_TADIAMB_delta t =
        (1000 ^ 3 : ℝ) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
      simp only [p_TADIAMB_delta, c_evalPoly_pDeltaX, c_evalPoly_pLin, t, deltaX,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring
    rw [hev] at hpos; nlinarith [show (0 : ℝ) < (1000 ^ 3 : ℝ) by positivity]
  have hrho : 8 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) <
      rhoX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    obtain ⟨p, hp', hpos⟩ := checkBoxTree_sound ps_TADIAMB_rad2 degs_TADIAMB_rad2 tree_TADIAMB_rad2 hdegs_TADIAMB_rad2 hcert_TADIAMB_rad2 t ht
    simp only [ps_TADIAMB_rad2, List.mem_singleton] at hp'; subst hp'
    have hev : evalPoly p_TADIAMB_rad2 t =
        (1000 ^ 4 : ℝ) *
          (rhoX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) -
            8 * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) := by
      simp only [p_TADIAMB_rad2, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_pRhoX,
        c_evalPoly_pDeltaX, c_evalPoly_pLin, t, rhoX, deltaX,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring
    rw [hev] at hpos; nlinarith [show (0 : ℝ) < (1000 ^ 4 : ℝ) by positivity]
  unfold yOfX rad2X
  rw [lt_div_iff₀ (by linarith)]
  linarith

end Kepler.Nli.Backport3.Backport3PolyClose
