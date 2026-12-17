/-
Kepler.Nli.Slim.BoxBMono — lane `slim-t11pilot-2b-w1` (2026-12-10).

Shared Box B (`y1,y2,y3 ∈ [2, 2.52], y4 = 2, y5,y6 ∈ [3.01, 3.237]`) analytic &
Bernstein monotonicity toolkit powering compact replacements for the 4 Box B
T11Pilot whales (`3665919985`, `8875146520`, `5546286427`, `1948775510`):

1. `const1_bounds`, `sol0_bounds`, `taum_swap23`, `boxB_upsX_pos`.
2. `boxB_deltaY_gt_144`, `box126_deltaY_lt_361`, `box135_deltaY_lt_400`
   (3 single-leaf 243-term 5D `BernPoly` certificates).
3. `boxB_taum_mono_y5`, `boxB_taum_mono_y6` (`num1 > 0` on Box B via 450-term 5D `BernPoly`).
4. `boxB_taum_sub_lin_anti_y5`, `boxB_taum_sub_lin_anti_y6` (`∂taum/∂y5, ∂taum/∂y6 ≤ 5/4`
   on all Box B via 450-term 5D `BernPoly` `num1 * y2 < 535`).
5. `box126_taum_lower_y5` (`∂taum/∂y5 ≥ 22/100` on `box126`) and
   `box135_taum_lower_y6` (`∂taum/∂y6 ≥ 15/100` on `box135`).
6. `edge2FlatDX1_ge_of_deltaX_ge` (12-line parabola lemma eliminating `quadraticRootPlus`).
7. `taum_eq_compact` (algebraic bridge from `taum` to our compact 3D K2T DAG formula).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.BernPoly.Core
public import Kepler.Text.Packing.Gamma4.Gamma4Val
public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Local.Scs.MainEstimate

public import Kepler.Text.Local.Scs.AppendixConcl

public import Kepler.Nli.Certs.Kc.TaumMonoBridge

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Kepler.Nli.Slim.BoxBMono

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.BernPoly

/-! ## 1. Constants, wing symmetry, `upsX`, and `atn2` -/

theorem sol0_bounds :
    (551285596 : ℝ) / 1000000000 ≤ sol0 ∧ sol0 ≤ (551285600 : ℝ) / 1000000000 := by
  have h := g4v_sol0_bounds
  constructor <;> (norm_num at h ⊢; linarith)

theorem const1_bounds :
    (1754 : ℝ) / 10000 ≤ const1 ∧ const1 ≤ (1755 : ℝ) / 10000 := by
  have hsol := sol0_bounds
  have hmul : Real.pi * const1 = sol0 := pi_mul_const1
  have hpi_lo : (3.14159265 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d20; norm_num at h ⊢; linarith
  have hpi_hi : Real.pi < (3.14159266 : ℝ) := by
    have h := Real.pi_lt_d20; norm_num at h ⊢; linarith
  constructor <;> nlinarith

/-- Wing symmetry `(y2, y5) ↔ (y3, y6)` of `taum`. -/
theorem taum_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y3 y2 y4 y6 y5 = taum y1 y2 y3 y4 y5 y6 := by
  have h := taumCombo_wing 0 y1 y2 y3 y4 y5 y6
  simp only [zero_mul, add_zero] at h
  exact h.symm

/-- Heron factorization of `upsX` at squared lengths. -/
theorem upsX_sq_heron (a b c : ℝ) :
    upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  unfold upsX; ring

theorem boxB_upsX_pos {a b c : ℝ}
    (ha1 : (2 : ℝ) ≤ a) (ha2 : a ≤ (63 : ℝ) / 25)
    (hb1 : (2 : ℝ) ≤ b) (hb2 : b ≤ (63 : ℝ) / 25)
    (hc1 : (2 : ℝ) ≤ c) (hc2 : c ≤ (3237 : ℝ) / 1000) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [upsX_sq_heron]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < a + b - c := by linarith
  have h3 : 0 < a - b + c := by linarith
  have h4 : 0 < -a + b + c := by linarith
  positivity

/-- Local `atn2` right-half-plane reduction to `Real.arctan` (avoids importing `T11Pilot.Common`). -/
theorem atn2_eq_arctan' {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  split_ifs with hb hb2 hb3
  · rfl
  · have hBA : 0 < B / A := div_pos hb2 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_pos hBA]; ring
  · have hBA : B / A < 0 := div_neg_of_neg_of_pos hb3 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_neg hBA]; ring
  · have hB : B = 0 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb3)
    have hle : A ≤ |B| := le_of_not_gt hb
    rw [hB, abs_zero] at hle; linarith

/-! ## 2. 5D `BernPoly` bounds on `deltaX` (243 terms) -/

/-- Exact integer polynomial on `[0,1]^5` equal to
`1000000 * sgn * (deltaX (x1, x2, x3, 4, x5, x6) - C)` with `x_i = (a_i + w_i * t_i) / 100`. -/
def deltaPoly5 (sgn C a1 w1 a2 w2 a3 w3 a5 w5 a6 w6 : ℤ) : Poly 5 :=
  let X1 : Poly 5 := pAdd (pConst a1) (pMul (pConst w1) (pVar 0))
  let X2 : Poly 5 := pAdd (pConst a2) (pMul (pConst w2) (pVar 1))
  let X3 : Poly 5 := pAdd (pConst a3) (pMul (pConst w3) (pVar 2))
  let X4 : Poly 5 := pConst 400
  let X5 : Poly 5 := pAdd (pConst a5) (pMul (pConst w5) (pVar 3))
  let X6 : Poly 5 := pAdd (pConst a6) (pMul (pConst w6) (pVar 4))
  let s1 := pAdd (pSub (pAdd X2 X3) X1) (pSub (pAdd X5 X6) X4)
  let s2 := pAdd (pSub (pAdd X1 X3) X2) (pSub (pAdd X4 X6) X5)
  let s3 := pAdd (pSub (pAdd X1 X2) X3) (pSub (pAdd X4 X5) X6)
  let DL := pSub
    (pAdd (pMul (pMul X1 X4) s1)
      (pAdd (pMul (pMul X2 X5) s2) (pMul (pMul X3 X6) s3)))
    (pAdd (pMul (pMul X2 X3) X4)
      (pAdd (pMul (pMul X1 X3) X5)
        (pAdd (pMul (pMul X1 X2) X6) (pMul (pMul X4 X5) X6))))
  pMul (pConst sgn) (pSub DL (pConst (1000000 * C)))

private theorem eval_deltaPoly5 (sgn C a1 w1 a2 w2 a3 w3 a5 w5 a6 w6 : ℤ) (t : Fin 5 → ℝ) :
    evalPoly (deltaPoly5 sgn C a1 w1 a2 w2 a3 w3 a5 w5 a6 w6) t =
      (1000000 : ℝ) * (sgn : ℝ) *
        (deltaX (((a1 : ℝ) + (w1 : ℝ) * t 0) / 100)
                (((a2 : ℝ) + (w2 : ℝ) * t 1) / 100)
                (((a3 : ℝ) + (w3 : ℝ) * t 2) / 100)
                4
                (((a5 : ℝ) + (w5 : ℝ) * t 3) / 100)
                (((a6 : ℝ) + (w6 : ℝ) * t 4) / 100) - (C : ℝ)) := by
  unfold deltaPoly5
  simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_var]
  unfold deltaX
  push_cast
  ring

def checkDelta5 (sgn C a1 w1 a2 w2 a3 w3 a5 w5 a6 w6 : ℤ) : Bool :=
  allPos (polyToUB (pTrim (deltaPoly5 sgn C a1 w1 a2 w2 a3 w3 a5 w5 a6 w6)))

private theorem delta5_of_cert {sgn C a1 w1 a2 w2 a3 w3 a5 w5 a6 w6 : ℤ}
    (hw1 : (0 : ℝ) < (w1 : ℝ)) (hw2 : (0 : ℝ) < (w2 : ℝ)) (hw3 : (0 : ℝ) < (w3 : ℝ))
    (hw5 : (0 : ℝ) < (w5 : ℝ)) (hw6 : (0 : ℝ) < (w6 : ℝ))
    (hcert : checkDelta5 sgn C a1 w1 a2 w2 a3 w3 a5 w5 a6 w6 = true)
    {x1 x2 x3 x5 x6 : ℝ}
    (h1l : (a1 : ℝ) / 100 ≤ x1) (h1h : x1 ≤ ((a1 : ℝ) + (w1 : ℝ)) / 100)
    (h2l : (a2 : ℝ) / 100 ≤ x2) (h2h : x2 ≤ ((a2 : ℝ) + (w2 : ℝ)) / 100)
    (h3l : (a3 : ℝ) / 100 ≤ x3) (h3h : x3 ≤ ((a3 : ℝ) + (w3 : ℝ)) / 100)
    (h5l : (a5 : ℝ) / 100 ≤ x5) (h5h : x5 ≤ ((a5 : ℝ) + (w5 : ℝ)) / 100)
    (h6l : (a6 : ℝ) / 100 ≤ x6) (h6h : x6 ≤ ((a6 : ℝ) + (w6 : ℝ)) / 100) :
    0 < (sgn : ℝ) * (deltaX x1 x2 x3 4 x5 x6 - (C : ℝ)) := by
  let t : Fin 5 → ℝ :=
    ![(100 * x1 - (a1 : ℝ)) / (w1 : ℝ), (100 * x2 - (a2 : ℝ)) / (w2 : ℝ),
      (100 * x3 - (a3 : ℝ)) / (w3 : ℝ), (100 * x5 - (a5 : ℝ)) / (w5 : ℝ),
      (100 * x6 - (a6 : ℝ)) / (w6 : ℝ)]
  have ht : ∀ i : Fin 5, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw1.le, (div_le_one hw1).mpr (by linarith)⟩
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw2.le, (div_le_one hw2).mpr (by linarith)⟩
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw3.le, (div_le_one hw3).mpr (by linarith)⟩
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw5.le, (div_le_one hw5).mpr (by linarith)⟩
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw6.le, (div_le_one hw6).mpr (by linarith)⟩
  have hpos := evalPoly_pos_of_bern (deltaPoly5 sgn C a1 w1 a2 w2 a3 w3 a5 w5 a6 w6) t hcert ht
  rw [eval_deltaPoly5] at hpos
  have e0 : ((a1 : ℝ) + (w1 : ℝ) * t 0) / 100 = x1 := by dsimp [t]; field_simp [ne_of_gt hw1]; ring
  have e1 : ((a2 : ℝ) + (w2 : ℝ) * t 1) / 100 = x2 := by dsimp [t]; field_simp [ne_of_gt hw2]; ring
  have e2 : ((a3 : ℝ) + (w3 : ℝ) * t 2) / 100 = x3 := by dsimp [t]; field_simp [ne_of_gt hw3]; ring
  have e3 : ((a5 : ℝ) + (w5 : ℝ) * t 3) / 100 = x5 := by dsimp [t]; field_simp [ne_of_gt hw5]; ring
  have e4 : ((a6 : ℝ) + (w6 : ℝ) * t 4) / 100 = x6 := by dsimp [t]; field_simp [ne_of_gt hw6]; ring
  rw [e0, e1, e2, e3, e4] at hpos
  linarith

private theorem cert_delta_gt_144 :
    checkDelta5 1 144 400 236 400 236 400 236 906 142 906 142 = true := by decide
private theorem cert_delta126_lt_361 :
    checkDelta5 (-1) 361 400 89 400 89 400 236 906 142 961 87 = true := by decide
private theorem cert_delta135_lt_400 :
    checkDelta5 (-1) 400 400 125 400 236 400 125 930 118 906 142 = true := by decide

/-- Negative control: `deltaX > 200` on full Box B must be rejected (`min ≈ 167.4`). -/
theorem nc_delta_gt_200 :
    checkDelta5 1 200 400 236 400 236 400 236 906 142 906 142 = false := by decide

theorem boxB_deltaY_gt_144 {y1 y2 y3 y5 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (63 : ℝ) / 25)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (63 : ℝ) / 25)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (63 : ℝ) / 25)
    (h5l : (301 : ℝ) / 100 ≤ y5) (h5h : y5 ≤ (3237 : ℝ) / 1000)
    (h6l : (301 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000) :
    (144 : ℝ) < deltaY y1 y2 y3 2 y5 y6 := by
  have h := delta5_of_cert (sgn := 1) (C := 144) (a1 := 400) (w1 := 236)
    (a2 := 400) (w2 := 236) (a3 := 400) (w3 := 236) (a5 := 906) (w5 := 142)
    (a6 := 906) (w6 := 142) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) cert_delta_gt_144
    (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x5 := y5 * y5) (x6 := y6 * y6)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
  unfold deltaY
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h4]
  norm_num at h; linarith

theorem box126_deltaY_lt_361 {y1 y2 y3 y5 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (221 : ℝ) / 100)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (221 : ℝ) / 100)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (63 : ℝ) / 25)
    (h5l : (301 : ℝ) / 100 ≤ y5) (h5h : y5 ≤ (3237 : ℝ) / 1000)
    (h6l : (310 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000) :
    deltaY y1 y2 y3 2 y5 y6 < (361 : ℝ) := by
  have h := delta5_of_cert (sgn := -1) (C := 361) (a1 := 400) (w1 := 89)
    (a2 := 400) (w2 := 89) (a3 := 400) (w3 := 236) (a5 := 906) (w5 := 142)
    (a6 := 961) (w6 := 87) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) cert_delta126_lt_361
    (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x5 := y5 * y5) (x6 := y6 * y6)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
  unfold deltaY
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h4]
  norm_num at h; linarith

theorem box135_deltaY_lt_400 {y1 y2 y3 y5 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (229 : ℝ) / 100)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (63 : ℝ) / 25)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (229 : ℝ) / 100)
    (h5l : (305 : ℝ) / 100 ≤ y5) (h5h : y5 ≤ (3237 : ℝ) / 1000)
    (h6l : (301 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000) :
    deltaY y1 y2 y3 2 y5 y6 < (400 : ℝ) := by
  have h := delta5_of_cert (sgn := -1) (C := 400) (a1 := 400) (w1 := 125)
    (a2 := 400) (w2 := 236) (a3 := 400) (w3 := 125) (a5 := 930) (w5 := 118)
    (a6 := 906) (w6 := 142) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) cert_delta135_lt_400
    (x1 := y1 * y1) (x2 := y2 * y2) (x3 := y3 * y3) (x5 := y5 * y5) (x6 := y6 * y6)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
    (by norm_num; nlinarith) (by norm_num; nlinarith)
  unfold deltaY
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h4]
  norm_num at h; linarith

/-! ## 3. 5D `BernPoly` bounds on `num1 * y2` (450 terms) -/

/-- Parameterized `rho` at rational `const1` value `c1`. -/
private noncomputable def rhoAt (c1 y : ℝ) : ℝ :=
  1 + (y - 2) * c1 / ((2 : ℝ) * h0 - 2)

private theorem rhoAt_const1 (y : ℝ) : rhoAt const1 y = rho y := by
  unfold rhoAt rho
  have h : const1 = sol0 / Real.pi := by
    have hm := pi_mul_const1
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]; linarith
  rw [h]

private noncomputable def num1At (c1 y1 y2 y3 x5 x6 : ℝ) : ℝ :=
  let v := 8 * (1 - (y1 * y1 + y3 * y3 - x5) / (2 * y1 * y3))
  let w := 8 * (1 - (y1 * y1 + y2 * y2 - x6) / (2 * y1 * y2))
  let u := 8 * (1 - (y2 * y2 + y3 * y3 - 4) / (2 * y2 * y3))
  num1 (rhoAt c1 y2) (rhoAt c1 y3) (rhoAt c1 y1) v w u

private theorem num1At_eq_num1 (y1 y2 y3 y5 y6 : ℝ) :
    num1At const1 y1 y2 y3 (y5 * y5) (y6 * y6) =
      num1 (rho y2) (rho y3) (rho y1)
        (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 2) := by
  unfold num1At xrr
  simp only [rhoAt_const1]
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  rw [h4]

/-- Exact integer polynomial on `[0,1]^5` equal to
`52000000 * Y1^2 * Y3^2 * sgn * (y2 * num1At (c1Num/10000) y1 y2 y3 x5 x6 - M)`
with `y_i = (a_i + w_i * t_i)/100`, `x_5 = (a5 + w5 * t_3)/100`, `x_6 = (a6 + w6 * t_4)/100`. -/
def num1Poly5 (sgn M c1Num a1 w1 a2 w2 a3 w3 a5 w5 a6 w6 : ℤ) : Poly 5 :=
  let Y1 : Poly 5 := pAdd (pConst a1) (pMul (pConst w1) (pVar 0))
  let Y2 : Poly 5 := pAdd (pConst a2) (pMul (pConst w2) (pVar 1))
  let Y3 : Poly 5 := pAdd (pConst a3) (pMul (pConst w3) (pVar 2))
  let X5 : Poly 5 := pAdd (pConst a5) (pMul (pConst w5) (pVar 3))
  let X6 : Poly 5 := pAdd (pConst a6) (pMul (pConst w6) (pVar 4))
  let E1 := pAdd (pConst 520000) (pMul (pConst c1Num) (pSub Y2 (pConst 200)))
  let E2 := pAdd (pConst 520000) (pMul (pConst c1Num) (pSub Y3 (pConst 200)))
  let E3 := pAdd (pConst 520000) (pMul (pConst c1Num) (pSub Y1 (pConst 200)))
  let V := pMul (pConst 4) (pAdd (pSub (pSub (pMul (pConst 2) (pMul Y1 Y3)) (pMul Y1 Y1)) (pMul Y3 Y3)) (pMul (pConst 100) X5))
  let W := pMul (pConst 4) (pAdd (pSub (pSub (pMul (pConst 2) (pMul Y1 Y2)) (pMul Y1 Y1)) (pMul Y2 Y2)) (pMul (pConst 100) X6))
  let U := pMul (pConst 4) (pAdd (pSub (pSub (pMul (pConst 2) (pMul Y2 Y3)) (pMul Y2 Y2)) (pMul Y3 Y3)) (pConst 40000))
  let Y123 := pMul (pMul Y1 Y2) Y3
  let Y13 := pMul Y1 Y3
  let tA := pMul (pMul Y2 (pMul V V)) E1
  let tB := pMul (pConst 8) (pMul (pSub (pMul (pMul Y13 Y3) W) (pMul (pMul Y13 Y1) U)) (pSub E2 E3))
  let tC1 := pMul (pMul (pConst 16) (pMul Y123 V)) E1
  let tC2 := pMul (pSub (pMul (pMul Y3 V) W) (pMul (pConst 8) (pMul Y123 V))) E2
  let tC3 := pMul (pSub (pMul (pMul Y1 V) U) (pMul (pConst 8) (pMul Y123 V))) E3
  let numInt := pMul (pConst (-4)) (pSub (pAdd tA tB) (pAdd tC1 (pAdd tC2 tC3)))
  let rhs := pMul (pConst (52000000 * M)) (pMul Y13 Y13)
  pMul (pConst sgn) (pSub numInt rhs)

private theorem eval_num1Poly5_alg (sgnr Mr c1r Y1 Y2 Y3 X5 X6 : ℝ)
    (hy1 : Y1 ≠ 0) (hy2 : Y2 ≠ 0) (hy3 : Y3 ≠ 0) :
    let E1 := 520000 + c1r * (Y2 - 200)
    let E2 := 520000 + c1r * (Y3 - 200)
    let E3 := 520000 + c1r * (Y1 - 200)
    let V := 4 * (2 * (Y1 * Y3) - Y1 * Y1 - Y3 * Y3 + 100 * X5)
    let W := 4 * (2 * (Y1 * Y2) - Y1 * Y1 - Y2 * Y2 + 100 * X6)
    let U := 4 * (2 * (Y2 * Y3) - Y2 * Y2 - Y3 * Y3 + 40000)
    let Y123 := Y1 * Y2 * Y3
    let Y13 := Y1 * Y3
    let tA := Y2 * (V * V) * E1
    let tB := 8 * ((Y13 * Y3 * W - Y13 * Y1 * U) * (E2 - E3))
    let tC1 := 16 * (Y123 * V) * E1
    let tC2 := (Y3 * V * W - 8 * (Y123 * V)) * E2
    let tC3 := (Y1 * V * U - 8 * (Y123 * V)) * E3
    let numInt := -4 * (tA + tB - (tC1 + (tC2 + tC3)))
    let rhs := 52000000 * Mr * (Y13 * Y13)
    sgnr * (numInt - rhs) =
      (52000000 : ℝ) * (Y1 * Y3) ^ 2 * sgnr *
        ((Y2 / 100) * num1At (c1r / 10000) (Y1 / 100) (Y2 / 100) (Y3 / 100) (X5 / 100) (X6 / 100) - Mr) := by
  unfold num1At num1 rhoAt
  have hh0 : (2 : ℝ) * h0 - 2 = (52 : ℝ) / 100 := by norm_num [h0]
  rw [hh0]
  field_simp [hy1, hy2, hy3]
  ring

private theorem eval_num1Poly5 (sgn M c1Num a1 w1 a2 w2 a3 w3 a5 w5 a6 w6 : ℤ)
    (t : Fin 5 → ℝ)
    (hy1 : ((a1 : ℝ) + (w1 : ℝ) * t 0) ≠ 0)
    (hy2 : ((a2 : ℝ) + (w2 : ℝ) * t 1) ≠ 0)
    (hy3 : ((a3 : ℝ) + (w3 : ℝ) * t 2) ≠ 0) :
    evalPoly (num1Poly5 sgn M c1Num a1 w1 a2 w2 a3 w3 a5 w5 a6 w6) t =
      (52000000 : ℝ) * (((a1 : ℝ) + (w1 : ℝ) * t 0) * ((a3 : ℝ) + (w3 : ℝ) * t 2)) ^ 2 *
        (sgn : ℝ) *
        ((((a2 : ℝ) + (w2 : ℝ) * t 1) / 100) *
          num1At ((c1Num : ℝ) / 10000)
            (((a1 : ℝ) + (w1 : ℝ) * t 0) / 100)
            (((a2 : ℝ) + (w2 : ℝ) * t 1) / 100)
            (((a3 : ℝ) + (w3 : ℝ) * t 2) / 100)
            (((a5 : ℝ) + (w5 : ℝ) * t 3) / 100)
            (((a6 : ℝ) + (w6 : ℝ) * t 4) / 100) - (M : ℝ)) := by
  unfold num1Poly5
  simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_var]
  push_cast
  exact eval_num1Poly5_alg (sgn : ℝ) (M : ℝ) (c1Num : ℝ)
    ((a1 : ℝ) + (w1 : ℝ) * t 0) ((a2 : ℝ) + (w2 : ℝ) * t 1) ((a3 : ℝ) + (w3 : ℝ) * t 2)
    ((a5 : ℝ) + (w5 : ℝ) * t 3) ((a6 : ℝ) + (w6 : ℝ) * t 4) hy1 hy2 hy3

def checkNum1_5 (sgn M c1Num a1 w1 a2 w2 a3 w3 a5 w5 a6 w6 : ℤ) : Bool :=
  allPos (polyToUB (pTrim (num1Poly5 sgn M c1Num a1 w1 a2 w2 a3 w3 a5 w5 a6 w6)))

private theorem num1At_of_cert {sgn M c1Num a1 w1 a2 w2 a3 w3 a5 w5 a6 w6 : ℤ}
    (ha1 : (0 : ℝ) < (a1 : ℝ)) (ha2 : (0 : ℝ) < (a2 : ℝ)) (ha3 : (0 : ℝ) < (a3 : ℝ))
    (hw1 : (0 : ℝ) < (w1 : ℝ)) (hw2 : (0 : ℝ) < (w2 : ℝ)) (hw3 : (0 : ℝ) < (w3 : ℝ))
    (hw5 : (0 : ℝ) < (w5 : ℝ)) (hw6 : (0 : ℝ) < (w6 : ℝ))
    (hcert : checkNum1_5 sgn M c1Num a1 w1 a2 w2 a3 w3 a5 w5 a6 w6 = true)
    {y1 y2 y3 x5 x6 : ℝ}
    (h1l : (a1 : ℝ) / 100 ≤ y1) (h1h : y1 ≤ ((a1 : ℝ) + (w1 : ℝ)) / 100)
    (h2l : (a2 : ℝ) / 100 ≤ y2) (h2h : y2 ≤ ((a2 : ℝ) + (w2 : ℝ)) / 100)
    (h3l : (a3 : ℝ) / 100 ≤ y3) (h3h : y3 ≤ ((a3 : ℝ) + (w3 : ℝ)) / 100)
    (h5l : (a5 : ℝ) / 100 ≤ x5) (h5h : x5 ≤ ((a5 : ℝ) + (w5 : ℝ)) / 100)
    (h6l : (a6 : ℝ) / 100 ≤ x6) (h6h : x6 ≤ ((a6 : ℝ) + (w6 : ℝ)) / 100) :
    0 < (sgn : ℝ) * (y2 * num1At ((c1Num : ℝ) / 10000) y1 y2 y3 x5 x6 - (M : ℝ)) := by
  let t : Fin 5 → ℝ :=
    ![(100 * y1 - (a1 : ℝ)) / (w1 : ℝ), (100 * y2 - (a2 : ℝ)) / (w2 : ℝ),
      (100 * y3 - (a3 : ℝ)) / (w3 : ℝ), (100 * x5 - (a5 : ℝ)) / (w5 : ℝ),
      (100 * x6 - (a6 : ℝ)) / (w6 : ℝ)]
  have ht : ∀ i : Fin 5, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i; fin_cases i
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw1.le, (div_le_one hw1).mpr (by linarith)⟩
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw2.le, (div_le_one hw2).mpr (by linarith)⟩
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw3.le, (div_le_one hw3).mpr (by linarith)⟩
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw5.le, (div_le_one hw5).mpr (by linarith)⟩
    · dsimp [t]; exact ⟨div_nonneg (by linarith) hw6.le, (div_le_one hw6).mpr (by linarith)⟩
  have e0 : ((a1 : ℝ) + (w1 : ℝ) * t 0) / 100 = y1 := by dsimp [t]; field_simp [ne_of_gt hw1]; ring
  have e1 : ((a2 : ℝ) + (w2 : ℝ) * t 1) / 100 = y2 := by dsimp [t]; field_simp [ne_of_gt hw2]; ring
  have e2 : ((a3 : ℝ) + (w3 : ℝ) * t 2) / 100 = y3 := by dsimp [t]; field_simp [ne_of_gt hw3]; ring
  have e3 : ((a5 : ℝ) + (w5 : ℝ) * t 3) / 100 = x5 := by dsimp [t]; field_simp [ne_of_gt hw5]; ring
  have e4 : ((a6 : ℝ) + (w6 : ℝ) * t 4) / 100 = x6 := by dsimp [t]; field_simp [ne_of_gt hw6]; ring
  have hy1ne : (a1 : ℝ) + (w1 : ℝ) * t 0 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg ha1 (mul_nonneg hw1.le (ht 0).1))
  have hy2ne : (a2 : ℝ) + (w2 : ℝ) * t 1 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg ha2 (mul_nonneg hw2.le (ht 1).1))
  have hy3ne : (a3 : ℝ) + (w3 : ℝ) * t 2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg ha3 (mul_nonneg hw3.le (ht 2).1))
  have hpos := evalPoly_pos_of_bern (num1Poly5 sgn M c1Num a1 w1 a2 w2 a3 w3 a5 w5 a6 w6) t hcert ht
  rw [eval_num1Poly5 sgn M c1Num a1 w1 a2 w2 a3 w3 a5 w5 a6 w6 t hy1ne hy2ne hy3ne] at hpos
  rw [e0, e1, e2, e3, e4] at hpos
  have hscale : (0 : ℝ) < (52000000 : ℝ) *
      (((a1 : ℝ) + (w1 : ℝ) * t 0) * ((a3 : ℝ) + (w3 : ℝ) * t 2)) ^ 2 := by
    have hprod : ((a1 : ℝ) + (w1 : ℝ) * t 0) * ((a3 : ℝ) + (w3 : ℝ) * t 2) ≠ 0 :=
      mul_ne_zero hy1ne hy3ne
    positivity
  have hmul : 0 < (52000000 : ℝ) *
      (((a1 : ℝ) + (w1 : ℝ) * t 0) * ((a3 : ℝ) + (w3 : ℝ) * t 2)) ^ 2 *
      ((sgn : ℝ) * (y2 * num1At ((c1Num : ℝ) / 10000) y1 y2 y3 x5 x6 - (M : ℝ))) := by
    linarith
  exact pos_of_mul_pos_right hmul hscale.le

/-- `num1At` is affine in `c1`, so positivity at both endpoints `1754/10000` and `1755/10000`
implies positivity at `const1`. -/
private theorem num1At_const1_of_endpoints {sgn M y1 y2 y3 x5 x6 : ℝ}
    (hlo : 0 < sgn * (y2 * num1At ((1754 : ℝ) / 10000) y1 y2 y3 x5 x6 - M))
    (hhi : 0 < sgn * (y2 * num1At ((1755 : ℝ) / 10000) y1 y2 y3 x5 x6 - M)) :
    0 < sgn * (y2 * num1At const1 y1 y2 y3 x5 x6 - M) := by
  obtain ⟨hc1, hc2⟩ := const1_bounds
  set m := ((1755 : ℝ) / 10000 - const1) / ((1755 : ℝ) / 10000 - (1754 : ℝ) / 10000) with hmdef
  have hm0 : 0 ≤ m := div_nonneg (by linarith) (by norm_num)
  have hm1 : 0 ≤ 1 - m := by
    have : 1 - m = (const1 - (1754 : ℝ) / 10000) / ((1755 : ℝ) / 10000 - (1754 : ℝ) / 10000) := by
      rw [hmdef]; field_simp; ring
    rw [this]; exact div_nonneg (by linarith) (by norm_num)
  have hc_eq : const1 = m * ((1754 : ℝ) / 10000) + (1 - m) * ((1755 : ℝ) / 10000) := by
    rw [hmdef]; field_simp; ring
  have haff : sgn * (y2 * num1At const1 y1 y2 y3 x5 x6 - M) =
      m * (sgn * (y2 * num1At ((1754 : ℝ) / 10000) y1 y2 y3 x5 x6 - M)) +
      (1 - m) * (sgn * (y2 * num1At ((1755 : ℝ) / 10000) y1 y2 y3 x5 x6 - M)) := by
    rw [hc_eq]
    unfold num1At num1 rhoAt
    ring
  rw [haff]
  by_cases hm : m = 0
  · rw [hm]; linarith
  · have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm)
    nlinarith

-- The 8 kernel-checked 5D Bernstein certificates (450 terms each)
private theorem cert_num1_pos_lo : checkNum1_5 1 0 1754 200 52 200 52 200 52 906 142 906 142 = true := by decide
private theorem cert_num1_pos_hi : checkNum1_5 1 0 1755 200 52 200 52 200 52 906 142 906 142 = true := by decide
private theorem cert_num1_up_lo  : checkNum1_5 (-1) 535 1754 200 52 200 52 200 52 906 142 906 142 = true := by decide
private theorem cert_num1_up_hi  : checkNum1_5 (-1) 535 1755 200 52 200 52 200 52 906 142 906 142 = true := by decide
private theorem cert_num1_126_lo : checkNum1_5 1 178 1754 200 21 200 21 200 52 906 142 961 87 = true := by decide
private theorem cert_num1_126_hi : checkNum1_5 1 178 1755 200 21 200 21 200 52 906 142 961 87 = true := by decide
private theorem cert_num1_135_lo : checkNum1_5 1 128 1754 200 29 200 29 200 52 906 142 930 118 = true := by decide
private theorem cert_num1_135_hi : checkNum1_5 1 128 1755 200 29 200 29 200 52 906 142 930 118 = true := by decide

/-- Negative control: `num1 * y2 > 300` on Box B must be rejected (`min ≈ 35.8`). -/
theorem nc_num1_gt_300 :
    checkNum1_5 1 300 1754 200 52 200 52 200 52 906 142 906 142 = false := by decide

/-! ## 4. Clean `∂taum/∂y5` exact simplification and monotonicity theorems -/

/-- Exact simplified `y5`-derivative of `taum`:
`deriv (fun q => taum y1 y2 y3 2 q y6) y5 = (num1 * y2 * y5) / (2 * v * (16 - v) * √deltaY)`. -/
private theorem taum_hasDerivAt_y5_simple (y1 y2 y3 y5 y6 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy5 : 0 < y5)
    (hd : 0 < deltaY y1 y2 y3 2 y5 y6)
    (hu5 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    HasDerivAt (fun q => taum y1 y2 y3 2 q y6)
      ((num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 2) * y2 * y5) /
        (2 * xrr y1 y3 y5 * (16 - xrr y1 y3 y5) * Real.sqrt (deltaY y1 y2 y3 2 y5 y6))) y5 := by
  have h := taumCombo_hasDerivAt_y5 0 y1 y2 y3 2 y5 y6 hy1 hy2 hy3 hy5 hd hu5
  simp only [zero_mul, add_zero] at h
  refine h.congr_deriv ?_
  have hcyc : deltaX 4 4 4 (xrr y1 y3 y5) (xrr y1 y2 y6) (xrr y2 y3 2) =
      deltaX 4 4 4 (xrr y2 y3 2) (xrr y1 y3 y5) (xrr y1 y2 y6) := by
    unfold deltaX; ring
  rw [hcyc, delta_x_xrr_p22 y1 y2 y3 2 y5 y6 (ne_of_gt hy1) (ne_of_gt hy2) (ne_of_gt hy3)]
  have hsqrt : Real.sqrt (64 * deltaY y1 y2 y3 2 y5 y6 / (y1 * y2 * y3) ^ 2) =
      8 * Real.sqrt (deltaY y1 y2 y3 2 y5 y6) / (y1 * y2 * y3) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt (64 : ℝ) = 8 from by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hx5 := (xrr_bounds_2_p22 y1 y3 y5 hy1 hy3 hy5).mp hu5
  have hv0 : xrr y1 y3 y5 ≠ 0 := ne_of_gt hx5.1
  have h16 : (16 : ℝ) - xrr y1 y3 y5 ≠ 0 := ne_of_gt (by linarith [hx5.2])
  have hsd : Real.sqrt (deltaY y1 y2 y3 2 y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hy10 : y1 ≠ 0 := ne_of_gt hy1
  have hy20 : y2 ≠ 0 := ne_of_gt hy2
  have hy30 : y3 ≠ 0 := ne_of_gt hy3
  field_simp [hv0, h16, hsd, hy10, hy20, hy30]

theorem boxB_taum_mono_y5 {y1 y2 y3 y5 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (63 : ℝ) / 25)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (63 : ℝ) / 25)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (63 : ℝ) / 25)
    (h5l : (301 : ℝ) / 100 ≤ y5) (h5h : y5 ≤ (3237 : ℝ) / 1000)
    (h6l : (301 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000) :
    taum y1 y2 y3 2 ((301 : ℝ) / 100) y6 ≤ taum y1 y2 y3 2 y5 y6 := by
  have hmono : MonotoneOn (fun q => taum y1 y2 y3 2 q y6)
      (Set.Icc ((301 : ℝ) / 100) ((3237 : ℝ) / 1000)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro q hq
      exact ((taum_hasDerivAt_y5_simple y1 y2 y3 q y6 (by linarith) (by linarith) (by linarith) (by linarith [hq.1])
        (by linarith [boxB_deltaY_gt_144 h1l h1h h2l h2h h3l h3h hq.1 hq.2 h6l h6h])
        (boxB_upsX_pos h1l h1h h3l h3h (by linarith [hq.1]) hq.2)).continuousAt).continuousWithinAt
    · intro q hq
      have hq' : q ∈ Set.Icc ((301 : ℝ) / 100) ((3237 : ℝ) / 1000) := interior_subset hq
      exact ((taum_hasDerivAt_y5_simple y1 y2 y3 q y6 (by linarith) (by linarith) (by linarith) (by linarith [hq'.1])
        (by linarith [boxB_deltaY_gt_144 h1l h1h h2l h2h h3l h3h hq'.1 hq'.2 h6l h6h])
        (boxB_upsX_pos h1l h1h h3l h3h (by linarith [hq'.1]) hq'.2)).differentiableAt).differentiableWithinAt
    · intro q hq
      have hq' : q ∈ Set.Icc ((301 : ℝ) / 100) ((3237 : ℝ) / 1000) := interior_subset hq
      have hd := boxB_deltaY_gt_144 h1l h1h h2l h2h h3l h3h hq'.1 hq'.2 h6l h6h
      have hu := boxB_upsX_pos h1l h1h h3l h3h (by linarith [hq'.1]) hq'.2
      rw [(taum_hasDerivAt_y5_simple y1 y2 y3 q y6 (by linarith) (by linarith) (by linarith) (by linarith [hq'.1])
        (by linarith) hu).deriv]
      have hx5 := (xrr_bounds_2_p22 y1 y3 q (by linarith) (by linarith) (by linarith [hq'.1])).mp hu
      have hlo := num1At_of_cert (sgn := 1) (M := 0) (c1Num := 1754)
        (a1 := 200) (w1 := 52) (a2 := 200) (w2 := 52) (a3 := 200) (w3 := 52)
        (a5 := 906) (w5 := 142) (a6 := 906) (w6 := 142)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) cert_num1_pos_lo
        (y1 := y1) (y2 := y2) (y3 := y3) (x5 := q * q) (x6 := y6 * y6)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; nlinarith [hq'.1]) (by norm_num; nlinarith [hq'.1, hq'.2])
        (by norm_num; nlinarith [h6l]) (by norm_num; nlinarith [h6l, h6h])
      have hhi := num1At_of_cert (sgn := 1) (M := 0) (c1Num := 1755)
        (a1 := 200) (w1 := 52) (a2 := 200) (w2 := 52) (a3 := 200) (w3 := 52)
        (a5 := 906) (w5 := 142) (a6 := 906) (w6 := 142)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) cert_num1_pos_hi
        (y1 := y1) (y2 := y2) (y3 := y3) (x5 := q * q) (x6 := y6 * y6)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; nlinarith [hq'.1]) (by norm_num; nlinarith [hq'.1, hq'.2])
        (by norm_num; nlinarith [h6l]) (by norm_num; nlinarith [h6l, h6h])
      have hc := num1At_const1_of_endpoints (sgn := 1) (M := 0)
        (by norm_num at hlo ⊢; exact hlo) (by norm_num at hhi ⊢; exact hhi)
      rw [num1At_eq_num1] at hc
      have hnum : 0 < num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 2) * y2 := by
        linarith
      have hden : 0 < 2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 2 q y6) := by
        have h16 : 0 < 16 - xrr y1 y3 q := by linarith [hx5.2]
        have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 2 q y6) := Real.sqrt_pos.mpr (by linarith)
        have hv : 0 < xrr y1 y3 q := hx5.1
        positivity
      exact le_of_lt (div_pos (mul_pos hnum (by linarith [hq'.1])) hden)
  exact hmono ⟨le_rfl, by norm_num⟩ ⟨h5l, h5h⟩ h5l

theorem boxB_taum_mono_y6 {y1 y2 y3 y5 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (63 : ℝ) / 25)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (63 : ℝ) / 25)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (63 : ℝ) / 25)
    (h5l : (301 : ℝ) / 100 ≤ y5) (h5h : y5 ≤ (3237 : ℝ) / 1000)
    (h6l : (301 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000) :
    taum y1 y2 y3 2 y5 ((301 : ℝ) / 100) ≤ taum y1 y2 y3 2 y5 y6 := by
  rw [← taum_swap23 y1 y2 y3 2 y5 ((301 : ℝ) / 100), ← taum_swap23 y1 y2 y3 2 y5 y6]
  exact boxB_taum_mono_y5 h1l h1h h3l h3h h2l h2h h6l h6h h5l h5h

/-- On Box B, `xrr y1 y3 q ∈ [55/10, 105/10]` so `v * (16 - v) ≥ 5775/100`. -/
private theorem boxB_xrr_prod_ge {y1 y3 q : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (63 : ℝ) / 25)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (63 : ℝ) / 25)
    (hql : (301 : ℝ) / 100 ≤ q) (hqh : q ≤ (3237 : ℝ) / 1000) :
    (5775 : ℝ) / 100 ≤ xrr y1 y3 q * (16 - xrr y1 y3 q) := by
  set v := xrr y1 y3 q
  have h13 : 0 < 2 * y1 * y3 := by nlinarith
  have hv_lo : (55 : ℝ) / 10 ≤ v := by
    change (55 : ℝ) / 10 ≤ 8 * (1 - (y1 * y1 + y3 * y3 - q * q) / (2 * y1 * y3))
    have hnum : (y1 * y1 + y3 * y3 - q * q) ≤ (5 : ℝ) / 16 * (2 * y1 * y3) := by
      nlinarith [sq_nonneg (y1 - y3)]
    have hdiv : (y1 * y1 + y3 * y3 - q * q) / (2 * y1 * y3) ≤ (5 : ℝ) / 16 :=
      (div_le_iff₀ h13).mpr hnum
    linarith
  have hv_hi : v ≤ (105 : ℝ) / 10 := by
    change 8 * (1 - (y1 * y1 + y3 * y3 - q * q) / (2 * y1 * y3)) ≤ (105 : ℝ) / 10
    have hnum : -((5 : ℝ) / 16) * (2 * y1 * y3) ≤ y1 * y1 + y3 * y3 - q * q := by
      have hsq : (0 : ℝ) ≤ (y1 - y3) ^ 2 := sq_nonneg _
      nlinarith
    have hdiv : -((5 : ℝ) / 16) ≤ (y1 * y1 + y3 * y3 - q * q) / (2 * y1 * y3) :=
      (le_div_iff₀ h13).mpr hnum
    linarith
  nlinarith

/-- On ALL of Box B, `taum(y5) - s * y5` is antitone in `y5` for any slope `s ≥ 5/4`! -/
theorem boxB_taum_sub_lin_anti_y5 {s y1 y2 y3 y5 y6 : ℝ}
    (hs : (5 : ℝ) / 4 ≤ s)
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (63 : ℝ) / 25)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (63 : ℝ) / 25)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (63 : ℝ) / 25)
    (h5l : (301 : ℝ) / 100 ≤ y5) (h5h : y5 ≤ (3237 : ℝ) / 1000)
    (h6l : (301 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000) :
    taum y1 y2 y3 2 ((3237 : ℝ) / 1000) y6 - s * ((3237 : ℝ) / 1000) ≤
      taum y1 y2 y3 2 y5 y6 - s * y5 := by
  have hanti : AntitoneOn (fun q => taum y1 y2 y3 2 q y6 - s * q)
      (Set.Icc ((301 : ℝ) / 100) ((3237 : ℝ) / 1000)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro q hq
      have hd1 := taum_hasDerivAt_y5_simple y1 y2 y3 q y6 (by linarith) (by linarith) (by linarith) (by linarith [hq.1])
        (by linarith [boxB_deltaY_gt_144 h1l h1h h2l h2h h3l h3h hq.1 hq.2 h6l h6h])
        (boxB_upsX_pos h1l h1h h3l h3h (by linarith [hq.1]) hq.2)
      have hd2 : HasDerivAt (fun t => s * t) s q := by
        simpa using (hasDerivAt_id q).const_mul s
      exact (hd1.sub hd2).continuousAt.continuousWithinAt
    · intro q hq
      have hq' : q ∈ Set.Icc ((301 : ℝ) / 100) ((3237 : ℝ) / 1000) := interior_subset hq
      have hd1 := taum_hasDerivAt_y5_simple y1 y2 y3 q y6 (by linarith) (by linarith) (by linarith) (by linarith [hq'.1])
        (by linarith [boxB_deltaY_gt_144 h1l h1h h2l h2h h3l h3h hq'.1 hq'.2 h6l h6h])
        (boxB_upsX_pos h1l h1h h3l h3h (by linarith [hq'.1]) hq'.2)
      have hd2 : HasDerivAt (fun t => s * t) s q := by
        simpa using (hasDerivAt_id q).const_mul s
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro q hq
      have hq' : q ∈ Set.Icc ((301 : ℝ) / 100) ((3237 : ℝ) / 1000) := interior_subset hq
      have hd := boxB_deltaY_gt_144 h1l h1h h2l h2h h3l h3h hq'.1 hq'.2 h6l h6h
      have hu := boxB_upsX_pos h1l h1h h3l h3h (by linarith [hq'.1]) hq'.2
      have hd1 := taum_hasDerivAt_y5_simple y1 y2 y3 q y6 (by linarith) (by linarith) (by linarith) (by linarith [hq'.1])
        (by linarith) hu
      have hd2 : HasDerivAt (fun t => s * t) s q := by
        simpa using (hasDerivAt_id q).const_mul s
      have hsub : HasDerivAt (fun q => taum y1 y2 y3 2 q y6 - s * q)
          (num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 2) * y2 * q /
            (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 2 q y6)) - s) q :=
        hd1.sub hd2
      rw [hsub.deriv]
      have hlo := num1At_of_cert (sgn := -1) (M := 535) (c1Num := 1754)
        (a1 := 200) (w1 := 52) (a2 := 200) (w2 := 52) (a3 := 200) (w3 := 52)
        (a5 := 906) (w5 := 142) (a6 := 906) (w6 := 142)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) cert_num1_up_lo
        (y1 := y1) (y2 := y2) (y3 := y3) (x5 := q * q) (x6 := y6 * y6)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; nlinarith [hq'.1]) (by norm_num; nlinarith [hq'.1, hq'.2])
        (by norm_num; nlinarith [h6l]) (by norm_num; nlinarith [h6l, h6h])
      have hhi := num1At_of_cert (sgn := -1) (M := 535) (c1Num := 1755)
        (a1 := 200) (w1 := 52) (a2 := 200) (w2 := 52) (a3 := 200) (w3 := 52)
        (a5 := 906) (w5 := 142) (a6 := 906) (w6 := 142)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) cert_num1_up_hi
        (y1 := y1) (y2 := y2) (y3 := y3) (x5 := q * q) (x6 := y6 * y6)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; nlinarith [hq'.1]) (by norm_num; nlinarith [hq'.1, hq'.2])
        (by norm_num; nlinarith [h6l]) (by norm_num; nlinarith [h6l, h6h])
      have hc := num1At_const1_of_endpoints (sgn := -1) (M := 535)
        (by norm_num at hlo ⊢; exact hlo) (by norm_num at hhi ⊢; exact hhi)
      rw [num1At_eq_num1] at hc
      have hnum_le : num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 2) * y2 * q ≤
          535 * ((3237 : ℝ) / 1000) := by
        nlinarith [hq'.1, hq'.2]
      have hsd : (12 : ℝ) ≤ Real.sqrt (deltaY y1 y2 y3 2 q y6) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
      have hv16 := boxB_xrr_prod_ge h1l h1h h3l h3h hq'.1 hq'.2
      have hden_ge : 2 * ((5775 : ℝ) / 100) * 12 ≤
          2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 2 q y6) := by
        have hv16' : (5775 : ℝ) / 100 ≤ xrr y1 y3 q * (16 - xrr y1 y3 q) := hv16
        nlinarith
      have hden_pos : 0 < 2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 2 q y6) := by
        linarith
      have hquot : num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 2) * y2 * q /
          (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 2 q y6)) ≤ s := by
        rw [div_le_iff₀ hden_pos]
        nlinarith
      linarith
  exact hanti ⟨h5l, h5h⟩ ⟨by norm_num, le_rfl⟩ h5h

theorem boxB_taum_sub_lin_anti_y6 {s y1 y2 y3 y5 y6 : ℝ}
    (hs : (5 : ℝ) / 4 ≤ s)
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (63 : ℝ) / 25)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (63 : ℝ) / 25)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (63 : ℝ) / 25)
    (h5l : (301 : ℝ) / 100 ≤ y5) (h5h : y5 ≤ (3237 : ℝ) / 1000)
    (h6l : (301 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000) :
    taum y1 y2 y3 2 y5 ((3237 : ℝ) / 1000) - s * ((3237 : ℝ) / 1000) ≤
      taum y1 y2 y3 2 y5 y6 - s * y6 := by
  rw [← taum_swap23 y1 y2 y3 2 y5 ((3237 : ℝ) / 1000), ← taum_swap23 y1 y2 y3 2 y5 y6]
  exact boxB_taum_sub_lin_anti_y5 hs h1l h1h h3l h3h h2l h2h h6l h6h h5l h5h

/-- On `box126`, `∂taum/∂y5 ≥ 22/100`, hence `taum(3.01) + 0.22*(y5 - 3.01) ≤ taum(y5)`. -/
theorem box126_taum_lower_y5 {y1 y2 y3 y5 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (221 : ℝ) / 100)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (221 : ℝ) / 100)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (63 : ℝ) / 25)
    (h5l : (301 : ℝ) / 100 ≤ y5) (h5h : y5 ≤ (3237 : ℝ) / 1000)
    (h6l : (310 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000) :
    taum y1 y2 y3 2 ((301 : ℝ) / 100) y6 + ((22 : ℝ) / 100) * (y5 - (301 : ℝ) / 100) ≤
      taum y1 y2 y3 2 y5 y6 := by
  have h1h' : y1 ≤ (63 : ℝ) / 25 := by linarith
  have h2h' : y2 ≤ (63 : ℝ) / 25 := by linarith
  have h6l' : (301 : ℝ) / 100 ≤ y6 := by linarith
  have hmono : MonotoneOn (fun q => taum y1 y2 y3 2 q y6 - ((22 : ℝ) / 100) * q)
      (Set.Icc ((301 : ℝ) / 100) ((3237 : ℝ) / 1000)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro q hq
      have hd1 := taum_hasDerivAt_y5_simple y1 y2 y3 q y6 (by linarith) (by linarith) (by linarith) (by linarith [hq.1])
        (by linarith [boxB_deltaY_gt_144 h1l h1h' h2l h2h' h3l h3h hq.1 hq.2 h6l' h6h])
        (boxB_upsX_pos h1l h1h' h3l h3h (by linarith [hq.1]) hq.2)
      have hd2 : HasDerivAt (fun t => ((22 : ℝ) / 100) * t) ((22 : ℝ) / 100) q := by
        simpa using (hasDerivAt_id q).const_mul ((22 : ℝ) / 100)
      exact (hd1.sub hd2).continuousAt.continuousWithinAt
    · intro q hq
      have hq' : q ∈ Set.Icc ((301 : ℝ) / 100) ((3237 : ℝ) / 1000) := interior_subset hq
      have hd1 := taum_hasDerivAt_y5_simple y1 y2 y3 q y6 (by linarith) (by linarith) (by linarith) (by linarith [hq'.1])
        (by linarith [boxB_deltaY_gt_144 h1l h1h' h2l h2h' h3l h3h hq'.1 hq'.2 h6l' h6h])
        (boxB_upsX_pos h1l h1h' h3l h3h (by linarith [hq'.1]) hq'.2)
      have hd2 : HasDerivAt (fun t => ((22 : ℝ) / 100) * t) ((22 : ℝ) / 100) q := by
        simpa using (hasDerivAt_id q).const_mul ((22 : ℝ) / 100)
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro q hq
      have hq' : q ∈ Set.Icc ((301 : ℝ) / 100) ((3237 : ℝ) / 1000) := interior_subset hq
      have hd_lo := boxB_deltaY_gt_144 h1l h1h' h2l h2h' h3l h3h hq'.1 hq'.2 h6l' h6h
      have hd_hi := box126_deltaY_lt_361 h1l h1h h2l h2h h3l h3h hq'.1 hq'.2 h6l h6h
      have hu := boxB_upsX_pos h1l h1h' h3l h3h (by linarith [hq'.1]) hq'.2
      have hd1 := taum_hasDerivAt_y5_simple y1 y2 y3 q y6 (by linarith) (by linarith) (by linarith) (by linarith [hq'.1])
        (by linarith) hu
      have hd2 : HasDerivAt (fun t => ((22 : ℝ) / 100) * t) ((22 : ℝ) / 100) q := by
        simpa using (hasDerivAt_id q).const_mul ((22 : ℝ) / 100)
      have hsub : HasDerivAt (fun q => taum y1 y2 y3 2 q y6 - ((22 : ℝ) / 100) * q)
          (num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 2) * y2 * q /
            (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 2 q y6)) - (22 : ℝ) / 100) q :=
        hd1.sub hd2
      rw [hsub.deriv]
      have hlo := num1At_of_cert (sgn := 1) (M := 178) (c1Num := 1754)
        (a1 := 200) (w1 := 21) (a2 := 200) (w2 := 21) (a3 := 200) (w3 := 52)
        (a5 := 906) (w5 := 142) (a6 := 961) (w6 := 87)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) cert_num1_126_lo
        (y1 := y1) (y2 := y2) (y3 := y3) (x5 := q * q) (x6 := y6 * y6)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; nlinarith [hq'.1]) (by norm_num; nlinarith [hq'.1, hq'.2])
        (by norm_num; nlinarith [h6l]) (by norm_num; nlinarith [h6l, h6h])
      have hhi := num1At_of_cert (sgn := 1) (M := 178) (c1Num := 1755)
        (a1 := 200) (w1 := 21) (a2 := 200) (w2 := 21) (a3 := 200) (w3 := 52)
        (a5 := 906) (w5 := 142) (a6 := 961) (w6 := 87)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) cert_num1_126_hi
        (y1 := y1) (y2 := y2) (y3 := y3) (x5 := q * q) (x6 := y6 * y6)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; nlinarith [hq'.1]) (by norm_num; nlinarith [hq'.1, hq'.2])
        (by norm_num; nlinarith [h6l]) (by norm_num; nlinarith [h6l, h6h])
      have hc := num1At_const1_of_endpoints (sgn := 1) (M := 178)
        (by norm_num at hlo ⊢; exact hlo) (by norm_num at hhi ⊢; exact hhi)
      rw [num1At_eq_num1] at hc
      have hnum : (178 : ℝ) * ((301 : ℝ) / 100) ≤
          num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 2) * y2 * q := by
        nlinarith [hq'.1]
      have hsd_hi : Real.sqrt (deltaY y1 y2 y3 2 q y6) ≤ (19 : ℝ) := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
      have hv16_le : xrr y1 y3 q * (16 - xrr y1 y3 q) ≤ (64 : ℝ) := by
        nlinarith [sq_nonneg (xrr y1 y3 q - 8)]
      have hx5 := (xrr_bounds_2_p22 y1 y3 q (by linarith) (by linarith) (by linarith [hq'.1])).mp hu
      have hden_pos : 0 < 2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 2 q y6) := by
        have h16 : 0 < 16 - xrr y1 y3 q := by linarith [hx5.2]
        have hsd : 0 < Real.sqrt (deltaY y1 y2 y3 2 q y6) := Real.sqrt_pos.mpr (by linarith)
        have hv : 0 < xrr y1 y3 q := hx5.1
        positivity
      have hden_le : 2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 2 q y6) ≤
          2 * 64 * 19 := by
        have hsd_nn : 0 ≤ Real.sqrt (deltaY y1 y2 y3 2 q y6) := Real.sqrt_nonneg _
        nlinarith
      have hquot : (22 : ℝ) / 100 ≤
          num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 2) * y2 * q /
            (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 2 q y6)) := by
        rw [le_div_iff₀ hden_pos]
        nlinarith
      linarith
  have hstep := hmono ⟨le_rfl, by norm_num⟩ ⟨h5l, h5h⟩ h5l
  linarith

/-- On `box135`, `∂taum/∂y6 ≥ 15/100`, hence `taum(3.01) + 0.15*(y6 - 3.01) ≤ taum(y6)`. -/
theorem box135_taum_lower_y6 {y1 y2 y3 y5 y6 : ℝ}
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ (229 : ℝ) / 100)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ (63 : ℝ) / 25)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ (229 : ℝ) / 100)
    (h5l : (305 : ℝ) / 100 ≤ y5) (h5h : y5 ≤ (3237 : ℝ) / 1000)
    (h6l : (301 : ℝ) / 100 ≤ y6) (h6h : y6 ≤ (3237 : ℝ) / 1000) :
    taum y1 y2 y3 2 y5 ((301 : ℝ) / 100) + ((15 : ℝ) / 100) * (y6 - (301 : ℝ) / 100) ≤
      taum y1 y2 y3 2 y5 y6 := by
  rw [← taum_swap23 y1 y2 y3 2 y5 ((301 : ℝ) / 100), ← taum_swap23 y1 y2 y3 2 y5 y6]
  have h1h' : y1 ≤ (63 : ℝ) / 25 := by linarith
  have h3h' : y3 ≤ (63 : ℝ) / 25 := by linarith
  have h5l' : (301 : ℝ) / 100 ≤ y5 := by linarith
  have hmono : MonotoneOn (fun q => taum y1 y3 y2 2 q y5 - ((15 : ℝ) / 100) * q)
      (Set.Icc ((301 : ℝ) / 100) ((3237 : ℝ) / 1000)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro q hq
      have hd1 := taum_hasDerivAt_y5_simple y1 y3 y2 q y5 (by linarith) (by linarith) (by linarith) (by linarith [hq.1])
        (by linarith [boxB_deltaY_gt_144 h1l h1h' h3l h3h' h2l h2h hq.1 hq.2 h5l' h5h])
        (boxB_upsX_pos h1l h1h' h2l h2h (by linarith [hq.1]) hq.2)
      have hd2 : HasDerivAt (fun t => ((15 : ℝ) / 100) * t) ((15 : ℝ) / 100) q := by
        simpa using (hasDerivAt_id q).const_mul ((15 : ℝ) / 100)
      exact (hd1.sub hd2).continuousAt.continuousWithinAt
    · intro q hq
      have hq' : q ∈ Set.Icc ((301 : ℝ) / 100) ((3237 : ℝ) / 1000) := interior_subset hq
      have hd1 := taum_hasDerivAt_y5_simple y1 y3 y2 q y5 (by linarith) (by linarith) (by linarith) (by linarith [hq'.1])
        (by linarith [boxB_deltaY_gt_144 h1l h1h' h3l h3h' h2l h2h hq'.1 hq'.2 h5l' h5h])
        (boxB_upsX_pos h1l h1h' h2l h2h (by linarith [hq'.1]) hq'.2)
      have hd2 : HasDerivAt (fun t => ((15 : ℝ) / 100) * t) ((15 : ℝ) / 100) q := by
        simpa using (hasDerivAt_id q).const_mul ((15 : ℝ) / 100)
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro q hq
      have hq' : q ∈ Set.Icc ((301 : ℝ) / 100) ((3237 : ℝ) / 1000) := interior_subset hq
      have hd_lo := boxB_deltaY_gt_144 h1l h1h' h3l h3h' h2l h2h hq'.1 hq'.2 h5l' h5h
      have hd_hi' := box135_deltaY_lt_400 h1l h1h h2l h2h h3l h3h h5l h5h hq'.1 hq'.2
      have hd_sym : deltaY y1 y3 y2 2 q y5 = deltaY y1 y2 y3 2 y5 q := by
        unfold deltaY deltaX; ring
      have hd_hi : deltaY y1 y3 y2 2 q y5 < (400 : ℝ) := by rw [hd_sym]; exact hd_hi'
      have hu := boxB_upsX_pos h1l h1h' h2l h2h (by linarith [hq'.1]) hq'.2
      have hd1 := taum_hasDerivAt_y5_simple y1 y3 y2 q y5 (by linarith) (by linarith) (by linarith) (by linarith [hq'.1])
        (by linarith) hu
      have hd2 : HasDerivAt (fun t => ((15 : ℝ) / 100) * t) ((15 : ℝ) / 100) q := by
        simpa using (hasDerivAt_id q).const_mul ((15 : ℝ) / 100)
      have hsub : HasDerivAt (fun q => taum y1 y3 y2 2 q y5 - ((15 : ℝ) / 100) * q)
          (num1 (rho y3) (rho y2) (rho y1) (xrr y1 y2 q) (xrr y1 y3 y5) (xrr y3 y2 2) * y3 * q /
            (2 * xrr y1 y2 q * (16 - xrr y1 y2 q) * Real.sqrt (deltaY y1 y3 y2 2 q y5)) - (15 : ℝ) / 100) q :=
        hd1.sub hd2
      rw [hsub.deriv]
      have hlo := num1At_of_cert (sgn := 1) (M := 128) (c1Num := 1754)
        (a1 := 200) (w1 := 29) (a2 := 200) (w2 := 29) (a3 := 200) (w3 := 52)
        (a5 := 906) (w5 := 142) (a6 := 930) (w6 := 118)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) cert_num1_135_lo
        (y1 := y1) (y2 := y3) (y3 := y2) (x5 := q * q) (x6 := y5 * y5)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; nlinarith [hq'.1]) (by norm_num; nlinarith [hq'.1, hq'.2])
        (by norm_num; nlinarith [h5l]) (by norm_num; nlinarith [h5l, h5h])
      have hhi := num1At_of_cert (sgn := 1) (M := 128) (c1Num := 1755)
        (a1 := 200) (w1 := 29) (a2 := 200) (w2 := 29) (a3 := 200) (w3 := 52)
        (a5 := 906) (w5 := 142) (a6 := 930) (w6 := 118)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) cert_num1_135_hi
        (y1 := y1) (y2 := y3) (y3 := y2) (x5 := q * q) (x6 := y5 * y5)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; nlinarith [hq'.1]) (by norm_num; nlinarith [hq'.1, hq'.2])
        (by norm_num; nlinarith [h5l]) (by norm_num; nlinarith [h5l, h5h])
      have hc := num1At_const1_of_endpoints (sgn := 1) (M := 128)
        (by norm_num at hlo ⊢; exact hlo) (by norm_num at hhi ⊢; exact hhi)
      rw [num1At_eq_num1] at hc
      have hnum : (128 : ℝ) * ((301 : ℝ) / 100) ≤
          num1 (rho y3) (rho y2) (rho y1) (xrr y1 y2 q) (xrr y1 y3 y5) (xrr y3 y2 2) * y3 * q := by
        nlinarith [hq'.1]
      have hsd_hi : Real.sqrt (deltaY y1 y3 y2 2 q y5) ≤ (20 : ℝ) := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
      have hv16_le : xrr y1 y2 q * (16 - xrr y1 y2 q) ≤ (64 : ℝ) := by
        nlinarith [sq_nonneg (xrr y1 y2 q - 8)]
      have hx5 := (xrr_bounds_2_p22 y1 y2 q (by linarith) (by linarith) (by linarith [hq'.1])).mp hu
      have hden_pos : 0 < 2 * xrr y1 y2 q * (16 - xrr y1 y2 q) * Real.sqrt (deltaY y1 y3 y2 2 q y5) := by
        have h16 : 0 < 16 - xrr y1 y2 q := by linarith [hx5.2]
        have hsd : 0 < Real.sqrt (deltaY y1 y3 y2 2 q y5) := Real.sqrt_pos.mpr (by linarith)
        have hv : 0 < xrr y1 y2 q := hx5.1
        positivity
      have hden_le : 2 * xrr y1 y2 q * (16 - xrr y1 y2 q) * Real.sqrt (deltaY y1 y3 y2 2 q y5) ≤
          2 * 64 * 20 := by
        have hsd_nn : 0 ≤ Real.sqrt (deltaY y1 y3 y2 2 q y5) := Real.sqrt_nonneg _
        nlinarith
      have hquot : (15 : ℝ) / 100 ≤
          num1 (rho y3) (rho y2) (rho y1) (xrr y1 y2 q) (xrr y1 y3 y5) (xrr y3 y2 2) * y3 * q /
            (2 * xrr y1 y2 q * (16 - xrr y1 y2 q) * Real.sqrt (deltaY y1 y3 y2 2 q y5)) := by
        rw [le_div_iff₀ hden_pos]
        nlinarith
      linarith
  have hstep := hmono ⟨le_rfl, by norm_num⟩ ⟨h6l, h6h⟩ h6l
  linarith

/-! ## 5. The 12-line Parabola Lemma (eliminates `edge2FlatDX1_t11` / `quadraticRootPlus`) -/

/-- If `x4 > 0` and `deltaX z0 x2 x3 x4 a b ≥ d`, then the larger root
`edge2FlatDX1_t11 d x2 x3 x4 a b` satisfies `z0 ≤ edge2FlatDX1_t11 d x2 x3 x4 a b`. -/
theorem edge2FlatDX1_ge_of_deltaX_ge {d z0 x2 x3 x4 a b : ℝ}
    (hx4 : 0 < x4) (hd : d ≤ deltaX z0 x2 x3 x4 a b) :
    z0 ≤ edge2FlatDX1_t11 d x2 x3 x4 a b := by
  unfold edge2FlatDX1_t11 abcOfQuadratic_t11 quadraticRootPlus
  dsimp only
  set C := d - deltaX 0 x2 x3 x4 a b
  set P := d - deltaX 1 x2 x3 x4 a b
  set N := d - deltaX (-1) x2 x3 x4 a b
  set A := (P + N) / 2 - C
  set B := (P - N) / 2
  have hA : A = x4 := by
    simp only [A, P, N, C, deltaX]; ring
  have hf : A * z0 ^ 2 + B * z0 + C = d - deltaX z0 x2 x3 x4 a b := by
    simp only [A, B, P, N, C, deltaX]; ring
  have hdisc : (2 * A * z0 + B) ^ 2 ≤ B ^ 2 - 4 * A * C := by
    have h1 : B ^ 2 - 4 * A * C - (2 * A * z0 + B) ^ 2 = -4 * A * (A * z0 ^ 2 + B * z0 + C) := by ring
    rw [hf, hA] at h1
    nlinarith
  have hsq : 2 * A * z0 + B ≤ Real.sqrt (B ^ 2 - 4 * A * C) := by
    calc 2 * A * z0 + B ≤ |2 * A * z0 + B| := le_abs_self _
      _ = Real.sqrt ((2 * A * z0 + B) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (B ^ 2 - 4 * A * C) := Real.sqrt_le_sqrt hdisc
  have h2A : 0 < 2 * A := by rw [hA]; linarith
  rw [le_div_iff₀ h2A]
  linarith

/-- Lower bound on `flatTermX_t11 (edge2FlatDX1_t11 ...)` from `0 ≤ L` and `deltaX (L*L) ... ≥ d`. -/
theorem flatTermX_edge2_ge {d L x2 x3 x4 a b : ℝ}
    (hL : 0 ≤ L) (hx4 : 0 < x4) (hd : d ≤ deltaX (L * L) x2 x3 x4 a b) :
    flatTerm_t11 L ≤ flatTermX_t11 (edge2FlatDX1_t11 d x2 x3 x4 a b) := by
  have hge := edge2FlatDX1_ge_of_deltaX_ge hx4 hd
  have hsq : L ≤ Real.sqrt (edge2FlatDX1_t11 d x2 x3 x4 a b) := by
    rw [Real.le_sqrt hL (by nlinarith)]; linarith
  unfold flatTermX_t11 flatTerm_t11
  have hsol : 0 < sol0 := by linarith [sol0_bounds.1]
  have hden : (0 : ℝ) < 2 * h0 - 2 := by norm_num [h0]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hsol.le) hden.le

/-! ## 6. Compact algebraic identity for `taum` (shared by all 3D K2T bridges) -/

/-- Exact rewrite of `taum y1 y2 y3 y4 y5 y6` into the compact 1-`sqrt`, 3-`arctan` form:
`π/2 + ((25/26)*(y1+y2+y3) - 88/13)*sol0 + ∑ ρ(y_i) * arctan(-D4_i / (2*y_i*√Δ))`. -/
theorem taum_eq_compact {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
    let sD := Real.sqrt (deltaX x1 x2 x3 x4 x5 x6)
    let t1 := Real.arctan (-(deltaX4 x1 x2 x3 x4 x5 x6) * (y1 * (2 * sD))⁻¹)
    let t2 := Real.arctan (-(deltaX4 x2 x3 x1 x5 x6 x4) * (y2 * (2 * sD))⁻¹)
    let t3 := Real.arctan (-(deltaX4 x3 x1 x2 x6 x4 x5) * (y3 * (2 * sD))⁻¹)
    let c1 := sol0 * Real.pi⁻¹
    let r1 := 1 + (25 / 13 : ℝ) * c1 * (y1 - 2)
    let r2 := 1 + (25 / 13 : ℝ) * c1 * (y2 - 2)
    let r3 := 1 + (25 / 13 : ℝ) * c1 * (y3 - 2)
    taum y1 y2 y3 y4 y5 y6 =
      ((1 / 2 : ℝ) * Real.pi + sol0 * ((25 / 26 : ℝ) * y1 + (25 / 26 : ℝ) * y2 + (25 / 26 : ℝ) * y3 + (-88 / 13 : ℝ))) +
      (r1 * t1 + r2 * t2 + r3 * t3) := by
  intro x1 x2 x3 x4 x5 x6 sD t1 t2 t3 c1 r1 r2 r3
  have hd_pos : 0 < deltaX x1 x2 x3 x4 x5 x6 := hd
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hd_pos
  have hcyc2 : deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hcyc3 : deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hs1 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) = y1 * (2 * sD) := by
    have h : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 = (2 * y1) ^ 2 * deltaX x1 x2 x3 x4 x5 x6 := by
      dsimp only [x1]; ring
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring
  have hs2 : Real.sqrt (4 * x2 * deltaX x2 x3 x1 x5 x6 x4) = y2 * (2 * sD) := by
    rw [hcyc2]
    have h : 4 * x2 * deltaX x1 x2 x3 x4 x5 x6 = (2 * y2) ^ 2 * deltaX x1 x2 x3 x4 x5 x6 := by
      dsimp only [x2]; ring
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring
  have hs3 : Real.sqrt (4 * x3 * deltaX x3 x1 x2 x6 x4 x5) = y3 * (2 * sD) := by
    rw [hcyc3]
    have h : 4 * x3 * deltaX x1 x2 x3 x4 x5 x6 = (2 * y3) ^ 2 * deltaX x1 x2 x3 x4 x5 x6 := by
      dsimp only [x3]; ring
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring
  have hd1 : dihY y1 y2 y3 y4 y5 y6 = Real.pi / 2 + t1 := by
    unfold dihY dihXf
    rw [hs1, atn2_eq_arctan' (by positivity)]
    congr 1
  have hd2 : dihY y2 y3 y1 y5 y6 y4 = Real.pi / 2 + t2 := by
    unfold dihY dihXf
    rw [hs2, atn2_eq_arctan' (by positivity)]
    congr 1
  have hd3 : dihY y3 y1 y2 y6 y4 y5 = Real.pi / 2 + t3 := by
    unfold dihY dihXf
    rw [hs3, atn2_eq_arctan' (by positivity)]
    congr 1
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hc1_eq : const1 = c1 := by
    have hm := pi_mul_const1
    dsimp only [c1]
    field_simp [hpi]; linarith
  unfold taum solY lnazim ly
  rw [hd1, hd2, hd3, hc1_eq]
  dsimp only [r1, r2, r3, c1]
  norm_num
  field_simp [hpi]
  ring

end Kepler.Nli.Slim.BoxBMono
