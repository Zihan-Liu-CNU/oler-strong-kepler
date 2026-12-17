/-
Kepler.Nli.Has140.Has140BernPrereqs — lane `t11-has140-w0-w1` (2026-12-10).

All 22 shared kernel-reflected `BernPoly.evalPoly_pos_of_bern` polynomial
prerequisites for the `T11-nonhas1` 19-debt `Has140MonoKit` campaign, plus
the kernel-checked negative control `nc_bad_L4_16`.

Families:
1. U1 (5 certs): `-deltaX4(s1, a^2, b^2, t^2, 4, 4) > 0` on `[2,2.52]^2 × [3.01,3.915]`
   for `s1 ∈ {4, 2.17^2, 2.26^2, 2.35^2, 2.52^2}`.
2. U2 (1 cert): `-deltaX(4, a^2, b^2, U(a,b)^2, 4, 4) > 0` where `U(a,b) = 7/4 + (11/25)(a+b)`.
3. U3 (6 certs): `targetP3d` endpoint positivity (`P_lo`, `P_hi`) and `dP/dx5 > 0`
   at `cLy ∈ {3374/10000, 3375/10000}` on `[2,2.52]^3`.
4. L_* (7 certs): exact affine lower bounds `L(a,b) = c0 + c1*(a+b)` for slots 4, 3, 0.
5. Slot2_* (3 certs): `deltaX(4, a^2, b^2, L(a,b)^2, 4, 4) > S(a,b)^2` for slot 2 splits.
6. Negative control: `nc_bad_L4_16` (`L = 1.65 + 0.45*(a+b)` rejected by kernel).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.BernPoly.Core
public import Kepler.Text.Trig.SphereKit

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

namespace Kepler.Nli.Has140

open Kepler.Text
open Kepler.Nli.Engines.BernPoly

/-! ## 0. Scaled polynomial primitives (`Poly n`) -/

/-- Exact integer polynomial `deltaX(X1, X2, X3, X4, X5, X6)` (homogeneous of degree 3). -/
def deltaXP {n : ℕ} (X1 X2 X3 X4 X5 X6 : Poly n) : Poly n :=
  let s1 := pAdd (pAdd (pAdd (pSub (pAdd X2 X3) X1) (pNeg X4)) X5) X6
  let s2 := pAdd (pAdd (pAdd (pSub (pAdd X1 X3) X2) X4) (pNeg X5)) X6
  let s3 := pAdd (pAdd (pAdd (pSub (pAdd X1 X2) X3) X4) X5) (pNeg X6)
  let t1 := pMul (pMul X1 X4) s1
  let t2 := pMul (pMul X2 X5) s2
  let t3 := pMul (pMul X3 X6) s3
  let m1 := pMul (pMul X2 X3) X4
  let m2 := pMul (pMul X1 X3) X5
  let m3 := pMul (pMul X1 X2) X6
  let m4 := pMul (pMul X4 X5) X6
  pSub (pAdd (pAdd t1 t2) t3) (pAdd (pAdd m1 m2) (pAdd m3 m4))

/-- Exact integer polynomial `deltaX4(X1, X2, X3, X4, X5, X6)` (homogeneous of degree 2). -/
def deltaX4P {n : ℕ} (X1 X2 X3 X4 X5 X6 : Poly n) : Poly n :=
  let s1 := pAdd (pAdd (pAdd (pSub (pAdd X2 X3) X1) (pNeg X4)) X5) X6
  let pos := pAdd (pAdd (pMul X1 s1) (pMul X2 X5)) (pMul X3 X6)
  let neg := pAdd (pAdd (pMul X2 X3) (pMul X1 X4)) (pMul X5 X6)
  pSub pos neg

/-- Exact integer polynomial `upsX(A, B, C)` (homogeneous of degree 2). -/
def upsXP {n : ℕ} (A B C : Poly n) : Poly n :=
  pSub (pMul (pConst 2) (pAdd (pAdd (pMul A C) (pMul A B)) (pMul B C)))
       (pAdd (pAdd (pMul A A) (pMul B B)) (pMul C C))

private theorem evalPoly_deltaXP {n : ℕ} (X1 X2 X3 X4 X5 X6 : Poly n) (t : Fin n → ℝ) :
    evalPoly (deltaXP X1 X2 X3 X4 X5 X6) t =
      deltaX (evalPoly X1 t) (evalPoly X2 t) (evalPoly X3 t)
             (evalPoly X4 t) (evalPoly X5 t) (evalPoly X6 t) := by
  unfold deltaXP deltaX
  simp only [evalPoly_add, evalPoly_sub, evalPoly_neg, evalPoly_mul]
  ring

private theorem evalPoly_deltaX4P {n : ℕ} (X1 X2 X3 X4 X5 X6 : Poly n) (t : Fin n → ℝ) :
    evalPoly (deltaX4P X1 X2 X3 X4 X5 X6) t =
      deltaX4 (evalPoly X1 t) (evalPoly X2 t) (evalPoly X3 t)
              (evalPoly X4 t) (evalPoly X5 t) (evalPoly X6 t) := by
  unfold deltaX4P deltaX4
  simp only [evalPoly_add, evalPoly_sub, evalPoly_neg, evalPoly_mul]
  ring

private theorem evalPoly_upsXP {n : ℕ} (A B C : Poly n) (t : Fin n → ℝ) :
    evalPoly (upsXP A B C) t =
      upsX (evalPoly A t) (evalPoly B t) (evalPoly C t) := by
  unfold upsXP upsX
  simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const]
  push_cast
  ring

private theorem unit_param_bounds {a w D y : ℝ} (hD : 0 < D) (hw : 0 < w)
    (hlo : a / D ≤ y) (hhi : y ≤ (a + w) / D) :
    (0 ≤ (D * y - a) / w ∧ (D * y - a) / w ≤ 1) ∧
    (a + w * ((D * y - a) / w)) / D = y := by
  have h1 : a ≤ D * y := by linarith [(div_le_iff₀ hD).mp hlo]
  have h2 : D * y ≤ a + w := by linarith [(le_div_iff₀ hD).mp hhi]
  refine ⟨⟨div_nonneg (by linarith) hw.le, (div_le_one hw).mpr (by linarith)⟩, ?_⟩
  have hD' := ne_of_gt hD; have hw' := ne_of_gt hw
  field_simp [hD', hw']
  ring

/-! ## 1. Family U1 (5 certs): `-deltaX4(s1, a^2, b^2, t^2, 4, 4) > 0` -/

/-- Integer polynomial equal to `(40000 * s1d)^2 * (-deltaX4 (s1n/s1d) a^2 b^2 t^2 4 4)`
on `a, b ∈ [2, 2.52]`, `t ∈ [3.01, 3.915]`.
Common scale `K = 40000 * s1d`:
- `a = (50 + 13 u0)/25` ⇒ `K * a^2 = 64 * s1d * (50 + 13 u0)^2`
- `t = (602 + 181 u2)/200` ⇒ `K * t^2 = s1d * (602 + 181 u2)^2`
- `K * (s1n/s1d) = 40000 * s1n`, `K * 4 = 160000 * s1d`. -/
def u1Poly (s1n s1d : ℤ) : Poly 3 :=
  let A : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 0))
  let B : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 1))
  let T : Poly 3 := pAdd (pConst 602) (pMul (pConst 181) (pVar 2))
  let X1 : Poly 3 := pConst (40000 * s1n)
  let X2 : Poly 3 := pMul (pConst (64 * s1d)) (pMul A A)
  let X3 : Poly 3 := pMul (pConst (64 * s1d)) (pMul B B)
  let X4 : Poly 3 := pMul (pConst s1d) (pMul T T)
  let X5 : Poly 3 := pConst (160000 * s1d)
  pNeg (deltaX4P X1 X2 X3 X4 X5 X5)

private theorem u1_of_bern {s1n s1d : ℤ} (hs1d : (0 : ℝ) < (s1d : ℝ))
    (hcert : allPos (polyToUB (pTrim (u1Poly s1n s1d))) = true)
    {a b t : ℝ} (ha1 : (2 : ℝ) ≤ a) (ha2 : a ≤ (2.52 : ℝ))
    (hb1 : (2 : ℝ) ≤ b) (hb2 : b ≤ (2.52 : ℝ))
    (ht1 : (3.01 : ℝ) ≤ t) (ht2 : t ≤ (3.915 : ℝ)) :
    0 < -deltaX4 ((s1n : ℝ) / (s1d : ℝ)) (a * a) (b * b) (t * t) 4 4 := by
  have hpa := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := a)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hpb := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := b)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hpt := unit_param_bounds (a := 602) (w := 181) (D := 200) (y := t)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  let u : Fin 3 → ℝ := ![(25 * a - 50) / 13, (25 * b - 50) / 13, (200 * t - 602) / 181]
  have hu : ∀ i : Fin 3, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i; fin_cases i
    · exact hpa.1
    · exact hpb.1
    · exact hpt.1
  have hpos := evalPoly_pos_of_bern (u1Poly s1n s1d) u hcert hu
  have heval : evalPoly (u1Poly s1n s1d) u =
      ((40000 : ℝ) * (s1d : ℝ)) ^ 2 *
        (-deltaX4 ((s1n : ℝ) / (s1d : ℝ)) (a * a) (b * b) (t * t) 4 4) := by
    unfold u1Poly
    rw [evalPoly_neg, evalPoly_deltaX4P]
    simp only [evalPoly_add, evalPoly_mul, evalPoly_const, evalPoly_var]
    have hu0 : u 0 = (25 * a - 50) / 13 := rfl
    have hu1 : u 1 = (25 * b - 50) / 13 := rfl
    have hu2 : u 2 = (200 * t - 602) / 181 := rfl
    rw [hu0, hu1, hu2]
    push_cast
    unfold deltaX4
    have hne : (s1d : ℝ) ≠ 0 := ne_of_gt hs1d
    field_simp [hne]
    ring
  rw [heval] at hpos
  have hsc : (0 : ℝ) < ((40000 : ℝ) * (s1d : ℝ)) ^ 2 := by positivity
  exact (mul_pos_iff_of_pos_left hsc).mp hpos

theorem cert_U1_4 : allPos (polyToUB (pTrim (u1Poly 4 1))) = true := by decide
theorem cert_U1_217 : allPos (polyToUB (pTrim (u1Poly 47089 10000))) = true := by decide
theorem cert_U1_226 : allPos (polyToUB (pTrim (u1Poly 51076 10000))) = true := by decide
theorem cert_U1_235 : allPos (polyToUB (pTrim (u1Poly 55225 10000))) = true := by decide
theorem cert_U1_252 : allPos (polyToUB (pTrim (u1Poly 63504 10000))) = true := by decide

theorem neg_deltaX4_ear_pos_4 {a b t : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) (ht1 : 3.01 ≤ t) (ht2 : t ≤ 3.915) :
    0 < -deltaX4 4 (a * a) (b * b) (t * t) 4 4 := by
  simpa using u1_of_bern (s1n := 4) (s1d := 1) (by norm_num) cert_U1_4 ha1 ha2 hb1 hb2 ht1 ht2

theorem neg_deltaX4_ear_pos_217 {a b t : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) (ht1 : 3.01 ≤ t) (ht2 : t ≤ 3.915) :
    0 < -deltaX4 ((2.17 : ℝ) ^ 2) (a * a) (b * b) (t * t) 4 4 := by
  have h := u1_of_bern (s1n := 47089) (s1d := 10000) (by norm_num) cert_U1_217 ha1 ha2 hb1 hb2 ht1 ht2
  have heq : ((47089 : ℤ) : ℝ) / ((10000 : ℤ) : ℝ) = (2.17 : ℝ) ^ 2 := by norm_num
  rwa [heq] at h

theorem neg_deltaX4_ear_pos_226 {a b t : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) (ht1 : 3.01 ≤ t) (ht2 : t ≤ 3.915) :
    0 < -deltaX4 ((2.26 : ℝ) ^ 2) (a * a) (b * b) (t * t) 4 4 := by
  have h := u1_of_bern (s1n := 51076) (s1d := 10000) (by norm_num) cert_U1_226 ha1 ha2 hb1 hb2 ht1 ht2
  have heq : ((51076 : ℤ) : ℝ) / ((10000 : ℤ) : ℝ) = (2.26 : ℝ) ^ 2 := by norm_num
  rwa [heq] at h

theorem neg_deltaX4_ear_pos_235 {a b t : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) (ht1 : 3.01 ≤ t) (ht2 : t ≤ 3.915) :
    0 < -deltaX4 ((2.35 : ℝ) ^ 2) (a * a) (b * b) (t * t) 4 4 := by
  have h := u1_of_bern (s1n := 55225) (s1d := 10000) (by norm_num) cert_U1_235 ha1 ha2 hb1 hb2 ht1 ht2
  have heq : ((55225 : ℤ) : ℝ) / ((10000 : ℤ) : ℝ) = (2.35 : ℝ) ^ 2 := by norm_num
  rwa [heq] at h

theorem neg_deltaX4_ear_pos_252 {a b t : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) (ht1 : 3.01 ≤ t) (ht2 : t ≤ 3.915) :
    0 < -deltaX4 ((2.52 : ℝ) ^ 2) (a * a) (b * b) (t * t) 4 4 := by
  have h := u1_of_bern (s1n := 63504) (s1d := 10000) (by norm_num) cert_U1_252 ha1 ha2 hb1 hb2 ht1 ht2
  have heq : ((63504 : ℤ) : ℝ) / ((10000 : ℤ) : ℝ) = (2.52 : ℝ) ^ 2 := by norm_num
  rwa [heq] at h

/-! ## 2. Families U2 & L_* (8 certs + NC): `sgn * (deltaX(s1, a^2, b^2, L(a,b)^2, 4, 4) - c) > 0` -/

/-- Integer polynomial equal to
`K^3 * sgn * (deltaX (s1n/s1d) a^2 b^2 ((c0n + c1n*(a+b))/100)^2 4 4 - cval)`
with `K = 6250000 * s1d` (since `L = (25*c0n + c1n*(A+B)) / 2500`, `2500^2 = 6250000`). -/
def earAffPoly (sgn s1n s1d c0n c1n cval : ℤ) : Poly 2 :=
  let A : Poly 2 := pAdd (pConst 50) (pMul (pConst 13) (pVar 0))
  let B : Poly 2 := pAdd (pConst 50) (pMul (pConst 13) (pVar 1))
  let L : Poly 2 := pAdd (pConst (25 * c0n)) (pMul (pConst c1n) (pAdd A B))
  let K : ℤ := 6250000 * s1d
  let X1 : Poly 2 := pConst (6250000 * s1n)
  let X2 : Poly 2 := pMul (pConst (10000 * s1d)) (pMul A A)
  let X3 : Poly 2 := pMul (pConst (10000 * s1d)) (pMul B B)
  let X4 : Poly 2 := pMul (pConst s1d) (pMul L L)
  let X5 : Poly 2 := pConst (4 * K)
  let D := deltaXP X1 X2 X3 X4 X5 X5
  pMul (pConst sgn) (pSub D (pConst (cval * K * K * K)))

private theorem earAff_of_bern {sgn s1n s1d c0n c1n cval : ℤ}
    (hs1d : (0 : ℝ) < (s1d : ℝ))
    (hcert : allPos (polyToUB (pTrim (earAffPoly sgn s1n s1d c0n c1n cval))) = true)
    {a b : ℝ} (ha1 : (2 : ℝ) ≤ a) (ha2 : a ≤ (2.52 : ℝ))
    (hb1 : (2 : ℝ) ≤ b) (hb2 : b ≤ (2.52 : ℝ)) :
    0 < (sgn : ℝ) *
      (deltaX ((s1n : ℝ) / (s1d : ℝ)) (a * a) (b * b)
        ((((c0n : ℝ) + (c1n : ℝ) * (a + b)) / 100) *
         (((c0n : ℝ) + (c1n : ℝ) * (a + b)) / 100)) 4 4 - (cval : ℝ)) := by
  have hpa := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := a)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hpb := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := b)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  let u : Fin 2 → ℝ := ![(25 * a - 50) / 13, (25 * b - 50) / 13]
  have hu : ∀ i : Fin 2, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i; fin_cases i
    · exact hpa.1
    · exact hpb.1
  have hpos := evalPoly_pos_of_bern (earAffPoly sgn s1n s1d c0n c1n cval) u hcert hu
  have heval : evalPoly (earAffPoly sgn s1n s1d c0n c1n cval) u =
      ((6250000 : ℝ) * (s1d : ℝ)) ^ 3 *
        ((sgn : ℝ) *
          (deltaX ((s1n : ℝ) / (s1d : ℝ)) (a * a) (b * b)
            ((((c0n : ℝ) + (c1n : ℝ) * (a + b)) / 100) *
             (((c0n : ℝ) + (c1n : ℝ) * (a + b)) / 100)) 4 4 - (cval : ℝ))) := by
    unfold earAffPoly
    simp only [evalPoly_mul, evalPoly_sub, evalPoly_const, evalPoly_deltaXP,
      evalPoly_add, evalPoly_var]
    have hu0 : u 0 = (25 * a - 50) / 13 := rfl
    have hu1 : u 1 = (25 * b - 50) / 13 := rfl
    rw [hu0, hu1]
    push_cast
    unfold deltaX
    have hne : (s1d : ℝ) ≠ 0 := ne_of_gt hs1d
    field_simp [hne]
    ring
  rw [heval] at hpos
  have hsc : (0 : ℝ) < ((6250000 : ℝ) * (s1d : ℝ)) ^ 3 := by positivity
  exact (mul_pos_iff_of_pos_left hsc).mp hpos

-- U2: U(a,b) = 7/4 + (11/25)*(a+b) = (175 + 44*(a+b))/100
theorem cert_U2_ub : allPos (polyToUB (pTrim (earAffPoly (-1) 4 1 175 44 0))) = true := by decide

-- L_* (7 affine lower bounds)
theorem cert_L4_16  : allPos (polyToUB (pTrim (earAffPoly 1 4 1 161 45 16))) = true := by decide
theorem cert_L3_58  : allPos (polyToUB (pTrim (earAffPoly 1 4 1 126 50 58))) = true := by decide
theorem cert_L3_100 : allPos (polyToUB (pTrim (earAffPoly 1 4 1 69 59 100))) = true := by decide
theorem cert_L0_252 : allPos (polyToUB (pTrim (earAffPoly 1 63504 10000 94 54 0))) = true := by decide
theorem cert_L0_226 : allPos (polyToUB (pTrim (earAffPoly 1 51076 10000 133 49 0))) = true := by decide
theorem cert_L0_217 : allPos (polyToUB (pTrim (earAffPoly 1 47089 10000 147 47 0))) = true := by decide
theorem cert_L0_235 : allPos (polyToUB (pTrim (earAffPoly 1 55225 10000 119 51 0))) = true := by decide

/-- Negative control NC3: corrupted `L4_16` (`1.65 + 0.45*(a+b)`) is rejected by kernel. -/
theorem nc_bad_L4_16 : allPos (polyToUB (pTrim (earAffPoly 1 4 1 165 45 16))) = false := by decide

/-- Universal affine upper bound `U(a, b) = 1.75 + 0.44*(a + b)` for `de(4) ≥ 0`. -/
noncomputable def affU (a b : ℝ) : ℝ := 175 / 100 + (44 / 100) * (a + b)

theorem deltaEar4_neg_at_U {a b : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) :
    deltaX 4 (a * a) (b * b) (affU a b * affU a b) 4 4 < 0 := by
  have h := earAff_of_bern (sgn := -1) (s1n := 4) (s1d := 1) (c0n := 175) (c1n := 44) (cval := 0)
    (by norm_num) cert_U2_ub ha1 ha2 hb1 hb2
  have heq : (((175 : ℤ) : ℝ) + ((44 : ℤ) : ℝ) * (a + b)) / 100 = affU a b := by
    unfold affU; push_cast; ring
  rw [heq] at h
  norm_num at h
  linarith

theorem deltaEar_gt_at_L4_16 {a b : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) :
    let L := (161 / 100 : ℝ) + (45 / 100) * (a + b)
    16 < deltaX 4 (a * a) (b * b) (L * L) 4 4 := by
  have h := earAff_of_bern (sgn := 1) (s1n := 4) (s1d := 1) (c0n := 161) (c1n := 45) (cval := 16)
    (by norm_num) cert_L4_16 ha1 ha2 hb1 hb2
  have heq : (((161 : ℤ) : ℝ) + ((45 : ℤ) : ℝ) * (a + b)) / 100 =
      (161 / 100 : ℝ) + (45 / 100) * (a + b) := by push_cast; ring
  rw [heq] at h; norm_num at h; linarith

theorem deltaEar_gt_at_L3_58 {a b : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) :
    let L := (126 / 100 : ℝ) + (50 / 100) * (a + b)
    58 < deltaX 4 (a * a) (b * b) (L * L) 4 4 := by
  have h := earAff_of_bern (sgn := 1) (s1n := 4) (s1d := 1) (c0n := 126) (c1n := 50) (cval := 58)
    (by norm_num) cert_L3_58 ha1 ha2 hb1 hb2
  have heq : (((126 : ℤ) : ℝ) + ((50 : ℤ) : ℝ) * (a + b)) / 100 =
      (126 / 100 : ℝ) + (50 / 100) * (a + b) := by push_cast; ring
  rw [heq] at h; norm_num at h; linarith

theorem deltaEar_gt_at_L3_100 {a b : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) :
    let L := (69 / 100 : ℝ) + (59 / 100) * (a + b)
    100 < deltaX 4 (a * a) (b * b) (L * L) 4 4 := by
  have h := earAff_of_bern (sgn := 1) (s1n := 4) (s1d := 1) (c0n := 69) (c1n := 59) (cval := 100)
    (by norm_num) cert_L3_100 ha1 ha2 hb1 hb2
  have heq : (((69 : ℤ) : ℝ) + ((59 : ℤ) : ℝ) * (a + b)) / 100 =
      (69 / 100 : ℝ) + (59 / 100) * (a + b) := by push_cast; ring
  rw [heq] at h; norm_num at h; linarith

theorem deltaEar_pos_at_L0_252 {a b : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) :
    let L := (94 / 100 : ℝ) + (54 / 100) * (a + b)
    0 < deltaX ((2.52 : ℝ) ^ 2) (a * a) (b * b) (L * L) 4 4 := by
  have h := earAff_of_bern (sgn := 1) (s1n := 63504) (s1d := 10000) (c0n := 94) (c1n := 54) (cval := 0)
    (by norm_num) cert_L0_252 ha1 ha2 hb1 hb2
  have hs : ((63504 : ℤ) : ℝ) / ((10000 : ℤ) : ℝ) = (2.52 : ℝ) ^ 2 := by norm_num
  have heq : (((94 : ℤ) : ℝ) + ((54 : ℤ) : ℝ) * (a + b)) / 100 =
      (94 / 100 : ℝ) + (54 / 100) * (a + b) := by push_cast; ring
  rw [hs, heq] at h; norm_num at h; linarith

theorem deltaEar_pos_at_L0_226 {a b : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) :
    let L := (133 / 100 : ℝ) + (49 / 100) * (a + b)
    0 < deltaX ((2.26 : ℝ) ^ 2) (a * a) (b * b) (L * L) 4 4 := by
  have h := earAff_of_bern (sgn := 1) (s1n := 51076) (s1d := 10000) (c0n := 133) (c1n := 49) (cval := 0)
    (by norm_num) cert_L0_226 ha1 ha2 hb1 hb2
  have hs : ((51076 : ℤ) : ℝ) / ((10000 : ℤ) : ℝ) = (2.26 : ℝ) ^ 2 := by norm_num
  have heq : (((133 : ℤ) : ℝ) + ((49 : ℤ) : ℝ) * (a + b)) / 100 =
      (133 / 100 : ℝ) + (49 / 100) * (a + b) := by push_cast; ring
  rw [hs, heq] at h; norm_num at h; linarith

theorem deltaEar_pos_at_L0_217 {a b : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) :
    let L := (147 / 100 : ℝ) + (47 / 100) * (a + b)
    0 < deltaX ((2.17 : ℝ) ^ 2) (a * a) (b * b) (L * L) 4 4 := by
  have h := earAff_of_bern (sgn := 1) (s1n := 47089) (s1d := 10000) (c0n := 147) (c1n := 47) (cval := 0)
    (by norm_num) cert_L0_217 ha1 ha2 hb1 hb2
  have hs : ((47089 : ℤ) : ℝ) / ((10000 : ℤ) : ℝ) = (2.17 : ℝ) ^ 2 := by norm_num
  have heq : (((147 : ℤ) : ℝ) + ((47 : ℤ) : ℝ) * (a + b)) / 100 =
      (147 / 100 : ℝ) + (47 / 100) * (a + b) := by push_cast; ring
  rw [hs, heq] at h; norm_num at h; linarith

theorem deltaEar_pos_at_L0_235 {a b : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) :
    let L := (119 / 100 : ℝ) + (51 / 100) * (a + b)
    0 < deltaX ((2.35 : ℝ) ^ 2) (a * a) (b * b) (L * L) 4 4 := by
  have h := earAff_of_bern (sgn := 1) (s1n := 55225) (s1d := 10000) (c0n := 119) (c1n := 51) (cval := 0)
    (by norm_num) cert_L0_235 ha1 ha2 hb1 hb2
  have hs : ((55225 : ℤ) : ℝ) / ((10000 : ℤ) : ℝ) = (2.35 : ℝ) ^ 2 := by norm_num
  have heq : (((119 : ℤ) : ℝ) + ((51 : ℤ) : ℝ) * (a + b)) / 100 =
      (119 / 100 : ℝ) + (51 / 100) * (a + b) := by push_cast; ring
  rw [hs, heq] at h; norm_num at h; linarith

/-! ## 3. Family Slot2_* (3 certs): `deltaX(4, a^2, b^2, L(a,b)^2, 4, 4) > S(a,b)^2` -/

/-- Integer polynomial equal to
`K^3 * (deltaX 4 a^2 b^2 L(a,b)^2 4 4 - S(a,b)^2)` with `K = 6250000`. -/
def slot2SplitPoly (Lc0 Lc1 Sc0 Sc1 : ℤ) : Poly 2 :=
  let A : Poly 2 := pAdd (pConst 50) (pMul (pConst 13) (pVar 0))
  let B : Poly 2 := pAdd (pConst 50) (pMul (pConst 13) (pVar 1))
  let L : Poly 2 := pAdd (pConst (25 * Lc0)) (pMul (pConst Lc1) (pAdd A B))
  let S : Poly 2 := pAdd (pConst (25 * Sc0)) (pMul (pConst Sc1) (pAdd A B))
  let K : ℤ := 6250000
  let X1 : Poly 2 := pConst (4 * K)
  let X2 : Poly 2 := pMul (pConst 10000) (pMul A A)
  let X3 : Poly 2 := pMul (pConst 10000) (pMul B B)
  let X4 : Poly 2 := pMul L L
  let D := deltaXP X1 X2 X3 X4 X1 X1
  pSub D (pMul (pConst (K * K)) (pMul S S))

private theorem slot2Split_of_bern {Lc0 Lc1 Sc0 Sc1 : ℤ}
    (hcert : allPos (polyToUB (pTrim (slot2SplitPoly Lc0 Lc1 Sc0 Sc1))) = true)
    {a b : ℝ} (ha1 : (2 : ℝ) ≤ a) (ha2 : a ≤ (2.52 : ℝ))
    (hb1 : (2 : ℝ) ≤ b) (hb2 : b ≤ (2.52 : ℝ)) :
    let L := ((Lc0 : ℝ) + (Lc1 : ℝ) * (a + b)) / 100
    let S := ((Sc0 : ℝ) + (Sc1 : ℝ) * (a + b)) / 100
    S * S < deltaX 4 (a * a) (b * b) (L * L) 4 4 := by
  have hpa := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := a)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hpb := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := b)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  let u : Fin 2 → ℝ := ![(25 * a - 50) / 13, (25 * b - 50) / 13]
  have hu : ∀ i : Fin 2, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i; fin_cases i
    · exact hpa.1
    · exact hpb.1
  have hpos := evalPoly_pos_of_bern (slot2SplitPoly Lc0 Lc1 Sc0 Sc1) u hcert hu
  have heval : evalPoly (slot2SplitPoly Lc0 Lc1 Sc0 Sc1) u =
      (6250000 : ℝ) ^ 3 *
        (deltaX 4 (a * a) (b * b)
          ((((Lc0 : ℝ) + (Lc1 : ℝ) * (a + b)) / 100) *
           (((Lc0 : ℝ) + (Lc1 : ℝ) * (a + b)) / 100)) 4 4 -
         ((((Sc0 : ℝ) + (Sc1 : ℝ) * (a + b)) / 100) *
          (((Sc0 : ℝ) + (Sc1 : ℝ) * (a + b)) / 100))) := by
    unfold slot2SplitPoly
    simp only [evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_deltaXP,
      evalPoly_add, evalPoly_var]
    have hu0 : u 0 = (25 * a - 50) / 13 := rfl
    have hu1 : u 1 = (25 * b - 50) / 13 := rfl
    rw [hu0, hu1]
    push_cast
    unfold deltaX
    field_simp
    ring
  rw [heval] at hpos
  have hsc : (0 : ℝ) < (6250000 : ℝ) ^ 3 := by positivity
  have hgt := (mul_pos_iff_of_pos_left hsc).mp hpos
  dsimp only
  linarith

theorem cert_Slot2_2m : allPos (polyToUB (pTrim (slot2SplitPoly 165 34 (-180) 300))) = true := by decide
theorem cert_Slot2_2a : allPos (polyToUB (pTrim (slot2SplitPoly 125 44 155 218))) = true := by decide
theorem cert_Slot2_2b : allPos (polyToUB (pTrim (slot2SplitPoly 205 24 (-440) 366))) = true := by decide

theorem slot2_2m_sq_lt {a b : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) :
    let L := (165 / 100 : ℝ) + (34 / 100) * (a + b)
    let S := (-180 / 100 : ℝ) + (300 / 100) * (a + b)
    S * S < deltaX 4 (a * a) (b * b) (L * L) 4 4 := by
  have h := slot2Split_of_bern cert_Slot2_2m ha1 ha2 hb1 hb2
  have hL : (((165 : ℤ) : ℝ) + ((34 : ℤ) : ℝ) * (a + b)) / 100 =
      (165 / 100 : ℝ) + (34 / 100) * (a + b) := by push_cast; ring
  have hS : (((-180 : ℤ) : ℝ) + ((300 : ℤ) : ℝ) * (a + b)) / 100 =
      (-180 / 100 : ℝ) + (300 / 100) * (a + b) := by push_cast; ring
  dsimp only at h ⊢
  rwa [hL, hS] at h

theorem slot2_2a_sq_lt {a b : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) :
    let L := (125 / 100 : ℝ) + (44 / 100) * (a + b)
    let S := (155 / 100 : ℝ) + (218 / 100) * (a + b)
    S * S < deltaX 4 (a * a) (b * b) (L * L) 4 4 := by
  have h := slot2Split_of_bern cert_Slot2_2a ha1 ha2 hb1 hb2
  have hL : (((125 : ℤ) : ℝ) + ((44 : ℤ) : ℝ) * (a + b)) / 100 =
      (125 / 100 : ℝ) + (44 / 100) * (a + b) := by push_cast; ring
  have hS : (((155 : ℤ) : ℝ) + ((218 : ℤ) : ℝ) * (a + b)) / 100 =
      (155 / 100 : ℝ) + (218 / 100) * (a + b) := by push_cast; ring
  dsimp only at h ⊢
  rwa [hL, hS] at h

theorem slot2_2b_sq_lt {a b : ℝ} (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52)
    (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) :
    let L := (205 / 100 : ℝ) + (24 / 100) * (a + b)
    let S := (-440 / 100 : ℝ) + (366 / 100) * (a + b)
    S * S < deltaX 4 (a * a) (b * b) (L * L) 4 4 := by
  have h := slot2Split_of_bern cert_Slot2_2b ha1 ha2 hb1 hb2
  have hL : (((205 : ℤ) : ℝ) + ((24 : ℤ) : ℝ) * (a + b)) / 100 =
      (205 / 100 : ℝ) + (24 / 100) * (a + b) := by push_cast; ring
  have hS : (((-440 : ℤ) : ℝ) + ((366 : ℤ) : ℝ) * (a + b)) / 100 =
      (-440 / 100 : ℝ) + (366 / 100) * (a + b) := by push_cast; ring
  dsimp only at h ⊢
  rwa [hL, hS] at h

/-! ## 4. Family U3 (6 certs): Universal `targetP3d > 0` on ALL of `{de(4) ≥ 0}` -/

/-- Exact real expression `targetP3d` parameterized by `cLy` (avoids importing `Align829` here). -/
noncomputable def p3dParam (cLy x4 x5 x6 y1 y2 y3 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let r1 := 1 + cLy * (y1 - 2)
  let r2 := 1 + cLy * (y2 - 2)
  let r3 := 1 + cLy * (y3 - 2)
  r1 * y1 * upsX x2 x3 x4 -
  r2 * y2 * deltaX4 x3 x1 x2 x6 x4 x5 -
  r3 * y3 * deltaX4 x2 x3 x1 x5 x6 x4

/-- Integer polynomial for `P_lo` at `cLy = cN / 10000` (scale `250000 * 25 * 10000^2`).
- `Yi = 50 + 13*ui` (`yi = Yi/25`)
- `Ri = 250000 + cN * 13 * ui` (`ri = Ri/250000`)
- `Xi = 16 * Yi^2` (`xi = Xi/10000`), `X301 = 90601` (`3.01^2 = 90601/10000`). -/
def u3PLoPoly (cN : ℤ) : Poly 3 :=
  let Y1 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 0))
  let Y2 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 1))
  let Y3 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 2))
  let R1 : Poly 3 := pAdd (pConst 250000) (pMul (pConst (13 * cN)) (pVar 0))
  let R2 : Poly 3 := pAdd (pConst 250000) (pMul (pConst (13 * cN)) (pVar 1))
  let R3 : Poly 3 := pAdd (pConst 250000) (pMul (pConst (13 * cN)) (pVar 2))
  let X1 : Poly 3 := pMul (pConst 16) (pMul Y1 Y1)
  let X2 : Poly 3 := pMul (pConst 16) (pMul Y2 Y2)
  let X3 : Poly 3 := pMul (pConst 16) (pMul Y3 Y3)
  let X301 : Poly 3 := pConst 90601
  pSub (pSub (pMul (pMul R1 Y1) (upsXP X2 X3 X301))
             (pMul (pMul R2 Y2) (deltaX4P X3 X1 X2 X301 X301 X301)))
       (pMul (pMul R3 Y3) (deltaX4P X2 X3 X1 X301 X301 X301))

/-- Integer polynomial for `P_hi` (`x4 = U(y2, y3)^2`, `x5 = x6 = 3.01^2`) at `cLy = cN / 10000`.
Common `x`-scale `6250000` (`2500^2`):
- `U = (4375 + 44*(Y2 + Y3)) / 2500` ⇒ `X4ub = (4375 + 44*(Y2 + Y3))^2`
- `Xi = 10000 * Yi^2`, `X301 = 625 * 90601 = 56625625`. -/
def u3PHiPoly (cN : ℤ) : Poly 3 :=
  let Y1 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 0))
  let Y2 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 1))
  let Y3 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 2))
  let R1 : Poly 3 := pAdd (pConst 250000) (pMul (pConst (13 * cN)) (pVar 0))
  let R2 : Poly 3 := pAdd (pConst 250000) (pMul (pConst (13 * cN)) (pVar 1))
  let R3 : Poly 3 := pAdd (pConst 250000) (pMul (pConst (13 * cN)) (pVar 2))
  let X1 : Poly 3 := pMul (pConst 10000) (pMul Y1 Y1)
  let X2 : Poly 3 := pMul (pConst 10000) (pMul Y2 Y2)
  let X3 : Poly 3 := pMul (pConst 10000) (pMul Y3 Y3)
  let U  : Poly 3 := pAdd (pConst 4375) (pMul (pConst 44) (pAdd Y2 Y3))
  let X4 : Poly 3 := pMul U U
  let X301 : Poly 3 := pConst 56625625
  pSub (pSub (pMul (pMul R1 Y1) (upsXP X2 X3 X4))
             (pMul (pMul R2 Y2) (deltaX4P X3 X1 X2 X301 X4 X301)))
       (pMul (pMul R3 Y3) (deltaX4P X2 X3 X1 X301 X301 X4))

/-- Integer polynomial for `dP/dx5 = 2*r3*y3*x2 + r2*y2*(3.01^2 - x2 - x3)` at `cLy = cN / 10000`. -/
def u3DPdx5Poly (cN : ℤ) : Poly 3 :=
  let Y2 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 1))
  let Y3 : Poly 3 := pAdd (pConst 50) (pMul (pConst 13) (pVar 2))
  let R2 : Poly 3 := pAdd (pConst 250000) (pMul (pConst (13 * cN)) (pVar 1))
  let R3 : Poly 3 := pAdd (pConst 250000) (pMul (pConst (13 * cN)) (pVar 2))
  let X2 : Poly 3 := pMul (pConst 16) (pMul Y2 Y2)
  let X3 : Poly 3 := pMul (pConst 16) (pMul Y3 Y3)
  let X301 : Poly 3 := pConst 90601
  pAdd (pMul (pConst 2) (pMul (pMul R3 Y3) X2))
       (pMul (pMul R2 Y2) (pSub X301 (pAdd X2 X3)))

theorem cert_U3_PLo_3374 : allPos (polyToUB (pTrim (u3PLoPoly 3374))) = true := by decide
theorem cert_U3_PLo_3375 : allPos (polyToUB (pTrim (u3PLoPoly 3375))) = true := by decide
theorem cert_U3_PHi_3374 : allPos (polyToUB (pTrim (u3PHiPoly 3374))) = true := by decide
theorem cert_U3_PHi_3375 : allPos (polyToUB (pTrim (u3PHiPoly 3375))) = true := by decide
theorem cert_U3_dP_3374  : allPos (polyToUB (pTrim (u3DPdx5Poly 3374))) = true := by decide
theorem cert_U3_dP_3375  : allPos (polyToUB (pTrim (u3DPdx5Poly 3375))) = true := by decide

private theorem u3_PLo_of_bern {cN : ℤ}
    (hcert : allPos (polyToUB (pTrim (u3PLoPoly cN))) = true)
    {y1 y2 y3 : ℝ} (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52)
    (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52) (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) :
    0 < p3dParam ((cN : ℝ) / 10000) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01)
          ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
  have hp1 := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := y1)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hp2 := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := y2)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hp3 := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := y3)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  let u : Fin 3 → ℝ := ![(25 * y1 - 50) / 13, (25 * y2 - 50) / 13, (25 * y3 - 50) / 13]
  have hu : ∀ i : Fin 3, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i; fin_cases i
    · exact hp1.1
    · exact hp2.1
    · exact hp3.1
  have hpos := evalPoly_pos_of_bern (u3PLoPoly cN) u hcert hu
  have heval : evalPoly (u3PLoPoly cN) u =
      (250000 : ℝ) * 25 * (10000 : ℝ) ^ 2 *
        p3dParam ((cN : ℝ) / 10000) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01)
          ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
    unfold u3PLoPoly p3dParam
    simp only [evalPoly_sub, evalPoly_mul, evalPoly_upsXP, evalPoly_deltaX4P,
      evalPoly_add, evalPoly_const, evalPoly_var]
    have hu0 : u 0 = (25 * y1 - 50) / 13 := rfl
    have hu1 : u 1 = (25 * y2 - 50) / 13 := rfl
    have hu2 : u 2 = (25 * y3 - 50) / 13 := rfl
    rw [hu0, hu1, hu2]
    push_cast
    unfold upsX deltaX4
    ring
  rw [heval] at hpos
  have hsc : (0 : ℝ) < (250000 : ℝ) * 25 * (10000 : ℝ) ^ 2 := by positivity
  exact (mul_pos_iff_of_pos_left hsc).mp hpos

private theorem u3_PHi_of_bern {cN : ℤ}
    (hcert : allPos (polyToUB (pTrim (u3PHiPoly cN))) = true)
    {y1 y2 y3 : ℝ} (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52)
    (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52) (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) :
    0 < p3dParam ((cN : ℝ) / 10000) (affU y2 y3 * affU y2 y3) ((3.01 : ℝ) * 3.01)
          ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
  have hp1 := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := y1)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hp2 := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := y2)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hp3 := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := y3)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  let u : Fin 3 → ℝ := ![(25 * y1 - 50) / 13, (25 * y2 - 50) / 13, (25 * y3 - 50) / 13]
  have hu : ∀ i : Fin 3, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i; fin_cases i
    · exact hp1.1
    · exact hp2.1
    · exact hp3.1
  have hpos := evalPoly_pos_of_bern (u3PHiPoly cN) u hcert hu
  have heval : evalPoly (u3PHiPoly cN) u =
      (250000 : ℝ) * 25 * (6250000 : ℝ) ^ 2 *
        p3dParam ((cN : ℝ) / 10000) (affU y2 y3 * affU y2 y3) ((3.01 : ℝ) * 3.01)
          ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
    unfold u3PHiPoly p3dParam affU
    simp only [evalPoly_sub, evalPoly_mul, evalPoly_upsXP, evalPoly_deltaX4P,
      evalPoly_add, evalPoly_const, evalPoly_var]
    have hu0 : u 0 = (25 * y1 - 50) / 13 := rfl
    have hu1 : u 1 = (25 * y2 - 50) / 13 := rfl
    have hu2 : u 2 = (25 * y3 - 50) / 13 := rfl
    rw [hu0, hu1, hu2]
    push_cast
    unfold upsX deltaX4
    ring
  rw [heval] at hpos
  have hsc : (0 : ℝ) < (250000 : ℝ) * 25 * (6250000 : ℝ) ^ 2 := by positivity
  exact (mul_pos_iff_of_pos_left hsc).mp hpos

private theorem u3_dP_of_bern {cN : ℤ}
    (hcert : allPos (polyToUB (pTrim (u3DPdx5Poly cN))) = true)
    {y1 y2 y3 : ℝ} (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52)
    (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52) (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) :
    let cLy := (cN : ℝ) / 10000
    let r2 := 1 + cLy * (y2 - 2)
    let r3 := 1 + cLy * (y3 - 2)
    0 < 2 * r3 * y3 * (y2 * y2) + r2 * y2 * ((3.01 : ℝ) * 3.01 - y2 * y2 - y3 * y3) := by
  have hp1 := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := y1)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hp2 := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := y2)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  have hp3 := unit_param_bounds (a := 50) (w := 13) (D := 25) (y := y3)
    (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
  let u : Fin 3 → ℝ := ![(25 * y1 - 50) / 13, (25 * y2 - 50) / 13, (25 * y3 - 50) / 13]
  have hu : ∀ i : Fin 3, 0 ≤ u i ∧ u i ≤ 1 := by
    intro i; fin_cases i
    · exact hp1.1
    · exact hp2.1
    · exact hp3.1
  have hpos := evalPoly_pos_of_bern (u3DPdx5Poly cN) u hcert hu
  have heval : evalPoly (u3DPdx5Poly cN) u =
      (250000 : ℝ) * 25 * 10000 *
        (2 * (1 + ((cN : ℝ) / 10000) * (y3 - 2)) * y3 * (y2 * y2) +
          (1 + ((cN : ℝ) / 10000) * (y2 - 2)) * y2 * ((3.01 : ℝ) * 3.01 - y2 * y2 - y3 * y3)) := by
    unfold u3DPdx5Poly
    simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_var]
    have hu1 : u 1 = (25 * y2 - 50) / 13 := rfl
    have hu2 : u 2 = (25 * y3 - 50) / 13 := rfl
    rw [hu1, hu2]
    push_cast
    ring
  rw [heval] at hpos
  have hsc : (0 : ℝ) < (250000 : ℝ) * 25 * 10000 := by positivity
  exact (mul_pos_iff_of_pos_left hsc).mp hpos

/-- Interpolated `P_lo > 0` for any `cLy ∈ [3374/10000, 3375/10000]`. -/
theorem p3dParam_lo_pos {cLy y1 y2 y3 : ℝ}
    (hc1 : (3374 / 10000 : ℝ) ≤ cLy) (hc2 : cLy ≤ (3375 / 10000 : ℝ))
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) :
    0 < p3dParam cLy ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
  have hlo := u3_PLo_of_bern cert_U3_PLo_3374 h1 h1h h2 h2h h3 h3h
  have hhi := u3_PLo_of_bern cert_U3_PLo_3375 h1 h1h h2 h2h h3 h3h
  have hlin : (1 / 10000 : ℝ) *
      p3dParam cLy ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 =
      ((3375 / 10000 : ℝ) - cLy) *
        p3dParam (3374 / 10000) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 +
      (cLy - (3374 / 10000 : ℝ)) *
        p3dParam (3375 / 10000) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
    unfold p3dParam; ring
  push_cast at hlo hhi
  have h1' : 0 ≤ ((3375 / 10000 : ℝ) - cLy) *
      p3dParam (3374 / 10000) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 :=
    mul_nonneg (by linarith) hlo.le
  have h2' : 0 ≤ (cLy - (3374 / 10000 : ℝ)) *
      p3dParam (3375 / 10000) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 :=
    mul_nonneg (by linarith) hhi.le
  rcases eq_or_lt_of_le hc1 with rfl | hgt
  · linarith
  · have : 0 < (cLy - (3374 / 10000 : ℝ)) *
      p3dParam (3375 / 10000) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 :=
      mul_pos (by linarith) hhi
    linarith

/-- Interpolated `P_hi > 0` for any `cLy ∈ [3374/10000, 3375/10000]`. -/
theorem p3dParam_hi_pos {cLy y1 y2 y3 : ℝ}
    (hc1 : (3374 / 10000 : ℝ) ≤ cLy) (hc2 : cLy ≤ (3375 / 10000 : ℝ))
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) :
    0 < p3dParam cLy (affU y2 y3 * affU y2 y3) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
  have hlo := u3_PHi_of_bern cert_U3_PHi_3374 h1 h1h h2 h2h h3 h3h
  have hhi := u3_PHi_of_bern cert_U3_PHi_3375 h1 h1h h2 h2h h3 h3h
  have hlin : (1 / 10000 : ℝ) *
      p3dParam cLy (affU y2 y3 * affU y2 y3) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 =
      ((3375 / 10000 : ℝ) - cLy) *
        p3dParam (3374 / 10000) (affU y2 y3 * affU y2 y3) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 +
      (cLy - (3374 / 10000 : ℝ)) *
        p3dParam (3375 / 10000) (affU y2 y3 * affU y2 y3) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 := by
    unfold p3dParam; ring
  push_cast at hlo hhi
  have h1' : 0 ≤ ((3375 / 10000 : ℝ) - cLy) *
      p3dParam (3374 / 10000) (affU y2 y3 * affU y2 y3) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 :=
    mul_nonneg (by linarith) hlo.le
  rcases eq_or_lt_of_le hc1 with rfl | hgt
  · linarith
  · have : 0 < (cLy - (3374 / 10000 : ℝ)) *
      p3dParam (3375 / 10000) (affU y2 y3 * affU y2 y3) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) y1 y2 y3 :=
      mul_pos (by linarith) hhi
    linarith

/-- Interpolated `dP/dx5 > 0` for any `cLy ∈ [3374/10000, 3375/10000]`. -/
theorem p3dParam_dPdx5_pos {cLy y2 y3 : ℝ}
    (hc1 : (3374 / 10000 : ℝ) ≤ cLy) (hc2 : cLy ≤ (3375 / 10000 : ℝ))
    (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52) (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52) :
    0 < 2 * (1 + cLy * (y3 - 2)) * y3 * (y2 * y2) +
        (1 + cLy * (y2 - 2)) * y2 * ((3.01 : ℝ) * 3.01 - y2 * y2 - y3 * y3) := by
  have hlo := u3_dP_of_bern cert_U3_dP_3374 (y1 := 2) (by norm_num) (by norm_num) h2 h2h h3 h3h
  have hhi := u3_dP_of_bern cert_U3_dP_3375 (y1 := 2) (by norm_num) (by norm_num) h2 h2h h3 h3h
  dsimp only at hlo hhi
  push_cast at hlo hhi
  have hlin : (1 / 10000 : ℝ) *
      (2 * (1 + cLy * (y3 - 2)) * y3 * (y2 * y2) +
       (1 + cLy * (y2 - 2)) * y2 * ((3.01 : ℝ) * 3.01 - y2 * y2 - y3 * y3)) =
      ((3375 / 10000 : ℝ) - cLy) *
        (2 * (1 + (3374 / 10000 : ℝ) * (y3 - 2)) * y3 * (y2 * y2) +
         (1 + (3374 / 10000 : ℝ) * (y2 - 2)) * y2 * ((3.01 : ℝ) * 3.01 - y2 * y2 - y3 * y3)) +
      (cLy - (3374 / 10000 : ℝ)) *
        (2 * (1 + (3375 / 10000 : ℝ) * (y3 - 2)) * y3 * (y2 * y2) +
         (1 + (3375 / 10000 : ℝ) * (y2 - 2)) * y2 * ((3.01 : ℝ) * 3.01 - y2 * y2 - y3 * y3)) := by
    ring
  have h1' : 0 ≤ ((3375 / 10000 : ℝ) - cLy) *
      (2 * (1 + (3374 / 10000 : ℝ) * (y3 - 2)) * y3 * (y2 * y2) +
       (1 + (3374 / 10000 : ℝ) * (y2 - 2)) * y2 * ((3.01 : ℝ) * 3.01 - y2 * y2 - y3 * y3)) :=
    mul_nonneg (by linarith) hlo.le
  rcases eq_or_lt_of_le hc1 with rfl | hgt
  · linarith
  · have : 0 < (cLy - (3374 / 10000 : ℝ)) *
      (2 * (1 + (3375 / 10000 : ℝ) * (y3 - 2)) * y3 * (y2 * y2) +
       (1 + (3375 / 10000 : ℝ) * (y2 - 2)) * y2 * ((3.01 : ℝ) * 3.01 - y2 * y2 - y3 * y3)) :=
      mul_pos (by linarith) hhi
    linarith

end Kepler.Nli.Has140
