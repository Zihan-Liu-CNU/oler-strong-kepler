/-
Kepler.Text.TaylorSecond.NLI6.Has1Family.Has1Bridge782S3 — lane
`t11-782-close-bern-w1` (2026-12-10).

Compact 7-leaf kernel-reflected Bernstein proof of `mainEstimate_7823243247`:
  ∀ x1..x6 ∈ [4, 6.3504]^3 × [9, 15.328]^3,
    0 < deltaX x1 x2 x3 x4 x5 x6 ∨ eulerAX_t11 x1 x2 x3 x4 x5 x6 < 0.

Key mathematical reductions:
1. S3 tandem pair symmetry reduces to the canonical wedge `x4 ≤ x5 ≤ x6`.
2. Positive linear combination `comboF c y1 y2 y3 x4 x5 x6 :=
     deltaX (y1^2) (y2^2) (y3^2) x4 x5 x6 + c * (-2 * eulerAX_t11 (y1^2) (y2^2) (y3^2) x4 x5 x6)`
   with `c ≥ 0`: `0 < comboF c` implies the disjunction even across the
   `deltaX = 0` / `eulerAX_t11 = 0` transition hypersurface.
3. Because `deltaX` is concave in each of `x4, x5, x6` (quadratic coefficients
   `-y1^2, -y2^2, -y3^2 ≤ 0`) and `-2 * eulerAX_t11` is linear in `x4, x5, x6`,
   `comboF c` is coordinate-wise concave in `(x4, x5, x6)`. Hence positivity on
   a 6D box follows from positivity at the 8 `(x4, x5, x6)` corners.
4. At each corner `(x4, x5, x6) = (n4/Dx, n5/Dx, n6/Dx)`, multiplying by
   `Dy^4 * Dx^3 > 0` yields an exact 3-variable integer polynomial `comboPoly3`
   on `[0, 1]^3`, certified strictly positive by `BernPoly.evalPoly_pos_of_bern`
   via a single kernel `by decide`.
5. Splitting `x4 ≤ x5 ≤ x6` at `59/5` (`11.8`) yields just 7 leaves total:
   LLL (1), LLH (2), LHH (2), HHH (2).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.BernPoly.Core
public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Local.Scs.MainEstimate

public import Kepler.Text.Local.Scs.AppendixConcl


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Kepler.Nli.Slim.T11_7823243247S3

open Kepler.Text
open Kepler.Nli.Engines.BernPoly

/-! ## 1. Positive linear combination `comboF` and disjunction bridge -/

/-- Weighted combination `deltaX(y^2, x) + c * (-2 * eulerAX_t11(y^2, x))`. -/
def comboF (c : ℝ) (y1 y2 y3 x4 x5 x6 : ℝ) : ℝ :=
  deltaX (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 +
    c * (y1 * (x4 - y2 * y2 - y3 * y3) + y2 * (x5 - y1 * y1 - y3 * y3) +
         y3 * (x6 - y1 * y1 - y2 * y2) - 2 * y1 * y2 * y3)

theorem disj_of_comboF_pos {c y1 y2 y3 x4 x5 x6 : ℝ}
    (hc : 0 ≤ c) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hy3 : 0 ≤ y3)
    (hpos : 0 < comboF c y1 y2 y3 x4 x5 x6) :
    0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 ∨
      eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 < 0 := by
  by_cases hd : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6
  · exact Or.inl hd
  · right
    have hea : eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 =
        y1 * y2 * y3 + y1 * (y2 * y2 + y3 * y3 - x4) / 2 +
        y2 * (y1 * y1 + y3 * y3 - x5) / 2 + y3 * (y1 * y1 + y2 * y2 - x6) / 2 := by
      unfold eulerAX_t11
      rw [Real.sqrt_mul_self hy1, Real.sqrt_mul_self hy2, Real.sqrt_mul_self hy3]
    unfold comboF at hpos
    have hd' : deltaX (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 ≤ 0 := le_of_not_gt hd
    by_contra hge
    have hge' : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) x4 x5 x6 := le_of_not_gt hge
    rw [hea] at hge'
    have hneg2 : y1 * (x4 - y2 * y2 - y3 * y3) + y2 * (x5 - y1 * y1 - y3 * y3) +
        y3 * (x6 - y1 * y1 - y2 * y2) - 2 * y1 * y2 * y3 ≤ 0 := by linarith
    nlinarith

/-! ## 2. Coordinate-wise concavity of `comboF` in `(x4, x5, x6)` -/

private theorem comboF_interp4 (c y1 y2 y3 x5 x6 m u v : ℝ) :
    comboF c y1 y2 y3 (m * u + (1 - m) * v) x5 x6 =
      m * comboF c y1 y2 y3 u x5 x6 + (1 - m) * comboF c y1 y2 y3 v x5 x6 +
        (y1 * y1) * m * (1 - m) * (u - v) * (u - v) := by
  unfold comboF deltaX
  ring

private theorem comboF_interp5 (c y1 y2 y3 x4 x6 m u v : ℝ) :
    comboF c y1 y2 y3 x4 (m * u + (1 - m) * v) x6 =
      m * comboF c y1 y2 y3 x4 u x6 + (1 - m) * comboF c y1 y2 y3 x4 v x6 +
        (y2 * y2) * m * (1 - m) * (u - v) * (u - v) := by
  unfold comboF deltaX
  ring

private theorem comboF_interp6 (c y1 y2 y3 x4 x5 m u v : ℝ) :
    comboF c y1 y2 y3 x4 x5 (m * u + (1 - m) * v) =
      m * comboF c y1 y2 y3 x4 x5 u + (1 - m) * comboF c y1 y2 y3 x4 x5 v +
        (y3 * y3) * m * (1 - m) * (u - v) * (u - v) := by
  unfold comboF deltaX
  ring

private theorem seg_pos_of_conc {f : ℝ → ℝ} {a u v t : ℝ}
    (ha : 0 ≤ a)
    (hinterp : ∀ m, f (m * u + (1 - m) * v) =
      m * f u + (1 - m) * f v + a * m * (1 - m) * (u - v) * (u - v))
    (hut : u ≤ t) (htv : t ≤ v) (hfu : 0 < f u) (hfv : 0 < f v) :
    0 < f t := by
  rcases eq_or_lt_of_le hut with rfl | hult
  · exact hfu
  · have hvu : 0 < v - u := by linarith
    set m := (v - t) / (v - u) with hmdef
    have hm0 : 0 ≤ m := div_nonneg (by linarith) hvu.le
    have hm1 : 0 ≤ 1 - m := by
      have h1 : 1 - m = (t - u) / (v - u) := by
        rw [hmdef]; field_simp; ring
      rw [h1]
      exact div_nonneg (by linarith) hvu.le
    have ht : t = m * u + (1 - m) * v := by
      rw [hmdef]; field_simp; ring
    rw [ht, hinterp m]
    have hrem : 0 ≤ a * m * (1 - m) * (u - v) * (u - v) := by
      have hsq : 0 ≤ (u - v) * (u - v) := mul_self_nonneg (u - v)
      have h1 : 0 ≤ a * m * (1 - m) := mul_nonneg (mul_nonneg ha hm0) hm1
      nlinarith
    have hlin : 0 < m * f u + (1 - m) * f v := by
      by_cases hm : m = 0
      · rw [hm]; linarith
      · have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm)
        nlinarith
    linarith

private theorem comboF_pos_of_corners3 {c y1 y2 y3 l4 h4 l5 h5 l6 h6 x4 x5 x6 : ℝ}
    (h4l : l4 ≤ x4) (h4h : x4 ≤ h4)
    (h5l : l5 ≤ x5) (h5h : x5 ≤ h5)
    (h6l : l6 ≤ x6) (h6h : x6 ≤ h6)
    (c000 : 0 < comboF c y1 y2 y3 l4 l5 l6)
    (c001 : 0 < comboF c y1 y2 y3 l4 l5 h6)
    (c010 : 0 < comboF c y1 y2 y3 l4 h5 l6)
    (c011 : 0 < comboF c y1 y2 y3 l4 h5 h6)
    (c100 : 0 < comboF c y1 y2 y3 h4 l5 l6)
    (c101 : 0 < comboF c y1 y2 y3 h4 l5 h6)
    (c110 : 0 < comboF c y1 y2 y3 h4 h5 l6)
    (c111 : 0 < comboF c y1 y2 y3 h4 h5 h6) :
    0 < comboF c y1 y2 y3 x4 x5 x6 := by
  have s6 : ∀ a b, 0 < comboF c y1 y2 y3 a b l6 → 0 < comboF c y1 y2 y3 a b h6 →
      0 < comboF c y1 y2 y3 a b x6 := fun a b hu hv =>
    seg_pos_of_conc (f := fun z => comboF c y1 y2 y3 a b z) (mul_self_nonneg y3)
      (fun m => comboF_interp6 c y1 y2 y3 a b m l6 h6) h6l h6h hu hv
  have p00 := s6 l4 l5 c000 c001
  have p01 := s6 l4 h5 c010 c011
  have p10 := s6 h4 l5 c100 c101
  have p11 := s6 h4 h5 c110 c111
  have s5 : ∀ a, 0 < comboF c y1 y2 y3 a l5 x6 → 0 < comboF c y1 y2 y3 a h5 x6 →
      0 < comboF c y1 y2 y3 a x5 x6 := fun a hu hv =>
    seg_pos_of_conc (f := fun z => comboF c y1 y2 y3 a z x6) (mul_self_nonneg y2)
      (fun m => comboF_interp5 c y1 y2 y3 a x6 m l5 h5) h5l h5h hu hv
  have q0 := s5 l4 p00 p01
  have q1 := s5 h4 p10 p11
  exact seg_pos_of_conc (f := fun z => comboF c y1 y2 y3 z x5 x6) (mul_self_nonneg y1)
    (fun m => comboF_interp4 c y1 y2 y3 x5 x6 m l4 h4) h4l h4h q0 q1

/-! ## 3. Exact scaled integer 3D Bernstein certificate via `BernPoly` -/

/-- Exact integer polynomial on `[0, 1]^3` equal to
`(Dy^4 * Dx^3) * comboF c ((a1 + w1*t0)/Dy) ((a2 + w2*t1)/Dy) ((a3 + w3*t2)/Dy) (n4/Dx) (n5/Dx) (n6/Dx)`. -/
def comboPoly3 (a1 w1 a2 w2 a3 w3 Dy n4 n5 n6 Dx c : ℤ) : Poly 3 :=
  let Y1 : Poly 3 := pAdd (pConst a1) (pMul (pConst w1) (pVar 0))
  let Y2 : Poly 3 := pAdd (pConst a2) (pMul (pConst w2) (pVar 1))
  let Y3 : Poly 3 := pAdd (pConst a3) (pMul (pConst w3) (pVar 2))
  let X1 := pMul Y1 Y1
  let X2 := pMul Y2 Y2
  let X3 := pMul Y3 Y3
  let D2 := Dy * Dy
  let Dx2 := Dx * Dx
  let Dx3 := Dx2 * Dx
  let s1 := pAdd (pMul (pConst Dx2) (pAdd (pSub X2 X1) X3))
                 (pConst (D2 * Dx * (-n4 + n5 + n6)))
  let s2 := pAdd (pMul (pConst Dx2) (pAdd (pSub X1 X2) X3))
                 (pConst (D2 * Dx * (n4 - n5 + n6)))
  let s3 := pAdd (pMul (pConst Dx2) (pAdd (pAdd X1 X2) (pNeg X3)))
                 (pConst (D2 * Dx * (n4 + n5 - n6)))
  let t1 := pMul (pMul (pConst n4) X1) s1
  let t2 := pMul (pMul (pConst n5) X2) s2
  let t3 := pMul (pMul (pConst n6) X3) s3
  let t4 := pMul (pConst (-Dx2))
              (pAdd (pMul (pConst n4) (pMul X2 X3))
                (pAdd (pMul (pConst n5) (pMul X1 X3))
                      (pMul (pConst n6) (pMul X1 X2))))
  let t5 := pConst (-D2 * D2 * n4 * n5 * n6)
  let dxP := pAdd (pAdd (pAdd t1 t2) (pAdd t3 t4)) t5
  let e1 := pMul Y1 (pSub (pConst (n4 * Dy * D2 * Dx2)) (pMul (pConst (Dy * Dx3)) (pAdd X2 X3)))
  let e2 := pMul Y2 (pSub (pConst (n5 * Dy * D2 * Dx2)) (pMul (pConst (Dy * Dx3)) (pAdd X1 X3)))
  let e3 := pMul Y3 (pSub (pConst (n6 * Dy * D2 * Dx2)) (pMul (pConst (Dy * Dx3)) (pAdd X1 X2)))
  let e4 := pMul (pConst (-2 * Dy * Dx3)) (pMul (pMul Y1 Y2) Y3)
  let eaP := pAdd (pAdd e1 e2) (pAdd e3 e4)
  pAdd dxP (pMul (pConst c) eaP)

theorem evalPoly_comboPoly3 (a1 w1 a2 w2 a3 w3 Dy n4 n5 n6 Dx c : ℤ)
    (hDy : (Dy : ℝ) ≠ 0) (hDx : (Dx : ℝ) ≠ 0) (t : Fin 3 → ℝ) :
    evalPoly (comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4 n5 n6 Dx c) t =
      ((Dy : ℝ) ^ 4 * (Dx : ℝ) ^ 3) *
        comboF (c : ℝ)
          (((a1 : ℝ) + (w1 : ℝ) * t 0) / (Dy : ℝ))
          (((a2 : ℝ) + (w2 : ℝ) * t 1) / (Dy : ℝ))
          (((a3 : ℝ) + (w3 : ℝ) * t 2) / (Dy : ℝ))
          ((n4 : ℝ) / (Dx : ℝ)) ((n5 : ℝ) / (Dx : ℝ)) ((n6 : ℝ) / (Dx : ℝ)) := by
  unfold comboPoly3 comboF deltaX
  simp only [evalPoly_add, evalPoly_sub, evalPoly_neg, evalPoly_mul, evalPoly_const, evalPoly_var]
  push_cast
  field_simp [hDy, hDx]
  ring

/-- Check all 8 `(x4, x5, x6)` corners of a 6D box via 3D integer Bernstein positivity. -/
def checkBox782 (a1 w1 a2 w2 a3 w3 Dy n4l n4h n5l n5h n6l n6h Dx c : ℤ) : Bool :=
  allPos (polyToUB (pTrim (comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4l n5l n6l Dx c))) &&
  allPos (polyToUB (pTrim (comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4l n5l n6h Dx c))) &&
  allPos (polyToUB (pTrim (comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4l n5h n6l Dx c))) &&
  allPos (polyToUB (pTrim (comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4l n5h n6h Dx c))) &&
  allPos (polyToUB (pTrim (comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4h n5l n6l Dx c))) &&
  allPos (polyToUB (pTrim (comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4h n5l n6h Dx c))) &&
  allPos (polyToUB (pTrim (comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4h n5h n6l Dx c))) &&
  allPos (polyToUB (pTrim (comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4h n5h n6h Dx c)))

private theorem comboF_corner_of_bern {a1 w1 a2 w2 a3 w3 Dy n4 n5 n6 Dx c : ℤ}
    {t : Fin 3 → ℝ}
    (hDy : (0 : ℝ) < (Dy : ℝ)) (hDx : (0 : ℝ) < (Dx : ℝ))
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
    (hcert : allPos (polyToUB (pTrim (comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4 n5 n6 Dx c))) = true) :
    0 < comboF (c : ℝ)
      (((a1 : ℝ) + (w1 : ℝ) * t 0) / (Dy : ℝ))
      (((a2 : ℝ) + (w2 : ℝ) * t 1) / (Dy : ℝ))
      (((a3 : ℝ) + (w3 : ℝ) * t 2) / (Dy : ℝ))
      ((n4 : ℝ) / (Dx : ℝ)) ((n5 : ℝ) / (Dx : ℝ)) ((n6 : ℝ) / (Dx : ℝ)) := by
  have hpos := evalPoly_pos_of_bern (comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4 n5 n6 Dx c) t hcert ht
  rw [evalPoly_comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4 n5 n6 Dx c (ne_of_gt hDy) (ne_of_gt hDx) t] at hpos
  have hscale : (0 : ℝ) < (Dy : ℝ) ^ 4 * (Dx : ℝ) ^ 3 := by positivity
  exact (mul_pos_iff_of_pos_left hscale).mp hpos

theorem comboBox_pos {a1 w1 a2 w2 a3 w3 Dy n4l n4h n5l n5h n6l n6h Dx c : ℤ}
    (hDy : (0 : ℝ) < (Dy : ℝ)) (hDx : (0 : ℝ) < (Dx : ℝ))
    (hw1 : (0 : ℝ) < (w1 : ℝ)) (hw2 : (0 : ℝ) < (w2 : ℝ)) (hw3 : (0 : ℝ) < (w3 : ℝ))
    (hcert : checkBox782 a1 w1 a2 w2 a3 w3 Dy n4l n4h n5l n5h n6l n6h Dx c = true)
    {y1 y2 y3 x4 x5 x6 : ℝ}
    (hy1l : (a1 : ℝ) / (Dy : ℝ) ≤ y1) (hy1h : y1 ≤ ((a1 : ℝ) + (w1 : ℝ)) / (Dy : ℝ))
    (hy2l : (a2 : ℝ) / (Dy : ℝ) ≤ y2) (hy2h : y2 ≤ ((a2 : ℝ) + (w2 : ℝ)) / (Dy : ℝ))
    (hy3l : (a3 : ℝ) / (Dy : ℝ) ≤ y3) (hy3h : y3 ≤ ((a3 : ℝ) + (w3 : ℝ)) / (Dy : ℝ))
    (hx4l : (n4l : ℝ) / (Dx : ℝ) ≤ x4) (hx4h : x4 ≤ (n4h : ℝ) / (Dx : ℝ))
    (hx5l : (n5l : ℝ) / (Dx : ℝ) ≤ x5) (hx5h : x5 ≤ (n5h : ℝ) / (Dx : ℝ))
    (hx6l : (n6l : ℝ) / (Dx : ℝ) ≤ x6) (hx6h : x6 ≤ (n6h : ℝ) / (Dx : ℝ)) :
    0 < comboF (c : ℝ) y1 y2 y3 x4 x5 x6 := by
  simp only [checkBox782, Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨c000, c001⟩, c010⟩, c011⟩, c100⟩, c101⟩, c110⟩, c111⟩
  let t : Fin 3 → ℝ :=
    ![((Dy : ℝ) * y1 - (a1 : ℝ)) / (w1 : ℝ),
      ((Dy : ℝ) * y2 - (a2 : ℝ)) / (w2 : ℝ),
      ((Dy : ℝ) * y3 - (a3 : ℝ)) / (w3 : ℝ)]
  have h1a : (a1 : ℝ) ≤ (Dy : ℝ) * y1 := by
    have := (div_le_iff₀ hDy).mp hy1l; linarith
  have h1b : (Dy : ℝ) * y1 ≤ (a1 : ℝ) + (w1 : ℝ) := by
    have := (le_div_iff₀ hDy).mp hy1h; linarith
  have h2a : (a2 : ℝ) ≤ (Dy : ℝ) * y2 := by
    have := (div_le_iff₀ hDy).mp hy2l; linarith
  have h2b : (Dy : ℝ) * y2 ≤ (a2 : ℝ) + (w2 : ℝ) := by
    have := (le_div_iff₀ hDy).mp hy2h; linarith
  have h3a : (a3 : ℝ) ≤ (Dy : ℝ) * y3 := by
    have := (div_le_iff₀ hDy).mp hy3l; linarith
  have h3b : (Dy : ℝ) * y3 ≤ (a3 : ℝ) + (w3 : ℝ) := by
    have := (le_div_iff₀ hDy).mp hy3h; linarith
  have ht : ∀ i : Fin 3, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    fin_cases i
    · refine ⟨div_nonneg (by linarith) hw1.le, (div_le_one hw1).mpr (by linarith)⟩
    · refine ⟨div_nonneg (by linarith) hw2.le, (div_le_one hw2).mpr (by linarith)⟩
    · refine ⟨div_nonneg (by linarith) hw3.le, (div_le_one hw3).mpr (by linarith)⟩
  have ey1 : (((a1 : ℝ) + (w1 : ℝ) * t 0) / (Dy : ℝ)) = y1 := by
    have ht0 : t 0 = ((Dy : ℝ) * y1 - (a1 : ℝ)) / (w1 : ℝ) := rfl
    rw [ht0]
    have hDy' := ne_of_gt hDy; have hw1' := ne_of_gt hw1
    field_simp [hDy', hw1']; ring
  have ey2 : (((a2 : ℝ) + (w2 : ℝ) * t 1) / (Dy : ℝ)) = y2 := by
    have ht1 : t 1 = ((Dy : ℝ) * y2 - (a2 : ℝ)) / (w2 : ℝ) := rfl
    rw [ht1]
    have hDy' := ne_of_gt hDy; have hw2' := ne_of_gt hw2
    field_simp [hDy', hw2']; ring
  have ey3 : (((a3 : ℝ) + (w3 : ℝ) * t 2) / (Dy : ℝ)) = y3 := by
    have ht2 : t 2 = ((Dy : ℝ) * y3 - (a3 : ℝ)) / (w3 : ℝ) := rfl
    rw [ht2]
    have hDy' := ne_of_gt hDy; have hw3' := ne_of_gt hw3
    field_simp [hDy', hw3']; ring
  have hcorner : ∀ n4 n5 n6,
      allPos (polyToUB (pTrim (comboPoly3 a1 w1 a2 w2 a3 w3 Dy n4 n5 n6 Dx c))) = true →
      0 < comboF (c : ℝ) y1 y2 y3 ((n4 : ℝ) / (Dx : ℝ)) ((n5 : ℝ) / (Dx : ℝ)) ((n6 : ℝ) / (Dx : ℝ)) := by
    intro n4 n5 n6 hc'
    have h := comboF_corner_of_bern hDy hDx ht hc'
    rwa [ey1, ey2, ey3] at h
  exact comboF_pos_of_corners3 hx4l hx4h hx5l hx5h hx6l hx6h
    (hcorner n4l n5l n6l c000) (hcorner n4l n5l n6h c001)
    (hcorner n4l n5h n6l c010) (hcorner n4l n5h n6h c011)
    (hcorner n4h n5l n6l c100) (hcorner n4h n5l n6h c101)
    (hcorner n4h n5h n6l c110) (hcorner n4h n5h n6h c111)

/-! ## 4. The 7 certified leaves covering `x4 ≤ x5 ≤ x6` -/

theorem cert_LLL : checkBox782 50 13 50 13 50 13 25 45 59 45 59 45 59 5 0 = true := by
  decide

theorem cert_LLH_a : checkBox782 50 13 50 13 50 8 25 1125 1475 1125 1475 1475 1916 125 14 = true := by
  decide

theorem cert_LLH_b : checkBox782 50 13 50 13 58 5 25 1125 1475 1125 1475 1475 1916 125 5 = true := by
  decide

theorem cert_LHH_a : checkBox782 50 13 50 13 50 13 25 1125 1300 1475 1916 1475 1916 125 18 = true := by
  decide

theorem cert_LHH_b : checkBox782 50 13 50 13 50 13 25 1300 1475 1475 1916 1475 1916 125 21 = true := by
  decide

theorem cert_HHH_a : checkBox782 50 13 50 13 50 13 25 1475 1625 1475 1916 1475 1916 125 24 = true := by
  decide

theorem cert_HHH_b : checkBox782 50 13 50 13 50 13 25 1625 1916 1475 1916 1475 1916 125 28 = true := by
  decide

/-! ## 5. Negative controls (kernel rejects unsplit/corrupted boxes) -/

/-- NC1: Full unsplit root box `[2, 2.52]^3 × [9, 15.328]^3` with `c = 0` is rejected. -/
theorem nc_root_c0 : checkBox782 50 13 50 13 50 13 25 1125 1916 1125 1916 1125 1916 125 0 = false := by
  decide

/-- NC2: Full unsplit root box `[2, 2.52]^3 × [9, 15.328]^3` with `c = 15` is rejected. -/
theorem nc_root_c15 : checkBox782 50 13 50 13 50 13 25 1125 1916 1125 1916 1125 1916 125 15 = false := by
  decide

/-- NC3: Corrupted leaf (`HHH_b` with wrong weight `c = 0`) is rejected. -/
theorem nc_corrupted_leaf : checkBox782 50 13 50 13 50 13 25 1625 1916 1475 1916 1475 1916 125 0 = false := by
  decide

/-! ## 6. Canonical wedge theorem (`x4 ≤ x5 ≤ x6`) and S3 lift -/

private theorem mainEstimate_7823243247_ordered (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1 : (4 : ℝ) ≤ x1) (h2 : x1 ≤ (6.3504 : ℝ))
    (h3 : (4 : ℝ) ≤ x2) (h4 : x2 ≤ (6.3504 : ℝ))
    (h5 : (4 : ℝ) ≤ x3) (h6 : x3 ≤ (6.3504 : ℝ))
    (h7 : (9.0 : ℝ) ≤ x4) (h8 : x4 ≤ (15.328 : ℝ))
    (h9 : (9.0 : ℝ) ≤ x5) (h10 : x5 ≤ (15.328 : ℝ))
    (h11 : (9.0 : ℝ) ≤ x6) (h12 : x6 ≤ (15.328 : ℝ))
    (h45 : x4 ≤ x5) (h56 : x5 ≤ x6) :
    (0 : ℝ) < deltaX x1 x2 x3 x4 x5 x6 ∨ eulerAX_t11 x1 x2 x3 x4 x5 x6 < (0 : ℝ) := by
  set y1 := Real.sqrt x1
  set y2 := Real.sqrt x2
  set y3 := Real.sqrt x3
  have hx1nn : (0 : ℝ) ≤ x1 := by linarith
  have hx2nn : (0 : ℝ) ≤ x2 := by linarith
  have hx3nn : (0 : ℝ) ≤ x3 := by linarith
  have hy1nn : (0 : ℝ) ≤ y1 := Real.sqrt_nonneg x1
  have hy2nn : (0 : ℝ) ≤ y2 := Real.sqrt_nonneg x2
  have hy3nn : (0 : ℝ) ≤ y3 := Real.sqrt_nonneg x3
  have hsq1 : y1 * y1 = x1 := Real.mul_self_sqrt hx1nn
  have hsq2 : y2 * y2 = x2 := Real.mul_self_sqrt hx2nn
  have hsq3 : y3 * y3 = x3 := Real.mul_self_sqrt hx3nn
  have hy1l : (50 : ℝ) / 25 ≤ y1 := by
    have h := Real.sqrt_le_sqrt (show (2 : ℝ) * 2 ≤ x1 by linarith)
    rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)] at h; linarith
  have hy1h : y1 ≤ ((50 : ℝ) + 13) / 25 := by
    have h := Real.sqrt_le_sqrt (show x1 ≤ (2.52 : ℝ) * 2.52 by norm_num; linarith)
    rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2.52)] at h; linarith
  have hy2l : (50 : ℝ) / 25 ≤ y2 := by
    have h := Real.sqrt_le_sqrt (show (2 : ℝ) * 2 ≤ x2 by linarith)
    rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)] at h; linarith
  have hy2h : y2 ≤ ((50 : ℝ) + 13) / 25 := by
    have h := Real.sqrt_le_sqrt (show x2 ≤ (2.52 : ℝ) * 2.52 by norm_num; linarith)
    rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2.52)] at h; linarith
  have hy3l : (50 : ℝ) / 25 ≤ y3 := by
    have h := Real.sqrt_le_sqrt (show (2 : ℝ) * 2 ≤ x3 by linarith)
    rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)] at h; linarith
  have hy3h : y3 ≤ ((50 : ℝ) + 13) / 25 := by
    have h := Real.sqrt_le_sqrt (show x3 ≤ (2.52 : ℝ) * 2.52 by norm_num; linarith)
    rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2.52)] at h; linarith
  rw [← hsq1, ← hsq2, ← hsq3]
  rcases le_total x6 (59 / 5 : ℝ) with hx6L | hx6H
  · -- Leaf 1: LLL (x4, x5, x6 ∈ [9, 59/5])
    refine disj_of_comboF_pos (c := ((0 : ℤ) : ℝ)) (by norm_num) hy1nn hy2nn hy3nn ?_
    exact comboBox_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      cert_LLL hy1l hy1h hy2l hy2h hy3l hy3h
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith) (by norm_num; linarith)
  · rcases le_total x5 (59 / 5 : ℝ) with hx5L | hx5H
    · -- LLH (x4, x5 ∈ [9, 59/5], x6 ∈ [59/5, 1916/125])
      rcases le_total y3 (58 / 25 : ℝ) with hy3a | hy3b
      · -- Leaf 2: LLH_a
        refine disj_of_comboF_pos (c := ((14 : ℤ) : ℝ)) (by norm_num) hy1nn hy2nn hy3nn ?_
        exact comboBox_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          cert_LLH_a hy1l hy1h hy2l hy2h hy3l (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
      · -- Leaf 3: LLH_b
        refine disj_of_comboF_pos (c := ((5 : ℤ) : ℝ)) (by norm_num) hy1nn hy2nn hy3nn ?_
        exact comboBox_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          cert_LLH_b hy1l hy1h hy2l hy2h (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith) (by norm_num; linarith)
    · rcases le_total x4 (59 / 5 : ℝ) with hx4L | hx4H
      · -- LHH (x4 ∈ [9, 59/5], x5, x6 ∈ [59/5, 1916/125])
        rcases le_total x4 (52 / 5 : ℝ) with hx4a | hx4b
        · -- Leaf 4: LHH_a
          refine disj_of_comboF_pos (c := ((18 : ℤ) : ℝ)) (by norm_num) hy1nn hy2nn hy3nn ?_
          exact comboBox_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            cert_LHH_a hy1l hy1h hy2l hy2h hy3l hy3h
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
        · -- Leaf 5: LHH_b
          refine disj_of_comboF_pos (c := ((21 : ℤ) : ℝ)) (by norm_num) hy1nn hy2nn hy3nn ?_
          exact comboBox_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            cert_LHH_b hy1l hy1h hy2l hy2h hy3l hy3h
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
      · -- HHH (x4, x5, x6 ∈ [59/5, 1916/125])
        rcases le_total x4 (13 : ℝ) with hx4a | hx4b
        · -- Leaf 6: HHH_a
          refine disj_of_comboF_pos (c := ((24 : ℤ) : ℝ)) (by norm_num) hy1nn hy2nn hy3nn ?_
          exact comboBox_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            cert_HHH_a hy1l hy1h hy2l hy2h hy3l hy3h
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
        · -- Leaf 7: HHH_b
          refine disj_of_comboF_pos (c := ((28 : ℤ) : ℝ)) (by norm_num) hy1nn hy2nn hy3nn ?_
          exact comboBox_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            cert_HHH_b hy1l hy1h hy2l hy2h hy3l hy3h
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)
            (by norm_num; linarith) (by norm_num; linarith)

private theorem deltaX_sym01' (a b c d e f : ℝ) : deltaX a b c d e f = deltaX b a c e d f := by
  unfold deltaX; ring
private theorem deltaX_sym12' (a b c d e f : ℝ) : deltaX a b c d e f = deltaX a c b d f e := by
  unfold deltaX; ring
private theorem eulerAX_sym01' (a b c d e f : ℝ) : eulerAX_t11 a b c d e f = eulerAX_t11 b a c e d f := by
  unfold eulerAX_t11; ring
private theorem eulerAX_sym12' (a b c d e f : ℝ) : eulerAX_t11 a b c d e f = eulerAX_t11 a c b d f e := by
  unfold eulerAX_t11; ring

private theorem disj_swap01 {x1 x2 x3 x4 x5 x6 : ℝ}
    (h : (0 : ℝ) < deltaX x2 x1 x3 x5 x4 x6 ∨ eulerAX_t11 x2 x1 x3 x5 x4 x6 < 0) :
    (0 : ℝ) < deltaX x1 x2 x3 x4 x5 x6 ∨ eulerAX_t11 x1 x2 x3 x4 x5 x6 < 0 := by
  rw [deltaX_sym01', eulerAX_sym01']; exact h

private theorem disj_swap12 {x1 x2 x3 x4 x5 x6 : ℝ}
    (h : (0 : ℝ) < deltaX x1 x3 x2 x4 x6 x5 ∨ eulerAX_t11 x1 x3 x2 x4 x6 x5 < 0) :
    (0 : ℝ) < deltaX x1 x2 x3 x4 x5 x6 ∨ eulerAX_t11 x1 x2 x3 x4 x5 x6 < 0 := by
  rw [deltaX_sym12', eulerAX_sym12']; exact h

/-- Main closure theorem for debt `nliT11_7823243247` (7 kernel Bernstein leaves + S3 lift). -/
theorem mainEstimate_7823243247S3 : mainEstimate_7823243247 := by
  intro x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rcases le_total x4 x5 with h45 | h54
  · rcases le_total x5 x6 with h56 | h65
    · exact mainEstimate_7823243247_ordered x1 x2 x3 x4 x5 x6
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h45 h56
    · rcases le_total x4 x6 with h46 | h64
      · exact disj_swap12 (mainEstimate_7823243247_ordered x1 x3 x2 x4 x6 x5
          h1 h2 h5 h6 h3 h4 h7 h8 h11 h12 h9 h10 h46 h65)
      · exact disj_swap12 (disj_swap01 (mainEstimate_7823243247_ordered x3 x1 x2 x6 x4 x5
          h5 h6 h1 h2 h3 h4 h11 h12 h7 h8 h9 h10 h64 h45))
  · rcases le_total x4 x6 with h46 | h64
    · exact disj_swap01 (mainEstimate_7823243247_ordered x2 x1 x3 x5 x4 x6
        h3 h4 h1 h2 h5 h6 h9 h10 h7 h8 h11 h12 h54 h46)
    · rcases le_total x5 x6 with h56 | h65
      · exact disj_swap01 (disj_swap12 (mainEstimate_7823243247_ordered x2 x3 x1 x5 x6 x4
          h3 h4 h5 h6 h1 h2 h9 h10 h11 h12 h7 h8 h56 h64))
      · exact disj_swap12 (disj_swap01 (disj_swap12 (mainEstimate_7823243247_ordered x3 x2 x1 x6 x5 x4
          h5 h6 h3 h4 h1 h2 h11 h12 h9 h10 h7 h8 h65 h54)))

end Kepler.Nli.Slim.T11_7823243247S3
