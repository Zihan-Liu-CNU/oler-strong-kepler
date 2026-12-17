/-
Kepler.Nli.T11Direct.K2DerivAlign — lane `t11-direct-20-close-w1` (2026-12-10).

Alignment bridge for `K2DerivDag.mk9563dDerivDag5D` connecting zero-Mathlib 5D
`checkTree` proofs directly to `TaumSlotKit`'s exact `∂taum/∂y5` derivative formula.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.K2Align
public import Kepler.Nli.Certs.T11Direct.K2DerivDag
public import Kepler.Nli.Certs.Kc.TaumMonoBridge

@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.T11Direct.K2DerivAlign

open Kepler.Text (deltaX num1 rho xrr rhoICD_t11 h0 const1 sol0)
open Kepler.Nli.T11Direct.K2Core
open Kepler.Nli.T11Direct.K2Align
open Kepler.Nli.T11Direct.K2DerivDag
open Kepler.Nli.T11Direct.PadeMatan (rhoICD_eq_cLy)

theorem xrr_eq_four_div (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    4 * (c * c - (a - b) * (a - b)) * (a * b)⁻¹ = xrr a b c := by
  unfold xrr
  field_simp [ha, hb]
  ring

theorem FoldC_pushXrr {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (ia ib ic : Nat) (a b c : ℝ)
    (hia : ia < prev.length) (hib : ib < prev.length) (hic : ic < prev.length)
    (ha : idxGetC prev ia = some a) (hb : idxGetC prev ib = some b) (hc : idxGetC prev ic = some (c * c))
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushXrr prev.length ia ib ic) prev = some out ∧
      out.length = prev.length + 8 ∧
      idxGetC out (prev.length + 7) = some (xrr a b c) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  have hc4 : cqrToR ⟨4, 0⟩ = (4 : ℝ) := by norm_num [cqrToR]
  unfold pushXrr
  simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
    [FoldC, evalPt, nSub, nMul, nCst, nInv, idxGetC_cons_lt, idxGetC_cons_self', ha, hb, hc, hc4]
  refine ⟨_, rfl, by simp, ?_, ?_⟩
  · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]
    congr 1; exact xrr_eq_four_div a b c ha0 hb0
  · intro k hk
    simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]

theorem rhoICD_eq_rho (y : ℝ) : rhoICD_t11 y = rho y := by
  rw [rhoICD_eq_cLy]
  unfold rho
  have h52 : (2 : ℝ) * h0 - 2 = (52 : ℝ) / 100 := by
    norm_num [h0]
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hc1 : const1 = sol0 / Real.pi := by
    have hm := Kepler.Nli.Kc.pi_mul_const1
    field_simp [hpi]; linarith
  rw [h52, hc1]; ring

theorem eval_mk9563dDerivDag5D (twoM : CQR) (upper : Bool) (sq : SqHint)
    (y1 y2 y3 y5 y6 : ℝ) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0) :
    let u4 := xrr y2 y3 3
    let u5 := xrr y1 y3 y5
    let u6 := xrr y1 y2 y6
    let sD := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) 9 (y5*y5) (y6*y6))
    let lhs := cqrToR twoM * (u5 * (16 - u5)) * sD
    let rhs := num1 (rho y2) (rho y3) (rho y1) u5 u6 u4 * (y2 * y5)
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3, y5, y6] : Fin 5 → ℝ)) (mk9563dDerivDag5D twoM upper sq) [] =
        some ((if upper then lhs - rhs else rhs - lhs) :: rs) := by
  let x : Fin 5 → ℝ := ![y1, y2, y3, y5, y6]
  have h9 : cqrToR ⟨9, 0⟩ = (9 : ℝ) := by norm_num [cqrToR]
  let a0 : List ℝ := [y6*y6, y5*y5, 9, y3*y3, y2*y2, y1*y1, y6, y5, y3, y2, y1]
  have hf0 : FoldC (evalPt x)
      [nVar 0, nVar 1, nVar 2, nVar 3, nVar 4,
       nMul 0 0, nMul 1 1, nMul 2 2, nCst ⟨9, 0⟩, nMul 3 3, nMul 4 4] [] = some a0 := by
    simp [FoldC, evalPt, nVar, nCst, nMul, idxGetC, nthOptC, x, a0, h9]
  obtain ⟨a1, hf1, hl1, gD, fr1⟩ := FoldC_pushDelta x a0 5 6 7 8 9 10 _ _ _ _ _ _
    (by simp [a0]) (by simp [a0]) (by simp [a0]) (by simp [a0]) (by simp [a0]) (by simp [a0])
    rfl rfl rfl rfl rfl rfl
  have hL1 : a1.length = 46 := by simp [a0] at hl1; exact hl1
  have gD45 : idxGetC a1 45 = some (deltaX (y1*y1) (y2*y2) (y3*y3) 9 (y5*y5) (y6*y6)) := by
    simpa [a0] using gD
  let sD := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) 9 (y5*y5) (y6*y6))
  let a2 := sD :: a1
  have hf2 : FoldC (evalPt x) [nSqrt 45 sq.s0 sq.s1 sq.s2 sq.s3] a1 = some a2 := by
    simp [FoldC, evalPt, nSqrt, gD45, a2, sD]
  have hL2 : a2.length = 47 := by simp [a2, hL1]
  have fr2 : ∀ k < 46, idxGetC a2 k = idxGetC a1 k := fun k hk => idxGetC_cons_lt _ _ (by omega)
  have h3sq : (3 : ℝ) * 3 = 9 := by norm_num
  have g0_2 : idxGetC a2 0 = some y1 := by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl
  have g1_2 : idxGetC a2 1 = some y2 := by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl
  have g2_2 : idxGetC a2 2 = some y3 := by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl
  have g3_2 : idxGetC a2 3 = some y5 := by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl
  have g8_2 : idxGetC a2 8 = some ((3 : ℝ) * 3) := by rw [h3sq, fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl
  have g9_2 : idxGetC a2 9 = some (y5 * y5) := by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl
  have g10_2 : idxGetC a2 10 = some (y6 * y6) := by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl
  have g46_2 : idxGetC a2 46 = some sD := idxGetC_cons_self' _ _ (by omega)
  obtain ⟨a3, hf3, hl3, gu4, fr3⟩ := FoldC_pushXrr x a2 1 2 8 y2 y3 3
    (by omega) (by omega) (by omega) g1_2 g2_2 g8_2 hy2 hy3
  obtain ⟨a4, hf4, hl4, gu5, fr4⟩ := FoldC_pushXrr x a3 0 2 9 y1 y3 y5
    (by omega) (by omega) (by omega)
    (by rw [fr3 _ (by omega)]; exact g0_2) (by rw [fr3 _ (by omega)]; exact g2_2)
    (by rw [fr3 _ (by omega)]; exact g9_2) hy1 hy3
  obtain ⟨a5, hf5, hl5, gu6, fr5⟩ := FoldC_pushXrr x a4 0 1 10 y1 y2 y6
    (by omega) (by omega) (by omega)
    (by rw [fr4 _ (by omega), fr3 _ (by omega)]; exact g0_2)
    (by rw [fr4 _ (by omega), fr3 _ (by omega)]; exact g1_2)
    (by rw [fr4 _ (by omega), fr3 _ (by omega)]; exact g10_2) hy1 hy2
  obtain ⟨a6, hf6, hl6, gr1, fr6⟩ := FoldC_pushRho x a5 0 y1 (by omega)
    (by rw [fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega)]; exact g0_2)
  obtain ⟨a7, hf7, hl7, gr2, fr7⟩ := FoldC_pushRho x a6 1 y2 (by omega)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega)]; exact g1_2)
  obtain ⟨a8, hf8, hl8, gr3, fr8⟩ := FoldC_pushRho x a7 2 y3 (by omega)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega)]; exact g2_2)
  have hL8 : a8.length = 89 := by omega
  have m1 : idxGetC a8 1 = some y2 := by
    rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega)]; exact g1_2
  have m3 : idxGetC a8 3 = some y5 := by
    rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega)]; exact g3_2
  have m46 : idxGetC a8 46 = some sD := by
    rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega)]; exact g46_2
  have m54 : idxGetC a8 54 = some (xrr y2 y3 3) := by
    rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; simpa [hL2] using gu4
  have m62 : idxGetC a8 62 = some (xrr y1 y3 y5) := by
    rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega)]; simpa [hl3, hL2] using gu5
  have m70 : idxGetC a8 70 = some (xrr y1 y2 y6) := by
    rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega)]; simpa [hl4, hl3, hL2] using gu6
  have m76 : idxGetC a8 76 = some (rho y1) := by
    rw [fr8 _ (by omega), fr7 _ (by omega), ← rhoICD_eq_rho]; simpa [hl5, hl4, hl3, hL2] using gr1
  have m82 : idxGetC a8 82 = some (rho y2) := by
    rw [fr8 _ (by omega), ← rhoICD_eq_rho]; simpa [hl6, hl5, hl4, hl3, hL2] using gr2
  have m88 : idxGetC a8 88 = some (rho y3) := by
    rw [← rhoICD_eq_rho]; simpa [hl7, hl6, hl5, hl4, hl3, hL2] using gr3
  have hc4 : cqrToR ⟨4, 0⟩ = (4 : ℝ) := by norm_num [cqrToR]
  have hc8 : cqrToR ⟨8, 0⟩ = (8 : ℝ) := by norm_num [cqrToR]
  have hc16 : cqrToR ⟨16, 0⟩ = (16 : ℝ) := by norm_num [cqrToR]
  unfold mk9563dDerivDag5D; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0]
  rw [FoldC_append_of _ (congrArg (fun o => pushDelta o 5 6 7 8 9 10) (show (11 : Nat) = a0.length by rfl)) hf1]
  rw [FoldC_append _ _ _ _ _ hf2]
  rw [FoldC_append_of _ (congrArg (fun o => pushXrr o 1 2 8) (show (47 : Nat) = a2.length by omega)) hf3]
  rw [FoldC_append_of _ (congrArg (fun o => pushXrr o 0 2 9) (show (55 : Nat) = a3.length by omega)) hf4]
  rw [FoldC_append_of _ (congrArg (fun o => pushXrr o 0 1 10) (show (63 : Nat) = a4.length by omega)) hf5]
  rw [FoldC_append_of _ (congrArg (fun o => pushRho o 0) (show (71 : Nat) = a5.length by omega)) hf6]
  rw [FoldC_append_of _ (congrArg (fun o => pushRho o 1) (show (77 : Nat) = a6.length by omega)) hf7]
  rw [FoldC_append_of _ (congrArg (fun o => pushRho o 2) (show (83 : Nat) = a7.length by omega)) hf8]
  cases upper with
  | true =>
    simp (discharger := first | omega | (simp only [List.length_cons, hL8]; omega)) only
      [↓reduceIte, FoldC, evalPt, nCst, nSub, nMul, nAdd, idxGetC_cons_lt, idxGetC_cons_self',
       m1, m3, m46, m54, m62, m70, m76, m82, m88, hc4, hc8, hc16]
    refine ⟨_, congrArg some (congrArg (· :: _) ?_)⟩
    unfold num1; ring
  | false =>
    simp (discharger := first | omega | (simp only [List.length_cons, hL8]; omega)) only
      [Bool.false_eq_true, ↓reduceIte, FoldC, evalPt, nCst, nSub, nMul, nAdd, idxGetC_cons_lt, idxGetC_cons_self',
       m1, m3, m46, m54, m62, m70, m76, m82, m88, hc4, hc8, hc16]
    refine ⟨_, congrArg some (congrArg (· :: _) ?_)⟩
    unfold num1; ring

end Kepler.Nli.T11Direct.K2DerivAlign
