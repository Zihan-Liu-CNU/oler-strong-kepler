/-
Kepler.Text.TaylorSecond.NLI6.BernP1.GroupALP — lane `bernpoly-p1-poly-w1`.

Kernel-reflected Bernstein closure of all 4 open `POLY-ONLY` LP NLI debts:
1. `lpIneqStatement_094` (`5584033259`, 6-var, 1 leaf)
2. `lpIneqStatement_118` (`6170936724`, 5-var, 1 leaf — unblocks `hLP YapexGuardCore`)
3. `lpIneqStatement_121` (`8673686234 a`, 6-var via AM-GM/secant x-reduction, 10 leaves — unblocks `hLP YapexGuardCore`)
4. `lpIneqStatement_106` (`4092227918`, 6-var conic disjunction, 2 leaves)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.BernPoly.Subbox
public import Kepler.LP.StaticBridge.LpIneqProps

@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.Engines.BernPoly.GroupALP

open Kepler.Text
open Kepler.Assembly
open Kepler.Nli.Engines.BernPoly
open Kepler.Nli.Engines.BernPoly.Subbox

private theorem deltaX_scale (c x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX (c * x1) (c * x2) (c * x3) (c * x4) (c * x5) (c * x6) =
      c ^ 3 * deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

private theorem lin_eval_aux {n : ℕ} (lo w : ℤ) (i : Fin n) (t : Fin n → ℝ) (c v : ℝ)
    (ht : t i = (c * v - (lo : ℝ)) / (w : ℝ)) (hw : (w : ℝ) ≠ 0) :
    evalPoly (pLin lo w i) t = c * v := by
  rw [evalPoly_pLin, ht]
  field_simp [hw]
  ring

private theorem secant_2_207 {y : ℝ} (hl : 2 ≤ y) (hh : y ≤ 2.07) :
    (2 : ℝ) + (y * y - 4) / (407 / 100) ≤ y := by nlinarith

private theorem amgm_29 (y : ℝ) :
    y ≤ (y * y + (29 / 10 : ℝ) ^ 2) / (58 / 10) := by nlinarith [sq_nonneg (y - 29 / 10)]

private theorem sq_bounds {y a b : ℝ} (ha : 0 ≤ a) (hl : a ≤ y) (hh : y ≤ b) :
    a * a ≤ y * y ∧ y * y ≤ b * b := ⟨by nlinarith, by nlinarith⟩

/-! ## 1. `lpIneqStatement_094` (`5584033259`, 1 leaf) -/

private def p094 : Poly 6 :=
  let x1 := pLin 250000 146900 0
  let x2 := pLin 62500 32981 1
  let x3 := pLin 62500 32981 2
  let x4 := pLin 140625 256275 3
  let x5 := pLin 62500 32981 4
  let x6 := pLin 62500 32981 5
  pNeg (pDeltaX x1 x2 x3 x4 x5 x6)

private theorem p094_bern_pos : allPos (polyToUB (pTrim p094)) = true := by
  decide

theorem lpIneqStatement_094_proved : lpIneqStatement_094 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  by_cases hy1 : y1 < 4
  · exact Or.inl hy1
  · right
    have h0v : h0 = (1.26 : ℝ) := rfl
    have hy1_ge : (4 : ℝ) ≤ y1 := le_of_not_gt hy1
    have hy1_le : y1 ≤ (5.04 : ℝ) := by linarith [h1.2, h0v]
    have hy4_le : y4 ≤ (5.04 : ℝ) := by linarith [h4.2, h0v]
    have hx1 : (16 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ 25.4016 := by
      have ⟨a, b⟩ := sq_bounds (by norm_num) hy1_ge hy1_le
      exact ⟨by linarith, by linarith⟩
    have hx2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 6.110784 := by
      have ⟨a, b⟩ := sq_bounds (by norm_num) h2.1 h2.2
      exact ⟨by linarith, by linarith⟩
    have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 6.110784 := by
      have ⟨a, b⟩ := sq_bounds (by norm_num) h3.1 h3.2
      exact ⟨by linarith, by linarith⟩
    have hx4 : (9 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 25.4016 := by
      have ⟨a, b⟩ := sq_bounds (by norm_num) h4.1 hy4_le
      exact ⟨by linarith, by linarith⟩
    have hx5 : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 6.110784 := by
      have ⟨a, b⟩ := sq_bounds (by norm_num) h5.1 h5.2
      exact ⟨by linarith, by linarith⟩
    have hx6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 6.110784 := by
      have ⟨a, b⟩ := sq_bounds (by norm_num) h6.1 h6.2
      exact ⟨by linarith, by linarith⟩
    let t : Fin 6 → ℝ :=
      ![(15625 * (y1 * y1) - 250000) / 146900,
        (15625 * (y2 * y2) - 62500) / 32981,
        (15625 * (y3 * y3) - 62500) / 32981,
        (15625 * (y4 * y4) - 140625) / 256275,
        (15625 * (y5 * y5) - 62500) / 32981,
        (15625 * (y6 * y6) - 62500) / 32981]
    have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
      intro i
      fin_cases i <;> dsimp [t] <;> constructor <;>
        linarith [hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2, hx4.1, hx4.2, hx5.1, hx5.2, hx6.1, hx6.2]
    have hpos := evalPoly_pos_of_bern p094 t p094_bern_pos ht
    have he0 : evalPoly (pLin (n := 6) 250000 146900 0) t = 15625 * (y1 * y1) :=
      lin_eval_aux 250000 146900 0 t 15625 (y1 * y1) rfl (by norm_num)
    have he1 : evalPoly (pLin (n := 6) 62500 32981 1) t = 15625 * (y2 * y2) :=
      lin_eval_aux 62500 32981 1 t 15625 (y2 * y2) rfl (by norm_num)
    have he2 : evalPoly (pLin (n := 6) 62500 32981 2) t = 15625 * (y3 * y3) :=
      lin_eval_aux 62500 32981 2 t 15625 (y3 * y3) rfl (by norm_num)
    have he3 : evalPoly (pLin (n := 6) 140625 256275 3) t = 15625 * (y4 * y4) :=
      lin_eval_aux 140625 256275 3 t 15625 (y4 * y4) rfl (by norm_num)
    have he4 : evalPoly (pLin (n := 6) 62500 32981 4) t = 15625 * (y5 * y5) :=
      lin_eval_aux 62500 32981 4 t 15625 (y5 * y5) rfl (by norm_num)
    have he5 : evalPoly (pLin (n := 6) 62500 32981 5) t = 15625 * (y6 * y6) :=
      lin_eval_aux 62500 32981 5 t 15625 (y6 * y6) rfl (by norm_num)
    have heval : evalPoly p094 t = -(15625 : ℝ) ^ 3 * deltaY y1 y2 y3 y4 y5 y6 := by
      unfold p094; dsimp only
      rw [evalPoly_neg, evalPoly_pDeltaX, he0, he1, he2, he3, he4, he5, deltaX_scale]
      unfold deltaY; ring
    rw [heval] at hpos
    linarith

/-! ## 2. `lpIneqStatement_118` (`6170936724`, 1 leaf) -/

private def p118 : Poly 5 :=
  let x1 := pConst 5625
  let x2 := pLin 2500 1469 0
  let x3 := pLin 2500 1469 1
  let x4 := pLin 5000 10876 2
  let x5 := pLin 2500 1469 3
  let x6 := pLin 2500 1469 4
  pNeg (pDeltaX1 x1 x2 x3 x4 x5 x6)

private theorem p118_bern_pos : allPos (polyToUB (pTrim p118)) = true := by
  decide

theorem lpIneqStatement_118_proved : lpIneqStatement_118 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h0v : h0 = (1.26 : ℝ) := rfl
  have hy1eq : y1 = 3 := le_antisymm h1.2 h1.1
  have hy4_le : y4 ≤ (5.04 : ℝ) := by linarith [h4.2, h0v]
  have hs8nn : (0 : ℝ) ≤ sqrt8 := Real.sqrt_nonneg 8
  have hs8sq : sqrt8 * sqrt8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hy4nn : (0 : ℝ) ≤ y4 := le_trans hs8nn h4.1
  have hx4 : (8 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 25.4016 :=
    ⟨by nlinarith [h4.1, hs8nn, hs8sq], by nlinarith⟩
  have hx2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 6.3504 := ⟨by nlinarith [h2.1], by nlinarith [h2.1, h2.2]⟩
  have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 6.3504 := ⟨by nlinarith [h3.1], by nlinarith [h3.1, h3.2]⟩
  have hx5 : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 6.3504 := ⟨by nlinarith [h5.1], by nlinarith [h5.1, h5.2]⟩
  have hx6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 6.3504 := ⟨by nlinarith [h6.1], by nlinarith [h6.1, h6.2]⟩
  let t : Fin 5 → ℝ :=
    ![(625 * (y2 * y2) - 2500) / 1469,
      (625 * (y3 * y3) - 2500) / 1469,
      (625 * (y4 * y4) - 5000) / 10876,
      (625 * (y5 * y5) - 2500) / 1469,
      (625 * (y6 * y6) - 2500) / 1469]
  have ht : ∀ i : Fin 5, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [hx2.1, hx2.2, hx3.1, hx3.2, hx4.1, hx4.2, hx5.1, hx5.2, hx6.1, hx6.2]
  have hpos := evalPoly_pos_of_bern p118 t p118_bern_pos ht
  have heval : evalPoly p118 t = -(625 : ℝ) ^ 2 * yOfX deltaX1 y1 y2 y3 y4 y5 y6 := by
    subst hy1eq
    simp only [p118, evalPoly_neg, evalPoly_pDeltaX1, evalPoly_const, evalPoly_pLin, t, yOfX, deltaX1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    ring
  rw [heval] at hpos
  linarith

/-! ## 3. `lpIneqStatement_121` (`8673686234 a`, 10 leaves via x-space reduction) -/

private def p121 : Poly 6 :=
  let x1 := pLin 80000 10000 0
  let x2 := pLin 40000 2849 1
  let x3 := pLin 40000 2849 2
  let x4 := pLin 80000 174016 3
  let x5 := pLin 40000 2849 4
  let x6 := pLin 40000 2849 5
  let s2356 := pSub (pAdd x2 (pAdd x3 (pAdd x5 x6))) (pConst 160000)
  let s14 := pAdd x1 (pAdd x4 (pConst 168200))
  let linPart := pSub (pAdd (pMul (pConst 23200) s2356) (pConst (94424 * 77881)))
    (pMul (pConst 22385) s14)
  pSub (pMul (pConst 1000000000000) linPart) (pMul (pConst 3635324) (pDeltaX x1 x2 x3 x4 x5 x6))

private def tree121 : BernTree 6 :=
  .split 3 (.split 3 (.split 3 (.split 3 (.split 3
    (.split 0 (.split 3 (.split 0 (.leaf [(0, 1)]) (.leaf [(0, 1)]))
                        (.split 0 (.leaf [(0, 1)]) (.leaf [(0, 1)])))
              (.leaf [(0, 1)]))
    (.leaf [(0, 1)])) (.leaf [(0, 1)])) (.leaf [(0, 1)])) (.leaf [(0, 1)])) (.leaf [(0, 1)])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem p121_tree_ok :
    checkTree ([p121].map (fun p => polyToUB (pTrim p))) tree121 = true := by
  decide

theorem lpIneqStatement_121_proved : lpIneqStatement_121 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h0v : h0 = (1.26 : ℝ) := rfl
  have hy4_le : y4 ≤ (5.04 : ℝ) := by linarith [h4.2, h0v]
  have hs8nn : (0 : ℝ) ≤ sqrt8 := Real.sqrt_nonneg 8
  have hs8sq : sqrt8 * sqrt8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hs8lo : (7071 : ℝ) / 2500 ≤ sqrt8 := by
    nlinarith [hs8nn, hs8sq, show ((7071 : ℝ) / 2500) * ((7071 : ℝ) / 2500) ≤ 8 by norm_num]
  have hx1 : (8 : ℝ) ≤ y1 * y1 ∧ y1 * y1 ≤ 9 := by
    have ⟨a, b⟩ := sq_bounds hs8nn h1.1 h1.2
    exact ⟨by linarith [hs8sq], by linarith⟩
  have hx2 : (4 : ℝ) ≤ y2 * y2 ∧ y2 * y2 ≤ 4.2849 := by
    have ⟨a, b⟩ := sq_bounds (by norm_num) h2.1 h2.2
    exact ⟨by linarith, by linarith⟩
  have hx3 : (4 : ℝ) ≤ y3 * y3 ∧ y3 * y3 ≤ 4.2849 := by
    have ⟨a, b⟩ := sq_bounds (by norm_num) h3.1 h3.2
    exact ⟨by linarith, by linarith⟩
  have hx4 : (8 : ℝ) ≤ y4 * y4 ∧ y4 * y4 ≤ 25.4016 := by
    have ⟨a, b⟩ := sq_bounds hs8nn h4.1 hy4_le
    exact ⟨by linarith [hs8sq], by linarith⟩
  have hx5 : (4 : ℝ) ≤ y5 * y5 ∧ y5 * y5 ≤ 4.2849 := by
    have ⟨a, b⟩ := sq_bounds (by norm_num) h5.1 h5.2
    exact ⟨by linarith, by linarith⟩
  have hx6 : (4 : ℝ) ≤ y6 * y6 ∧ y6 * y6 ≤ 4.2849 := by
    have ⟨a, b⟩ := sq_bounds (by norm_num) h6.1 h6.2
    exact ⟨by linarith, by linarith⟩
  have hy2l := secant_2_207 h2.1 h2.2
  have hy3l := secant_2_207 h3.1 h3.2
  have hy5l := secant_2_207 h5.1 h5.2
  have hy6l := secant_2_207 h6.1 h6.2
  have hy1u := amgm_29 y1
  have hy4u := amgm_29 y4
  let t : Fin 6 → ℝ :=
    ![(10000 * (y1 * y1) - 80000) / 10000,
      (10000 * (y2 * y2) - 40000) / 2849,
      (10000 * (y3 * y3) - 40000) / 2849,
      (10000 * (y4 * y4) - 80000) / 174016,
      (10000 * (y5 * y5) - 40000) / 2849,
      (10000 * (y6 * y6) - 40000) / 2849]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2, hx4.1, hx4.2, hx5.1, hx5.2, hx6.1, hx6.2]
  obtain ⟨p, hp, hpos⟩ := checkTree_sound [p121] tree121 p121_tree_ok t ht
  simp only [List.mem_singleton] at hp
  subst hp
  have he0 : evalPoly (pLin (n := 6) 80000 10000 0) t = 10000 * (y1 * y1) :=
    lin_eval_aux 80000 10000 0 t 10000 (y1 * y1) rfl (by norm_num)
  have he1 : evalPoly (pLin (n := 6) 40000 2849 1) t = 10000 * (y2 * y2) :=
    lin_eval_aux 40000 2849 1 t 10000 (y2 * y2) rfl (by norm_num)
  have he2 : evalPoly (pLin (n := 6) 40000 2849 2) t = 10000 * (y3 * y3) :=
    lin_eval_aux 40000 2849 2 t 10000 (y3 * y3) rfl (by norm_num)
  have he3 : evalPoly (pLin (n := 6) 80000 174016 3) t = 10000 * (y4 * y4) :=
    lin_eval_aux 80000 174016 3 t 10000 (y4 * y4) rfl (by norm_num)
  have he4 : evalPoly (pLin (n := 6) 40000 2849 4) t = 10000 * (y5 * y5) :=
    lin_eval_aux 40000 2849 4 t 10000 (y5 * y5) rfl (by norm_num)
  have he5 : evalPoly (pLin (n := 6) 40000 2849 5) t = 10000 * (y6 * y6) :=
    lin_eval_aux 40000 2849 5 t 10000 (y6 * y6) rfl (by norm_num)
  have heval : evalPoly p121 t = (944240000 : ℝ) * (10 : ℝ) ^ 12 *
      (((2 + (y2 * y2 - 4) / (407 / 100)) + (2 + (y3 * y3 - 4) / (407 / 100)) +
        (2 + (y5 * y5 - 4) / (407 / 100)) + (2 + (y6 * y6 - 4) / (407 / 100)) - 7.99) -
        0.00385 * deltaY y1 y2 y3 y4 y5 y6 -
        2.75 * ((((y1 * y1 + (29 / 10 : ℝ) ^ 2) / (58 / 10)) +
          ((y4 * y4 + (29 / 10 : ℝ) ^ 2) / (58 / 10))) / 2 - 7071 / 2500)) := by
    unfold p121; dsimp only
    rw [evalPoly_sub, evalPoly_mul, evalPoly_const, evalPoly_sub, evalPoly_add,
      evalPoly_mul, evalPoly_const, evalPoly_sub, evalPoly_add, evalPoly_add, evalPoly_add,
      evalPoly_const, evalPoly_const, evalPoly_mul, evalPoly_const, evalPoly_add, evalPoly_add,
      evalPoly_const, evalPoly_mul, evalPoly_const, evalPoly_pDeltaX,
      he0, he1, he2, he3, he4, he5, deltaX_scale]
    unfold deltaY; push_cast; ring
  rw [heval] at hpos
  linarith

/-! ## 4. `lpIneqStatement_106` (`4092227918`, 2 leaves conic disjunction) -/

private def p106_d4 : Poly 6 :=
  pDeltaX4 (pLin 4 3 0) (pLin 4 3 1) (pLin 4 3 2) (pLin 4 3 3) (pLin 8 20 4) (pLin 4 3 5)

private def p106_d : Poly 6 :=
  pDeltaX (pLin 4 3 0) (pLin 4 3 1) (pLin 4 3 2) (pLin 4 3 3) (pLin 8 20 4) (pLin 4 3 5)

private def tree106 : BernTree 6 :=
  .split 4 (.leaf [(0, 19), (1, 1)]) (.leaf [(0, 1)])

private theorem p106_tree_ok :
    checkTree ([p106_d4, p106_d].map (fun p => polyToUB (pTrim p))) tree106 = true := by
  decide

theorem lpIneqStatement_106_proved : lpIneqStatement_106 := by
  intro x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6
  let t : Fin 6 → ℝ :=
    ![(x1 - 4) / 3, (x2 - 4) / 3, (x3 - 4) / 3, (x4 - 4) / 3, (x5 - 8) / 20, (x6 - 4) / 3]
  have ht : ∀ i : Fin 6, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    fin_cases i <;> dsimp [t] <;> constructor <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  obtain ⟨p, hp, hpos⟩ := checkTree_sound [p106_d4, p106_d] tree106 p106_tree_ok t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · left
    have heval : evalPoly p106_d4 t = deltaX4 x1 x2 x3 x4 x5 x6 := by
      simp only [p106_d4, evalPoly_pDeltaX4, evalPoly_pLin, t, deltaX4]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    rw [heval] at hpos
    unfold delta4SquaredX
    positivity
  · right
    have heval : evalPoly p106_d t = deltaX x1 x2 x3 x4 x5 x6 := by
      simp only [p106_d, evalPoly_pDeltaX, evalPoly_pLin, t, deltaX]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    rw [heval] at hpos
    exact hpos

end Kepler.Nli.Engines.BernPoly.GroupALP
