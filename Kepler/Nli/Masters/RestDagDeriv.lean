/-
Kepler.Nli.Masters.RestDagDeriv — All-6-Axis `HasDerivAt` & `ContinuousOn` for `gamma4fgcy / 2`.

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.RestDagSoundExt

@[expose] public section

namespace Kepler.Nli.Masters

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI OxDebtCfg oxGenFCfg
  dihYPerm deltaXY gchi0R gchi1R oxDerivTarget oxDerivAlg1 oxDerivAlg2 oxDerivAlg4 oxDerivCoef
  dXPartY dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2 dXPartY_eq_dX4_3 dXPartY_eq_dX4_4
  dXPartY_eq_dX4_5 oxGenFCfg_hasDerivAt_y1 oxGenFCfg_hasDerivAt_y2 oxGenFCfg_hasDerivAt_y4
  lmfun_continuous vec6)
open Kepler.Nli.Engines.LpCompact (evalLpFunI)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 2400000

/-! ## 4. Exact All-6-Axis `HasDerivAt` & `ContinuousOn` for `gamma4fgcy / 2` -/

theorem dXPartY_comp (k : Nat) (j : Fin 6) (x : Fin 6 → ℝ) :
    dXPartY j.val (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k j).val x := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
    fin_cases j <;> (
      simp only [restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl,
        ← dXPartY_eq_dX4_0, ← dXPartY_eq_dX4_1, ← dXPartY_eq_dX4_2,
        ← dXPartY_eq_dX4_3, ← dXPartY_eq_dX4_4, ← dXPartY_eq_dX4_5]
      try (unfold deltaX4; ring))

/-- Exact `HasDerivAt` of `gamma4fgcy / 2 + cC` along ANY coordinate `axis : Fin 6`,
proved directly from `Y4Mono`'s `oxGenFCfg_hasDerivAt_y1`, `y2`, `y4` + tetrahedral symmetry! -/
theorem gamma4Div2_hasDerivAt (axis : Fin 6) (lmMask : Fin 6 → Bool) (cC : ℝ) (x : Fin 6 → ℝ)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hlm : ∀ i : Fin 6, if lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (hstrict : if lmMask axis then x axis < 2 * h0 else 2 * h0 < x axis) :
    HasDerivAt (fun t => gamma4DivTarget 2 cC (Function.update x axis t))
      (schlafliTarget axis lmMask x / Real.sqrt (deltaXY x)) (x axis) := by
  have hconst_add : ∀ {a : ℝ} {f : ℝ → ℝ} {d : ℝ}, HasDerivAt f d a →
      HasDerivAt (fun t => f t + cC) d a := fun h => by
    simpa using h.add_const cC
  have hcoef : ∀ (lm : Fin 6 → Bool) (y : Fin 6 → ℝ) (k : Fin 6),
      oxDerivCoef (pureHalfCfg lm) k y =
        -(1 / 2 : ℝ) * (if lm k then gchi0R + y k * gchi1R else 4 * mm1 / Real.pi) := by
    intro lm y k
    unfold oxDerivCoef pureHalfCfg
    cases hlk : lm k <;> simp [hlk, qrZero, qrToQ_def, Kepler.Nli.Engines.OxCompact.qrVal, qrToQ_def] <;> ring
  have hdih_sw : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a c b d f e := by
    intro a b c d e f; unfold dihY dihXf
    have ha : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX; ring
    have hb : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX4; ring
    rw [ha, hb]
  have hdx_eq : ∀ (a b c d e f : ℝ),
      deltaX4 a b c d e f = deltaX4 a c b d f e := fun _ _ _ _ _ _ => by unfold deltaX4; ring
  have hups_sym : ∀ (a b c : ℝ), upsX a b c = upsX b a c ∧ upsX a b c = upsX a c b ∧ upsX a b c = upsX c b a :=
    fun _ _ _ => ⟨by unfold upsX; ring, by unfold upsX; ring, by unfold upsX; ring⟩
  -- Helper: pull `HasDerivAt` through a tetrahedral permutation `restDihPerm k` (`p 0 = k` or `p 1 = ...`)!
  have pull_y1 : ∀ (k : Fin 6) (hlmf : lmMask k = false) (hgt : 2 * h0 < x k),
      let p := restDihPerm k.val
      let x' : Fin 6 → ℝ := fun i => x (p i)
      let lm' : Fin 6 → Bool := fun i => lmMask (p i)
      HasDerivAt (fun t => gamma4DivTarget 2 cC (Function.update x k t))
        (oxDerivTarget .d1 (pureHalfCfg lm') x' / Real.sqrt (deltaXY x')) (x k) := by
    intro k hlmf hgt p x' lm'
    have hp0 : p 0 = k := by fin_cases k <;> rfl
    have hD' : deltaXY x' = deltaXY x := by
      fin_cases k <;> (simp only [deltaXY, deltaX, x', p, restDihPerm, vec6, Fin.isValue]; try ring)
    have hderiv := oxGenFCfg_hasDerivAt_y1 (pureHalfCfg lm') x'
      (by simp [pureHalfCfg, lm', hp0, hlmf]) (fun i => hpos (p i)) (by rw [hD']; exact hd)
      (fun i => hlm (p i)) (by simp [x', hp0]; exact hgt)
    rw [show x' 0 = x k from by simp [x', hp0]] at hderiv
    have hfun : (fun t => gamma4DivTarget 2 cC (Function.update x k t)) =
        (fun t => oxGenFCfg (pureHalfCfg lm') (Function.update x' 0 t) + cC) := by
      funext t
      rw [oxGenFCfg_pureHalf]
      unfold gamma4DivTarget
      have hupd : Function.update x' 0 t = fun i => Function.update x k t (p i) := by
        funext i; fin_cases k <;> fin_cases i <;> simp [p, x', restDihPerm, vec6, Function.update]
      rw [hupd, gamma4fgcy_tetPerm k.val (Function.update x k t)]
      push_cast; rfl
    rw [hfun]
    exact hconst_add hderiv
  -- Helper: pull `HasDerivAt` through `oxGenFCfg_hasDerivAt_y2` via ANY rigid tetrahedral perm `p` with `p 1 = axis`!
  have pull_y2_gen : ∀ (p : Fin 6 → Fin 6) (hp1 : p 1 = axis) (hinj : Function.Injective p)
      (hlma : lmMask axis = true) (hlt : x axis < 2 * h0)
      (hgam : ∀ y : Fin 6 → ℝ, gamma4fgcy (y (p 0)) (y (p 1)) (y (p 2)) (y (p 3)) (y (p 4)) (y (p 5)) lmfun =
        gamma4fgcy (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun)
      (hD' : deltaXY (fun i => x (p i)) = deltaXY x),
      HasDerivAt (fun t => gamma4DivTarget 2 cC (Function.update x axis t))
        (oxDerivTarget .d2 (pureHalfCfg (fun i => lmMask (p i))) (fun i => x (p i)) / Real.sqrt (deltaXY x)) (x axis) := by
    intro p hp1 hinj hlma hlt hgam hD'
    let x' : Fin 6 → ℝ := fun i => x (p i)
    let lm' : Fin 6 → Bool := fun i => lmMask (p i)
    have hderiv := oxGenFCfg_hasDerivAt_y2 (pureHalfCfg lm') x'
      (by simp [pureHalfCfg, lm', hp1, hlma]) (fun i => hpos (p i)) (by rw [hD']; exact hd)
      (fun i => hlm (p i)) (by simp [x', hp1]; exact hlt)
    rw [show x' 1 = x axis from by simp [x', hp1], hD'] at hderiv
    have hfun : (fun t => gamma4DivTarget 2 cC (Function.update x axis t)) =
        (fun t => oxGenFCfg (pureHalfCfg lm') (Function.update x' 1 t) + cC) := by
      funext t
      rw [oxGenFCfg_pureHalf]; unfold gamma4DivTarget
      have hupd : Function.update x' 1 t = fun i => Function.update x axis t (p i) := by
        funext i; by_cases hi : i = 1
        · subst hi; simp [hp1, Function.update]
        · have hne : p i ≠ axis := by rw [← hp1]; exact fun h => hi (hinj h)
          simp [hi, hne, x', Function.update]
      rw [hupd, hgam (Function.update x axis t)]
      push_cast; rfl
    rw [hfun]; exact hconst_add hderiv
  have hu1 : upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by unfold upsX; ring
  have hu2 : upsX (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by unfold upsX; ring
  have hu3 : upsX (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) = upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) := by unfold upsX; ring
  have hu4 : upsX (x 4 * x 4) (x 0 * x 0) (x 2 * x 2) = upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) := by unfold upsX; ring
  have hu5 : upsX (x 2 * x 2) (x 1 * x 1) (x 3 * x 3) = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := by unfold upsX; ring
  have hu6 : upsX (x 3 * x 3) (x 2 * x 2) (x 1 * x 1) = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := by unfold upsX; ring
  have hu7 : upsX (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by unfold upsX; ring
  have hu8 : upsX (x 5 * x 5) (x 4 * x 4) (x 3 * x 3) = upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) := by unfold upsX; ring
  have hf0 : ∀ h, (⟨0, h⟩ : Fin 6) = 0 := fun _ => rfl
  have hf1 : ∀ h, (⟨1, h⟩ : Fin 6) = 1 := fun _ => rfl
  have hf2 : ∀ h, (⟨2, h⟩ : Fin 6) = 2 := fun _ => rfl
  have hf3 : ∀ h, (⟨3, h⟩ : Fin 6) = 3 := fun _ => rfl
  have hf4 : ∀ h, (⟨4, h⟩ : Fin 6) = 4 := fun _ => rfl
  have hf5 : ∀ h, (⟨5, h⟩ : Fin 6) = 5 := fun _ => rfl
  have hdx_c : ∀ (k : Nat) (j : Fin 6),
      dXPartY j.val (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k j).val x :=
    fun k j => dXPartY_comp k j x
  have hdx_c0 : ∀ k, dXPartY 0 (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k 0).val x := fun k => hdx_c k 0
  have hdx_c1 : ∀ k, dXPartY 1 (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k 1).val x := fun k => hdx_c k 1
  have hdx_c2 : ∀ k, dXPartY 2 (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k 2).val x := fun k => hdx_c k 2
  have hdx_c3 : ∀ k, dXPartY 3 (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k 3).val x := fun k => hdx_c k 3
  have hdx_c4 : ∀ k, dXPartY 4 (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k 4).val x := fun k => hdx_c k 4
  have hdx_c5 : ∀ k, dXPartY 5 (fun i => x (restDihPerm k i)) = dXPartY (restDihPerm k 5).val x := fun k => hdx_c k 5
  have hdx_comp2 : ∀ (k1 k2 : Nat) (j : Fin 6),
      dXPartY j.val (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY (restDihPerm k1 (restDihPerm k2 j)).val x :=
    fun k1 k2 j => (dXPartY_comp k2 j (fun i => x (restDihPerm k1 i))).trans (dXPartY_comp k1 (restDihPerm k2 j) x)
  have hdx2_0 : ∀ k1 k2, dXPartY 0 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY (restDihPerm k1 (restDihPerm k2 0)).val x := fun k1 k2 => hdx_comp2 k1 k2 0
  have hdx2_1 : ∀ k1 k2, dXPartY 1 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY (restDihPerm k1 (restDihPerm k2 1)).val x := fun k1 k2 => hdx_comp2 k1 k2 1
  have hdx2_2 : ∀ k1 k2, dXPartY 2 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY (restDihPerm k1 (restDihPerm k2 2)).val x := fun k1 k2 => hdx_comp2 k1 k2 2
  have hdx2_3 : ∀ k1 k2, dXPartY 3 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY (restDihPerm k1 (restDihPerm k2 3)).val x := fun k1 k2 => hdx_comp2 k1 k2 3
  have hdx2_4 : ∀ k1 k2, dXPartY 4 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY (restDihPerm k1 (restDihPerm k2 4)).val x := fun k1 k2 => hdx_comp2 k1 k2 4
  have hdx2_5 : ∀ k1 k2, dXPartY 5 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) = dXPartY (restDihPerm k1 (restDihPerm k2 5)).val x := fun k1 k2 => hdx_comp2 k1 k2 5
  -- Now dispatch all 6 × 2 cases cleanly!
  cases hlma : lmMask axis
  · -- lmMask axis = false (use `pull_y1 axis`)
    simp only [hlma, Bool.false_eq_true, ↓reduceIte] at hstrict
    have hd1 := pull_y1 axis hlma hstrict
    have hD' : deltaXY (fun i => x (restDihPerm axis.val i)) = deltaXY x := by
      fin_cases axis <;> (simp only [deltaXY, deltaX, restDihPerm, vec6, Fin.isValue]; try ring)
    refine hd1.congr_deriv ?_
    rw [hD']; congr 1
    fin_cases axis <;> (
      dsimp only at hlma ⊢
      simp only [hf0, hf1, hf2, hf3, hf4, hf5] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg1
      simp only [hcoef, hdx_c0, hdx_c1, hdx_c2, hdx_c3, hdx_c4, hdx_c5]
      simp only [pureHalfCfg, hlma, Bool.false_eq_true, ↓reduceIte, qrZero, qrToQ_def,
        Kepler.Nli.Engines.OxCompact.qrVal, qrToQ_def,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div, zero_mul, add_zero, restDihPerm, vec6, Fin.isValue,
        hf0, hf1, hf2, hf3, hf4, hf5,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl,
        hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
      ring)
  · simp only [hlma, ↓reduceIte] at hstrict
    have hcomp_gam : ∀ (k1 k2 : Nat) (y : Fin 6 → ℝ),
        let p := fun i => restDihPerm k1 (restDihPerm k2 i)
        gamma4fgcy (y (p 0)) (y (p 1)) (y (p 2)) (y (p 3)) (y (p 4)) (y (p 5)) lmfun =
        gamma4fgcy (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun := by
      intro k1 k2 y; dsimp only
      rw [gamma4fgcy_tetPerm k2 (fun i => y (restDihPerm k1 i)), gamma4fgcy_tetPerm k1 y]
    have hdih_c : ∀ (k : Nat), dihYPerm 1 (fun i => x (restDihPerm k i)) = dihYPerm (restDihPerm k 1).val x :=
      fun k => dihYPerm_comp k 1 x
    have hdih_comp2 : ∀ (k1 k2 : Nat),
        dihYPerm 1 (fun i => x (restDihPerm k1 (restDihPerm k2 i))) =
          dihYPerm (restDihPerm k1 (restDihPerm k2 1)).val x := fun k1 k2 => by
      have h1 := dihYPerm_comp k2 1 (fun i => x (restDihPerm k1 i))
      have h2 := dihYPerm_comp k1 (restDihPerm k2 1) x
      exact h1.trans h2
    fin_cases axis
    · -- axis = 0: `p = restDihPerm 2` (`p 1 = 0`)
      have hD' : deltaXY (fun i => x (restDihPerm 2 i)) = deltaXY x := by simp only [deltaXY, deltaX, restDihPerm, vec6, Fin.isValue]; ring
      refine (pull_y2_gen (restDihPerm 2) rfl (by decide) hlma hstrict (gamma4fgcy_tetPerm 2) hD').congr_deriv ?_
      congr 1; dsimp only at hlma ⊢; simp only [hf0, hf1, hf2, hf3, hf4, hf5] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg2
      rw [hdih_c 2, hD']
      simp only [hcoef, hdx_c0, hdx_c1, hdx_c2, hdx_c3, hdx_c4, hdx_c5]
      simp only [pureHalfCfg, hlma, ↓reduceIte, qrZero, qrToQ_def, Kepler.Nli.Engines.OxCompact.qrVal, Int.cast_zero, Nat.cast_zero, zero_add, zero_div, zero_mul, add_zero,
        restDihPerm, vec6, Fin.isValue, hf0, hf1, hf2, hf3, hf4, hf5,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl,
        hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
      ring
    · -- axis = 1: `p = restDihPerm 0` (`p 1 = 1`)
      have hD' : deltaXY (fun i => x (restDihPerm 0 i)) = deltaXY x := by simp only [deltaXY, deltaX, restDihPerm, vec6, Fin.isValue]
      refine (pull_y2_gen (restDihPerm 0) rfl (by decide) hlma hstrict (gamma4fgcy_tetPerm 0) hD').congr_deriv ?_
      congr 1; dsimp only at hlma ⊢; simp only [hf0, hf1, hf2, hf3, hf4, hf5] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg2
      rw [hdih_c 0, hD']
      simp only [hcoef, hdx_c0, hdx_c1, hdx_c2, hdx_c3, hdx_c4, hdx_c5]
      simp only [pureHalfCfg, hlma, ↓reduceIte, qrZero, qrToQ_def, Kepler.Nli.Engines.OxCompact.qrVal, Int.cast_zero, Nat.cast_zero, zero_add, zero_div, zero_mul, add_zero,
        restDihPerm, vec6, Fin.isValue, hf0, hf1, hf2, hf3, hf4, hf5,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl,
        hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
      ring
    · -- axis = 2: `p = restDihPerm 1` (`p 1 = 2`)
      have hD' : deltaXY (fun i => x (restDihPerm 1 i)) = deltaXY x := by simp only [deltaXY, deltaX, restDihPerm, vec6, Fin.isValue]; ring
      refine (pull_y2_gen (restDihPerm 1) rfl (by decide) hlma hstrict (gamma4fgcy_tetPerm 1) hD').congr_deriv ?_
      congr 1; dsimp only at hlma ⊢; simp only [hf0, hf1, hf2, hf3, hf4, hf5] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg2
      rw [hdih_c 1, hD']
      simp only [hcoef, hdx_c0, hdx_c1, hdx_c2, hdx_c3, hdx_c4, hdx_c5]
      simp only [pureHalfCfg, hlma, ↓reduceIte, qrZero, qrToQ_def, Kepler.Nli.Engines.OxCompact.qrVal, Int.cast_zero, Nat.cast_zero, zero_add, zero_div, zero_mul, add_zero,
        restDihPerm, vec6, Fin.isValue, hf0, hf1, hf2, hf3, hf4, hf5,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl,
        hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
      ring
    · -- axis = 3: `p = restDihPerm 3 ∘ restDihPerm 2` (`p 1 = 3`)
      let p : Fin 6 → Fin 6 := fun i => restDihPerm 3 (restDihPerm 2 i)
      have hD' : deltaXY (fun i => x (p i)) = deltaXY x := by simp only [deltaXY, deltaX, p, restDihPerm, vec6, Fin.isValue]; ring
      refine (pull_y2_gen p rfl (by decide) hlma hstrict (hcomp_gam 3 2) hD').congr_deriv ?_
      congr 1; dsimp only at hlma ⊢; simp only [hf0, hf1, hf2, hf3, hf4, hf5] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg2
      rw [hD']; dsimp only [p]; rw [hdih_comp2 3 2]
      simp only [hcoef, hdx2_0, hdx2_1, hdx2_2, hdx2_3, hdx2_4, hdx2_5]
      simp only [pureHalfCfg, hlma, ↓reduceIte, qrZero, qrToQ_def, Kepler.Nli.Engines.OxCompact.qrVal, Int.cast_zero, Nat.cast_zero, zero_add, zero_div, zero_mul, add_zero,
        restDihPerm, vec6, Fin.isValue, hf0, hf1, hf2, hf3, hf4, hf5,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl,
        hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
      ring
    · -- axis = 4: `p = restDihPerm 4 ∘ restDihPerm 2` (`p 1 = 4`)
      let p : Fin 6 → Fin 6 := fun i => restDihPerm 4 (restDihPerm 2 i)
      have hD' : deltaXY (fun i => x (p i)) = deltaXY x := by simp only [deltaXY, deltaX, p, restDihPerm, vec6, Fin.isValue]; ring
      refine (pull_y2_gen p rfl (by decide) hlma hstrict (hcomp_gam 4 2) hD').congr_deriv ?_
      congr 1; dsimp only at hlma ⊢; simp only [hf0, hf1, hf2, hf3, hf4, hf5] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg2
      rw [hD']; dsimp only [p]; rw [hdih_comp2 4 2]
      simp only [hcoef, hdx2_0, hdx2_1, hdx2_2, hdx2_3, hdx2_4, hdx2_5]
      simp only [pureHalfCfg, hlma, ↓reduceIte, qrZero, qrToQ_def, Kepler.Nli.Engines.OxCompact.qrVal, Int.cast_zero, Nat.cast_zero, zero_add, zero_div, zero_mul, add_zero,
        restDihPerm, vec6, Fin.isValue, hf0, hf1, hf2, hf3, hf4, hf5,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl,
        hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
      ring
    · -- axis = 5: `p = restDihPerm 5 ∘ restDihPerm 2` (`p 1 = 5`)
      let p : Fin 6 → Fin 6 := fun i => restDihPerm 5 (restDihPerm 2 i)
      have hD' : deltaXY (fun i => x (p i)) = deltaXY x := by simp only [deltaXY, deltaX, p, restDihPerm, vec6, Fin.isValue]; ring
      refine (pull_y2_gen p rfl (by decide) hlma hstrict (hcomp_gam 5 2) hD').congr_deriv ?_
      congr 1; dsimp only at hlma ⊢; simp only [hf0, hf1, hf2, hf3, hf4, hf5] at hlma ⊢
      unfold schlafliTarget oxDerivTarget oxDerivAlg2
      rw [hD']; dsimp only [p]; rw [hdih_comp2 5 2]
      simp only [hcoef, hdx2_0, hdx2_1, hdx2_2, hdx2_3, hdx2_4, hdx2_5]
      simp only [pureHalfCfg, hlma, ↓reduceIte, qrZero, qrToQ_def, Kepler.Nli.Engines.OxCompact.qrVal, Int.cast_zero, Nat.cast_zero, zero_add, zero_div, zero_mul, add_zero,
        restDihPerm, vec6, Fin.isValue, hf0, hf1, hf2, hf3, hf4, hf5,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl,
        hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
      ring

/-- `gamma4DivTarget 2 cC (Function.update x axis ·)` is continuous on `[lo, hi]` whenever
`0 < y_i` and `0 < deltaXY` on `[lo, hi]`. -/
theorem gamma4Div2_continuousOn (axis : Fin 6) (cC : ℝ) (x : Fin 6 → ℝ) (lo hi : ℝ)
    (hpos : ∀ t ∈ Set.Icc lo hi, ∀ i : Fin 6, 0 < Function.update x axis t i)
    (hd : ∀ t ∈ Set.Icc lo hi, 0 < deltaXY (Function.update x axis t)) :
    ContinuousOn (fun t => gamma4DivTarget 2 cC (Function.update x axis t)) (Set.Icc lo hi) := by
  have heq : (fun t => gamma4DivTarget 2 cC (Function.update x axis t)) =
      fun t =>
        let y := Function.update x axis t
        (1 / 2 : ℝ) * (Real.sqrt (deltaXY y) / 12) + (8 * mm1) * (1 / 2 : ℝ) +
        (-(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (y 0 / 2))) * dihYPerm 0 y +
        (-(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (y 1 / 2))) * dihYPerm 1 y +
        (-(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (y 2 / 2))) * dihYPerm 2 y +
        (-(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (y 3 / 2))) * dihYPerm 3 y +
        (-(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (y 4 / 2))) * dihYPerm 4 y +
        (-(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (y 5 / 2))) * dihYPerm 5 y + cC := by
    funext t
    have hs := oxGenFCfg_eq_sum (pureHalfCfg (vec6 false false false false false false)) (Function.update x axis t)
    rw [oxGenFCfg_pureHalf] at hs
    unfold gamma4DivTarget; push_cast; rw [hs]
    simp only [pureHalfCfg, Bool.false_eq_true, ↓reduceIte, qrZero, qrToQ_def,
      Int.cast_zero, Nat.cast_zero, zero_add, zero_div, add_zero, volY, volXf, deltaXY]
    ring
  rw [heq]
  have hcoord : ∀ i : Fin 6, ContinuousOn (fun t => Function.update x axis t i) (Set.Icc lo hi) := fun i => by
    by_cases hi : i = axis
    · subst hi; simp [Function.update]; exact continuousOn_id
    · simp [Function.update, hi]; exact continuousOn_const
  have hdel : ContinuousOn (fun t => deltaXY (Function.update x axis t)) (Set.Icc lo hi) := by
    unfold deltaXY deltaX; fun_prop (disch := assumption)
  have hdih : ∀ k : Fin 6, ContinuousOn (fun t => dihYPerm k (Function.update x axis t)) (Set.Icc lo hi) := fun k => by
    refine ContinuousOn.congr ?_ (fun t ht => dihYPerm_eq_pi2_add_arctan k _ (hpos t ht) (hd t ht))
    unfold dihRatio
    have hden_ne : ∀ t ∈ Set.Icc lo hi,
        Function.update x axis t (restDihPerm k.val 0) * (2 * Real.sqrt (deltaXY (Function.update x axis t))) ≠ 0 := by
      intro t ht; exact mul_ne_zero (ne_of_gt (hpos t ht _)) (mul_ne_zero (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr (hd t ht))))
    have hdx_c : ContinuousOn (fun t =>
        let y := Function.update x axis t; let p := restDihPerm k.val
        deltaX4 (y (p 0) * y (p 0)) (y (p 1) * y (p 1)) (y (p 2) * y (p 2))
          (y (p 3) * y (p 3)) (y (p 4) * y (p 4)) (y (p 5) * y (p 5))) (Set.Icc lo hi) := by
      unfold deltaX4; fun_prop
    exact continuousOn_const.add (Real.continuous_arctan.comp_continuousOn
      (hdx_c.neg.mul (((hcoord _).mul (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hdel))).inv₀ hden_ne)))
  have hlm_c : ∀ k : Fin 6, ContinuousOn (fun t => lmfun (Function.update x axis t k / 2)) (Set.Icc lo hi) := fun k =>
    lmfun_continuous.comp_continuousOn ((hcoord k).div_const 2)
  have hw_c : ∀ k : Fin 6, ContinuousOn (fun t => -(1 / 2 : ℝ) * (4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (Function.update x axis t k / 2))) (Set.Icc lo hi) :=
    fun k => continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul (hlm_c k)))
  exact ((((((((continuousOn_const.mul ((Real.continuous_sqrt.comp_continuousOn hdel).div_const 12)).add continuousOn_const).add
    ((hw_c 0).mul (hdih 0))).add ((hw_c 1).mul (hdih 1))).add ((hw_c 2).mul (hdih 2))).add
    ((hw_c 3).mul (hdih 3))).add ((hw_c 4).mul (hdih 4))).add ((hw_c 5).mul (hdih 5))).add continuousOn_const

theorem upsX_pos_of_Icc_4_8 {a b c : ℝ}
    (ha1 : 4 ≤ a) (ha2 : a ≤ 8) (hb1 : 4 ≤ b) (hb2 : b ≤ 8) (hc1 : 4 ≤ c) (hc2 : c ≤ 8) :
    0 < upsX a b c := by
  have hEq : upsX a b c =
      48 + (a - 4) * (8 - a) + (b - 4) * (8 - b) + (c - 4) * (8 - c) +
        4 * ((a - 4) + (b - 4) + (c - 4)) +
        2 * ((a - 4) * (b - 4) + (b - 4) * (c - 4) + (c - 4) * (a - 4)) := by
    unfold upsX; ring
  rw [hEq]
  have t1 : 0 ≤ (a - 4) * (8 - a) := mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ (b - 4) * (8 - b) := mul_nonneg (by linarith) (by linarith)
  have t3 : 0 ≤ (c - 4) * (8 - c) := mul_nonneg (by linarith) (by linarith)
  have t4 : 0 ≤ (a - 4) * (b - 4) := mul_nonneg (by linarith) (by linarith)
  have t5 : 0 ≤ (b - 4) * (c - 4) := mul_nonneg (by linarith) (by linarith)
  have t6 : 0 ≤ (c - 4) * (a - 4) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem schlafliTarget_div_sqrt_continuousOn (axis : Fin 6) (lmMask : Fin 6 → Bool) (x : Fin 6 → ℝ) (lo hi : ℝ)
    (hlo : ∀ t ∈ Set.Icc lo hi, ∀ i : Fin 6, 2 ≤ Function.update x axis t i)
    (hhi : ∀ t ∈ Set.Icc lo hi, ∀ i : Fin 6, Function.update x axis t i ≤ Real.sqrt 8)
    (hd : ∀ t ∈ Set.Icc lo hi, 0 < deltaXY (Function.update x axis t)) :
    ContinuousOn (fun t => schlafliTarget axis lmMask (Function.update x axis t) /
        Real.sqrt (deltaXY (Function.update x axis t))) (Set.Icc lo hi) := by
  have hpos : ∀ t ∈ Set.Icc lo hi, ∀ i : Fin 6, 0 < Function.update x axis t i :=
    fun t ht i => lt_of_lt_of_le (by norm_num) (hlo t ht i)
  have hsq : ∀ t ∈ Set.Icc lo hi, ∀ i : Fin 6,
      4 ≤ Function.update x axis t i * Function.update x axis t i ∧
      Function.update x axis t i * Function.update x axis t i ≤ 8 := fun t ht i => by
    have h1 := hlo t ht i; have h2 := hhi t ht i
    have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    exact ⟨by nlinarith, by nlinarith [Real.sqrt_nonneg 8]⟩
  have hcoord : ∀ i : Fin 6, ContinuousOn (fun t => Function.update x axis t i) (Set.Icc lo hi) := fun i => by
    by_cases hi' : i = axis
    · subst hi'; simp [Function.update]; exact continuousOn_id
    · simp [Function.update, hi']; exact continuousOn_const
  have hdel : ContinuousOn (fun t => deltaXY (Function.update x axis t)) (Set.Icc lo hi) := by
    unfold deltaXY deltaX; fun_prop
  have hsdel : ContinuousOn (fun t => Real.sqrt (deltaXY (Function.update x axis t))) (Set.Icc lo hi) :=
    Real.continuous_sqrt.comp_continuousOn hdel
  have hsdel_ne : ∀ t ∈ Set.Icc lo hi, Real.sqrt (deltaXY (Function.update x axis t)) ≠ 0 :=
    fun t ht => ne_of_gt (Real.sqrt_pos.mpr (hd t ht))
  have hdx : ∀ j : Fin 6, ContinuousOn (fun t => dXPartY j (Function.update x axis t)) (Set.Icc lo hi) := fun j => by
    fin_cases j <;> (dsimp only [Fin.val_mk]; simp only [← dXPartY_eq_dX4_0, ← dXPartY_eq_dX4_1, ← dXPartY_eq_dX4_2,
      ← dXPartY_eq_dX4_3, ← dXPartY_eq_dX4_4, ← dXPartY_eq_dX4_5]; unfold deltaX4; fun_prop)
  have hups_inv : ∀ a b c : Fin 6, ContinuousOn
      (fun t => (upsX (Function.update x axis t a * Function.update x axis t a)
                      (Function.update x axis t b * Function.update x axis t b)
                      (Function.update x axis t c * Function.update x axis t c))⁻¹) (Set.Icc lo hi) := by
    intro a b c
    refine ContinuousOn.inv₀ (by unfold upsX; fun_prop) fun t ht => ne_of_gt ?_
    exact upsX_pos_of_Icc_4_8 (hsq t ht a).1 (hsq t ht a).2 (hsq t ht b).1 (hsq t ht b).2 (hsq t ht c).1 (hsq t ht c).2
  have hdih : ContinuousOn (fun t => dihYPerm axis (Function.update x axis t)) (Set.Icc lo hi) := by
    refine ContinuousOn.congr ?_ (fun t ht => dihYPerm_eq_pi2_add_arctan axis _ (hpos t ht) (hd t ht))
    unfold dihRatio
    have hden_ne : ∀ t ∈ Set.Icc lo hi,
        Function.update x axis t (restDihPerm axis.val 0) * (2 * Real.sqrt (deltaXY (Function.update x axis t))) ≠ 0 := by
      intro t ht; exact mul_ne_zero (ne_of_gt (hpos t ht _)) (mul_ne_zero (by norm_num) (hsdel_ne t ht))
    have hdx_c : ContinuousOn (fun t =>
        let y := Function.update x axis t; let p := restDihPerm axis.val
        deltaX4 (y (p 0) * y (p 0)) (y (p 1) * y (p 1)) (y (p 2) * y (p 2))
          (y (p 3) * y (p 3)) (y (p 4) * y (p 4)) (y (p 5) * y (p 5))) (Set.Icc lo hi) := by
      unfold deltaX4; fun_prop
    exact continuousOn_const.add (Real.continuous_arctan.comp_continuousOn
      (hdx_c.neg.mul (((hcoord _).mul (continuousOn_const.mul hsdel)).inv₀ hden_ne)))
  have hc : ∀ k : Fin 6, ContinuousOn (fun t =>
      -(1 / 2 : ℝ) * (if lmMask k then gchi0R + Function.update x axis t k * gchi1R else 4 * mm1 / Real.pi)) (Set.Icc lo hi) := by
    intro k; cases lmMask k <;> simp <;> fun_prop
  have hdc : ∀ k : Fin 6, ContinuousOn (fun t =>
      (-(1 / 2 : ℝ) * (if lmMask k then gchi0R + Function.update x axis t k * gchi1R else 4 * mm1 / Real.pi)) *
        Function.update x axis t axis -
      (-(1 / 2 : ℝ) * (if lmMask axis then gchi0R + Function.update x axis t axis * gchi1R else 4 * mm1 / Real.pi)) *
        Function.update x axis t k) (Set.Icc lo hi) :=
    fun k => ((hc k).mul (hcoord axis)).sub ((hc axis).mul (hcoord k))
  have hsch : ContinuousOn (fun t => schlafliTarget axis lmMask (Function.update x axis t)) (Set.Icc lo hi) := by
    unfold schlafliTarget
    have halg : ContinuousOn (fun t =>
        match axis with
        | 0 =>
          let y := Function.update x axis t
          let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + y k * gchi1R else 4 * mm1 / Real.pi)
          let dc (k : Fin 6) : ℝ := c k * y axis - c axis * y k
          (y 0 * dXPartY 0 y) * (1 / 24 : ℝ) +
            (dc 3 * y 3 - (dc 1 * y 1 * dXPartY 2 y + dc 5 * y 5 * dXPartY 4 y) * (upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5))⁻¹
              - (dc 2 * y 2 * dXPartY 1 y + dc 4 * y 4 * dXPartY 5 y) * (upsX (y 0 * y 0) (y 2 * y 2) (y 4 * y 4))⁻¹) * 2
        | 1 =>
          let y := Function.update x axis t
          let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + y k * gchi1R else 4 * mm1 / Real.pi)
          let dc (k : Fin 6) : ℝ := c k * y axis - c axis * y k
          (y 1 * dXPartY 1 y) * (1 / 24 : ℝ) +
            (dc 4 * y 4 - (dc 0 * y 0 * dXPartY 2 y + dc 5 * y 5 * dXPartY 3 y) * (upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5))⁻¹
              - (dc 2 * y 2 * dXPartY 0 y + dc 3 * y 3 * dXPartY 5 y) * (upsX (y 1 * y 1) (y 2 * y 2) (y 3 * y 3))⁻¹) * 2
        | 2 =>
          let y := Function.update x axis t
          let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + y k * gchi1R else 4 * mm1 / Real.pi)
          let dc (k : Fin 6) : ℝ := c k * y axis - c axis * y k
          (y 2 * dXPartY 2 y) * (1 / 24 : ℝ) +
            (dc 5 * y 5 - (dc 0 * y 0 * dXPartY 1 y + dc 4 * y 4 * dXPartY 3 y) * (upsX (y 0 * y 0) (y 2 * y 2) (y 4 * y 4))⁻¹
              - (dc 1 * y 1 * dXPartY 0 y + dc 3 * y 3 * dXPartY 4 y) * (upsX (y 1 * y 1) (y 2 * y 2) (y 3 * y 3))⁻¹) * 2
        | 3 =>
          let y := Function.update x axis t
          let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + y k * gchi1R else 4 * mm1 / Real.pi)
          let dc (k : Fin 6) : ℝ := c k * y axis - c axis * y k
          (y 3 * dXPartY 3 y) * (1 / 24 : ℝ) +
            (dc 0 * y 0 - (dc 1 * y 1 * dXPartY 5 y + dc 2 * y 2 * dXPartY 4 y) * (upsX (y 1 * y 1) (y 2 * y 2) (y 3 * y 3))⁻¹
              - (dc 4 * y 4 * dXPartY 2 y + dc 5 * y 5 * dXPartY 1 y) * (upsX (y 3 * y 3) (y 4 * y 4) (y 5 * y 5))⁻¹) * 2
        | 4 =>
          let y := Function.update x axis t
          let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + y k * gchi1R else 4 * mm1 / Real.pi)
          let dc (k : Fin 6) : ℝ := c k * y axis - c axis * y k
          (y 4 * dXPartY 4 y) * (1 / 24 : ℝ) +
            (dc 1 * y 1 - (dc 0 * y 0 * dXPartY 5 y + dc 2 * y 2 * dXPartY 3 y) * (upsX (y 0 * y 0) (y 2 * y 2) (y 4 * y 4))⁻¹
              - (dc 3 * y 3 * dXPartY 2 y + dc 5 * y 5 * dXPartY 0 y) * (upsX (y 3 * y 3) (y 4 * y 4) (y 5 * y 5))⁻¹) * 2
        | 5 =>
          let y := Function.update x axis t
          let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + y k * gchi1R else 4 * mm1 / Real.pi)
          let dc (k : Fin 6) : ℝ := c k * y axis - c axis * y k
          (y 5 * dXPartY 5 y) * (1 / 24 : ℝ) +
            (dc 2 * y 2 - (dc 0 * y 0 * dXPartY 4 y + dc 1 * y 1 * dXPartY 3 y) * (upsX (y 0 * y 0) (y 1 * y 1) (y 5 * y 5))⁻¹
              - (dc 3 * y 3 * dXPartY 1 y + dc 4 * y 4 * dXPartY 0 y) * (upsX (y 3 * y 3) (y 4 * y 4) (y 5 * y 5))⁻¹) * 2) (Set.Icc lo hi) := by
      fin_cases axis
      · exact (((hcoord 0).mul (hdx 0)).mul continuousOn_const).add
          (((((hdc 3).mul (hcoord 3)).sub
            (((((hdc 1).mul (hcoord 1)).mul (hdx 2)).add (((hdc 5).mul (hcoord 5)).mul (hdx 4))).mul (hups_inv 0 1 5))).sub
            (((((hdc 2).mul (hcoord 2)).mul (hdx 1)).add (((hdc 4).mul (hcoord 4)).mul (hdx 5))).mul (hups_inv 0 2 4))).mul continuousOn_const)
      · exact (((hcoord 1).mul (hdx 1)).mul continuousOn_const).add
          (((((hdc 4).mul (hcoord 4)).sub
            (((((hdc 0).mul (hcoord 0)).mul (hdx 2)).add (((hdc 5).mul (hcoord 5)).mul (hdx 3))).mul (hups_inv 0 1 5))).sub
            (((((hdc 2).mul (hcoord 2)).mul (hdx 0)).add (((hdc 3).mul (hcoord 3)).mul (hdx 5))).mul (hups_inv 1 2 3))).mul continuousOn_const)
      · exact (((hcoord 2).mul (hdx 2)).mul continuousOn_const).add
          (((((hdc 5).mul (hcoord 5)).sub
            (((((hdc 0).mul (hcoord 0)).mul (hdx 1)).add (((hdc 4).mul (hcoord 4)).mul (hdx 3))).mul (hups_inv 0 2 4))).sub
            (((((hdc 1).mul (hcoord 1)).mul (hdx 0)).add (((hdc 3).mul (hcoord 3)).mul (hdx 4))).mul (hups_inv 1 2 3))).mul continuousOn_const)
      · exact (((hcoord 3).mul (hdx 3)).mul continuousOn_const).add
          (((((hdc 0).mul (hcoord 0)).sub
            (((((hdc 1).mul (hcoord 1)).mul (hdx 5)).add (((hdc 2).mul (hcoord 2)).mul (hdx 4))).mul (hups_inv 1 2 3))).sub
            (((((hdc 4).mul (hcoord 4)).mul (hdx 2)).add (((hdc 5).mul (hcoord 5)).mul (hdx 1))).mul (hups_inv 3 4 5))).mul continuousOn_const)
      · exact (((hcoord 4).mul (hdx 4)).mul continuousOn_const).add
          (((((hdc 1).mul (hcoord 1)).sub
            (((((hdc 0).mul (hcoord 0)).mul (hdx 5)).add (((hdc 2).mul (hcoord 2)).mul (hdx 3))).mul (hups_inv 0 2 4))).sub
            (((((hdc 3).mul (hcoord 3)).mul (hdx 2)).add (((hdc 5).mul (hcoord 5)).mul (hdx 0))).mul (hups_inv 3 4 5))).mul continuousOn_const)
      · exact (((hcoord 5).mul (hdx 5)).mul continuousOn_const).add
          (((((hdc 2).mul (hcoord 2)).sub
            (((((hdc 0).mul (hcoord 0)).mul (hdx 4)).add (((hdc 1).mul (hcoord 1)).mul (hdx 3))).mul (hups_inv 0 1 5))).sub
            (((((hdc 3).mul (hcoord 3)).mul (hdx 1)).add (((hdc 4).mul (hcoord 4)).mul (hdx 0))).mul (hups_inv 3 4 5))).mul continuousOn_const)
    cases hlm : lmMask axis
    · exact halg.congr fun t _ => by
        dsimp only; rw [hlm, if_neg Bool.false_ne_true]; fin_cases axis <;> rfl
    · exact (halg.sub ((hsdel.mul hdih).mul (continuousOn_const (c := gchi1R / 2)))).congr fun t _ => by
        simp only [Pi.sub_apply, Pi.mul_apply]; rw [hlm, if_pos rfl]; fin_cases axis <;> rfl
  exact hsch.div hsdel hsdel_ne

end Kepler.Nli.Masters
