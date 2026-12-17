/-
Kepler.Nli.RestCompact.CloseW1BPartE — Part E1 (Inner Ball) & Part E2 (Outer 5D/V4) for `nliRestGLFVCVK4`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.RestCompact.CloseW0B
public import Kepler.Nli.Certs.RestCompact.Shards.nliRestGLFVCVK4

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW1BPartE

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0
open Kepler.Nli.RestCompact.CloseW0B

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1600000

private theorem two_le_two_hminus : (2 : ℝ) ≤ 2 * hminus := by
  linarith [nb17_two_hminus_bounds.1]

private theorem two_hminus_le_sqrt8 : 2 * hminus ≤ Real.sqrt 8 := by
  linarith [nb17_two_hminus_bounds.2, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]

private theorem two_hplus_le_sqrt8 : 2 * hplus ≤ Real.sqrt 8 := by
  linarith [two_hplus_eq, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]

private theorem two_h0_le_sqrt8 : 2 * h0 ≤ Real.sqrt 8 := by
  linarith [two_h0_eq, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]

theorem two_hminus_ge_t18 : (246350884418000923 : ℝ) / 100000000000000000 ≤ 2 * hminus := by
  have hs_lo : (1.4142135623730950 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 2 < 1.4142135623730952 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨h12, _, hspec⟩ := mi_hminus_prop
  by_contra hlt
  push_neg at hlt
  have h2 : hminus ≤ 1.231754422090004615 := by linarith
  have hD : (0 : ℝ) < (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by
    have a : (0 : ℝ) < Real.sqrt 2 - 1 := by linarith
    have b : (0 : ℝ) < hplus - 1 := by rw [hplus]; norm_num
    positivity
  have hDge : (1.4142135623730950 - 1) * 5 * (hplus - 1)
      ≤ (Real.sqrt 2 - 1) * 5 * (hplus - 1) := by
    have b : (0 : ℝ) < 5 * (hplus - 1) := by rw [hplus]; norm_num
    nlinarith [hs_lo]
  have hB : (0 : ℝ) < hplus - hminus := by rw [hplus]; linarith
  have hC : (0 : ℝ) < 17 * hminus - 9 * hminus ^ 2 - 3 := by
    have hprod : (0 : ℝ) ≤ (hminus - 1.2) * (1.231754422090004615 - hminus) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  have hE : (0 : ℝ) < h0 - hminus := by rw [h0]; linarith
  have hE1 : (0 : ℝ) < h0 - 1 := by rw [h0]; norm_num
  have hmq : marchalQuartic hminus =
      (Real.sqrt 2 - hminus) * (hplus - hminus) * (17 * hminus - 9 * hminus ^ 2 - 3) /
        ((Real.sqrt 2 - 1) * 5 * (hplus - 1)) := by
    unfold marchalQuartic; ring
  have hlm : lmfun hminus = (h0 - hminus) / (h0 - 1) := by
    unfold lmfun; rw [if_pos (by rw [h0]; linarith)]
  have hkey : (0 : ℝ) < (h0 - hminus) * ((1.4142135623730950 - 1) * 5 * (hplus - 1)) -
      (1.4142135623730952 - hminus) * (hplus - hminus) * (17 * hminus - 9 * hminus ^ 2 - 3) * (h0 - 1) := by
    rw [show h0 = (1.26 : ℝ) from rfl, show hplus = (1.3254 : ℝ) from rfl]
    have ht0 : (0 : ℝ) ≤ 1.231754422090004615 - hminus := by linarith
    have htT : 1.231754422090004615 - hminus ≤ 0.031754422090004615 := by linarith
    have h2t : (1.231754422090004615 - hminus) ^ 2
        ≤ 0.031754422090004615 * (1.231754422090004615 - hminus) := by nlinarith
    have h3t : (1.231754422090004615 - hminus) ^ 3
        ≤ 0.031754422090004615 ^ 2 * (1.231754422090004615 - hminus) := by nlinarith
    have h4t : (0 : ℝ) ≤ (1.231754422090004615 - hminus) ^ 4 := by positivity
    nlinarith [ht0, htT, h2t, h3t, h4t]
  have hmq_lt : marchalQuartic hminus < lmfun hminus := by
    rw [hmq, hlm, div_lt_div_iff₀ hD hE1]
    have hBCE : (0 : ℝ) < (hplus - hminus) * (17 * hminus - 9 * hminus ^ 2 - 3) * (h0 - 1) :=
      mul_pos (mul_pos hB hC) hE1
    have hp := mul_lt_mul_of_pos_right (show Real.sqrt 2 - hminus < 1.4142135623730952 - hminus by linarith) hBCE
    have hDge' := mul_le_mul_of_nonneg_left hDge hE.le
    linarith
  linarith [hspec, hmq_lt]

private noncomputable def cfgG (b0 b1 b2 b3 b4 b5 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 b0 b1 b2 b3 b4 b5, ⟨0, 0⟩, ⟨0, 0⟩, false⟩

private theorem cfgG_eq (b0 b1 b2 b3 b4 b5 : Bool) (x : Fin 6 → ℝ) :
    restGamma4F (cfgG b0 b1 b2 b3 b4 b5) x = gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun := by
  unfold restGamma4F cfgG; simp [qrToQ_toR]

private theorem gamma4_rad2_V4_goal (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (x : Fin 6 → ℝ)
    (h : gamma4fgcy (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
          (permAct p x 4) (permAct p x 5) lmfun > 0 ∨
        yOfX rad2X (permAct p x 0) (permAct p x 1) (permAct p x 2) (permAct p x 3)
          (permAct p x 4) (permAct p x 5) > 2) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun > 0 ∨
      yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have hinv := v4_perm_invariants p hp x
  rw [hinv.2.2.2.1, hinv.2.1] at h
  exact h

/-! ### 2A. Part E1: Inner Ball Box `M × [2, 2.06]^5` -/

private theorem ball_step_mono (k : Fin 6) (hk0 : k ≠ 0) (cfg : RestFormulaCfg) (cBall : ℝ)
    (hlm_k : cfg.lmMask k = true)
    (x : Fin 6 → ℝ) (lo hi : ℝ) (hhi : lo ≤ hi) (hxk : x k = hi)
    (hpos : ∀ t, lo ≤ t → t ≤ hi → ∀ i : Fin 6, 0 < Function.update x k t i)
    (hdel : ∀ t, lo ≤ t → t ≤ hi → 0 < deltaXY (Function.update x k t))
    (hlm : ∀ t, lo ≤ t → t ≤ hi → ∀ i : Fin 6,
      if cfg.lmMask i then Function.update x k t i ≤ 2 * h0 else 2 * h0 ≤ Function.update x k t i)
    (hderiv : ∀ t, lo ≤ t → t ≤ hi → 0 < restDerivBallTarget k cfg cBall (Function.update x k t)) :
    restGamma4BallTarget cfg cBall (Function.update x k lo) ≤ restGamma4BallTarget cfg cBall x := by
  rcases eq_or_lt_of_le hhi with rfl | hlt
  · have : Function.update x k lo = x := by rw [← hxk]; simp
    rw [this]
  · suffices hε : ∀ ε : ℝ, 0 < ε →
        0 < restGamma4BallTarget cfg cBall x - restGamma4BallTarget cfg cBall (Function.update x k lo) + ε by
      by_contra hlt'
      push Not at hlt'
      have := hε ((restGamma4BallTarget cfg cBall (Function.update x k lo) - restGamma4BallTarget cfg cBall x) / 2)
        (by linarith)
      linarith
    intro ε hε
    let a : Fin 6 → ℝ := Function.update x k lo
    let b : Fin 6 → ℝ := x
    have hab : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) →
        z = Function.update x k (z k) ∧ lo ≤ z k ∧ z k ≤ hi := by
      intro z hz
      refine ⟨?_, ?_, ?_⟩
      · funext i
        by_cases hik : i = k
        · subst hik; simp
        · have hzi := hz i
          simp only [a, b, Function.update_of_ne hik] at hzi ⊢
          exact le_antisymm hzi.2 hzi.1
      · have hzk := (hz k).1; simpa [a] using hzk
      · have hzk := (hz k).2; simpa [b, hxk] using hzk
    let F : (Fin 6 → ℝ) → ℝ := fun z =>
      restGamma4BallTarget cfg cBall z - restGamma4BallTarget cfg cBall (Function.update x k lo) + ε
    have hF_cont : ContinuousOn F (Set.pi Set.univ fun i => Set.Icc (a i) (b i)) := by
      have hg_cont : ContinuousOn (restGamma4F cfg) (Set.pi Set.univ fun i => Set.Icc (a i) (b i)) :=
        restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (a i) (b i))
          (fun z hz => by
            obtain ⟨heq, hzl, hzh⟩ := hab z (fun i => hz i (Set.mem_univ i))
            rw [heq]; exact hpos (z k) hzl hzh)
          (fun z hz => by
            obtain ⟨heq, hzl, hzh⟩ := hab z (fun i => hz i (Set.mem_univ i))
            rw [heq]; exact hdel (z k) hzl hzh)
      have hpoly_cont : ContinuousOn (fun z : Fin 6 → ℝ =>
          cBall * ((6627 / 2500 - z 0) * (z 0 - 15397 / 6250) -
            ((z 1 - 2) * (z 1 - 2) + (z 2 - 2) * (z 2 - 2) + (z 3 - 2) * (z 3 - 2) +
             (z 4 - 2) * (z 4 - 2) + (z 5 - 2) * (z 5 - 2))))
          (Set.pi Set.univ fun i => Set.Icc (a i) (b i)) := by
        fun_prop
      exact ((hg_cont.add hpoly_cont).sub continuousOn_const).add continuousOn_const
    have hres := pos_of_downward_fermat_left (F := F) (G := fun _ => False) (a := a) (b := b) (S := {k})
      hF_cont (fun _ _ _ _ _ hG => hG)
      (fun j hj z hz hzj => by
        simp only [Finset.mem_singleton] at hj; subst j
        obtain ⟨heq, _, _⟩ := hab z hz
        have hzk : z k = lo := by simpa [a] using hzj
        have hz_lo : z = Function.update x k lo := by rw [heq, hzk]
        dsimp only [F]; rw [hz_lo]; exact Or.inl (by linarith))
      (fun z hz hgt => by
        obtain ⟨heq, hzl, hzh⟩ := hab z hz
        right; right
        have hpos_z : ∀ i : Fin 6, 0 < z i := by rw [heq]; exact hpos (z k) hzl hzh
        have hdel_z : 0 < deltaXY z := by rw [heq]; exact hdel (z k) hzl hzh
        have hlm_z : ∀ i : Fin 6, if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := by
          rw [heq]; exact hlm (z k) hzl hzh
        have hdg := restGamma4F_hasDerivWithinAt_axis k cfg z hpos_z hdel_z hlm_z
          (fun h => by rw [hlm_k] at h; cases h)
        have hsq : HasDerivAt (fun s : ℝ => (s - 2) * (s - 2)) (1 * (z k - 2) + (z k - 2) * 1) (z k) :=
          ((hasDerivAt_id (z k)).sub_const 2).mul ((hasDerivAt_id (z k)).sub_const 2)
        have hpen : HasDerivWithinAt (fun s : ℝ => -cBall * ((s - 2) * (s - 2)))
            (-cBall * (1 * (z k - 2) + (z k - 2) * 1)) (Set.Iic (z k)) (z k) :=
          (hsq.const_mul (-cBall)).hasDerivWithinAt
        have hsqrt_ne : Real.sqrt (deltaXY z) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdel_z)
        have hd_eq : restDerivTarget k cfg z / Real.sqrt (deltaXY z) +
            -cBall * (1 * (z k - 2) + (z k - 2) * 1) =
            restDerivBallTarget k cfg cBall z / Real.sqrt (deltaXY z) := by
          unfold restDerivBallTarget
          field_simp [hsqrt_ne]
          ring
        have hF_split : ∃ C : ℝ, ∀ s : ℝ,
            F (Function.update z k s) = restGamma4F cfg (Function.update z k s) + (-cBall * ((s - 2) * (s - 2))) + C := by
          rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hk0
          · exact ⟨cBall * ((6627 / 2500 - z 0) * (z 0 - 15397 / 6250) -
              ((z 2 - 2) * (z 2 - 2) + (z 3 - 2) * (z 3 - 2) + (z 4 - 2) * (z 4 - 2) + (z 5 - 2) * (z 5 - 2))) -
              restGamma4BallTarget cfg cBall (Function.update x 1 lo) + ε,
              fun s => by dsimp only [F]; unfold restGamma4BallTarget; simp [Function.update]; ring⟩
          · exact ⟨cBall * ((6627 / 2500 - z 0) * (z 0 - 15397 / 6250) -
              ((z 1 - 2) * (z 1 - 2) + (z 3 - 2) * (z 3 - 2) + (z 4 - 2) * (z 4 - 2) + (z 5 - 2) * (z 5 - 2))) -
              restGamma4BallTarget cfg cBall (Function.update x 2 lo) + ε,
              fun s => by dsimp only [F]; unfold restGamma4BallTarget; simp [Function.update]; ring⟩
          · exact ⟨cBall * ((6627 / 2500 - z 0) * (z 0 - 15397 / 6250) -
              ((z 1 - 2) * (z 1 - 2) + (z 2 - 2) * (z 2 - 2) + (z 4 - 2) * (z 4 - 2) + (z 5 - 2) * (z 5 - 2))) -
              restGamma4BallTarget cfg cBall (Function.update x 3 lo) + ε,
              fun s => by dsimp only [F]; unfold restGamma4BallTarget; simp [Function.update]; ring⟩
          · exact ⟨cBall * ((6627 / 2500 - z 0) * (z 0 - 15397 / 6250) -
              ((z 1 - 2) * (z 1 - 2) + (z 2 - 2) * (z 2 - 2) + (z 3 - 2) * (z 3 - 2) + (z 5 - 2) * (z 5 - 2))) -
              restGamma4BallTarget cfg cBall (Function.update x 4 lo) + ε,
              fun s => by dsimp only [F]; unfold restGamma4BallTarget; simp [Function.update]; ring⟩
          · exact ⟨cBall * ((6627 / 2500 - z 0) * (z 0 - 15397 / 6250) -
              ((z 1 - 2) * (z 1 - 2) + (z 2 - 2) * (z 2 - 2) + (z 3 - 2) * (z 3 - 2) + (z 4 - 2) * (z 4 - 2))) -
              restGamma4BallTarget cfg cBall (Function.update x 5 lo) + ε,
              fun s => by dsimp only [F]; unfold restGamma4BallTarget; simp [Function.update]; ring⟩
        obtain ⟨C, hC⟩ := hF_split
        have hF_fun : (fun s => F (Function.update z k s)) =
            fun s => restGamma4F cfg (Function.update z k s) + (-cBall * ((s - 2) * (s - 2))) + C := funext hC
        have hdv : HasDerivWithinAt (fun s => F (Function.update z k s))
            (restDerivBallTarget k cfg cBall z / Real.sqrt (deltaXY z)) (Set.Iic (z k)) (z k) := by
          rw [hF_fun, ← hd_eq]
          exact (hdg.add hpen).add_const C
        have hderiv_z : 0 < restDerivBallTarget k cfg cBall z := by
          rw [heq]; exact hderiv (z k) hzl hzh
        exact ⟨k, Finset.mem_singleton_self k, restDerivBallTarget k cfg cBall z / Real.sqrt (deltaXY z),
          hdv, div_pos hderiv_z (Real.sqrt_pos.mpr hdel_z)⟩)
      x (fun i => by
        by_cases hik : i = k
        · subst hik; simp [a, b, hxk, hhi]
        · simp [a, b, Function.update_of_ne hik])
    rcases hres with hposF | hfalse
    · exact hposF
    · exact False.elim hfalse

private theorem restDerivBallTarget_perm_V4 (cfg : RestFormulaCfg) (cBall : ℝ)
    (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (hlm_p : ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i) (x : Fin 6 → ℝ) :
    restDerivBallTarget 1 cfg cBall (permAct p x) = restDerivBallTarget (p 1) cfg cBall x := by
  unfold restDerivBallTarget
  rw [restDerivTarget_perm_V4_all 1 cfg p hp hlm_p x]
  have hdel : deltaXY (permAct p x) = deltaXY x := by
    rcases hp with rfl | rfl | rfl <;>
      simp only [deltaXY, deltaX, permAct, cOxIdx1, cOxIdx2, cOxIdx3, vec6] <;> ring
  rw [hdel]; rfl

private theorem partE1_inner_band (b0 : Bool)
    (bH2 : CBox6) (tH2 : RestTree)
    (okH2 : checkRestTreeAny [mkRestDerivBallNodes 1 (cfgG b0 true true true true true) ⟨17, 19⟩] [] [] .id bH2 tH2)
    (bH4 : CBox6) (tH4 : RestTree)
    (okH4 : checkRestTreeAny [mkRestDerivBallNodes 3 (cfgG b0 true true true true true) ⟨17, 19⟩] [] [] .id bH4 tH4)
    (b1D : CBox6) (t1D : RestTree)
    (ok1D : checkRestTreeAny [mkRestGamma4BallNodes (cfgG b0 true true true true true) ⟨17, 19⟩] [] [] .id b1D t1D)
    (hbH2 : BoxOK bH2) (hbH4 : BoxOK bH4) (hb1D : BoxOK b1D)
    (hlm1D : BoxLmOK (cfgG b0 true true true true true) b1D)
    (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h1_lm : if b0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (h1_H2 : (qrToQ (bH2.lo 0) : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ (bH2.hi 0) : ℝ))
    (h1_H4 : (qrToQ (bH4.lo 0) : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ (bH4.hi 0) : ℝ))
    (h1_1D : (qrToQ (b1D.lo 0) : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ (b1D.hi 0) : ℝ))
    (hH2_w : ∀ i : Fin 6, i ≠ 0 → (qrToQ (bH2.lo i) : ℝ) ≤ 2 ∧ (103 / 50 : ℝ) ≤ (qrToQ (bH2.hi i) : ℝ))
    (hH4_w : (qrToQ (bH4.lo 1) : ℝ) ≤ 2 ∧ 2 ≤ (qrToQ (bH4.hi 1) : ℝ) ∧
      (qrToQ (bH4.lo 2) : ℝ) ≤ 2 ∧ 2 ≤ (qrToQ (bH4.hi 2) : ℝ) ∧
      (qrToQ (bH4.lo 3) : ℝ) ≤ 2 ∧ (103 / 50 : ℝ) ≤ (qrToQ (bH4.hi 3) : ℝ) ∧
      (qrToQ (bH4.lo 4) : ℝ) ≤ 2 ∧ 2 ≤ (qrToQ (bH4.hi 4) : ℝ) ∧
      (qrToQ (bH4.lo 5) : ℝ) ≤ 2 ∧ 2 ≤ (qrToQ (bH4.hi 5) : ℝ))
    (h1D_w : ∀ i : Fin 6, i ≠ 0 → (qrToQ (b1D.lo i) : ℝ) ≤ 2 ∧ 2 ≤ (qrToQ (b1D.hi i) : ℝ))
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 103 / 50) (h3l : 2 ≤ y3) (h3h : y3 ≤ 103 / 50)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 103 / 50) (h5l : 2 ≤ y5) (h5h : y5 ≤ 103 / 50)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 103 / 50) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ norm2hh y1 y2 y3 y4 y5 y6 < (hplus - hminus) ^ 2 := by
  let cfg := cfgG b0 true true true true true
  have hdH2_box : ∀ z : Fin 6 → ℝ, (tBox bH2).mem z → 0 < restDerivBallTarget 1 cfg (qrToQ ⟨17, 19⟩ : ℝ) z :=
    ballDeriv_tree_sound_any 1 cfg ⟨17, 19⟩ rfl bH2 tH2 okH2
      (tBox_pos_of_ge2 hbH2.2.2.1) (tBox_del_of_wide8001 hbH2.1 hbH2.2.1 hbH2.2.2.1 hbH2.2.2.2)
  have hdH4_box : ∀ z : Fin 6 → ℝ, (tBox bH4).mem z → 0 < restDerivBallTarget 3 cfg (qrToQ ⟨17, 19⟩ : ℝ) z :=
    ballDeriv_tree_sound_any 3 cfg ⟨17, 19⟩ rfl bH4 tH4 okH4
      (tBox_pos_of_ge2 hbH4.2.2.1) (tBox_del_of_wide8001 hbH4.1 hbH4.2.1 hbH4.2.2.1 hbH4.2.2.2)
  have h1D_box : ∀ z : Fin 6 → ℝ, (tBox b1D).mem z → 0 < restGamma4BallTarget cfg (qrToQ ⟨17, 19⟩ : ℝ) z :=
    ballGamma4_tree_sound_any cfg ⟨17, 19⟩ b1D t1D ok1D
      (tBox_pos_of_ge2 hb1D.2.2.1) (tBox_del_of_wide8001 hb1D.1 hb1D.2.1 hb1D.2.2.1 hb1D.2.2.2) hlm1D
  have hmem_H2 : ∀ z : Fin 6 → ℝ, z 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ z i ∧ z i ≤ 103 / 50) → (tBox bH2).mem z := by
    intro z hz0 hzw i
    by_cases hi : i = 0
    · subst hi; rw [hz0]; exact h1_H2
    · exact ⟨le_trans (hH2_w i hi).1 (hzw i hi).1, le_trans (hzw i hi).2 (hH2_w i hi).2⟩
  have hlm_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i := fun p hp i => by
    rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl
  have hd_wing : ∀ k : Fin 6, (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) →
      ∀ z : Fin 6 → ℝ, z 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ z i ∧ z i ≤ 103 / 50) →
        0 < restDerivBallTarget k cfg (qrToQ ⟨17, 19⟩ : ℝ) z := by
    intro k hk z hz0 hzw
    rcases hk with rfl | rfl | rfl | rfl
    · exact hdH2_box z (hmem_H2 z hz0 hzw)
    · have hp := hdH2_box (permAct cOxIdx1 z) (hmem_H2 _ (by simpa [permAct, cOxIdx1, vec6] using hz0)
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simpa [permAct, cOxIdx1, vec6] using hzw _ (by decide))))
      rwa [restDerivBallTarget_perm_V4 cfg _ cOxIdx1 (Or.inl rfl) (hlm_p cOxIdx1 (Or.inl rfl)) z] at hp
    · have hp := hdH2_box (permAct cOxIdx2 z) (hmem_H2 _ (by simpa [permAct, cOxIdx2, vec6] using hz0)
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simpa [permAct, cOxIdx2, vec6] using hzw _ (by decide))))
      rwa [restDerivBallTarget_perm_V4 cfg _ cOxIdx2 (Or.inr (Or.inl rfl)) (hlm_p cOxIdx2 (Or.inr (Or.inl rfl))) z] at hp
    · have hp := hdH2_box (permAct cOxIdx3 z) (hmem_H2 _ (by simpa [permAct, cOxIdx3, vec6] using hz0)
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simpa [permAct, cOxIdx3, vec6] using hzw _ (by decide))))
      rwa [restDerivBallTarget_perm_V4 cfg _ cOxIdx3 (Or.inr (Or.inr rfl)) (hlm_p cOxIdx3 (Or.inr (Or.inr rfl))) z] at hp
  have hpos_mk : ∀ z : Fin 6 → ℝ, z 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ z i ∧ z i ≤ 103 / 50) → ∀ i : Fin 6, 0 < z i := by
    intro z hz0 hzw i
    by_cases hi : i = 0
    · subst hi; rw [hz0]; linarith [two_le_two_hminus]
    · linarith [(hzw i hi).1]
  have hdel_mk : ∀ z : Fin 6 → ℝ, z 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ z i ∧ z i ≤ 103 / 50) → 0 < deltaXY z := by
    intro z hz0 hzw
    refine dX_box_pos_wide8001 (by rw [hz0]; linarith [nb17_two_hminus_bounds.1])
      (by rw [hz0]; linarith [two_hplus_eq]) (fun i => ?_)
    by_cases hi : i = 0
    · subst hi; rw [hz0]; exact ⟨by linarith [two_le_two_hminus], by linarith [two_hplus_eq]⟩
    · exact ⟨(hzw i hi).1, by linarith [(hzw i hi).2]⟩
  have hlm_mk : ∀ z : Fin 6 → ℝ, z 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ z i ∧ z i ≤ 103 / 50) →
      ∀ i : Fin 6, if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := by
    intro z hz0 hzw i
    by_cases hi : i = 0
    · subst hi; simpa [cfg, cfgG, vec6, hz0] using h1_lm
    · have hzi := (hzw i hi).2
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      all_goals
        simp only [cfg, cfgG, vec6, ↓reduceIte]
        linarith [two_h0_eq]
  -- Chain 5 monotone-increasing steps: y6 -> 2, y5 -> 2, y3 -> 2, y2 -> 2, y4 -> 2!
  have hstep : ∀ (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) (z : Fin 6 → ℝ),
      z 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ z i ∧ z i ≤ 103 / 50) →
      restGamma4BallTarget cfg (qrToQ ⟨17, 19⟩ : ℝ) (Function.update z k 2) ≤
        restGamma4BallTarget cfg (qrToQ ⟨17, 19⟩ : ℝ) z := fun k hk z hz0 hzw => by
    have hk0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have hlmk : cfg.lmMask k = true := by rcases hk with rfl | rfl | rfl | rfl <;> rfl
    have hzw_t : ∀ t, 2 ≤ t → t ≤ z k → ∀ i : Fin 6, i ≠ 0 → 2 ≤ Function.update z k t i ∧ Function.update z k t i ≤ 103 / 50 :=
      fun t htl hth i hi => by
        by_cases hik : i = k
        · subst i; simp only [Function.update_self]; exact ⟨htl, le_trans hth (hzw k hk0).2⟩
        · simp only [Function.update_of_ne hik]; exact hzw i hi
    exact ball_step_mono k hk0 cfg _ hlmk z 2 (z k) (hzw k hk0).1 rfl
      (fun t htl hth => hpos_mk _ (by simp [Function.update_of_ne hk0.symm, hz0]) (hzw_t t htl hth))
      (fun t htl hth => hdel_mk _ (by simp [Function.update_of_ne hk0.symm, hz0]) (hzw_t t htl hth))
      (fun t htl hth => hlm_mk _ (by simp [Function.update_of_ne hk0.symm, hz0]) (hzw_t t htl hth))
      (fun t htl hth => hd_wing k hk _ (by simp [Function.update_of_ne hk0.symm, hz0]) (hzw_t t htl hth))
  have hs6 := hstep 5 (Or.inr (Or.inr (Or.inr rfl))) (vec6 y1 y2 y3 y4 y5 y6) rfl
    (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | exact ⟨by assumption, by assumption⟩)
  have heq6 : Function.update (vec6 y1 y2 y3 y4 y5 y6) 5 2 = vec6 y1 y2 y3 y4 y5 2 := by
    funext i; fin_cases i <;> simp [vec6, Function.update]
  rw [heq6] at hs6
  have hs5 := hstep 4 (Or.inr (Or.inr (Or.inl rfl))) (vec6 y1 y2 y3 y4 y5 2) rfl
    (fun i hi => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | (simp only [vec6]; exact ⟨by linarith, by linarith⟩))
  have heq5 : Function.update (vec6 y1 y2 y3 y4 y5 2) 4 2 = vec6 y1 y2 y3 y4 2 2 := by
    funext i; fin_cases i <;> simp [vec6, Function.update]
  rw [heq5] at hs5
  have hs3 := hstep 2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 y4 2 2) rfl
    (fun i hi => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | (simp only [vec6]; exact ⟨by linarith, by linarith⟩))
  have heq3 : Function.update (vec6 y1 y2 y3 y4 2 2) 2 2 = vec6 y1 y2 2 y4 2 2 := by
    funext i; fin_cases i <;> simp [vec6, Function.update]
  rw [heq3] at hs3
  have hs2 := hstep 1 (Or.inl rfl) (vec6 y1 y2 2 y4 2 2) rfl
    (fun i hi => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | (simp only [vec6]; exact ⟨by linarith, by linarith⟩))
  have heq2 : Function.update (vec6 y1 y2 2 y4 2 2) 1 2 = vec6 y1 2 2 y4 2 2 := by
    funext i; fin_cases i <;> simp [vec6, Function.update]
  rw [heq2] at hs2
  -- Step y4 -> 2 using dH4!
  have hs4 : restGamma4BallTarget cfg (qrToQ ⟨17, 19⟩ : ℝ) (vec6 y1 2 2 2 2 2) ≤
      restGamma4BallTarget cfg (qrToQ ⟨17, 19⟩ : ℝ) (vec6 y1 2 2 y4 2 2) := by
    have heq4 : Function.update (vec6 y1 2 2 y4 2 2) 3 2 = vec6 y1 2 2 2 2 2 := by
      funext i; fin_cases i <;> simp [vec6, Function.update]
    rw [← heq4]
    have hzw_t : ∀ t, 2 ≤ t → t ≤ y4 → ∀ i : Fin 6, i ≠ 0 → 2 ≤ Function.update (vec6 y1 2 2 y4 2 2) 3 t i ∧
        Function.update (vec6 y1 2 2 y4 2 2) 3 t i ≤ 103 / 50 := fun t htl hth i hi => by
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hi | (simp only [vec6, Function.update, Fin.reduceEq, ↓reduceDIte, ↓reduceIte]; constructor <;> linarith)
    exact ball_step_mono 3 (by decide) cfg _ rfl (vec6 y1 2 2 y4 2 2) 2 y4 h4l rfl
      (fun t htl hth => hpos_mk _ rfl (hzw_t t htl hth))
      (fun t htl hth => hdel_mk _ rfl (hzw_t t htl hth))
      (fun t htl hth => hlm_mk _ rfl (hzw_t t htl hth))
      (fun t htl hth => hdH4_box _ (fun i => by
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · simpa [tBox, vec6, Function.update] using h1_H4
        · simp only [vec6, Function.update_of_ne (by decide : (1 : Fin 6) ≠ 3)]; exact ⟨hH4_w.1, hH4_w.2.1⟩
        · simp only [vec6, Function.update_of_ne (by decide : (2 : Fin 6) ≠ 3)]; exact ⟨hH4_w.2.2.1, hH4_w.2.2.2.1⟩
        · simp only [vec6, Function.update_self]; exact ⟨le_trans hH4_w.2.2.2.2.1 htl, le_trans (le_trans hth h4h) hH4_w.2.2.2.2.2.1⟩
        · simp only [vec6, Function.update_of_ne (by decide : (4 : Fin 6) ≠ 3)]; exact ⟨hH4_w.2.2.2.2.2.2.1, hH4_w.2.2.2.2.2.2.2.1⟩
        · simp only [vec6, Function.update_of_ne (by decide : (5 : Fin 6) ≠ 3)]; exact ⟨hH4_w.2.2.2.2.2.2.2.2.1, hH4_w.2.2.2.2.2.2.2.2.2⟩))
  -- Base 1D evaluation at (y1, 2, 2, 2, 2, 2)
  have h1d_pos : 0 < restGamma4BallTarget cfg (qrToQ ⟨17, 19⟩ : ℝ) (vec6 y1 2 2 2 2 2) :=
    h1D_box (vec6 y1 2 2 2 2 2) (fun i => by
      by_cases hi : i = 0
      · subst hi; simpa [tBox, vec6] using h1_1D
      · have hw := h1D_w i hi
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hi | simpa [tBox, vec6] using hw)
  have hball_pos : 0 < restGamma4BallTarget cfg (qrToQ ⟨17, 19⟩ : ℝ) (vec6 y1 y2 y3 y4 y5 y6) := by
    linarith
  -- Unpack restGamma4BallTarget > 0 into gamma4 > 0 ∨ norm2hh < (hplus - hminus)^2
  unfold restGamma4BallTarget at hball_pos
  rw [cfgG_eq] at hball_pos
  simp only [vec6] at hball_pos
  have hc_pos : (0 : ℝ) < (qrToQ ⟨17, 19⟩ : ℝ) := by norm_num [qrToQ_toR]
  have hprod_le : (6627 / 2500 - y1) * (y1 - 15397 / 6250) ≤ (hplus - hminus) ^ 2 - (y1 - hminus - hplus) ^ 2 := by
    have hfac : (hplus - hminus) ^ 2 - (y1 - hminus - hplus) ^ 2 = (2 * hplus - y1) * (y1 - 2 * hminus) := by ring
    rw [hfac, ← two_hplus_rat]
    have hge0 : 0 ≤ (6627 / 2500 : ℝ) - y1 := by linarith [two_hplus_rat]
    nlinarith [two_hminus_hi_rat]
  by_contra hcon
  push Not at hcon
  have hnorm_ge : (hplus - hminus) ^ 2 ≤ norm2hh y1 y2 y3 y4 y5 y6 := hcon.2
  unfold norm2hh at hnorm_ge
  have hdiff_le : (6627 / 2500 - y1) * (y1 - 15397 / 6250) -
      ((y2 - 2) * (y2 - 2) + (y3 - 2) * (y3 - 2) + (y4 - 2) * (y4 - 2) + (y5 - 2) * (y5 - 2) + (y6 - 2) * (y6 - 2)) ≤ 0 := by
    nlinarith
  nlinarith

theorem partE1_inner (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 103 / 50) (h3l : 2 ≤ y3) (h3h : y3 ≤ 103 / 50)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 103 / 50) (h5l : 2 ≤ y5) (h5h : y5 ≤ 103 / 50)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 103 / 50) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ norm2hh y1 y2 y3 y4 y5 y6 < (hplus - hminus) ^ 2 := by
  by_cases h1m : y1 ≤ 2 * h0
  · exact partE1_inner_band true
      Shards.nliRestGLFVCVK4.partE1_m1_dH2_box Shards.nliRestGLFVCVK4.partE1_m1_dH2_tree Shards.nliRestGLFVCVK4.partE1_m1_dH2_ok_any
      Shards.nliRestGLFVCVK4.partE1_m1_dH4_box Shards.nliRestGLFVCVK4.partE1_m1_dH4_tree Shards.nliRestGLFVCVK4.partE1_m1_dH4_ok_any
      Shards.nliRestGLFVCVK4.partE1_m1_1D_box Shards.nliRestGLFVCVK4.partE1_m1_1D_tree Shards.nliRestGLFVCVK4.partE1_m1_1D_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partE1_m1_dH2_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partE1_m1_dH2_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE1_m1_dH2_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE1_m1_dH2_box, vec6, qrToQ_toR]⟩
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partE1_m1_dH4_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partE1_m1_dH4_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE1_m1_dH4_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE1_m1_dH4_box, vec6, qrToQ_toR]⟩
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partE1_m1_1D_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partE1_m1_1D_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE1_m1_1D_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE1_m1_1D_box, vec6, qrToQ_toR]⟩
      (fun x hx i => by
        have hxi := hx i
        fin_cases i <;> simp [cfgG, tBox, Shards.nliRestGLFVCVK4.partE1_m1_1D_box, vec6, qrToQ_toR] at hxi ⊢ <;>
          linarith [two_h0_rat])
      y1 y2 y3 y4 y5 y6 h1l h1h (by simpa using h1m)
      ⟨by simp [Shards.nliRestGLFVCVK4.partE1_m1_dH2_box, vec6, qrToQ_toR]; linarith [two_hminus_ge_t18],
       by simp [Shards.nliRestGLFVCVK4.partE1_m1_dH2_box, vec6, qrToQ_toR]; linarith [two_h0_rat]⟩
      ⟨by simp [Shards.nliRestGLFVCVK4.partE1_m1_dH4_box, vec6, qrToQ_toR]; linarith [two_hminus_ge_t18],
       by simp [Shards.nliRestGLFVCVK4.partE1_m1_dH4_box, vec6, qrToQ_toR]; linarith [two_h0_rat]⟩
      ⟨by simp [Shards.nliRestGLFVCVK4.partE1_m1_1D_box, vec6, qrToQ_toR]; linarith [two_hminus_ge_t18],
       by simp [Shards.nliRestGLFVCVK4.partE1_m1_1D_box, vec6, qrToQ_toR]; linarith [two_h0_rat]⟩
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE1_m1_dH2_box, vec6, qrToQ_toR])
      (by norm_num [Shards.nliRestGLFVCVK4.partE1_m1_dH4_box, vec6, qrToQ_toR])
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE1_m1_1D_box, vec6, qrToQ_toR])
      h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  · push Not at h1m
    exact partE1_inner_band false
      Shards.nliRestGLFVCVK4.partE1_m0_dH2_box Shards.nliRestGLFVCVK4.partE1_m0_dH2_tree Shards.nliRestGLFVCVK4.partE1_m0_dH2_ok_any
      Shards.nliRestGLFVCVK4.partE1_m0_dH4_box Shards.nliRestGLFVCVK4.partE1_m0_dH4_tree Shards.nliRestGLFVCVK4.partE1_m0_dH4_ok_any
      Shards.nliRestGLFVCVK4.partE1_m0_1D_box Shards.nliRestGLFVCVK4.partE1_m0_1D_tree Shards.nliRestGLFVCVK4.partE1_m0_1D_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partE1_m0_dH2_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partE1_m0_dH2_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE1_m0_dH2_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE1_m0_dH2_box, vec6, qrToQ_toR]⟩
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partE1_m0_dH4_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partE1_m0_dH4_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE1_m0_dH4_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE1_m0_dH4_box, vec6, qrToQ_toR]⟩
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partE1_m0_1D_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partE1_m0_1D_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE1_m0_1D_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE1_m0_1D_box, vec6, qrToQ_toR]⟩
      (fun x hx i => by
        have hxi := hx i
        fin_cases i <;> simp [cfgG, tBox, Shards.nliRestGLFVCVK4.partE1_m0_1D_box, vec6, qrToQ_toR] at hxi ⊢ <;>
          linarith [two_h0_rat])
      y1 y2 y3 y4 y5 y6 h1l h1h (by simpa using le_of_lt h1m)
      ⟨by simp [Shards.nliRestGLFVCVK4.partE1_m0_dH2_box, vec6, qrToQ_toR]; linarith [two_h0_rat],
       by simp [Shards.nliRestGLFVCVK4.partE1_m0_dH2_box, vec6, qrToQ_toR]; linarith [two_hplus_rat]⟩
      ⟨by simp [Shards.nliRestGLFVCVK4.partE1_m0_dH4_box, vec6, qrToQ_toR]; linarith [two_h0_rat],
       by simp [Shards.nliRestGLFVCVK4.partE1_m0_dH4_box, vec6, qrToQ_toR]; linarith [two_hplus_rat]⟩
      ⟨by simp [Shards.nliRestGLFVCVK4.partE1_m0_1D_box, vec6, qrToQ_toR]; linarith [two_h0_rat],
       by simp [Shards.nliRestGLFVCVK4.partE1_m0_1D_box, vec6, qrToQ_toR]; linarith [two_hplus_rat]⟩
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE1_m0_dH2_box, vec6, qrToQ_toR])
      (by norm_num [Shards.nliRestGLFVCVK4.partE1_m0_dH4_box, vec6, qrToQ_toR])
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE1_m0_1D_box, vec6, qrToQ_toR])
      h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

/-! ### 2B. Part E2: Outer `M × S^5 \ M × [2, 2.06]^5` -/

private theorem fermat_v4_rad2_face_eval5 (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2] [] .v4 root tree)
    (hS_sub : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (root.hi i) : ℝ) ≤ 2)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb : BoxOK root)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => BoxLmOK cfg' root
      | _ => True) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x → RestCornerDom x →
      (∀ k ∈ S, (if k = 3 then (103 / 50 : ℝ) else 2) < x k) →
      ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨
       (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
       yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) := by
  let Goal : (Fin 6 → ℝ) → Prop := fun x =>
    (∃ k ∈ S, x k ≤ (if k = 3 then (103 / 50 : ℝ) else 2)) ∨
    ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨
     (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
     yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
  have hlm_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i := by
    intro p hp i
    rcases hp with rfl | rfl | rfl <;> fin_cases i <;>
      simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6, hlm_v4.1, hlm_v4.2.1, hlm_v4.2.2.1, hlm_v4.2.2.2]
  have hsym_step : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, (tBox root).mem x → (tBox root).mem (permAct p x) → Goal (permAct p x) → Goal x := by
    intro p hp x _ hpx hGp
    have hp_invol : ∀ i : Fin 6, p (p i) = i := fun i => by
      rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl
    have hp_fix3 : p 3 = 3 := by rcases hp with rfl | rfl | rfl <;> rfl
    have hp_wing : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) →
        (p i = 1 ∨ p i = 2 ∨ p i = 4 ∨ p i = 5) := fun i hi => by
      rcases hp with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl <;>
        simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6]
    by_cases hpres : ∀ k ∈ S, p k ∈ S
    · rcases hGp with ⟨k, hkS, hle⟩ | ⟨hmem, hF⟩ | ⟨k, hkS, hD⟩ | hrad
      · have h3iff : (p k = 3) ↔ (k = 3) := by
          constructor
          · intro h; rw [← hp_invol k, h, hp_fix3]
          · intro h; rw [h, hp_fix3]
        exact Or.inl ⟨p k, hpres k hkS, by simpa [permAct, h3iff] using hle⟩
      · exact Or.inr (Or.inl ⟨hmem, by rwa [restGamma4F_perm_V4 cfg p hp x] at hF⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p k, hpres k hkS, by
          rwa [restDerivTarget_perm_V4_all k cfg p hp (hlm_p p hp) x] at hD⟩))
      · exact Or.inr (Or.inr (Or.inr (by rwa [(v4_perm_invariants p hp x).2.1] at hrad)))
    · push Not at hpres
      obtain ⟨k, hkS, hpk_not⟩ := hpres
      have hk_ne3 : k ≠ 3 := fun hk3 => by subst hk3; rw [hp_fix3] at hpk_not; exact hpk_not hkS
      have hk_wing : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 := by
        rcases hS_sub k hkS with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hk_ne3
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      have hhi_pk := hpin (p k) (hp_wing k hk_wing) hpk_not
      have hpx_pk := (hpx (p k)).2
      have hval : permAct p x (p k) = x k := by unfold permAct; rw [hp_invol k]
      rw [hval] at hpx_pk
      exact Or.inl ⟨k, hkS, by simp [hk_ne3]; exact le_trans hpx_pk hhi_pk⟩
  have hmain := restSpec_tree_sound_goal_any specs [.rad2Gt2] [] .v4 root tree Goal hchk
    (fun _ => restBoxDom_of_rat hb.1 hb.2.2.1) (tBox_pos_of_ge2 hb.2.2.1)
    (tBox_del_of_wide8001 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
    (fun s hs => by
      have := hlm_root s hs
      cases s with
      | gamma4 _ => exact this
      | deriv _ _ => trivial
      | gamma3f _ _ _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h
      | cosDih _ _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h)
    (fun x _ htg => by
      rcases htg with ⟨F, hFmem, hFpos⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, hp, _⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hFmem
        rcases hspecs_ok s hs with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨k, hkS, hFpos⟩))
        · exact Or.inr (Or.inl ⟨hs, hFpos⟩)
      · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr (Or.inr (Or.inr hcgp))
      · cases hp)
    ⟨hsym_step cOxIdx1 (Or.inl rfl), hsym_step cOxIdx2 (Or.inr (Or.inl rfl)),
     hsym_step cOxIdx3 (Or.inr (Or.inr rfl))⟩
    (fun _ _ _ _ hc => by cases hc)
  intro x hx hdom hgt
  rcases hmain x hx (fun _ => hdom) with ⟨k, hkS, hle⟩ | hrest
  · exact absurd (hgt k hkS) (not_lt.mpr hle)
  · exact hrest

private theorem v4_fermat_cascade_5_rad2_y4 (cfg : RestFormulaCfg) (y1 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (hlm_all : cfg.lmMask 0 = true ∧ cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧
      cfg.lmMask 3 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hfbase : 0 < restGamma4F cfg (vec6 y1 2 2 (103 / 50) 2 2) ∨ yOfX rad2X y1 2 2 (103 / 50) 2 2 > 2)
    (hf6 : ∀ y6, 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 (103 / 50) 2 y6) ∨ 0 < restDerivTarget 5 cfg (vec6 y1 2 2 (103 / 50) 2 y6) ∨
      yOfX rad2X y1 2 2 (103 / 50) 2 y6 > 2)
    (hf56 : ∀ y5 y6, 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 (103 / 50) y5 y6) ∨
      (∃ k ∈ ({4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 (103 / 50) y5 y6)) ∨
      yOfX rad2X y1 2 2 (103 / 50) y5 y6 > 2)
    (hf36 : ∀ y3 y6, 2 < y3 → y3 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 (103 / 50) 2 y6) ∨
      (∃ k ∈ ({2, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 (103 / 50) 2 y6)) ∨
      yOfX rad2X y1 2 y3 (103 / 50) 2 y6 > 2)
    (hf35 : ∀ y3 y5, 2 < y3 → y3 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 (103 / 50) y5 2) ∨
      (∃ k ∈ ({2, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 (103 / 50) y5 2)) ∨
      yOfX rad2X y1 2 y3 (103 / 50) y5 2 > 2)
    (hf356 : ∀ y3 y5 y6, 2 < y3 → y3 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 (103 / 50) y5 y6) ∨
      (∃ k ∈ ({2, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 (103 / 50) y5 y6)) ∨
      yOfX rad2X y1 2 y3 (103 / 50) y5 y6 > 2)
    (hf2356 : ∀ y2 y3 y5 y6, 2 < y2 → y2 ≤ 2 * hminus → 2 < y3 → y3 ≤ 2 * hminus →
      2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 (103 / 50) y5 y6) ∨
      (∃ k ∈ ({1, 2, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 y2 y3 (103 / 50) y5 y6)) ∨
      yOfX rad2X y1 y2 y3 (103 / 50) y5 y6 > 2)
    (hf4 : ∀ y4, 103 / 50 < y4 → y4 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) ∨ 0 < restDerivTarget 3 cfg (vec6 y1 2 2 y4 2 2) ∨
      yOfX rad2X y1 2 2 y4 2 2 > 2)
    (hf46 : ∀ y4 y6, 103 / 50 < y4 → y4 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) ∨
      (∃ k ∈ ({3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 2 y6)) ∨
      yOfX rad2X y1 2 2 y4 2 y6 > 2)
    (hf456 : ∀ y4 y5 y6, 103 / 50 < y4 → y4 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) ∨
      (∃ k ∈ ({3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 y5 y6)) ∨
      yOfX rad2X y1 2 2 y4 y5 y6 > 2)
    (hf346 : ∀ y3 y4 y6, 2 < y3 → y3 ≤ 2 * hminus → 103 / 50 < y4 → y4 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) ∨
      (∃ k ∈ ({2, 3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 2 y6)) ∨
      yOfX rad2X y1 2 y3 y4 2 y6 > 2)
    (hf345 : ∀ y3 y4 y5, 2 < y3 → y3 ≤ 2 * hminus → 103 / 50 < y4 → y4 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) ∨
      (∃ k ∈ ({2, 3, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 2)) ∨
      yOfX rad2X y1 2 y3 y4 y5 2 > 2)
    (hf3456 : ∀ y3 y4 y5 y6, 2 < y3 → y3 ≤ 2 * hminus → 103 / 50 < y4 → y4 ≤ 2 * hminus →
      2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) ∨
      (∃ k ∈ ({2, 3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 y6)) ∨
      yOfX rad2X y1 2 y3 y4 y5 y6 > 2)
    (hf23456 : ∀ y2 y3 y4 y5 y6, 2 < y2 → y2 ≤ 2 * hminus → 2 < y3 → y3 ≤ 2 * hminus →
      103 / 50 < y4 → y4 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) ∨
      (∃ k ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 y2 y3 y4 y5 y6)) ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2) :
    ∀ y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      103 / 50 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let loA : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i = 3 then 103 / 50 else 2
  let G : (Fin 6 → ℝ) → Prop := fun x => yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2
  have hP_v4 : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, (0 < restGamma4F cfg (permAct p x) ∨ G (permAct p x)) → (0 < restGamma4F cfg x ∨ G x) := fun p hp x h => by
    rcases h with hF | hR
    · exact Or.inl (by rwa [restGamma4F_perm_V4 cfg p hp x] at hF)
    · exact Or.inr (by dsimp only [G] at hR ⊢; rwa [(v4_perm_invariants p hp x).2.1] at hR)
  have hvec : ∀ z : Fin 6 → ℝ, z = vec6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z => by
    funext i; fin_cases i <;> rfl
  have hdom_mk : ∀ z : Fin 6 → ℝ, z 0 = y1 →
      (∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), loA i ≤ z i ∧ z i ≤ 2 * hminus) → RestCornerDom z := by
    intro z hz0 hzw
    refine restCornerDom_of_bounds (by rw [hz0]; linarith [nb17_two_hminus_bounds.1]) (by rw [hz0]; linarith [two_h0_eq]) (fun i => ?_)
    by_cases hi0 : i = 0
    · subst hi0; rw [hz0]; exact ⟨by linarith [two_le_two_hminus], by linarith [two_h0_le_sqrt8]⟩
    · have hi_mem : i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)) := by
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hi0
        all_goals decide
      have hi := hzw i hi_mem
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hi0
      all_goals
        simp only [loA, Fin.reduceEq, ↓reduceIte] at hi
        exact ⟨by linarith, by linarith [two_hminus_le_sqrt8]⟩
  have hrun : ∀ (S : Finset (Fin 6)),
      (∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) →
      (∀ k ∈ S, ∀ x : Fin 6 → ℝ, x 0 = y1 →
        (∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), loA i ≤ x i ∧ x i ≤ (if i ∈ S then 2 * hminus else loA i)) →
        x k = loA k → 0 < restGamma4F cfg x ∨ G x) →
      (∀ x : Fin 6 → ℝ, x 0 = y1 →
        (∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), loA i ≤ x i ∧ x i ≤ (if i ∈ S then 2 * hminus else loA i)) →
        (∀ k ∈ S, loA k < x k) →
        0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨ G x) →
      ∀ x : Fin 6 → ℝ, x 0 = y1 →
        (∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), loA i ≤ x i ∧ x i ≤ (if i ∈ S then 2 * hminus else loA i)) →
        0 < restGamma4F cfg x ∨ G x := by
    intro S hS hfaces hbulk x hx0 hxb
    let a : Fin 6 → ℝ := loA
    let b : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i ∈ S then 2 * hminus else loA i
    have hbox_ok : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) →
        z 0 = y1 ∧ (∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), loA i ≤ z i ∧ z i ≤ (if i ∈ S then 2 * hminus else loA i)) := by
      intro z hz
      refine ⟨le_antisymm (by simpa [b] using (hz 0).2) (by simpa [a, loA] using (hz 0).1), fun i hi => ?_⟩
      have hne0 : i ≠ 0 := by fin_cases i <;> simp at hi <;> decide
      have hzi := hz i; simpa [a, b, hne0] using hzi
    have hbox_dom : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → RestCornerDom z := fun z hz => by
      obtain ⟨hz0, hzw⟩ := hbox_ok z hz
      exact hdom_mk z hz0 (fun i hi => ⟨(hzw i hi).1, le_trans (hzw i hi).2 (by
        split_ifs
        · exact le_rfl
        · rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
          · simp at hi
          all_goals
            simp only [loA, Fin.reduceEq, ↓reduceIte]; linarith [nb17_two_hminus_bounds.1])⟩)
    refine pos_of_downward_fermat_left (F := restGamma4F cfg) (G := G) (a := a) (b := b) (S := S)
      (restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (a i) (b i))
        (fun z hz i => by have hd := (hbox_dom z (fun j => hz j (Set.mem_univ j))).2.2.1 i; linarith)
        (fun z hz => (hbox_dom z (fun j => hz j (Set.mem_univ j))).2.2.2))
      (fun y z hyz hyb _ hGz => rad2Gt2_downward
        (hbox_dom y (fun i => ⟨le_trans (hyz i).1 (hyz i).2, hyb i⟩))
        (hbox_dom z (fun i => ⟨(hyz i).1, le_trans (hyz i).2 (hyb i)⟩))
        (fun i => (hyz i).2) hGz)
      (fun k hk z hz hzk => by obtain ⟨hz0, hzw⟩ := hbox_ok z hz; exact hfaces k hk z hz0 hzw hzk)
      (fun z hz hgt => by
        obtain ⟨hz0, hzw⟩ := hbox_ok z hz
        rcases hbulk z hz0 hzw hgt with hF | ⟨k, hk, hD⟩ | hR
        · exact Or.inl hF
        · right; right
          have hd := hbox_dom z hz
          have hlm_z : ∀ i : Fin 6, if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := fun i => by
            rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [hlm_all.1, ↓reduceIte, hz0]; exact h1h
            · have hi := hzw 1 (by decide)
              have hle : z 1 ≤ 2 * hminus := le_trans hi.2 (by split_ifs; exact le_rfl; simp only [loA, Fin.reduceEq, ↓reduceIte]; linarith [nb17_two_hminus_bounds.1])
              simp only [hlm_all.2.1, ↓reduceIte]; linarith [two_hminus_lt_two_h0]
            · have hi := hzw 2 (by decide)
              have hle : z 2 ≤ 2 * hminus := le_trans hi.2 (by split_ifs; exact le_rfl; simp only [loA, Fin.reduceEq, ↓reduceIte]; linarith [nb17_two_hminus_bounds.1])
              simp only [hlm_all.2.2.1, ↓reduceIte]; linarith [two_hminus_lt_two_h0]
            · have hi := hzw 3 (by decide)
              have hle : z 3 ≤ 2 * hminus := le_trans hi.2 (by split_ifs; exact le_rfl; simp only [loA, Fin.reduceEq, ↓reduceIte]; linarith [nb17_two_hminus_bounds.1])
              simp only [hlm_all.2.2.2.1, ↓reduceIte]; linarith [two_hminus_lt_two_h0]
            · have hi := hzw 4 (by decide)
              have hle : z 4 ≤ 2 * hminus := le_trans hi.2 (by split_ifs; exact le_rfl; simp only [loA, Fin.reduceEq, ↓reduceIte]; linarith [nb17_two_hminus_bounds.1])
              simp only [hlm_all.2.2.2.2.1, ↓reduceIte]; linarith [two_hminus_lt_two_h0]
            · have hi := hzw 5 (by decide)
              have hle : z 5 ≤ 2 * hminus := le_trans hi.2 (by split_ifs; exact le_rfl; simp only [loA, Fin.reduceEq, ↓reduceIte]; linarith [nb17_two_hminus_bounds.1])
              simp only [hlm_all.2.2.2.2.2, ↓reduceIte]; linarith [two_hminus_lt_two_h0]
          have hlmk : cfg.lmMask k = true := by
            rcases hS k hk with rfl | rfl | rfl | rfl | rfl
            · exact hlm_all.2.1
            · exact hlm_all.2.2.1
            · exact hlm_all.2.2.2.1
            · exact hlm_all.2.2.2.2.1
            · exact hlm_all.2.2.2.2.2
          have hdv := restGamma4F_hasDerivWithinAt_axis k cfg z (fun i => by linarith [(hd.2.2.1 i).1]) hd.2.2.2 hlm_z
            (fun h => by rw [hlmk] at h; cases h)
          exact ⟨k, hk, restDerivTarget k cfg z / Real.sqrt (deltaXY z),
            hdv, div_pos hD (Real.sqrt_pos.mpr hd.2.2.2)⟩
        · exact Or.inr (Or.inl hR))
      x (fun i => by
        by_cases hi : i = 0
        · subst hi; simp [a, b, loA, hx0]
        · have hmem : i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)) := by fin_cases i <;> first | exact absurd rfl hi | decide
          simpa [a, b, hi] using hxb i hmem)
  -- Helper to extract fixed coordinates
  have fix_eq : ∀ {S : Finset (Fin 6)} {x : Fin 6 → ℝ},
      (∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), loA i ≤ x i ∧ x i ≤ (if i ∈ S then 2 * hminus else loA i)) →
      ∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), i ∉ S → x i = loA i := fun hxb i hi hni => by
    have h := hxb i hi; simp only [if_neg hni] at h; exact le_antisymm h.2 h.1
  -- Level 0: S = ∅
  have hL0 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → x 2 = 2 → x 3 = 103 / 50 → x 4 = 2 → x 5 = 2 →
      0 < restGamma4F cfg x ∨ G x := fun x h0 h1 h2 h3 h4 h5 => by
    rw [hvec x, h0, h1, h2, h3, h4, h5]; exact hfbase
  -- Level 1 (y4 = 103/50): S = {5}, then V4 orbit -> {1}, {2}, {4}
  have h5 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → x 2 = 2 → x 3 = 103 / 50 → x 4 = 2 →
      2 ≤ x 5 → x 5 ≤ 2 * hminus → 0 < restGamma4F cfg x ∨ G x := by
    intro x h0 h1 h2 h3 h4 h5l h5h
    exact hrun {5} (by intro k hk; simp at hk; subst hk; exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (fun k hk z hz0 hzw hzk => by
        simp at hk; subst hk; simp [loA] at hzk
        exact hL0 z hz0 (fix_eq hzw 1 (by decide) (by decide)) (fix_eq hzw 2 (by decide) (by decide))
          (fix_eq hzw 3 (by decide) (by decide)) (fix_eq hzw 4 (by decide) (by decide)) hzk)
      (fun z hz0 hzw hgt => by
        have h1' := fix_eq hzw 1 (by decide) (by decide); have h2' := fix_eq hzw 2 (by decide) (by decide)
        have h3' := fix_eq hzw 3 (by decide) (by decide); have h4' := fix_eq hzw 4 (by decide) (by decide)
        have h5g := hgt 5 (by simp); have h5u := (hzw 5 (by decide)).2
        simp [loA] at h1' h2' h3' h4' h5g h5u
        rw [hvec z, hz0, h1', h2', h3', h4']
        rcases hf6 (z 5) h5g h5u with hF | hD | hR
        · exact Or.inl hF
        · exact Or.inr (Or.inl ⟨5, by simp, hD⟩)
        · exact Or.inr (Or.inr hR))
      x h0 (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, h1, h2, h3, h4, h5l, h5h])
  have h1 : ∀ x : Fin 6 → ℝ, x 0 = y1 → 2 ≤ x 1 → x 1 ≤ 2 * hminus → x 2 = 2 → x 3 = 103 / 50 → x 4 = 2 → x 5 = 2 →
      0 < restGamma4F cfg x ∨ G x := fun x h0 h1l' h1h' h2 h3 h4 h5' =>
    hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) x (h5 (permAct cOxIdx3 x) h0 h5' h4 h3 h2 h1l' h1h')
  have h2 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → 2 ≤ x 2 → x 2 ≤ 2 * hminus → x 3 = 103 / 50 → x 4 = 2 → x 5 = 2 →
      0 < restGamma4F cfg x ∨ G x := fun x h0 h1' h2l h2h h3 h4 h5' =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) x (h5 (permAct cOxIdx2 x) h0 h4 h5' h3 h1' h2l h2h)
  have h4 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → x 2 = 2 → x 3 = 103 / 50 → 2 ≤ x 4 → x 4 ≤ 2 * hminus → x 5 = 2 →
      0 < restGamma4F cfg x ∨ G x := fun x h0 h1' h2' h3 h4l h4h h5' =>
    hP_v4 cOxIdx1 (Or.inl rfl) x (h5 (permAct cOxIdx1 x) h0 h2' h1' h3 h5' h4l h4h)
  -- Level 2 (y4 = 103/50): {4,5}, {2,5}, {2,4} + V4 mirrors {1,2}, {1,4}, {1,5}
  have h45 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → x 2 = 2 → x 3 = 103 / 50 →
      2 ≤ x 4 → x 4 ≤ 2 * hminus → 2 ≤ x 5 → x 5 ≤ 2 * hminus → 0 < restGamma4F cfg x ∨ G x := by
    intro x h0 h1' h2' h3 h4l h4h h5l h5h
    exact hrun {4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> decide)
      (fun k hk z hz0 hzw hzk => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz2 := fix_eq hzw 2 (by decide) (by decide)
        have hz3 := fix_eq hzw 3 (by decide) (by decide); simp [loA] at hz1 hz2 hz3
        simp at hk; rcases hk with rfl | rfl
        · simp [loA] at hzk; exact h5 z hz0 hz1 hz2 hz3 hzk (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk; exact h4 z hz0 hz1 hz2 hz3 (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2) hzk)
      (fun z hz0 hzw hgt => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz2 := fix_eq hzw 2 (by decide) (by decide)
        have hz3 := fix_eq hzw 3 (by decide) (by decide); simp [loA] at hz1 hz2 hz3
        rw [hvec z, hz0, hz1, hz2, hz3]
        exact hf56 (z 4) (z 5) (by simpa [loA] using hgt 4 (by simp)) (by simpa using (hzw 4 (by decide)).2)
          (by simpa [loA] using hgt 5 (by simp)) (by simpa using (hzw 5 (by decide)).2))
      x h0 (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, h1', h2', h3, h4l, h4h, h5l, h5h])
  have h25 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → 2 ≤ x 2 → x 2 ≤ 2 * hminus → x 3 = 103 / 50 → x 4 = 2 →
      2 ≤ x 5 → x 5 ≤ 2 * hminus → 0 < restGamma4F cfg x ∨ G x := by
    intro x h0 h1' h2l h2h h3 h4' h5l h5h
    exact hrun {2, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> decide)
      (fun k hk z hz0 hzw hzk => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz3 := fix_eq hzw 3 (by decide) (by decide)
        have hz4 := fix_eq hzw 4 (by decide) (by decide); simp [loA] at hz1 hz3 hz4
        simp at hk; rcases hk with rfl | rfl
        · simp [loA] at hzk; exact h5 z hz0 hz1 hzk hz3 hz4 (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk; exact h2 z hz0 hz1 (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2) hz3 hz4 hzk)
      (fun z hz0 hzw hgt => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz3 := fix_eq hzw 3 (by decide) (by decide)
        have hz4 := fix_eq hzw 4 (by decide) (by decide); simp [loA] at hz1 hz3 hz4
        rw [hvec z, hz0, hz1, hz3, hz4]
        exact hf36 (z 2) (z 5) (by simpa [loA] using hgt 2 (by simp)) (by simpa using (hzw 2 (by decide)).2)
          (by simpa [loA] using hgt 5 (by simp)) (by simpa using (hzw 5 (by decide)).2))
      x h0 (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, h1', h2l, h2h, h3, h4', h5l, h5h])
  have h24 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → 2 ≤ x 2 → x 2 ≤ 2 * hminus → x 3 = 103 / 50 →
      2 ≤ x 4 → x 4 ≤ 2 * hminus → x 5 = 2 → 0 < restGamma4F cfg x ∨ G x := by
    intro x h0 h1' h2l h2h h3 h4l h4h h5'
    exact hrun {2, 4} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> decide)
      (fun k hk z hz0 hzw hzk => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz3 := fix_eq hzw 3 (by decide) (by decide)
        have hz5 := fix_eq hzw 5 (by decide) (by decide); simp [loA] at hz1 hz3 hz5
        simp at hk; rcases hk with rfl | rfl
        · simp [loA] at hzk; exact h4 z hz0 hz1 hzk hz3 (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2) hz5
        · simp [loA] at hzk; exact h2 z hz0 hz1 (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2) hz3 hzk hz5)
      (fun z hz0 hzw hgt => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz3 := fix_eq hzw 3 (by decide) (by decide)
        have hz5 := fix_eq hzw 5 (by decide) (by decide); simp [loA] at hz1 hz3 hz5
        rw [hvec z, hz0, hz1, hz3, hz5]
        exact hf35 (z 2) (z 4) (by simpa [loA] using hgt 2 (by simp)) (by simpa using (hzw 2 (by decide)).2)
          (by simpa [loA] using hgt 4 (by simp)) (by simpa using (hzw 4 (by decide)).2))
      x h0 (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, h1', h2l, h2h, h3, h4l, h4h, h5'])
  -- Level 3 (y4 = 103/50): {2,4,5}, then V4 orbit -> {1,4,5}, {1,2,5}, {1,2,4}
  have h245 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → 2 ≤ x 2 → x 2 ≤ 2 * hminus → x 3 = 103 / 50 →
      2 ≤ x 4 → x 4 ≤ 2 * hminus → 2 ≤ x 5 → x 5 ≤ 2 * hminus → 0 < restGamma4F cfg x ∨ G x := by
    intro x h0 h1' h2l h2h h3 h4l h4h h5l h5h
    exact hrun {2, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> decide)
      (fun k hk z hz0 hzw hzk => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz3 := fix_eq hzw 3 (by decide) (by decide)
        simp [loA] at hz1 hz3
        simp at hk; rcases hk with rfl | rfl | rfl
        · simp [loA] at hzk; exact h45 z hz0 hz1 hzk hz3 (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2)
            (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk; exact h25 z hz0 hz1 (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2) hz3 hzk
            (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk; exact h24 z hz0 hz1 (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2) hz3
            (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2) hzk)
      (fun z hz0 hzw hgt => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz3 := fix_eq hzw 3 (by decide) (by decide)
        simp [loA] at hz1 hz3
        rw [hvec z, hz0, hz1, hz3]
        exact hf356 (z 2) (z 4) (z 5) (by simpa [loA] using hgt 2 (by simp)) (by simpa using (hzw 2 (by decide)).2)
          (by simpa [loA] using hgt 4 (by simp)) (by simpa using (hzw 4 (by decide)).2)
          (by simpa [loA] using hgt 5 (by simp)) (by simpa using (hzw 5 (by decide)).2))
      x h0 (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, h1', h2l, h2h, h3, h4l, h4h, h5l, h5h])
  -- Level 4 (y4 = 103/50): {1,2,4,5}
  have h1245 : ∀ x : Fin 6 → ℝ, x 0 = y1 → 2 ≤ x 1 → x 1 ≤ 2 * hminus → 2 ≤ x 2 → x 2 ≤ 2 * hminus → x 3 = 103 / 50 →
      2 ≤ x 4 → x 4 ≤ 2 * hminus → 2 ≤ x 5 → x 5 ≤ 2 * hminus → 0 < restGamma4F cfg x ∨ G x := by
    intro x h0 h1l' h1h' h2l h2h h3 h4l h4h h5l h5h
    exact hrun {1, 2, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> decide)
      (fun k hk z hz0 hzw hzk => by
        have hz3 := fix_eq hzw 3 (by decide) (by decide); simp [loA] at hz3
        simp at hk; rcases hk with rfl | rfl | rfl | rfl
        · simp [loA] at hzk
          exact h245 z hz0 hzk (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2) hz3
            (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2)
            (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk
          exact hP_v4 cOxIdx1 (Or.inl rfl) z (h245 (permAct cOxIdx1 z) (by simpa [permAct, cOxIdx1, vec6] using hz0) (by simpa [permAct, cOxIdx1, vec6] using hzk)
            (by simpa [loA, permAct, cOxIdx1, vec6] using (hzw 1 (by decide)).1) (by simpa [permAct, cOxIdx1, vec6] using (hzw 1 (by decide)).2) (by simpa [permAct, cOxIdx1, vec6] using hz3)
            (by simpa [loA, permAct, cOxIdx1, vec6] using (hzw 5 (by decide)).1) (by simpa [permAct, cOxIdx1, vec6] using (hzw 5 (by decide)).2)
            (by simpa [loA, permAct, cOxIdx1, vec6] using (hzw 4 (by decide)).1) (by simpa [permAct, cOxIdx1, vec6] using (hzw 4 (by decide)).2))
        · simp [loA] at hzk
          exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) z (h245 (permAct cOxIdx2 z) (by simpa [permAct, cOxIdx2, vec6] using hz0) (by simpa [permAct, cOxIdx2, vec6] using hzk)
            (by simpa [loA, permAct, cOxIdx2, vec6] using (hzw 5 (by decide)).1) (by simpa [permAct, cOxIdx2, vec6] using (hzw 5 (by decide)).2) (by simpa [permAct, cOxIdx2, vec6] using hz3)
            (by simpa [loA, permAct, cOxIdx2, vec6] using (hzw 1 (by decide)).1) (by simpa [permAct, cOxIdx2, vec6] using (hzw 1 (by decide)).2)
            (by simpa [loA, permAct, cOxIdx2, vec6] using (hzw 2 (by decide)).1) (by simpa [permAct, cOxIdx2, vec6] using (hzw 2 (by decide)).2))
        · simp [loA] at hzk
          exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) z (h245 (permAct cOxIdx3 z) (by simpa [permAct, cOxIdx3, vec6] using hz0) (by simpa [permAct, cOxIdx3, vec6] using hzk)
            (by simpa [loA, permAct, cOxIdx3, vec6] using (hzw 4 (by decide)).1) (by simpa [permAct, cOxIdx3, vec6] using (hzw 4 (by decide)).2) (by simpa [permAct, cOxIdx3, vec6] using hz3)
            (by simpa [loA, permAct, cOxIdx3, vec6] using (hzw 2 (by decide)).1) (by simpa [permAct, cOxIdx3, vec6] using (hzw 2 (by decide)).2)
            (by simpa [loA, permAct, cOxIdx3, vec6] using (hzw 1 (by decide)).1) (by simpa [permAct, cOxIdx3, vec6] using (hzw 1 (by decide)).2)))
      (fun z hz0 hzw hgt => by
        have hz3 := fix_eq hzw 3 (by decide) (by decide); simp [loA] at hz3
        rw [hvec z, hz0, hz3]
        exact hf2356 (z 1) (z 2) (z 4) (z 5)
          (by simpa [loA] using hgt 1 (by simp)) (by simpa using (hzw 1 (by decide)).2)
          (by simpa [loA] using hgt 2 (by simp)) (by simpa using (hzw 2 (by decide)).2)
          (by simpa [loA] using hgt 4 (by simp)) (by simpa using (hzw 4 (by decide)).2)
          (by simpa [loA] using hgt 5 (by simp)) (by simpa using (hzw 5 (by decide)).2))
      x h0 (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, h1l', h1h', h2l, h2h, h3, h4l, h4h, h5l, h5h])
  -- Now lift y4 ∈ [103/50, 2*hminus]: {3}, {3,5}, {3,4,5}, {2,3,5}, {2,3,4}, {2,3,4,5}, {1,2,3,4,5}!
  have h3 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → x 2 = 2 → 103 / 50 ≤ x 3 → x 3 ≤ 2 * hminus → x 4 = 2 → x 5 = 2 →
      0 < restGamma4F cfg x ∨ G x := by
    intro x h0 h1' h2' h3l h3h h4' h5'
    exact hrun {3} (by intro k hk; simp at hk; subst hk; exact Or.inr (Or.inr (Or.inl rfl)))
      (fun k hk z hz0 hzw hzk => by
        simp at hk; subst hk; simp [loA] at hzk
        exact hL0 z hz0 (fix_eq hzw 1 (by decide) (by decide)) (fix_eq hzw 2 (by decide) (by decide)) hzk
          (fix_eq hzw 4 (by decide) (by decide)) (fix_eq hzw 5 (by decide) (by decide)))
      (fun z hz0 hzw hgt => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz2 := fix_eq hzw 2 (by decide) (by decide)
        have hz4 := fix_eq hzw 4 (by decide) (by decide); have hz5 := fix_eq hzw 5 (by decide) (by decide)
        simp [loA] at hz1 hz2 hz4 hz5
        rw [hvec z, hz0, hz1, hz2, hz4, hz5]
        rcases hf4 (z 3) (by simpa [loA] using hgt 3 (by simp)) (by simpa using (hzw 3 (by decide)).2) with hF | hD | hR
        · exact Or.inl hF
        · exact Or.inr (Or.inl ⟨3, by simp, hD⟩)
        · exact Or.inr (Or.inr hR))
      x h0 (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, h1', h2', h3l, h3h, h4', h5'])
  have h35 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → x 2 = 2 → 103 / 50 ≤ x 3 → x 3 ≤ 2 * hminus → x 4 = 2 →
      2 ≤ x 5 → x 5 ≤ 2 * hminus → 0 < restGamma4F cfg x ∨ G x := by
    intro x h0 h1' h2' h3l h3h h4' h5l h5h
    exact hrun {3, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> decide)
      (fun k hk z hz0 hzw hzk => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz2 := fix_eq hzw 2 (by decide) (by decide)
        have hz4 := fix_eq hzw 4 (by decide) (by decide); simp [loA] at hz1 hz2 hz4
        simp at hk; rcases hk with rfl | rfl
        · simp [loA] at hzk; exact h5 z hz0 hz1 hz2 hzk hz4 (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk; exact h3 z hz0 hz1 hz2 (by simpa [loA] using (hzw 3 (by decide)).1) (by simpa using (hzw 3 (by decide)).2) hz4 hzk)
      (fun z hz0 hzw hgt => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz2 := fix_eq hzw 2 (by decide) (by decide)
        have hz4 := fix_eq hzw 4 (by decide) (by decide); simp [loA] at hz1 hz2 hz4
        rw [hvec z, hz0, hz1, hz2, hz4]
        exact hf46 (z 3) (z 5) (by simpa [loA] using hgt 3 (by simp)) (by simpa using (hzw 3 (by decide)).2)
          (by simpa [loA] using hgt 5 (by simp)) (by simpa using (hzw 5 (by decide)).2))
      x h0 (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, h1', h2', h3l, h3h, h4', h5l, h5h])
  have h34 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → x 2 = 2 → 103 / 50 ≤ x 3 → x 3 ≤ 2 * hminus →
      2 ≤ x 4 → x 4 ≤ 2 * hminus → x 5 = 2 → 0 < restGamma4F cfg x ∨ G x := fun x h0 h1' h2' h3l h3h h4l h4h h5' =>
    hP_v4 cOxIdx1 (Or.inl rfl) x (h35 (permAct cOxIdx1 x) h0 h2' h1' h3l h3h h5' h4l h4h)
  have h23 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → 2 ≤ x 2 → x 2 ≤ 2 * hminus → 103 / 50 ≤ x 3 → x 3 ≤ 2 * hminus →
      x 4 = 2 → x 5 = 2 → 0 < restGamma4F cfg x ∨ G x := fun x h0 h1' h2l h2h h3l h3h h4' h5' =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) x (h35 (permAct cOxIdx2 x) h0 h4' h5' h3l h3h h1' h2l h2h)
  have h345 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → x 2 = 2 → 103 / 50 ≤ x 3 → x 3 ≤ 2 * hminus →
      2 ≤ x 4 → x 4 ≤ 2 * hminus → 2 ≤ x 5 → x 5 ≤ 2 * hminus → 0 < restGamma4F cfg x ∨ G x := by
    intro x h0 h1' h2' h3l h3h h4l h4h h5l h5h
    exact hrun {3, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> decide)
      (fun k hk z hz0 hzw hzk => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz2 := fix_eq hzw 2 (by decide) (by decide)
        simp [loA] at hz1 hz2
        simp at hk; rcases hk with rfl | rfl | rfl
        · simp [loA] at hzk; exact h45 z hz0 hz1 hz2 hzk (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2)
            (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk; exact h35 z hz0 hz1 hz2 (by simpa [loA] using (hzw 3 (by decide)).1) (by simpa using (hzw 3 (by decide)).2) hzk
            (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk; exact h34 z hz0 hz1 hz2 (by simpa [loA] using (hzw 3 (by decide)).1) (by simpa using (hzw 3 (by decide)).2)
            (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2) hzk)
      (fun z hz0 hzw hgt => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz2 := fix_eq hzw 2 (by decide) (by decide)
        simp [loA] at hz1 hz2
        rw [hvec z, hz0, hz1, hz2]
        exact hf456 (z 3) (z 4) (z 5) (by simpa [loA] using hgt 3 (by simp)) (by simpa using (hzw 3 (by decide)).2)
          (by simpa [loA] using hgt 4 (by simp)) (by simpa using (hzw 4 (by decide)).2)
          (by simpa [loA] using hgt 5 (by simp)) (by simpa using (hzw 5 (by decide)).2))
      x h0 (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, h1', h2', h3l, h3h, h4l, h4h, h5l, h5h])
  have h235 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → 2 ≤ x 2 → x 2 ≤ 2 * hminus → 103 / 50 ≤ x 3 → x 3 ≤ 2 * hminus →
      x 4 = 2 → 2 ≤ x 5 → x 5 ≤ 2 * hminus → 0 < restGamma4F cfg x ∨ G x := by
    intro x h0 h1' h2l h2h h3l h3h h4' h5l h5h
    exact hrun {2, 3, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> decide)
      (fun k hk z hz0 hzw hzk => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz4 := fix_eq hzw 4 (by decide) (by decide)
        simp [loA] at hz1 hz4
        simp at hk; rcases hk with rfl | rfl | rfl
        · simp [loA] at hzk; exact h35 z hz0 hz1 hzk (by simpa [loA] using (hzw 3 (by decide)).1) (by simpa using (hzw 3 (by decide)).2) hz4
            (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk; exact h25 z hz0 hz1 (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2) hzk hz4
            (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk; exact h23 z hz0 hz1 (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2)
            (by simpa [loA] using (hzw 3 (by decide)).1) (by simpa using (hzw 3 (by decide)).2) hz4 hzk)
      (fun z hz0 hzw hgt => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz4 := fix_eq hzw 4 (by decide) (by decide)
        simp [loA] at hz1 hz4
        rw [hvec z, hz0, hz1, hz4]
        exact hf346 (z 2) (z 3) (z 5) (by simpa [loA] using hgt 2 (by simp)) (by simpa using (hzw 2 (by decide)).2)
          (by simpa [loA] using hgt 3 (by simp)) (by simpa using (hzw 3 (by decide)).2)
          (by simpa [loA] using hgt 5 (by simp)) (by simpa using (hzw 5 (by decide)).2))
      x h0 (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, h1', h2l, h2h, h3l, h3h, h4', h5l, h5h])
  have h234 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → 2 ≤ x 2 → x 2 ≤ 2 * hminus → 103 / 50 ≤ x 3 → x 3 ≤ 2 * hminus →
      2 ≤ x 4 → x 4 ≤ 2 * hminus → x 5 = 2 → 0 < restGamma4F cfg x ∨ G x := by
    intro x h0 h1' h2l h2h h3l h3h h4l h4h h5'
    exact hrun {2, 3, 4} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> decide)
      (fun k hk z hz0 hzw hzk => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz5 := fix_eq hzw 5 (by decide) (by decide)
        simp [loA] at hz1 hz5
        simp at hk; rcases hk with rfl | rfl | rfl
        · simp [loA] at hzk; exact h34 z hz0 hz1 hzk (by simpa [loA] using (hzw 3 (by decide)).1) (by simpa using (hzw 3 (by decide)).2)
            (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2) hz5
        · simp [loA] at hzk; exact h24 z hz0 hz1 (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2) hzk
            (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2) hz5
        · simp [loA] at hzk; exact h23 z hz0 hz1 (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2)
            (by simpa [loA] using (hzw 3 (by decide)).1) (by simpa using (hzw 3 (by decide)).2) hzk hz5)
      (fun z hz0 hzw hgt => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); have hz5 := fix_eq hzw 5 (by decide) (by decide)
        simp [loA] at hz1 hz5
        rw [hvec z, hz0, hz1, hz5]
        exact hf345 (z 2) (z 3) (z 4) (by simpa [loA] using hgt 2 (by simp)) (by simpa using (hzw 2 (by decide)).2)
          (by simpa [loA] using hgt 3 (by simp)) (by simpa using (hzw 3 (by decide)).2)
          (by simpa [loA] using hgt 4 (by simp)) (by simpa using (hzw 4 (by decide)).2))
      x h0 (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, h1', h2l, h2h, h3l, h3h, h4l, h4h, h5'])
  have h2345 : ∀ x : Fin 6 → ℝ, x 0 = y1 → x 1 = 2 → 2 ≤ x 2 → x 2 ≤ 2 * hminus → 103 / 50 ≤ x 3 → x 3 ≤ 2 * hminus →
      2 ≤ x 4 → x 4 ≤ 2 * hminus → 2 ≤ x 5 → x 5 ≤ 2 * hminus → 0 < restGamma4F cfg x ∨ G x := by
    intro x h0 h1' h2l h2h h3l h3h h4l h4h h5l h5h
    exact hrun {2, 3, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> decide)
      (fun k hk z hz0 hzw hzk => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); simp [loA] at hz1
        simp at hk; rcases hk with rfl | rfl | rfl | rfl
        · simp [loA] at hzk; exact h345 z hz0 hz1 hzk (by simpa [loA] using (hzw 3 (by decide)).1) (by simpa using (hzw 3 (by decide)).2)
            (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2)
            (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk; exact h245 z hz0 hz1 (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2) hzk
            (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2)
            (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk; exact h235 z hz0 hz1 (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2)
            (by simpa [loA] using (hzw 3 (by decide)).1) (by simpa using (hzw 3 (by decide)).2) hzk
            (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
        · simp [loA] at hzk; exact h234 z hz0 hz1 (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2)
            (by simpa [loA] using (hzw 3 (by decide)).1) (by simpa using (hzw 3 (by decide)).2)
            (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2) hzk)
      (fun z hz0 hzw hgt => by
        have hz1 := fix_eq hzw 1 (by decide) (by decide); simp [loA] at hz1
        rw [hvec z, hz0, hz1]
        exact hf3456 (z 2) (z 3) (z 4) (z 5)
          (by simpa [loA] using hgt 2 (by simp)) (by simpa using (hzw 2 (by decide)).2)
          (by simpa [loA] using hgt 3 (by simp)) (by simpa using (hzw 3 (by decide)).2)
          (by simpa [loA] using hgt 4 (by simp)) (by simpa using (hzw 4 (by decide)).2)
          (by simpa [loA] using hgt 5 (by simp)) (by simpa using (hzw 5 (by decide)).2))
      x h0 (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, h1', h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h])
  -- Top level {1,2,3,4,5}:
  intro y2 y3 y4 y5 y6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  exact hrun {1, 2, 3, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun k hk z hz0 hzw hzk => by
      simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl
      · simp [loA] at hzk
        exact h2345 z hz0 hzk (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2)
          (by simpa [loA] using (hzw 3 (by decide)).1) (by simpa using (hzw 3 (by decide)).2)
          (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2)
          (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
      · simp [loA] at hzk
        exact hP_v4 cOxIdx1 (Or.inl rfl) z (h2345 (permAct cOxIdx1 z) (by simpa [permAct, cOxIdx1, vec6] using hz0) (by simpa [permAct, cOxIdx1, vec6] using hzk)
          (by simpa [loA, permAct, cOxIdx1, vec6] using (hzw 1 (by decide)).1) (by simpa [permAct, cOxIdx1, vec6] using (hzw 1 (by decide)).2)
          (by simpa [loA, permAct, cOxIdx1, vec6] using (hzw 3 (by decide)).1) (by simpa [permAct, cOxIdx1, vec6] using (hzw 3 (by decide)).2)
          (by simpa [loA, permAct, cOxIdx1, vec6] using (hzw 5 (by decide)).1) (by simpa [permAct, cOxIdx1, vec6] using (hzw 5 (by decide)).2)
          (by simpa [loA, permAct, cOxIdx1, vec6] using (hzw 4 (by decide)).1) (by simpa [permAct, cOxIdx1, vec6] using (hzw 4 (by decide)).2))
      · simp [loA] at hzk
        exact h1245 z hz0 (by simpa [loA] using (hzw 1 (by decide)).1) (by simpa using (hzw 1 (by decide)).2)
          (by simpa [loA] using (hzw 2 (by decide)).1) (by simpa using (hzw 2 (by decide)).2) hzk
          (by simpa [loA] using (hzw 4 (by decide)).1) (by simpa using (hzw 4 (by decide)).2)
          (by simpa [loA] using (hzw 5 (by decide)).1) (by simpa using (hzw 5 (by decide)).2)
      · simp [loA] at hzk
        exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) z (h2345 (permAct cOxIdx2 z) (by simpa [permAct, cOxIdx2, vec6] using hz0) (by simpa [permAct, cOxIdx2, vec6] using hzk)
          (by simpa [loA, permAct, cOxIdx2, vec6] using (hzw 5 (by decide)).1) (by simpa [permAct, cOxIdx2, vec6] using (hzw 5 (by decide)).2)
          (by simpa [loA, permAct, cOxIdx2, vec6] using (hzw 3 (by decide)).1) (by simpa [permAct, cOxIdx2, vec6] using (hzw 3 (by decide)).2)
          (by simpa [loA, permAct, cOxIdx2, vec6] using (hzw 1 (by decide)).1) (by simpa [permAct, cOxIdx2, vec6] using (hzw 1 (by decide)).2)
          (by simpa [loA, permAct, cOxIdx2, vec6] using (hzw 2 (by decide)).1) (by simpa [permAct, cOxIdx2, vec6] using (hzw 2 (by decide)).2))
      · simp [loA] at hzk
        exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) z (h2345 (permAct cOxIdx3 z) (by simpa [permAct, cOxIdx3, vec6] using hz0) (by simpa [permAct, cOxIdx3, vec6] using hzk)
          (by simpa [loA, permAct, cOxIdx3, vec6] using (hzw 4 (by decide)).1) (by simpa [permAct, cOxIdx3, vec6] using (hzw 4 (by decide)).2)
          (by simpa [loA, permAct, cOxIdx3, vec6] using (hzw 3 (by decide)).1) (by simpa [permAct, cOxIdx3, vec6] using (hzw 3 (by decide)).2)
          (by simpa [loA, permAct, cOxIdx3, vec6] using (hzw 2 (by decide)).1) (by simpa [permAct, cOxIdx3, vec6] using (hzw 2 (by decide)).2)
          (by simpa [loA, permAct, cOxIdx3, vec6] using (hzw 1 (by decide)).1) (by simpa [permAct, cOxIdx3, vec6] using (hzw 1 (by decide)).2)))
    (fun z hz0 hzw hgt => by
      rw [hvec z, hz0]
      exact hf23456 (z 1) (z 2) (z 3) (z 4) (z 5)
        (by simpa [loA] using hgt 1 (by simp)) (by simpa using (hzw 1 (by decide)).2)
        (by simpa [loA] using hgt 2 (by simp)) (by simpa using (hzw 2 (by decide)).2)
        (by simpa [loA] using hgt 3 (by simp)) (by simpa using (hzw 3 (by decide)).2)
        (by simpa [loA] using hgt 4 (by simp)) (by simpa using (hzw 4 (by decide)).2)
        (by simpa [loA] using hgt 5 (by simp)) (by simpa using (hzw 5 (by decide)).2))
    (vec6 y1 y2 y3 y4 y5 y6) rfl
    (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h])

private theorem partE2_m1_y4ge206 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 103 / 50 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG true true true true true true
  have hdom_mk : ∀ a2 a3 a4 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      103 / 50 ≤ a4 → a4 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      RestCornerDom (vec6 y1 a2 a3 a4 a5 a6) := fun a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h =>
    restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_h0_eq]) (fun i => by
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_h0_le_sqrt8, two_hminus_le_sqrt8])
  have hlm_b : ∀ b : CBox6, (qrToQ (b.hi 0) : ℝ) ≤ 63 / 25 →
      (∀ i : Fin 6, i ≠ 0 → (qrToQ (b.hi i) : ℝ) ≤ 15397 / 6250) → BoxLmOK cfg b := by
    intro b h0h hwh x hx i
    by_cases hi : i = 0
    · subst hi; have hxi := (hx 0).2; simp only [tBox, tQR_toQ_eq_qrToQ, cfg, cfgG, vec6, ↓reduceIte] at hxi ⊢; linarith [two_h0_rat]
    · have hxi := (hx i).2; simp only [tBox, tQR_toQ_eq_qrToQ] at hxi; have hw := hwh i hi
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      all_goals
        simp only [cfg, cfgG, vec6, ↓reduceIte]; linarith [two_h0_rat]
  have hres := v4_fermat_cascade_5_rad2_y4 cfg y1 h1l h1h ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by -- fbase: (y1, 2, 2, 103/50, 2, 2)
      exact eval_gamma4_sym_rad2 cfg .v4
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23456_fbase_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23456_fbase_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23456_fbase_ok_any
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23456_fbase_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23456_fbase_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23456_fbase_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23456_fbase_box, vec6, qrToQ_toR]⟩
        (hlm_b _ (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23456_fbase_box, vec6, qrToQ_toR])
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23456_fbase_box, vec6, qrToQ_toR]))
        (vec6 y1 2 2 (103 / 50) 2 2)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23456_fbase_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_h0_rat])
        (hdom_mk 2 2 (103 / 50) 2 2 le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl (by linarith [nb17_two_hminus_bounds.1]) le_rfl two_le_two_hminus le_rfl two_le_two_hminus))
    (fun a6 ha6l ha6h => by -- f6 = p2345_f6
      rcases fermat_v4_rad2_face_eval5 cfg {5} [RestDagSpec.deriv 5 cfg, RestDagSpec.gamma4 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2345_f6_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2345_f6_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2345_f6_ok_any
        (by intro k hk; simp at hk; subst hk; decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hni | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2345_f6_box, vec6, qrToQ_toR])
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨5, by simp, rfl⟩; exact Or.inr rfl)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2345_f6_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2345_f6_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2345_f6_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2345_f6_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; rcases hs with rfl | rfl; trivial; exact hlm_b _ (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2345_f6_box, vec6, qrToQ_toR]) (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2345_f6_box, vec6, qrToQ_toR]))
        (vec6 y1 2 2 (103 / 50) 2 a6)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2345_f6_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk 2 2 (103 / 50) 2 a6 le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl (by linarith [nb17_two_hminus_bounds.1]) le_rfl two_le_two_hminus (le_of_lt ha6l) ha6h)
        (by intro k hk; simp at hk; subst hk; simpa [vec6] using ha6l) with ⟨_, hF⟩ | ⟨k, hk, hD⟩ | hR
      · exact Or.inl hF
      · simp at hk; subst hk; exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    (fun a5 a6 ha5l ha5h ha6l ha6h => by -- f56 = p234_f56
      rcases fermat_v4_rad2_face_eval5 cfg {4, 5} [RestDagSpec.deriv 4 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p234_f56_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p234_f56_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p234_f56_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hni | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p234_f56_box, vec6, qrToQ_toR])
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨4, by simp, rfl⟩)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p234_f56_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p234_f56_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p234_f56_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p234_f56_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; subst hs; trivial)
        (vec6 y1 2 2 (103 / 50) a5 a6)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p234_f56_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk 2 2 (103 / 50) a5 a6 le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl (by linarith [nb17_two_hminus_bounds.1]) (le_of_lt ha5l) ha5h (le_of_lt ha6l) ha6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simpa [vec6]) with ⟨_, hF⟩ | hD | hR
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    (fun a3 a6 ha3l ha3h ha6l ha6h => by -- f36 = p245_f36
      rcases fermat_v4_rad2_face_eval5 cfg {2, 5} [RestDagSpec.deriv 2 cfg, RestDagSpec.gamma4 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p245_f36_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p245_f36_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p245_f36_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hni | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p245_f36_box, vec6, qrToQ_toR])
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by simp, rfl⟩; exact Or.inr rfl)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p245_f36_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p245_f36_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p245_f36_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p245_f36_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; rcases hs with rfl | rfl; trivial; exact hlm_b _ (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p245_f36_box, vec6, qrToQ_toR]) (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p245_f36_box, vec6, qrToQ_toR]))
        (vec6 y1 2 a3 (103 / 50) 2 a6)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p245_f36_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk 2 a3 (103 / 50) 2 a6 le_rfl two_le_two_hminus (le_of_lt ha3l) ha3h le_rfl (by linarith [nb17_two_hminus_bounds.1]) le_rfl two_le_two_hminus (le_of_lt ha6l) ha6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simpa [vec6]) with ⟨_, hF⟩ | hD | hR
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    (fun a3 a5 ha3l ha3h ha5l ha5h => by -- f35 = p246_f35
      rcases fermat_v4_rad2_face_eval5 cfg {2, 4} [RestDagSpec.deriv 2 cfg, RestDagSpec.gamma4 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p246_f35_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p246_f35_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p246_f35_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hni | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p246_f35_box, vec6, qrToQ_toR])
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by simp, rfl⟩; exact Or.inr rfl)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p246_f35_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p246_f35_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p246_f35_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p246_f35_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; rcases hs with rfl | rfl; trivial; exact hlm_b _ (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p246_f35_box, vec6, qrToQ_toR]) (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p246_f35_box, vec6, qrToQ_toR]))
        (vec6 y1 2 a3 (103 / 50) a5 2)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p246_f35_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk 2 a3 (103 / 50) a5 2 le_rfl two_le_two_hminus (le_of_lt ha3l) ha3h le_rfl (by linarith [nb17_two_hminus_bounds.1]) (le_of_lt ha5l) ha5h le_rfl two_le_two_hminus)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simpa [vec6]) with ⟨_, hF⟩ | hD | hR
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    (fun a3 a5 a6 ha3l ha3h ha5l ha5h ha6l ha6h => by -- f356 = p24_f356
      rcases fermat_v4_rad2_face_eval5 cfg {2, 4, 5} [RestDagSpec.deriv 4 cfg, RestDagSpec.deriv 2 cfg, RestDagSpec.deriv 5 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p24_f356_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p24_f356_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p24_f356_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hni | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p24_f356_box, vec6, qrToQ_toR])
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨4, by simp, rfl⟩; exact Or.inl ⟨2, by simp, rfl⟩; exact Or.inl ⟨5, by simp, rfl⟩)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p24_f356_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p24_f356_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p24_f356_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p24_f356_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl <;> trivial)
        (vec6 y1 2 a3 (103 / 50) a5 a6)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p24_f356_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk 2 a3 (103 / 50) a5 a6 le_rfl two_le_two_hminus (le_of_lt ha3l) ha3h le_rfl (by linarith [nb17_two_hminus_bounds.1]) (le_of_lt ha5l) ha5h (le_of_lt ha6l) ha6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simpa [vec6]) with ⟨_, hF⟩ | hD | hR
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    (fun a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h => by -- f2356 = p4_f2356
      rcases fermat_v4_rad2_face_eval5 cfg {1, 2, 4, 5} [RestDagSpec.deriv 1 cfg, RestDagSpec.deriv 2 cfg, RestDagSpec.deriv 5 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p4_f2356_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p4_f2356_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p4_f2356_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> exact absurd (by simp) hni)
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨1, by simp, rfl⟩; exact Or.inl ⟨2, by simp, rfl⟩; exact Or.inl ⟨5, by simp, rfl⟩)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p4_f2356_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p4_f2356_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p4_f2356_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p4_f2356_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl <;> trivial)
        (vec6 y1 a2 a3 (103 / 50) a5 a6)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p4_f2356_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk a2 a3 (103 / 50) a5 a6 (le_of_lt ha2l) ha2h (le_of_lt ha3l) ha3h le_rfl (by linarith [nb17_two_hminus_bounds.1]) (le_of_lt ha5l) ha5h (le_of_lt ha6l) ha6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simpa [vec6]) with ⟨_, hF⟩ | hD | hR
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    (fun a4 ha4l ha4h => by -- f4 = p2356_f4
      rcases fermat_v4_rad2_face_eval5 cfg {3} [RestDagSpec.deriv 3 cfg, RestDagSpec.gamma4 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2356_f4_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2356_f4_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2356_f4_ok_any
        (by intro k hk; simp at hk; subst hk; decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hni | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2356_f4_box, vec6, qrToQ_toR])
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨3, by simp, rfl⟩; exact Or.inr rfl)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2356_f4_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2356_f4_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2356_f4_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2356_f4_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; rcases hs with rfl | rfl; trivial; exact hlm_b _ (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2356_f4_box, vec6, qrToQ_toR]) (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2356_f4_box, vec6, qrToQ_toR]))
        (vec6 y1 2 2 a4 2 2)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2356_f4_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk 2 2 a4 2 2 le_rfl two_le_two_hminus le_rfl two_le_two_hminus (le_of_lt ha4l) ha4h le_rfl two_le_two_hminus le_rfl two_le_two_hminus)
        (by intro k hk; simp at hk; subst hk; simpa [vec6] using ha4l) with ⟨_, hF⟩ | ⟨k, hk, hD⟩ | hR
      · exact Or.inl hF
      · simp at hk; subst hk; exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    (fun a4 a6 ha4l ha4h ha6l ha6h => by -- f46 = p235_f46
      rcases fermat_v4_rad2_face_eval5 cfg {3, 5} [RestDagSpec.deriv 3 cfg, RestDagSpec.deriv 5 cfg, RestDagSpec.gamma4 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p235_f46_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p235_f46_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p235_f46_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hni | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p235_f46_box, vec6, qrToQ_toR])
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨3, by simp, rfl⟩; exact Or.inl ⟨5, by simp, rfl⟩; exact Or.inr rfl)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p235_f46_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p235_f46_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p235_f46_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p235_f46_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl; trivial; trivial; exact hlm_b _ (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p235_f46_box, vec6, qrToQ_toR]) (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p235_f46_box, vec6, qrToQ_toR]))
        (vec6 y1 2 2 a4 2 a6)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p235_f46_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk 2 2 a4 2 a6 le_rfl two_le_two_hminus le_rfl two_le_two_hminus (le_of_lt ha4l) ha4h le_rfl two_le_two_hminus (le_of_lt ha6l) ha6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simpa [vec6]) with ⟨_, hF⟩ | hD | hR
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    (fun a4 a5 a6 ha4l ha4h ha5l ha5h ha6l ha6h => by -- f456 = p23_f456
      rcases fermat_v4_rad2_face_eval5 cfg {3, 4, 5} [RestDagSpec.deriv 3 cfg, RestDagSpec.deriv 4 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23_f456_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23_f456_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23_f456_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hni | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23_f456_box, vec6, qrToQ_toR])
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨3, by simp, rfl⟩; exact Or.inl ⟨4, by simp, rfl⟩)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23_f456_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23_f456_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23_f456_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23_f456_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> trivial)
        (vec6 y1 2 2 a4 a5 a6)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p23_f456_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk 2 2 a4 a5 a6 le_rfl two_le_two_hminus le_rfl two_le_two_hminus (le_of_lt ha4l) ha4h (le_of_lt ha5l) ha5h (le_of_lt ha6l) ha6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simpa [vec6]) with ⟨_, hF⟩ | hD | hR
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    (fun a3 a4 a6 ha3l ha3h ha4l ha4h ha6l ha6h => by -- f346 = p25_f346
      rcases fermat_v4_rad2_face_eval5 cfg {2, 3, 5} [RestDagSpec.deriv 2 cfg, RestDagSpec.deriv 3 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p25_f346_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p25_f346_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p25_f346_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hni | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p25_f346_box, vec6, qrToQ_toR])
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by simp, rfl⟩; exact Or.inl ⟨3, by simp, rfl⟩)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p25_f346_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p25_f346_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p25_f346_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p25_f346_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> trivial)
        (vec6 y1 2 a3 a4 2 a6)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p25_f346_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk 2 a3 a4 2 a6 le_rfl two_le_two_hminus (le_of_lt ha3l) ha3h (le_of_lt ha4l) ha4h le_rfl two_le_two_hminus (le_of_lt ha6l) ha6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simpa [vec6]) with ⟨_, hF⟩ | hD | hR
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    (fun a3 a4 a5 ha3l ha3h ha4l ha4h ha5l ha5h => by -- f345 = p26_f345
      rcases fermat_v4_rad2_face_eval5 cfg {2, 3, 4} [RestDagSpec.deriv 2 cfg, RestDagSpec.deriv 3 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p26_f345_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p26_f345_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p26_f345_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hni | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p26_f345_box, vec6, qrToQ_toR])
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by simp, rfl⟩; exact Or.inl ⟨3, by simp, rfl⟩)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p26_f345_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p26_f345_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p26_f345_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p26_f345_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; rcases hs with rfl | rfl <;> trivial)
        (vec6 y1 2 a3 a4 a5 2)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p26_f345_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk 2 a3 a4 a5 2 le_rfl two_le_two_hminus (le_of_lt ha3l) ha3h (le_of_lt ha4l) ha4h (le_of_lt ha5l) ha5h le_rfl two_le_two_hminus)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simpa [vec6]) with ⟨_, hF⟩ | hD | hR
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    (fun a3 a4 a5 a6 ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h => by -- f3456 = p2_f3456
      rcases fermat_v4_rad2_face_eval5 cfg {2, 3, 4, 5}
        [RestDagSpec.deriv 3 cfg, RestDagSpec.deriv 2 cfg, RestDagSpec.deriv 4 cfg, RestDagSpec.deriv 5 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2_f3456_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2_f3456_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2_f3456_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) hni | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2_f3456_box, vec6, qrToQ_toR])
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl; exact Or.inl ⟨3, by simp, rfl⟩; exact Or.inl ⟨2, by simp, rfl⟩; exact Or.inl ⟨4, by simp, rfl⟩; exact Or.inl ⟨5, by simp, rfl⟩)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2_f3456_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2_f3456_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2_f3456_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2_f3456_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl | rfl <;> trivial)
        (vec6 y1 2 a3 a4 a5 a6)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_p2_f3456_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk 2 a3 a4 a5 a6 le_rfl two_le_two_hminus (le_of_lt ha3l) ha3h (le_of_lt ha4l) ha4h (le_of_lt ha5l) ha5h (le_of_lt ha6l) ha6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simpa [vec6]) with ⟨_, hF⟩ | hD | hR
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    (fun a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h => by -- f23456 = pnone_f23456
      rcases fermat_v4_rad2_face_eval5 cfg {1, 2, 3, 4, 5}
        [RestDagSpec.deriv 1 cfg, RestDagSpec.deriv 2 cfg, RestDagSpec.deriv 3 cfg, RestDagSpec.deriv 5 cfg]
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_pnone_f23456_box Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_pnone_f23456_tree
        Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_pnone_f23456_ok_any
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide)
        (fun i hi hni => by rcases hi with rfl | rfl | rfl | rfl <;> exact absurd (by simp) hni)
        ⟨rfl, rfl, rfl, rfl⟩
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl; exact Or.inl ⟨1, by simp, rfl⟩; exact Or.inl ⟨2, by simp, rfl⟩; exact Or.inl ⟨3, by simp, rfl⟩; exact Or.inl ⟨5, by simp, rfl⟩)
        ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_pnone_f23456_box, vec6, qrToQ_toR],
         by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_pnone_f23456_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_pnone_f23456_box, vec6, qrToQ_toR],
         fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_pnone_f23456_box, vec6, qrToQ_toR]⟩
        (fun s hs => by simp at hs; rcases hs with rfl | rfl | rfl | rfl <;> trivial)
        (vec6 y1 a2 a3 a4 a5 a6)
        (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_y4ge206_pnone_f23456_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hdom_mk a2 a3 a4 a5 a6 (le_of_lt ha2l) ha2h (le_of_lt ha3l) ha3h (le_of_lt ha4l) ha4h (le_of_lt ha5l) ha5h (le_of_lt ha6l) ha6h)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> simpa [vec6]) with ⟨_, hF⟩ | hD | hR
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr hR))
    y2 y3 y4 y5 y6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rw [cfgG_eq] at hres; simpa [vec6] using hres

private theorem partE2_m1_pin_y4_to_2 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 103 / 50) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hface : gamma4fgcy y1 y2 y3 2 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 2 y5 y6 > 2) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  let cfg := cfgG true true true true true true
  have hsym : SymInvariant .v4 (RestTreeGoal [restDerivTarget 3 cfg] [.rad2Gt2] []) := by
    have hp : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
        ∀ z : Fin 6 → ℝ, RestTreeGoal [restDerivTarget 3 cfg] [.rad2Gt2] [] (permAct p z) →
          RestTreeGoal [restDerivTarget 3 cfg] [.rad2Gt2] [] z := fun p hp z hz => by
      have hp3 : p 3 = 3 := by rcases hp with rfl | rfl | rfl <;> rfl
      have hlm_p : ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i := fun i => by
        rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl
      rcases hz with ⟨F, hFm, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · simp at hFm; subst hFm
        rw [restDerivTarget_perm_V4_all 3 cfg p hp hlm_p z, hp3] at hFp
        exact Or.inl ⟨_, List.mem_singleton.mpr rfl, hFp⟩
      · simp at hcg; subst hcg
        exact Or.inr (Or.inl ⟨.rad2Gt2, List.mem_singleton.mpr rfl, by dsimp only [cornerGuardProp] at hcgp ⊢; rwa [(v4_perm_invariants p hp z).2.1] at hcgp⟩)
      · cases ho
    exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr (Or.inr rfl))⟩
  have hd4 : ∀ t : ℝ, 2 ≤ t → t ≤ y4 →
      0 < restDerivTarget 3 cfg (vec6 y1 y2 y3 t y5 y6) ∨ yOfX rad2X y1 y2 y3 t y5 y6 > 2 := fun t htl hth => by
    have h := restDeriv_tree_sound_any 3 cfg [.rad2Gt2] [] .v4
      Shards.nliRestGLFVCVK4.partE2_m1_d4_206_box Shards.nliRestGLFVCVK4.partE2_m1_d4_206_tree
      Shards.nliRestGLFVCVK4.partE2_m1_d4_206_ok_any
      (fun _ => restBoxDom_of_rat
        (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_d4_206_box, vec6, qrToQ_toR])
        (fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_d4_206_box, vec6, qrToQ_toR]))
      (tBox_pos_of_ge2 (fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_d4_206_box, vec6, qrToQ_toR]))
      (tBox_del_of_wide8001
        (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_d4_206_box, vec6, qrToQ_toR])
        (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_d4_206_box, vec6, qrToQ_toR])
        (fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_d4_206_box, vec6, qrToQ_toR])
        (fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_d4_206_box, vec6, qrToQ_toR]))
      hsym (vec6 y1 y2 y3 t y5 y6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_d4_206_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
      (fun _ => restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_h0_eq]) (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_h0_le_sqrt8, two_hminus_le_sqrt8, nb17_two_hminus_bounds.1]))
    rcases h with ⟨F, hFm, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
    · simp at hFm; subst hFm; exact Or.inl hFp
    · simp at hcg; subst hcg; exact Or.inr hcgp
    · cases ho
  let a := vec6 y1 y2 y3 2 y5 y6
  let b := vec6 y1 y2 y3 y4 y5 y6
  have hEq : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → z = vec6 y1 y2 y3 (z 3) y5 y6 := fun z hz => by
    funext i; have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp only [a, b, vec6] at hzi ⊢; exact le_antisymm hzi.2 hzi.1)
  have hdom : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → RestCornerDom z := fun z hz => by
    rw [hEq z hz]
    exact restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_h0_eq]) (fun i => by
      have hz3 := hz 3; simp only [a, b, vec6] at hz3
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_h0_le_sqrt8, two_hminus_le_sqrt8, nb17_two_hminus_bounds.1])
  have hres := pos_of_downward_fermat_left (F := restGamma4F cfg)
    (G := fun x => yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) (a := a) (b := b) (S := {3})
    (restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (a i) (b i))
      (fun z hz i => by linarith [((hdom z (fun j => hz j (Set.mem_univ j))).2.2.1 i).1])
      (fun z hz => (hdom z (fun j => hz j (Set.mem_univ j))).2.2.2))
    (fun y z hyz hyb _ hGz => rad2Gt2_downward
      (hdom y (fun i => ⟨le_trans (hyz i).1 (hyz i).2, hyb i⟩))
      (hdom z (fun i => ⟨(hyz i).1, le_trans (hyz i).2 (hyb i)⟩))
      (fun i => (hyz i).2) hGz)
    (fun k hk z hz hzk => by
      simp at hk; subst hk; simp [a, vec6] at hzk
      rw [hEq z hz, hzk, cfgG_eq]; exact hface)
    (fun z hz _ => by
      have hz3 := hz 3; simp [a, b, vec6] at hz3
      rcases hd4 (z 3) hz3.1 hz3.2 with hD | hR
      · rw [← hEq z hz] at hD
        have hd := hdom z hz
        have hlm_z : ∀ i : Fin 6, if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := fun i => by
          rw [hEq z hz]; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [cfg, cfgG, vec6, ↓reduceIte] <;> linarith [two_hminus_lt_two_h0, nb17_two_hminus_bounds.1]
        have hdv := restGamma4F_hasDerivWithinAt_axis 3 cfg z (fun i => by linarith [(hd.2.2.1 i).1]) hd.2.2.2 hlm_z (by simp [cfg, cfgG, vec6])
        exact Or.inr (Or.inr ⟨3, by simp, restDerivTarget 3 cfg z / Real.sqrt (deltaXY z),
          hdv, div_pos hD (Real.sqrt_pos.mpr hd.2.2.2)⟩)
      · rw [hEq z hz]; exact Or.inr (Or.inl hR))
    b (fun i => by fin_cases i <;> simp [a, b, vec6, h4l])
  rw [cfgG_eq] at hres; simpa [b, vec6] using hres

private theorem partE2_m1_5D_pin_y2 (y1 lo2 y2 y3 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (hlo2 : 2 ≤ lo2) (h2l : lo2 ≤ y2) (h2h : y2 ≤ 57 / 25)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hface : gamma4fgcy y1 lo2 y3 2 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 lo2 y3 2 y5 y6 > 2) :
    gamma4fgcy y1 y2 y3 2 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 2 y5 y6 > 2 := by
  let cfg := cfgG true true true true true true
  have hd2 : ∀ t : ℝ, lo2 ≤ t → t ≤ y2 →
      0 < restDerivTarget 1 cfg (vec6 y1 t y3 2 y5 y6) ∨ yOfX rad2X y1 t y3 2 y5 y6 > 2 := fun t htl hth => by
    have h := restDeriv_tree_sound_any 1 cfg [.rad2Gt2] [] .id
      Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_box Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_tree
      Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_ok_any
      (fun _ => restBoxDom_of_rat
        (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_box, vec6, qrToQ_toR])
        (fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_box, vec6, qrToQ_toR]))
      (tBox_pos_of_ge2 (fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_box, vec6, qrToQ_toR]))
      (tBox_del_of_wide8001
        (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_box, vec6, qrToQ_toR])
        (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_box, vec6, qrToQ_toR])
        (fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_box, vec6, qrToQ_toR])
        (fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_box, vec6, qrToQ_toR]))
      trivial (vec6 y1 t y3 2 y5 y6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_5D_d2_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
      (fun _ => restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_h0_eq]) (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_h0_le_sqrt8, two_hminus_le_sqrt8, nb17_two_hminus_bounds.1]))
    rcases h with ⟨F, hFm, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
    · simp at hFm; subst hFm; exact Or.inl hFp
    · simp at hcg; subst hcg; exact Or.inr hcgp
    · cases ho
  let a := vec6 y1 lo2 y3 2 y5 y6
  let b := vec6 y1 y2 y3 2 y5 y6
  have hEq : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → z = vec6 y1 (z 1) y3 2 y5 y6 := fun z hz => by
    funext i; have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp only [a, b, vec6] at hzi ⊢; exact le_antisymm hzi.2 hzi.1)
  have hdom : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → RestCornerDom z := fun z hz => by
    rw [hEq z hz]
    exact restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_h0_eq]) (fun i => by
      have hz1 := hz 1; simp only [a, b, vec6] at hz1
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_h0_le_sqrt8, two_hminus_le_sqrt8, nb17_two_hminus_bounds.1])
  have hres := pos_of_downward_fermat_left (F := restGamma4F cfg)
    (G := fun x => yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) (a := a) (b := b) (S := {1})
    (restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (a i) (b i))
      (fun z hz i => by linarith [((hdom z (fun j => hz j (Set.mem_univ j))).2.2.1 i).1])
      (fun z hz => (hdom z (fun j => hz j (Set.mem_univ j))).2.2.2))
    (fun y z hyz hyb _ hGz => rad2Gt2_downward
      (hdom y (fun i => ⟨le_trans (hyz i).1 (hyz i).2, hyb i⟩))
      (hdom z (fun i => ⟨(hyz i).1, le_trans (hyz i).2 (hyb i)⟩))
      (fun i => (hyz i).2) hGz)
    (fun k hk z hz hzk => by
      simp at hk; subst hk; simp [a, vec6] at hzk
      rw [hEq z hz, hzk, cfgG_eq]; exact hface)
    (fun z hz _ => by
      have hz1 := hz 1; simp [a, b, vec6] at hz1
      rcases hd2 (z 1) hz1.1 hz1.2 with hD | hR
      · rw [← hEq z hz] at hD
        have hd := hdom z hz
        have hlm_z : ∀ i : Fin 6, if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := fun i => by
          rw [hEq z hz]; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [cfg, cfgG, vec6, ↓reduceIte] <;> linarith [two_hminus_lt_two_h0, nb17_two_hminus_bounds.1]
        have hdv := restGamma4F_hasDerivWithinAt_axis 1 cfg z (fun i => by linarith [(hd.2.2.1 i).1]) hd.2.2.2 hlm_z (by simp [cfg, cfgG, vec6])
        exact Or.inr (Or.inr ⟨1, by simp, restDerivTarget 1 cfg z / Real.sqrt (deltaXY z),
          hdv, div_pos hD (Real.sqrt_pos.mpr hd.2.2.2)⟩)
      · rw [hEq z hz]; exact Or.inr (Or.inl hR))
    b (fun i => by fin_cases i <;> simp [a, b, vec6, h2l])
  rw [cfgG_eq] at hres; simpa [b, vec6] using hres

private theorem partE2_m1_5D_pin_y3 (y1 y2 y3 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 57 / 25)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hface : gamma4fgcy y1 y2 2 2 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 2 2 y5 y6 > 2) :
    gamma4fgcy y1 y2 y3 2 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 2 y5 y6 > 2 :=
  gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 2 y5 y6) (by
    simpa [permAct, cOxIdx1, vec6] using partE2_m1_5D_pin_y2 y1 2 y3 y2 y6 y5
      h1l h1h le_rfl h3l h3h h2l h2h h6l h6h h5l h5h
      (gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 2 y2 2 y6 y5) (by simpa [permAct, cOxIdx1, vec6] using hface)))

private theorem partE2_m1_5D_pin_y5 (y1 y2 y3 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 57 / 25) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hface : gamma4fgcy y1 y2 y3 2 2 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 2 2 y6 > 2) :
    gamma4fgcy y1 y2 y3 2 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 2 y5 y6 > 2 :=
  gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 2 y5 y6) (by
    simpa [permAct, cOxIdx2, vec6] using partE2_m1_5D_pin_y2 y1 2 y5 y6 y2 y3
      h1l h1h le_rfl h5l h5h h6l h6h h2l h2h h3l h3h
      (gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 2 y6 2 y2 y3) (by simpa [permAct, cOxIdx2, vec6] using hface)))

private theorem partE2_m1_5D_pin_y6 (y1 y2 y3 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 57 / 25)
    (hface : gamma4fgcy y1 y2 y3 2 y5 2 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 2 y5 2 > 2) :
    gamma4fgcy y1 y2 y3 2 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 2 y5 y6 > 2 :=
  gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 2 y5 y6) (by
    simpa [permAct, cOxIdx3, vec6] using partE2_m1_5D_pin_y2 y1 2 y6 y5 y3 y2
      h1l h1h le_rfl h6l h6h h5l h5h h3l h3h h2l h2h
      (gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 2 y5 2 y3 y2) (by simpa [permAct, cOxIdx3, vec6] using hface)))

private theorem partE2_m1_y4eq2_all_le_228 (y1 y2 y3 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 103 / 50 ≤ y2) (h2h : y2 ≤ 57 / 25)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 57 / 25) (h5l : 2 ≤ y5) (h5h : y5 ≤ 57 / 25)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 57 / 25) :
    gamma4fgcy y1 y2 y3 2 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 2 y5 y6 > 2 := by
  have h228_hm : (57 / 25 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  refine partE2_m1_5D_pin_y6 y1 y2 y3 y5 y6 h1l h1h (by linarith) (by linarith) h3l (by linarith) h5l (by linarith) h6l h6h ?_
  refine partE2_m1_5D_pin_y5 y1 y2 y3 y5 2 h1l h1h (by linarith) (by linarith) h3l (by linarith) h5l h5h le_rfl two_le_two_hminus ?_
  refine partE2_m1_5D_pin_y3 y1 y2 y3 2 2 h1l h1h (by linarith) (by linarith) h3l h3h le_rfl two_le_two_hminus le_rfl two_le_two_hminus ?_
  refine partE2_m1_5D_pin_y2 y1 (103 / 50) y2 2 2 2 h1l h1h (by norm_num) h2l h2h le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl two_le_two_hminus ?_
  left
  let cfg := cfgG true true true true true true
  have h := gamma4_tree_sound_any cfg [] [] .id
    Shards.nliRestGLFVCVK4.partE2_m1_1D_206_box Shards.nliRestGLFVCVK4.partE2_m1_1D_206_tree
    Shards.nliRestGLFVCVK4.partE2_m1_1D_206_ok_any
    (fun hc => absurd rfl hc)
    (tBox_pos_of_ge2 (fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_1D_206_box, vec6, qrToQ_toR]))
    (tBox_del_of_wide8001
      (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_1D_206_box, vec6, qrToQ_toR])
      (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_1D_206_box, vec6, qrToQ_toR])
      (fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_1D_206_box, vec6, qrToQ_toR])
      (fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_1D_206_box, vec6, qrToQ_toR]))
    (fun x hx i => by
      have hxi := (hx i).2
      fin_cases i <;> simp [cfg, cfgG, tBox, Shards.nliRestGLFVCVK4.partE2_m1_1D_206_box, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
    trivial (vec6 y1 (103 / 50) 2 2 2 2)
    (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_1D_206_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_h0_rat])
    (fun hc => absurd rfl hc)
  rcases h with ⟨F, hFm, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp at hFm; subst hFm; rw [cfgG_eq] at hFp; simpa [vec6] using hFp
  · cases hc
  · cases ho

private theorem partE2_m1_y4eq2_f6_eval (sym : SymGroupKind) (b : CBox6) (t : RestTree)
    (hok : checkRestTreeAny [mkRestGamma4Nodes (cfgG true true true true true true)] [.rad2Gt2] [] sym b t)
    (hb : BoxOK b) (hlm : BoxLmOK (cfgG true true true true true true) b)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x) (hdom : RestCornerDom x) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun > 0 ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have h := eval_gamma4_sym_rad2 (cfgG true true true true true true) sym b t hok hb hlm x hx hdom
  rw [cfgG_eq] at h; exact h

private theorem partE2_m1_y4eq2_any_ge_228 (y1 y2 y3 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hbig : 57 / 25 ≤ y2 ∨ 57 / 25 ≤ y3 ∨ 57 / 25 ≤ y5 ∨ 57 / 25 ≤ y6) :
    gamma4fgcy y1 y2 y3 2 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 2 y5 y6 > 2 := by
  -- First reduce each wing coord < 57/25 down to 2 via `partE2_m1_5D_pin_y*`!
  suffices hred : ∀ a2 a3 a5 a6 : ℝ,
      (a2 = 2 ∨ (57 / 25 ≤ a2 ∧ a2 ≤ 2 * hminus)) →
      (a3 = 2 ∨ (57 / 25 ≤ a3 ∧ a3 ≤ 2 * hminus)) →
      (a5 = 2 ∨ (57 / 25 ≤ a5 ∧ a5 ≤ 2 * hminus)) →
      (a6 = 2 ∨ (57 / 25 ≤ a6 ∧ a6 ≤ 2 * hminus)) →
      (57 / 25 ≤ a2 ∨ 57 / 25 ≤ a3 ∨ 57 / 25 ≤ a5 ∨ 57 / 25 ≤ a6) →
      gamma4fgcy y1 a2 a3 2 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 2 a5 a6 > 2 by
    have step6 : ∀ a2 a3 a5 : ℝ,
        (a2 = 2 ∨ (57 / 25 ≤ a2 ∧ a2 ≤ 2 * hminus)) →
        (a3 = 2 ∨ (57 / 25 ≤ a3 ∧ a3 ≤ 2 * hminus)) →
        (a5 = 2 ∨ (57 / 25 ≤ a5 ∧ a5 ≤ 2 * hminus)) →
        (57 / 25 ≤ a2 ∨ 57 / 25 ≤ a3 ∨ 57 / 25 ≤ a5 ∨ 57 / 25 ≤ y6) →
        gamma4fgcy y1 a2 a3 2 a5 y6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 2 a5 y6 > 2 := fun a2 a3 a5 ha2 ha3 ha5 hb => by
      by_cases h6 : 57 / 25 ≤ y6
      · exact hred a2 a3 a5 y6 ha2 ha3 ha5 (Or.inr ⟨h6, h6h⟩) hb
      · push Not at h6
        have h2b : 2 ≤ a2 ∧ a2 ≤ 2 * hminus := by rcases ha2 with rfl | h; exact ⟨le_rfl, two_le_two_hminus⟩; exact ⟨by linarith, h.2⟩
        have h3b : 2 ≤ a3 ∧ a3 ≤ 2 * hminus := by rcases ha3 with rfl | h; exact ⟨le_rfl, two_le_two_hminus⟩; exact ⟨by linarith, h.2⟩
        have h5b : 2 ≤ a5 ∧ a5 ≤ 2 * hminus := by rcases ha5 with rfl | h; exact ⟨le_rfl, two_le_two_hminus⟩; exact ⟨by linarith, h.2⟩
        refine partE2_m1_5D_pin_y6 y1 a2 a3 a5 y6 h1l h1h h2b.1 h2b.2 h3b.1 h3b.2 h5b.1 h5b.2 h6l (le_of_lt h6) ?_
        exact hred a2 a3 a5 2 ha2 ha3 ha5 (Or.inl rfl) (by rcases hb with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); linarith)
    have step5 : ∀ a2 a3 : ℝ,
        (a2 = 2 ∨ (57 / 25 ≤ a2 ∧ a2 ≤ 2 * hminus)) →
        (a3 = 2 ∨ (57 / 25 ≤ a3 ∧ a3 ≤ 2 * hminus)) →
        (57 / 25 ≤ a2 ∨ 57 / 25 ≤ a3 ∨ 57 / 25 ≤ y5 ∨ 57 / 25 ≤ y6) →
        gamma4fgcy y1 a2 a3 2 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 2 y5 y6 > 2 := fun a2 a3 ha2 ha3 hb => by
      by_cases h5 : 57 / 25 ≤ y5
      · exact step6 a2 a3 y5 ha2 ha3 (Or.inr ⟨h5, h5h⟩) hb
      · push Not at h5
        have h2b : 2 ≤ a2 ∧ a2 ≤ 2 * hminus := by rcases ha2 with rfl | h; exact ⟨le_rfl, two_le_two_hminus⟩; exact ⟨by linarith, h.2⟩
        have h3b : 2 ≤ a3 ∧ a3 ≤ 2 * hminus := by rcases ha3 with rfl | h; exact ⟨le_rfl, two_le_two_hminus⟩; exact ⟨by linarith, h.2⟩
        refine partE2_m1_5D_pin_y5 y1 a2 a3 y5 y6 h1l h1h h2b.1 h2b.2 h3b.1 h3b.2 h5l (le_of_lt h5) h6l h6h ?_
        exact step6 a2 a3 2 ha2 ha3 (Or.inl rfl) (by rcases hb with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); linarith; exact Or.inr (Or.inr (Or.inr h)))
    have step3 : ∀ a2 : ℝ,
        (a2 = 2 ∨ (57 / 25 ≤ a2 ∧ a2 ≤ 2 * hminus)) →
        (57 / 25 ≤ a2 ∨ 57 / 25 ≤ y3 ∨ 57 / 25 ≤ y5 ∨ 57 / 25 ≤ y6) →
        gamma4fgcy y1 a2 y3 2 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 a2 y3 2 y5 y6 > 2 := fun a2 ha2 hb => by
      by_cases h3 : 57 / 25 ≤ y3
      · exact step5 a2 y3 ha2 (Or.inr ⟨h3, h3h⟩) hb
      · push Not at h3
        have h2b : 2 ≤ a2 ∧ a2 ≤ 2 * hminus := by rcases ha2 with rfl | h; exact ⟨le_rfl, two_le_two_hminus⟩; exact ⟨by linarith, h.2⟩
        refine partE2_m1_5D_pin_y3 y1 a2 y3 y5 y6 h1l h1h h2b.1 h2b.2 h3l (le_of_lt h3) h5l h5h h6l h6h ?_
        exact step5 a2 2 ha2 (Or.inl rfl) (by rcases hb with h | h | h | h; exact Or.inl h; linarith; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)))
    by_cases h2 : 57 / 25 ≤ y2
    · exact step3 y2 (Or.inr ⟨h2, h2h⟩) hbig
    · push Not at h2
      refine partE2_m1_5D_pin_y2 y1 2 y2 y3 y5 y6 h1l h1h le_rfl h2l (le_of_lt h2) h3l h3h h5l h5h h6l h6h ?_
      exact step3 2 (Or.inl rfl) (by rcases hbig with h | h | h | h; linarith; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h)))
  -- Now dispatch all 15 non-empty {=2, ∈[57/25, 2*hminus]}^4 patterns via V4 to the 6 shards!
  have hdom_mk : ∀ a2 a3 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus → RestCornerDom (vec6 y1 a2 a3 2 a5 a6) :=
    fun a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h =>
      restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_h0_eq]) (fun i => by
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_h0_le_sqrt8, two_hminus_le_sqrt8])
  have hlm_b : ∀ b : CBox6, (qrToQ (b.hi 0) : ℝ) ≤ 63 / 25 →
      (∀ i : Fin 6, i ≠ 0 → (qrToQ (b.hi i) : ℝ) ≤ 15397 / 6250) → BoxLmOK (cfgG true true true true true true) b := by
    intro b h0h hwh x hx i
    by_cases hi : i = 0
    · subst hi; have hxi := (hx 0).2; simp only [tBox, tQR_toQ_eq_qrToQ, cfgG, vec6, ↓reduceIte] at hxi ⊢; linarith [two_h0_rat]
    · have hxi := (hx i).2; simp only [tBox, tQR_toQ_eq_qrToQ] at hxi; have hw := hwh i hi
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      all_goals
        simp only [cfgG, vec6, ↓reduceIte]; linarith [two_h0_rat]
  have hf0001 : ∀ a6, 57 / 25 ≤ a6 → a6 ≤ 2 * hminus →
      gamma4fgcy y1 2 2 2 2 a6 lmfun > 0 ∨ yOfX rad2X y1 2 2 2 2 a6 > 2 := fun a6 ha6l ha6h =>
    partE2_m1_y4eq2_f6_eval .id
      Shards.nliRestGLFVCVK4.partE2_m1_5D_f0001_box Shards.nliRestGLFVCVK4.partE2_m1_5D_f0001_tree
      Shards.nliRestGLFVCVK4.partE2_m1_5D_f0001_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0001_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0001_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0001_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0001_box, vec6, qrToQ_toR]⟩
      (hlm_b _ (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0001_box, vec6, qrToQ_toR])
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0001_box, vec6, qrToQ_toR]))
      (vec6 y1 2 2 2 2 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_5D_f0001_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
      (hdom_mk 2 2 2 a6 le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl two_le_two_hminus (by linarith) ha6h)
  have hf0011 : ∀ a5 a6, 57 / 25 ≤ a5 → a5 ≤ 2 * hminus → 57 / 25 ≤ a6 → a6 ≤ 2 * hminus →
      gamma4fgcy y1 2 2 2 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 2 2 2 a5 a6 > 2 := fun a5 a6 ha5l ha5h ha6l ha6h =>
    partE2_m1_y4eq2_f6_eval .z2_12_45
      Shards.nliRestGLFVCVK4.partE2_m1_5D_f0011_box Shards.nliRestGLFVCVK4.partE2_m1_5D_f0011_tree
      Shards.nliRestGLFVCVK4.partE2_m1_5D_f0011_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0011_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0011_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0011_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0011_box, vec6, qrToQ_toR]⟩
      (hlm_b _ (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0011_box, vec6, qrToQ_toR])
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0011_box, vec6, qrToQ_toR]))
      (vec6 y1 2 2 2 a5 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_5D_f0011_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
      (hdom_mk 2 2 a5 a6 le_rfl two_le_two_hminus le_rfl two_le_two_hminus (by linarith) ha5h (by linarith) ha6h)
  have hf0101 : ∀ a3 a6, 57 / 25 ≤ a3 → a3 ≤ 2 * hminus → 57 / 25 ≤ a6 → a6 ≤ 2 * hminus →
      gamma4fgcy y1 2 a3 2 2 a6 lmfun > 0 ∨ yOfX rad2X y1 2 a3 2 2 a6 > 2 := fun a3 a6 ha3l ha3h ha6l ha6h =>
    partE2_m1_y4eq2_f6_eval .z2_14_25
      Shards.nliRestGLFVCVK4.partE2_m1_5D_f0101_box Shards.nliRestGLFVCVK4.partE2_m1_5D_f0101_tree
      Shards.nliRestGLFVCVK4.partE2_m1_5D_f0101_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0101_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0101_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0101_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0101_box, vec6, qrToQ_toR]⟩
      (hlm_b _ (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0101_box, vec6, qrToQ_toR])
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0101_box, vec6, qrToQ_toR]))
      (vec6 y1 2 a3 2 2 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_5D_f0101_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
      (hdom_mk 2 a3 2 a6 le_rfl two_le_two_hminus (by linarith) ha3h le_rfl two_le_two_hminus (by linarith) ha6h)
  have hf0110 : ∀ a3 a5, 57 / 25 ≤ a3 → a3 ≤ 2 * hminus → 57 / 25 ≤ a5 → a5 ≤ 2 * hminus →
      gamma4fgcy y1 2 a3 2 a5 2 lmfun > 0 ∨ yOfX rad2X y1 2 a3 2 a5 2 > 2 := fun a3 a5 ha3l ha3h ha5l ha5h =>
    partE2_m1_y4eq2_f6_eval .z2_15_24
      Shards.nliRestGLFVCVK4.partE2_m1_5D_f0110_box Shards.nliRestGLFVCVK4.partE2_m1_5D_f0110_tree
      Shards.nliRestGLFVCVK4.partE2_m1_5D_f0110_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0110_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0110_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0110_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0110_box, vec6, qrToQ_toR]⟩
      (hlm_b _ (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0110_box, vec6, qrToQ_toR])
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0110_box, vec6, qrToQ_toR]))
      (vec6 y1 2 a3 2 a5 2)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_5D_f0110_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
      (hdom_mk 2 a3 a5 2 le_rfl two_le_two_hminus (by linarith) ha3h (by linarith) ha5h le_rfl two_le_two_hminus)
  have hf0111 : ∀ a3 a5 a6, 57 / 25 ≤ a3 → a3 ≤ 2 * hminus → 57 / 25 ≤ a5 → a5 ≤ 2 * hminus →
      57 / 25 ≤ a6 → a6 ≤ 2 * hminus → gamma4fgcy y1 2 a3 2 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 2 a3 2 a5 a6 > 2 :=
    fun a3 a5 a6 ha3l ha3h ha5l ha5h ha6l ha6h =>
    partE2_m1_y4eq2_f6_eval .id
      Shards.nliRestGLFVCVK4.partE2_m1_5D_f0111_box Shards.nliRestGLFVCVK4.partE2_m1_5D_f0111_tree
      Shards.nliRestGLFVCVK4.partE2_m1_5D_f0111_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0111_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0111_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0111_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0111_box, vec6, qrToQ_toR]⟩
      (hlm_b _ (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0111_box, vec6, qrToQ_toR])
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f0111_box, vec6, qrToQ_toR]))
      (vec6 y1 2 a3 2 a5 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_5D_f0111_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
      (hdom_mk 2 a3 a5 a6 le_rfl two_le_two_hminus (by linarith) ha3h (by linarith) ha5h (by linarith) ha6h)
  have hf1111 : ∀ a2 a3 a5 a6, 57 / 25 ≤ a2 → a2 ≤ 2 * hminus → 57 / 25 ≤ a3 → a3 ≤ 2 * hminus →
      57 / 25 ≤ a5 → a5 ≤ 2 * hminus → 57 / 25 ≤ a6 → a6 ≤ 2 * hminus →
      gamma4fgcy y1 a2 a3 2 a5 a6 lmfun > 0 ∨ yOfX rad2X y1 a2 a3 2 a5 a6 > 2 :=
    fun a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h =>
    partE2_m1_y4eq2_f6_eval .v4
      Shards.nliRestGLFVCVK4.partE2_m1_5D_f1111_box Shards.nliRestGLFVCVK4.partE2_m1_5D_f1111_tree
      Shards.nliRestGLFVCVK4.partE2_m1_5D_f1111_ok_any
      ⟨by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f1111_box, vec6, qrToQ_toR],
       by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f1111_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f1111_box, vec6, qrToQ_toR],
       fun i => by fin_cases i <;> norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f1111_box, vec6, qrToQ_toR]⟩
      (hlm_b _ (by norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f1111_box, vec6, qrToQ_toR])
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | norm_num [Shards.nliRestGLFVCVK4.partE2_m1_5D_f1111_box, vec6, qrToQ_toR]))
      (vec6 y1 a2 a3 2 a5 a6)
      (fun i => by fin_cases i <;> simp [tBox, Shards.nliRestGLFVCVK4.partE2_m1_5D_f1111_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
      (hdom_mk a2 a3 a5 a6 (by linarith) ha2h (by linarith) ha3h (by linarith) ha5h (by linarith) ha6h)
  intro a2 a3 a5 a6 ha2 ha3 ha5 ha6 hne
  rcases ha2 with rfl | ⟨h2a, h2b⟩ <;> rcases ha3 with rfl | ⟨h3a, h3b⟩ <;>
    rcases ha5 with rfl | ⟨h5a, h5b⟩ <;> rcases ha6 with rfl | ⟨h6a, h6b⟩
  · rcases hne with h | h | h | h <;> linarith
  · exact hf0001 a6 h6a h6b
  · exact gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 2 2 2 a5 2) (by simpa [permAct, cOxIdx1, vec6] using hf0001 a5 h5a h5b)
  · exact hf0011 a5 a6 h5a h5b h6a h6b
  · exact gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 2 a3 2 2 2) (by simpa [permAct, cOxIdx2, vec6] using hf0001 a3 h3a h3b)
  · exact hf0101 a3 a6 h3a h3b h6a h6b
  · exact hf0110 a3 a5 h3a h3b h5a h5b
  · exact hf0111 a3 a5 a6 h3a h3b h5a h5b h6a h6b
  · exact gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 a2 2 2 2 2) (by simpa [permAct, cOxIdx3, vec6] using hf0001 a2 h2a h2b)
  · exact gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 a2 2 2 2 a6) (by simpa [permAct, cOxIdx1, vec6] using hf0110 a2 a6 h2a h2b h6a h6b)
  · exact gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 a2 2 2 a5 2) (by simpa [permAct, cOxIdx1, vec6] using hf0101 a2 a5 h2a h2b h5a h5b)
  · exact gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 a2 2 2 a5 a6) (by simpa [permAct, cOxIdx1, vec6] using hf0111 a2 a6 a5 h2a h2b h6a h6b h5a h5b)
  · exact gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 a2 a3 2 2 2) (by simpa [permAct, cOxIdx2, vec6] using hf0011 a2 a3 h2a h2b h3a h3b)
  · exact gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 a2 a3 2 2 a6) (by simpa [permAct, cOxIdx2, vec6] using hf0111 a6 a2 a3 h6a h6b h2a h2b h3a h3b)
  · exact gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 a2 a3 2 a5 2) (by simpa [permAct, cOxIdx3, vec6] using hf0111 a5 a3 a2 h5a h5b h3a h3b h2a h2b)
  · exact hf1111 a2 a3 a5 a6 h2a h2b h3a h3b h5a h5b h6a h6b

private theorem partE2_outer_m1 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * h0)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hout : 103 / 50 ≤ y2 ∨ 103 / 50 ≤ y3 ∨ 103 / 50 ≤ y4 ∨ 103 / 50 ≤ y5 ∨ 103 / 50 ≤ y6) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  by_cases h4ge : 103 / 50 ≤ y4
  · exact partE2_m1_y4ge206 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4ge h4h h5l h5h h6l h6h
  · push Not at h4ge
    refine partE2_m1_pin_y4_to_2 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l (le_of_lt h4ge) h5l h5h h6l h6h ?_
    by_cases hbig : 57 / 25 ≤ y2 ∨ 57 / 25 ≤ y3 ∨ 57 / 25 ≤ y5 ∨ 57 / 25 ≤ y6
    · exact partE2_m1_y4eq2_any_ge_228 y1 y2 y3 y5 y6 h1l h1h h2l h2h h3l h3h h5l h5h h6l h6h hbig
    · push Not at hbig
      rcases hout with h2g | h3g | h4g | h5g | h6g
      · exact partE2_m1_y4eq2_all_le_228 y1 y2 y3 y5 y6 h1l h1h h2g (le_of_lt hbig.1) h3l (le_of_lt hbig.2.1) h5l (le_of_lt hbig.2.2.1) h6l (le_of_lt hbig.2.2.2)
      · exact gamma4_rad2_V4_goal cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 2 y5 y6) (by
          simpa [permAct, cOxIdx1, vec6] using partE2_m1_y4eq2_all_le_228 y1 y3 y2 y6 y5 h1l h1h h3g (le_of_lt hbig.2.1) h2l (le_of_lt hbig.1) h6l (le_of_lt hbig.2.2.2) h5l (le_of_lt hbig.2.2.1))
      · linarith
      · exact gamma4_rad2_V4_goal cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 2 y5 y6) (by
          simpa [permAct, cOxIdx2, vec6] using partE2_m1_y4eq2_all_le_228 y1 y5 y6 y2 y3 h1l h1h h5g (le_of_lt hbig.2.2.1) h6l (le_of_lt hbig.2.2.2) h2l (le_of_lt hbig.1) h3l (le_of_lt hbig.2.1))
      · exact gamma4_rad2_V4_goal cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 y3 2 y5 y6) (by
          simpa [permAct, cOxIdx3, vec6] using partE2_m1_y4eq2_all_le_228 y1 y6 y5 y3 y2 h1l h1h h6g (le_of_lt hbig.2.2.2) h5l (le_of_lt hbig.2.2.1) h3l (le_of_lt hbig.2.1) h2l (le_of_lt hbig.1))

theorem partE2_outer (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus) (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hout : 103 / 50 ≤ y2 ∨ 103 / 50 ≤ y3 ∨ 103 / 50 ≤ y4 ∨ 103 / 50 ≤ y5 ∨ 103 / 50 ≤ y6) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  by_cases h1m : y1 ≤ 2 * h0
  · exact partE2_outer_m1 y1 y2 y3 y4 y5 y6 h1l h1m h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h hout
  · push Not at h1m
    rcases partE2_outer_m1 (2 * h0) y2 y3 y4 y5 y6 (le_of_lt two_hminus_lt_two_h0) le_rfl
        h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h hout with hF | hR
    · have hmono := SharedW0.sh_D1_M0_MSSSSS y1 y2 y3 y4 y5 y6 (le_of_lt h1m) h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
      exact Or.inl (lt_of_lt_of_le hF hmono)
    · right
      exact rad2Gt2_downward
        (y := vec6 y1 y2 y3 y4 y5 y6) (z := vec6 (2 * h0) y2 y3 y4 y5 y6)
        (restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq]) (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_hplus_le_sqrt8, two_hminus_le_sqrt8]))
        (restCornerDom_of_bounds (by simp only [vec6]; linarith [two_h0_eq]) (by simp only [vec6]; linarith [two_h0_eq]) (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> constructor <;> linarith [two_le_two_hminus, two_h0_eq, two_h0_le_sqrt8, two_hminus_le_sqrt8]))
        (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> linarith) hR


end Kepler.Nli.RestCompact.CloseW1BPartE
