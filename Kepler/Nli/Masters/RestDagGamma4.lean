/-
Kepler.Nli.Masters.RestDagSoundExt — Soundness of `mkGamma4Adapter`, `mkGamma3fAdapter`,
`mkSchlafliAdapter`, and All-6-Axis `HasDerivAt` / `ContinuousOn` of `gamma4fgcy / 2`.

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.RestDagSound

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
set_option maxHeartbeats 400000

/-! ## 1. Weight Formula & `mkGamma4Adapter` Soundness -/

theorem lm_weight_eq (y : ℝ) (lm : Bool)
    (hlm : if lm then y ≤ 2 * h0 else 2 * h0 ≤ y) :
    4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y / 2) =
      if lm then gchi0R + y * gchi1R else 4 * mm1 / Real.pi := by
  cases lm
  · simp only [Bool.false_eq_true, ↓reduceIte] at hlm ⊢
    unfold lmfun
    by_cases hle : y / 2 ≤ h0
    · rw [if_pos hle]
      have heq : y / 2 = h0 := by linarith
      rw [heq]; ring
    · rw [if_neg hle]; ring
  · simp only [↓reduceIte] at hlm ⊢
    unfold lmfun gchi0R gchi1R
    rw [if_pos (by linarith)]
    have h2 : (2 * h0 - 2 : ℝ) ≠ 0 := by norm_num [h0]
    have h1 : (h0 - 1 : ℝ) ≠ 0 := by norm_num [h0]
    field_simp [h2, h1, Real.pi_ne_zero]; unfold h0; norm_num; ring

theorem gamma4fgcy_div_eq_sum (w : Nat) (lmMask : Fin 6 → Bool) (x : Fin 6 → ℝ)
    (hlm : ∀ i : Fin 6, if lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i) :
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / (w : ℝ) =
      Real.sqrt (deltaXY x) * (1 / (12 * (w : ℝ))) + (8 * mm1) * (1 / (w : ℝ)) +
        ∑ k : Fin 6, dihYPerm k x *
          ((if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi) * (-(1 : ℝ) / (w : ℝ))) := by
  have hcfg : oxGenFCfg ⟨false, false, lmMask, qrZero, qrZero, qrZero, qrZero⟩ x =
      gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun := by
    unfold oxGenFCfg oxGenF
    simp [qrZero, qrToQ_def]
  have hsum := oxGenFCfg_eq_sum ⟨false, false, lmMask, qrZero, qrZero, qrZero, qrZero⟩ x
  rw [hcfg] at hsum; rw [hsum]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul, qrZero, qrToQ_def,
    Int.cast_zero, Nat.cast_zero, zero_add, zero_div, add_zero]
  have hw_eq : ∀ k : Fin 6,
      4 * mm1 / Real.pi - 8 * mm2 / Real.pi * lmfun (x k / 2) =
        if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi :=
    fun k => lm_weight_eq (x k) (lmMask k) (hlm k)
  simp only [hw_eq, Fin.sum_univ_six, volY, volXf, deltaXY,
    show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
    show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
    show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl]
  ring

private theorem gamma4_loop_spec (w : Nat) (hw : 0 < w) (lmMask : Fin 6 → Bool) (root : CBox6)
    (C : RestConsts) (cNegG : Nat) (dihs : Fin 6 → Nat)
    (ks : List (Fin 6)) (dCur : DagB) (accIdx : Nat) (fAcc : (Fin 6 → ℝ) → ℝ)
    (hok : DagOK dCur) (hp : PreludeEq dCur) (hC : RestConstsEq dCur C)
    (hng : NodeEq dCur cNegG (fun _ => -(1 : ℝ) / (w : ℝ)))
    (hdihs : ∀ k : Fin 6, ∃ fd, NodeEq dCur (dihs k) fd ∧ ∀ x, (tBox root).mem x → fd x = dihYPerm k.val x)
    (hacc : NodeEq dCur accIdx fAcc) :
    let r := (forIn ks accIdx fun k acc => do
      let wk ←
        if !lmMask k then dMul C.c4mm1_pi cNegG
        else
          let p ← dMul k.val C.gchi1
          let s ← dAdd C.gchi0 p
          dMul s cNegG
      let term ← dMul (dihs k) wk
      let acc' ← dAdd acc term
      pure (ForInStep.yield acc')) dCur
    ∃ fOut, DagOK r.1 ∧ DagExt dCur r.1 ∧ (ks ≠ [] → r.2 = r.1.len - 1) ∧ NodeEq r.1 r.2 fOut ∧
      ∀ x, (tBox root).mem x →
        fOut x = fAcc x + (ks.map fun (k : Fin 6) =>
          dihYPerm k.val x * ((if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi) * (-(1 : ℝ) / (w : ℝ)))).sum := by
  induction ks generalizing dCur accIdx fAcc with
  | nil =>
    exact ⟨fAcc, hok, DagExt.refl dCur, fun h => absurd rfl h, hacc, fun _ _ => by simp⟩
  | cons k rest ih =>
    simp only [List.forIn_cons]
    dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
    obtain ⟨fd, hfd, hfd_eq⟩ := hdihs k
    cases hlmk : lmMask k
    · simp only [hlmk, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      have sw := step_dMul hok hC.hc4mm1 hng
      have sterm := step_dMul sw.1 (hfd.ext sw.2.1) sw.2.2.2
      have sadd := step_dAdd sterm.1 (hacc.ext (sw.2.1.trans sterm.2.1)) sterm.2.2.2
      have eStep := sw.2.1.trans (sterm.2.1.trans sadd.2.1)
      obtain ⟨fOut, hokR, hextR, htopR, hnodeR, hRestEq⟩ :=
        ih _ _ _ sadd.1 (hp.ext eStep) (hC.ext eStep) (hng.ext eStep)
          (fun j => let ⟨fj, hfj, hfj_eq⟩ := hdihs j; ⟨fj, hfj.ext eStep, hfj_eq⟩) sadd.2.2.2
      refine ⟨fOut, hokR, eStep.trans hextR, ?_, hnodeR, fun x hx => ?_⟩
      · intro _; cases rest with
        | nil => exact sadd.2.2.1
        | cons _ _ => exact htopR (List.cons_ne_nil _ _)
      · rw [hRestEq x hx, hfd_eq x hx]; simp only [List.map_cons, List.sum_cons, hlmk, Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [hlmk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have sp := step_dMul hok (hp.hy k) hC.hgchi1
      have ss := step_dAdd sp.1 (hC.hgchi0.ext sp.2.1) sp.2.2.2
      have sw := step_dMul ss.1 ss.2.2.2 (hng.ext (sp.2.1.trans ss.2.1))
      have ew := sp.2.1.trans (ss.2.1.trans sw.2.1)
      have sterm := step_dMul sw.1 (hfd.ext ew) sw.2.2.2
      have sadd := step_dAdd sterm.1 (hacc.ext (ew.trans sterm.2.1)) sterm.2.2.2
      have eStep := ew.trans (sterm.2.1.trans sadd.2.1)
      obtain ⟨fOut, hokR, hextR, htopR, hnodeR, hRestEq⟩ :=
        ih _ _ _ sadd.1 (hp.ext eStep) (hC.ext eStep) (hng.ext eStep)
          (fun j => let ⟨fj, hfj, hfj_eq⟩ := hdihs j; ⟨fj, hfj.ext eStep, hfj_eq⟩) sadd.2.2.2
      refine ⟨fOut, hokR, eStep.trans hextR, ?_, hnodeR, fun x hx => ?_⟩
      · intro _; cases rest with
        | nil => exact sadd.2.2.1
        | cons _ _ => exact htopR (List.cons_ne_nil _ _)
      · rw [hRestEq x hx, hfd_eq x hx]; simp only [List.map_cons, List.sum_cons, hlmk, ↓reduceIte]; ring

theorem dag_ex_bind {α : Type} {m : DagM α} {k : α → DagM Nat}
    {d0 : DagB} {P : ((Fin 6 → ℝ) → ℝ) → Prop}
    (h : ∀ d1 a, m d0 = (d1, a) → DagExt d0 d1 ∧ ∃ f, DagStep d1 (k a d1).1 (k a d1).2 f ∧ P f) :
    ∃ f, DagStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 f ∧ P f := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, a⟩
  obtain ⟨he, f, hs, hp⟩ := h d1 a hm
  exact ⟨f, ⟨hs.1, he.trans hs.2.1, hs.2.2.1, hs.2.2.2⟩, hp⟩

theorem dag_ex_step {m : DagM Nat} {k : Nat → DagM Nat}
    {d0 : DagB} {fm : (Fin 6 → ℝ) → ℝ} {P : ((Fin 6 → ℝ) → ℝ) → Prop}
    (sm : DagStep d0 (m d0).1 (m d0).2 fm)
    (h : ∀ d1 n1, DagOK d1 → DagExt d0 d1 → NodeEq d1 n1 fm →
      ∃ f, DagStep d1 (k n1 d1).1 (k n1 d1).2 f ∧ P f) :
    ∃ f, DagStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 f ∧ P f :=
  dag_ex_bind fun d1 n1 hm => by
    rw [hm] at sm
    exact ⟨sm.2.1, h d1 n1 sm.1 sm.2.1 sm.2.2.2⟩

theorem dag_ex_step_top {m : DagM Nat} {k : Nat → DagM Nat}
    {d0 : DagB} {fm : (Fin 6 → ℝ) → ℝ} {P : ((Fin 6 → ℝ) → ℝ) → Prop}
    (sm : DagStep d0 (m d0).1 (m d0).2 fm)
    (h : ∀ d1 n1, DagOK d1 → DagExt d0 d1 → n1 = d1.len - 1 → NodeEq d1 n1 fm →
      ∃ f, DagStep d1 (k n1 d1).1 (k n1 d1).2 f ∧ P f) :
    ∃ f, DagStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 f ∧ P f :=
  dag_ex_bind fun d1 n1 hm => by
    rw [hm] at sm
    exact ⟨sm.2.1, h d1 n1 sm.1 sm.2.1 sm.2.2.1 sm.2.2.2⟩

theorem mkGamma4Adapter_sound (allowHi : Fin 6 → Bool) (w : Nat) (hw : 0 < w)
    (lmMask : Fin 6 → Bool) (cC : OxI.QR) (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hd : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlm : ∀ x, (tBox root).mem x → ∀ i : Fin 6, if lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (ht : ∀ x, (tBox root).mem x → ∀ k : Fin 6,
      if allowHi k then -1 < dihRatio k x else dihRatio k x < 1) :
    (∀ tags sqrts nd, nd ∈ mkGamma4Adapter allowHi w lmMask cC tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkGamma4Adapter allowHi w lmMask cC tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkGamma4Adapter allowHi w lmMask cC tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = gamma4DivTarget w (qrToQ cC : ℝ) x) := by
  have hbuild : ∀ sig sqrts, sigModeOK allowHi sig = true →
      let out := runDag (buildGamma4M w lmMask cC sig) sqrts
      (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = gamma4DivTarget w (qrToQ cC : ℝ) x := by
    intro sig sqrts hsig
    suffices hstep : ∃ f, DagStep (DagB.init sqrts) (buildGamma4M w lmMask cC sig (DagB.init sqrts)).1
        (buildGamma4M w lmMask cC sig (DagB.init sqrts)).2 f ∧
        ∀ x, (tBox root).mem x → f x = gamma4DivTarget w (qrToQ cC : ℝ) x by
      obtain ⟨f, hs, hfeq⟩ := hstep
      obtain ⟨hv, ff, fs, hf, hff⟩ := runDag_sound_of_step sqrts hs
      exact ⟨hv, ff, fs, hf, fun x hx => by rw [hff x, hfeq x hx]⟩
    have hd0 := dagInit_ok sqrts; have hp := preludeEq_init sqrts
    unfold buildGamma4M
    refine dag_ex_bind fun dC C hC => ?_
    have sC := buildRestConsts_spec hd0 hp; rw [hC] at sC
    refine ⟨sC.2.1, ?_⟩
    have hp := hp.ext sC.2.1; have sCok := sC.1; have hCe := sC.2.2
    refine dag_ex_bind fun dD pD hD => ?_
    have sD := buildDeltaAndDxs_spec sCok (xs := vec6 6 7 8 9 10 11) (fs := fun i x => x i * x i)
      (fun i => by fin_cases i; exact hp.hx 0; exact hp.hx 1; exact hp.hx 2; exact hp.hx 3; exact hp.hx 4; exact hp.hx 5)
    rw [hD] at sD
    rcases pD with ⟨dNode, dxByDih, dxs⟩
    refine ⟨sD.2.1, ?_⟩
    have hp := hp.ext sD.2.1; have hCe := hCe.ext sD.2.1; have hdNode := sD.2.2.1; have hdx := sD.2.2.2.1
    refine dag_ex_step (step_dSqrt sD.1 hdNode) fun dSD sD okSD eSD hsD => ?_
    have hp := hp.ext eSD; have hCe := hCe.ext eSD; have hdx := fun k => (hdx k).ext eSD
    refine dag_ex_step (step_dMul okSD hp.hc2 hsD) fun dTwo twoSD okTwo eTwo hTwo => ?_
    have hp := hp.ext eTwo; have hCe := hCe.ext eTwo; have hsD := hsD.ext eTwo; have hdx := fun k => (hdx k).ext eTwo
    refine dag_ex_step (buildDihFromDx4_spec okTwo hp.hc0 hp.hc1 (hp.hy (restDihPerm 0 0)) (hdx 0) hTwo hCe.hpi2 hCe.hpi4 ((sig >>> 0) &&& 3)) fun d0 n0 ok0 e0 hn0 => ?_
    have hp := hp.ext e0; have hCe := hCe.ext e0; have hsD := hsD.ext e0; have hTwo := hTwo.ext e0; have hdx := fun k => (hdx k).ext e0
    refine dag_ex_step (buildDihFromDx4_spec ok0 hp.hc0 hp.hc1 (hp.hy (restDihPerm 1 0)) (hdx 1) hTwo hCe.hpi2 hCe.hpi4 ((sig >>> 2) &&& 3)) fun d1 n1 ok1 e1 hn1 => ?_
    have hp := hp.ext e1; have hCe := hCe.ext e1; have hsD := hsD.ext e1; have hTwo := hTwo.ext e1; have hdx := fun k => (hdx k).ext e1; have hn0 := hn0.ext e1
    refine dag_ex_step (buildDihFromDx4_spec ok1 hp.hc0 hp.hc1 (hp.hy (restDihPerm 2 0)) (hdx 2) hTwo hCe.hpi2 hCe.hpi4 ((sig >>> 4) &&& 3)) fun d2 n2 ok2 e2 hn2 => ?_
    have hp := hp.ext e2; have hCe := hCe.ext e2; have hsD := hsD.ext e2; have hTwo := hTwo.ext e2; have hdx := fun k => (hdx k).ext e2; have hn0 := hn0.ext e2; have hn1 := hn1.ext e2
    refine dag_ex_step (buildDihFromDx4_spec ok2 hp.hc0 hp.hc1 (hp.hy (restDihPerm 3 0)) (hdx 3) hTwo hCe.hpi2 hCe.hpi4 ((sig >>> 6) &&& 3)) fun d3 n3 ok3 e3 hn3 => ?_
    have hp := hp.ext e3; have hCe := hCe.ext e3; have hsD := hsD.ext e3; have hTwo := hTwo.ext e3; have hdx := fun k => (hdx k).ext e3; have hn0 := hn0.ext e3; have hn1 := hn1.ext e3; have hn2 := hn2.ext e3
    refine dag_ex_step (buildDihFromDx4_spec ok3 hp.hc0 hp.hc1 (hp.hy (restDihPerm 4 0)) (hdx 4) hTwo hCe.hpi2 hCe.hpi4 ((sig >>> 8) &&& 3)) fun d4 n4 ok4 e4 hn4 => ?_
    have hp := hp.ext e4; have hCe := hCe.ext e4; have hsD := hsD.ext e4; have hTwo := hTwo.ext e4; have hdx := fun k => (hdx k).ext e4; have hn0 := hn0.ext e4; have hn1 := hn1.ext e4; have hn2 := hn2.ext e4; have hn3 := hn3.ext e4
    refine dag_ex_step (buildDihFromDx4_spec ok4 hp.hc0 hp.hc1 (hp.hy (restDihPerm 5 0)) (hdx 5) hTwo hCe.hpi2 hCe.hpi4 ((sig >>> 10) &&& 3)) fun d5 n5 ok5 e5 hn5 => ?_
    have hp := hp.ext e5; have hCe := hCe.ext e5; have hsD := hsD.ext e5; have hn0 := hn0.ext e5; have hn1 := hn1.ext e5; have hn2 := hn2.ext e5; have hn3 := hn3.ext e5; have hn4 := hn4.ext e5
    refine dag_ex_step (step_dRat ok5 (mkQR 1 (12 * w))) fun dG12 cG12 okG12 eG12 hcG12 => ?_
    have hp := hp.ext eG12; have hCe := hCe.ext eG12; have hsD := hsD.ext eG12
    have hn0 := hn0.ext eG12; have hn1 := hn1.ext eG12; have hn2 := hn2.ext eG12; have hn3 := hn3.ext eG12; have hn4 := hn4.ext eG12; have hn5 := hn5.ext eG12
    refine dag_ex_step (step_dMul okG12 hsD hcG12) fun dVol tVol okVol eVol htVol => ?_
    have hp := hp.ext eVol; have hCe := hCe.ext eVol
    have hn0 := hn0.ext eVol; have hn1 := hn1.ext eVol; have hn2 := hn2.ext eVol; have hn3 := hn3.ext eVol; have hn4 := hn4.ext eVol; have hn5 := hn5.ext eVol
    refine dag_ex_step (step_dRat okVol (mkQR 1 w)) fun dG cG okG eG hcG => ?_
    have hp := hp.ext eG; have hCe := hCe.ext eG; have htVol := htVol.ext eG
    have hn0 := hn0.ext eG; have hn1 := hn1.ext eG; have hn2 := hn2.ext eG; have hn3 := hn3.ext eG; have hn4 := hn4.ext eG; have hn5 := hn5.ext eG
    refine dag_ex_step (step_dMul okG hCe.hc8mm1 hcG) fun d8m t8m ok8m e8m ht8m => ?_
    have hp := hp.ext e8m; have hCe := hCe.ext e8m; have htVol := htVol.ext e8m
    have hn0 := hn0.ext e8m; have hn1 := hn1.ext e8m; have hn2 := hn2.ext e8m; have hn3 := hn3.ext e8m; have hn4 := hn4.ext e8m; have hn5 := hn5.ext e8m
    refine dag_ex_step (step_dAdd ok8m htVol ht8m) fun dAcc0 acc0 okAcc0 eAcc0 hacc0 => ?_
    have hp := hp.ext eAcc0; have hCe := hCe.ext eAcc0
    have hn0 := hn0.ext eAcc0; have hn1 := hn1.ext eAcc0; have hn2 := hn2.ext eAcc0; have hn3 := hn3.ext eAcc0; have hn4 := hn4.ext eAcc0; have hn5 := hn5.ext eAcc0
    refine dag_ex_step (step_dRat okAcc0 (mkQR (-1) w)) fun dNegG cNegG okNegG eNegG hcNegG => ?_
    have hp := hp.ext eNegG; have hCe := hCe.ext eNegG; have hacc0 := hacc0.ext eNegG
    have hn0 := hn0.ext eNegG; have hn1 := hn1.ext eNegG; have hn2 := hn2.ext eNegG; have hn3 := hn3.ext eNegG; have hn4 := hn4.ext eNegG; have hn5 := hn5.ext eNegG
    -- Prove one loop step cleanly
    have hd_val : ∀ (k : Fin 6), ∃ fd, NodeEq dNegG
        (vec6 n0 n1 n2 n3 n4 n5 k) fd ∧
        ∀ x, (tBox root).mem x → fd x = dihYPerm k x := by
      have hslot := sigModeOK_slot hsig
      have h_eq_dih : ∀ (k : Fin 6) (x : Fin 6 → ℝ), (tBox root).mem x →
          (let sm := (sig >>> (2 * k.val)) &&& 3
           let t := dihRatio k x
           if sm == 0 then Real.pi / 2 + Real.arctan t
           else if sm == 1 then Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹)
           else (Real.pi / 2 + Real.pi / 4) + Real.arctan ((t - 1) * (1 + t)⁻¹)) = dihYPerm k x := by
        intro k x hx
        rw [dihYPerm_eq_pi2_add_arctan k x (hpos x hx) (hd x hx)]
        have hk := hslot k; have htk := ht x hx k
        apply dih_mode_eq
        · intro h1; cases ha : allowHi k
          · simp only [ha, Bool.false_eq_true, ↓reduceIte] at htk; exact htk
          · simp only [ha, ↓reduceIte] at hk; omega
        · intro h0 h1; cases ha : allowHi k
          · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hk; omega
          · simp only [ha, ↓reduceIte] at htk; exact htk
      intro k; fin_cases k
      · exact ⟨_, hn0, fun x hx => h_eq_dih 0 x hx⟩
      · exact ⟨_, hn1, fun x hx => h_eq_dih 1 x hx⟩
      · exact ⟨_, hn2, fun x hx => h_eq_dih 2 x hx⟩
      · exact ⟨_, hn3, fun x hx => h_eq_dih 3 x hx⟩
      · exact ⟨_, hn4, fun x hx => h_eq_dih 4 x hx⟩
      · exact ⟨_, hn5, fun x hx => h_eq_dih 5 x hx⟩
    dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
    obtain ⟨fLoop, hokL, hextL, htopL, hnodeL, hLoopEq⟩ :=
      gamma4_loop_spec w hw lmMask root C cNegG (vec6 n0 n1 n2 n3 n4 n5)
        (List.finRange 6) dNegG acc0 _ okNegG hp hCe
        (hcNegG.congr fun _ => by rw [qrToQ_mkQR (-1) w hw]; push_cast; ring)
        hd_val hacc0
    have htopL' : _ := htopL (by decide)
    have hfr6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
    -- Handle trailing `if cC.n != 0`
    by_cases hcn : (cC.n != 0) = true
    · simp only [hcn, ↓reduceIte]
      have sc := step_dRat hokL cC
      have sfin := step_dAdd sc.1 (hnodeL.ext sc.2.1) sc.2.2.2
      refine ⟨_, ⟨sfin.1, hextL.trans (sc.2.1.trans sfin.2.1), sfin.2.2.1, sfin.2.2.2⟩, fun x hx => ?_⟩
      rw [hLoopEq x hx, hfr6, qrToQ_mkQR 1 (12 * w) (by omega), qrToQ_mkQR 1 w hw]
      unfold gamma4DivTarget
      rw [gamma4fgcy_div_eq_sum w lmMask x (hlm x hx)]
      simp only [Fin.sum_univ_six, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, deltaXY,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl]
      push_cast; ring
    · simp only [Bool.not_eq_true] at hcn
      have hc0 : cC.n = 0 := by simpa using hcn
      have hcq0 : (qrToQ cC : ℝ) = 0 := by
        simp [qrToQ_def, hc0]
      simp only [hcn, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fLoop, ⟨hokL, hextL, htopL', hnodeL⟩, fun x hx => ?_⟩
      rw [hLoopEq x hx, hfr6, qrToQ_mkQR 1 (12 * w) (by omega), qrToQ_mkQR 1 w hw]
      unfold gamma4DivTarget
      rw [hcq0, add_zero, gamma4fgcy_div_eq_sum w lmMask x (hlm x hx)]
      simp only [Fin.sum_univ_six, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, deltaXY,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl]
      push_cast; ring
  refine ⟨fun tags sqrts nd hnd => ?_, fun tags sqrts hne => ?_⟩
  · unfold mkGamma4Adapter at hnd
    split at hnd
    · exact (hbuild tags sqrts ‹_›).1 nd hnd
    · simp at hnd
  · unfold mkGamma4Adapter at hne ⊢
    by_cases hsig : sigModeOK allowHi tags = true
    · simp only [hsig, ↓reduceIte]; exact (hbuild tags sqrts hsig).2
    · simp only [hsig, Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne


end Kepler.Nli.Masters
