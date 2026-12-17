/-
Kepler.Nli.Masters.RestDagSoundExt — Soundness of `mkGamma4Adapter`, `mkGamma3fAdapter`,
`mkSchlafliAdapter`, and All-6-Axis `HasDerivAt` / `ContinuousOn` of `gamma4fgcy / 2`.

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.RestDagGamma3f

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

/-! ## 3. Schläfli Target, `mkSchlafliAdapter_sound`, and All-6-Axis `HasDerivAt` -/

/-- Pure `OxDebtCfg` for `gamma4fgcy / 2` (zero bump, zero linear terms). -/
def pureHalfCfg (lmMask : Fin 6 → Bool) : OxDebtCfg :=
  ⟨true, false, lmMask, qrZero, qrZero, qrZero, qrZero⟩

theorem oxGenFCfg_pureHalf (lmMask : Fin 6 → Bool) (x : Fin 6 → ℝ) :
    oxGenFCfg (pureHalfCfg lmMask) x =
      gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / 2 := by
  unfold oxGenFCfg oxGenF pureHalfCfg
  simp [qrZero, qrToQ_def]
  ring

/-- Canonical `S_4` tetrahedral edge permutation sending edge `axis` to slot `0` (for `lm=false`)
or slot `1` (for `lm=true`). Every permutation here is a rigid symmetry of the tetrahedron! -/
def tetPermTo0 (axis : Fin 6) : Fin 6 → Fin 6 := restDihPerm axis.val

theorem dihYPerm_comp (k : Nat) (j : Fin 6) (x : Fin 6 → ℝ) :
    dihYPerm j.val (fun i => x (restDihPerm k i)) = dihYPerm (restDihPerm k j).val x := by
  have hdih : ∀ a b c d e f b' c' e' f' : ℝ,
      deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (b'*b') (c'*c') (d*d) (e'*e') (f'*f') →
      deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (b'*b') (c'*c') (d*d) (e'*e') (f'*f') →
      dihY a b c d e f = dihY a b' c' d e' f' := fun a b c d e f b' c' e' f' h1 h2 => by
    unfold dihY dihXf; rw [h1, h2]
  match k with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
    fin_cases j <;> (
      simp only [dihYPerm, restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl] <;>
      (first | rfl | exact hdih _ _ _ _ _ _ _ _ _ _ (by unfold deltaX; ring) (by unfold deltaX4; ring)))

theorem gamma4fgcy_tetPerm (k : Nat) (x : Fin 6 → ℝ) :
    gamma4fgcy (x (restDihPerm k 0)) (x (restDihPerm k 1)) (x (restDihPerm k 2))
      (x (restDihPerm k 3)) (x (restDihPerm k 4)) (x (restDihPerm k 5)) lmfun =
    gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun := by
  have hvol : ∀ a b c d e f : ℝ, deltaY a b c d e f = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
      volY a b c d e f = volY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := fun a b c d e f h => by
    unfold volY volXf
    unfold deltaY at h; rw [h]
  have hd0 := dihYPerm_comp k 0 x; have hd1 := dihYPerm_comp k 1 x; have hd2 := dihYPerm_comp k 2 x
  have hd3 := dihYPerm_comp k 3 x; have hd4 := dihYPerm_comp k 4 x; have hd5 := dihYPerm_comp k 5 x
  change dihYPerm 0 _ = _ at hd0; change dihYPerm 1 _ = _ at hd1; change dihYPerm 2 _ = _ at hd2
  change dihYPerm 3 _ = _ at hd3; change dihYPerm 4 _ = _ at hd4; change dihYPerm 5 _ = _ at hd5
  have heq : oxGenFCfg (pureHalfCfg (vec6 false false false false false false)) (fun i => x (restDihPerm k i)) =
      oxGenFCfg (pureHalfCfg (vec6 false false false false false false)) x := by
    rw [oxGenFCfg_eq_sum, oxGenFCfg_eq_sum]
    simp only [pureHalfCfg, Bool.false_eq_true, ↓reduceIte, qrZero, qrToQ_def,
      Int.cast_zero, Nat.cast_zero, zero_add, zero_div, add_zero]
    rw [hd0, hd1, hd2, hd3, hd4, hd5]
    match k with
    | 0 => rfl
    | 1 | 2 | 3 | 4 | _ + 5 =>
      rw [hvol _ _ _ _ _ _ (by simp only [deltaY, deltaX, restDihPerm, vec6, Fin.isValue]; ring)]
      simp only [restDihPerm, vec6, Fin.isValue,
        show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
        show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
        show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl]
      ring
  linarith [oxGenFCfg_pureHalf (vec6 false false false false false false) (fun i => x (restDihPerm k i)),
            oxGenFCfg_pureHalf (vec6 false false false false false false) x, heq]

/-- Exact algebraic Schläfli target `√Δ * ∂(gamma4/2)/∂y_axis` matching `buildSchlafliM axis 2 lmMask`. -/
noncomputable def schlafliTarget (axis : Fin 6) (lmMask : Fin 6 → Bool) (x : Fin 6 → ℝ) : ℝ :=
  let c (k : Fin 6) : ℝ :=
    -(1 / 2 : ℝ) * (if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi)
  let dc (k : Fin 6) : ℝ := c k * x axis - c axis * x k
  let alg : ℝ :=
    match axis with
    | 0 =>
      let Ua := upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      let Ub := upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
      (x 0 * dXPartY 0 x) * (1 / 24 : ℝ) +
        (dc 3 * x 3 - (dc 1 * x 1 * dXPartY 2 x + dc 5 * x 5 * dXPartY 4 x) * Ua⁻¹
          - (dc 2 * x 2 * dXPartY 1 x + dc 4 * x 4 * dXPartY 5 x) * Ub⁻¹) * 2
    | 1 =>
      let Ua := upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      let Ub := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
      (x 1 * dXPartY 1 x) * (1 / 24 : ℝ) +
        (dc 4 * x 4 - (dc 0 * x 0 * dXPartY 2 x + dc 5 * x 5 * dXPartY 3 x) * Ua⁻¹
          - (dc 2 * x 2 * dXPartY 0 x + dc 3 * x 3 * dXPartY 5 x) * Ub⁻¹) * 2
    | 2 =>
      let Ua := upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
      let Ub := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
      (x 2 * dXPartY 2 x) * (1 / 24 : ℝ) +
        (dc 5 * x 5 - (dc 0 * x 0 * dXPartY 1 x + dc 4 * x 4 * dXPartY 3 x) * Ua⁻¹
          - (dc 1 * x 1 * dXPartY 0 x + dc 3 * x 3 * dXPartY 4 x) * Ub⁻¹) * 2
    | 3 =>
      let Ua := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
      let Ub := upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
      (x 3 * dXPartY 3 x) * (1 / 24 : ℝ) +
        (dc 0 * x 0 - (dc 1 * x 1 * dXPartY 5 x + dc 2 * x 2 * dXPartY 4 x) * Ua⁻¹
          - (dc 4 * x 4 * dXPartY 2 x + dc 5 * x 5 * dXPartY 1 x) * Ub⁻¹) * 2
    | 4 =>
      let Ua := upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
      let Ub := upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
      (x 4 * dXPartY 4 x) * (1 / 24 : ℝ) +
        (dc 1 * x 1 - (dc 0 * x 0 * dXPartY 5 x + dc 2 * x 2 * dXPartY 3 x) * Ua⁻¹
          - (dc 3 * x 3 * dXPartY 2 x + dc 5 * x 5 * dXPartY 0 x) * Ub⁻¹) * 2
    | 5 =>
      let Ua := upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      let Ub := upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
      (x 5 * dXPartY 5 x) * (1 / 24 : ℝ) +
        (dc 2 * x 2 - (dc 0 * x 0 * dXPartY 4 x + dc 1 * x 1 * dXPartY 3 x) * Ua⁻¹
          - (dc 3 * x 3 * dXPartY 1 x + dc 4 * x 4 * dXPartY 0 x) * Ub⁻¹) * 2
  if lmMask axis then alg - Real.sqrt (deltaXY x) * dihYPerm axis x * (gchi1R / 2)
  else alg

theorem gchi0_add_h0_gchi1 : gchi0R + (63 / 25 : ℝ) * gchi1R = 4 * mm1 / Real.pi := by
  rw [← rest_gchi0_eq, ← rest_gchi1_eq]; ring

private theorem dag_step_step {m : DagM Nat} {k : Nat → DagM Nat}
    {d0 : DagB} {fm f : (Fin 6 → ℝ) → ℝ}
    (sm : DagStep d0 (m d0).1 (m d0).2 fm)
    (h : ∀ d1 n1, DagOK d1 → DagExt d0 d1 → NodeEq d1 n1 fm →
      DagStep d1 (k n1 d1).1 (k n1 d1).2 f) :
    DagStep d0 ((m >>= k) d0).1 ((m >>= k) d0).2 f := by
  dsimp only [Bind.bind, Monad.toBind]
  rcases hm : m d0 with ⟨d1, n1⟩
  rw [hm] at sm
  have hs := h d1 n1 sm.1 sm.2.1 sm.2.2.2
  exact ⟨hs.1, sm.2.1.trans hs.2.1, hs.2.2.1, hs.2.2.2⟩

theorem buildDiffC_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d) {C : RestConsts} (hC : RestConstsEq d C)
    (lmMask : Fin 6 → Bool) (axis k : Fin 6) :
    let r := buildDiffC C 2 lmMask axis k d
    DagStep d r.1 r.2 (fun x =>
      let ck := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi)
      let ca := -(1 / 2 : ℝ) * (if lmMask axis then gchi0R + x axis * gchi1R else 4 * mm1 / Real.pi)
      ck * x axis - ca * x k) := by
  dsimp only
  unfold buildDiffC
  cases hk : lmMask k <;> cases ha : lmMask axis <;> simp only [hk, ha, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · -- F, F
    refine dag_step_step (step_dRat hd (mkQR 1 2)) fun d1 cG ok1 e1 hcG => ?_
    have hp := hp.ext e1; have hC := hC.ext e1
    refine dag_step_step (step_dMul ok1 hC.hc4mm1 hcG) fun d2 p ok2 e2 hp2 => ?_
    have hp := hp.ext e2
    refine dag_step_step (step_dSub ok2 (hp.hy k) (hp.hy axis)) fun d3 dd ok3 e3 hdd => ?_
    have hp2 := hp2.ext e3
    have s4 := step_dMul ok3 hp2 hdd
    exact ⟨s4.1, s4.2.1, s4.2.2.1, s4.2.2.2.congr fun x => by rw [qrToQ_mkQR 1 2 (by omega)]; ring⟩
  · -- F, T
    refine dag_step_step (step_dSub hd (hp.hy k) (hp.hy axis)) fun d1 d1n ok1 e1 hd1 => ?_
    have hp := hp.ext e1; have hC := hC.ext e1
    refine dag_step_step (step_dMul ok1 hC.hgchi0 hd1) fun d2 t1 ok2 e2 ht1 => ?_
    have hp := hp.ext e2; have hC := hC.ext e2
    refine dag_step_step (step_dMul ok2 hC.hgchi1 (hp.hy axis)) fun d3 ga ok3 e3 hga => ?_
    have hp := hp.ext e3; have ht1 := ht1.ext e3
    refine dag_step_step (step_dRat ok3 (mkQR 63 25)) fun d4 ch0 ok4 e4 hch0 => ?_
    have hp := hp.ext e4; have ht1 := ht1.ext e4; have hga := hga.ext e4
    refine dag_step_step (step_dSub ok4 (hp.hy k) hch0) fun d5 d2n ok5 e5 hd2 => ?_
    have ht1 := ht1.ext e5; have hga := hga.ext e5
    refine dag_step_step (step_dMul ok5 hga hd2) fun d6 t2 ok6 e6 ht2 => ?_
    have ht1 := ht1.ext e6
    refine dag_step_step (step_dRat ok6 (mkQR 1 2)) fun d7 cG ok7 e7 hcG => ?_
    have ht1 := ht1.ext e7; have ht2 := ht2.ext e7
    refine dag_step_step (step_dAdd ok7 ht1 ht2) fun d8 sn ok8 e8 hsn => ?_
    have hcG := hcG.ext e8
    have s9 := step_dMul ok8 hcG hsn
    exact ⟨s9.1, s9.2.1, s9.2.2.1, s9.2.2.2.congr fun x => by
      rw [qrToQ_mkQR 63 25 (by omega), qrToQ_mkQR 1 2 (by omega), ← gchi0_add_h0_gchi1]; ring⟩
  · -- T, F
    refine dag_step_step (step_dSub hd (hp.hy k) (hp.hy axis)) fun d1 d1n ok1 e1 hd1 => ?_
    have hp := hp.ext e1; have hC := hC.ext e1
    refine dag_step_step (step_dMul ok1 hC.hgchi0 hd1) fun d2 t1 ok2 e2 ht1 => ?_
    have hp := hp.ext e2; have hC := hC.ext e2
    refine dag_step_step (step_dMul ok2 hC.hgchi1 (hp.hy k)) fun d3 gk ok3 e3 hgk => ?_
    have hp := hp.ext e3; have ht1 := ht1.ext e3
    refine dag_step_step (step_dRat ok3 (mkQR 63 25)) fun d4 ch0 ok4 e4 hch0 => ?_
    have hp := hp.ext e4; have ht1 := ht1.ext e4; have hgk := hgk.ext e4
    refine dag_step_step (step_dSub ok4 hch0 (hp.hy axis)) fun d5 d2n ok5 e5 hd2 => ?_
    have ht1 := ht1.ext e5; have hgk := hgk.ext e5
    refine dag_step_step (step_dMul ok5 hgk hd2) fun d6 t2 ok6 e6 ht2 => ?_
    have ht1 := ht1.ext e6
    refine dag_step_step (step_dRat ok6 (mkQR 1 2)) fun d7 cG ok7 e7 hcG => ?_
    have ht1 := ht1.ext e7; have ht2 := ht2.ext e7
    refine dag_step_step (step_dAdd ok7 ht1 ht2) fun d8 sn ok8 e8 hsn => ?_
    have hcG := hcG.ext e8
    have s9 := step_dMul ok8 hcG hsn
    exact ⟨s9.1, s9.2.1, s9.2.2.1, s9.2.2.2.congr fun x => by
      rw [qrToQ_mkQR 63 25 (by omega), qrToQ_mkQR 1 2 (by omega), ← gchi0_add_h0_gchi1]; ring⟩
  · -- T, T
    refine dag_step_step (step_dRat hd (mkQR 1 2)) fun d1 cG ok1 e1 hcG => ?_
    have hp := hp.ext e1; have hC := hC.ext e1
    refine dag_step_step (step_dMul ok1 hC.hgchi0 hcG) fun d2 p ok2 e2 hp2 => ?_
    have hp := hp.ext e2
    refine dag_step_step (step_dSub ok2 (hp.hy k) (hp.hy axis)) fun d3 dd ok3 e3 hdd => ?_
    have hp2 := hp2.ext e3
    have s4 := step_dMul ok3 hp2 hdd
    exact ⟨s4.1, s4.2.1, s4.2.2.1, s4.2.2.2.congr fun x => by rw [qrToQ_mkQR 1 2 (by omega)]; ring⟩

private theorem dag_forIn_cons {α β : Type} (a : α) (as : List α) (s : β)
    (f : α → β → DagM (ForInStep β)) (d : DagB) :
    (forIn (a :: as) s f) d =
      match f a s d with
      | (d', ForInStep.done s') => (d', s')
      | (d', ForInStep.yield s') => (forIn as s' f) d' := by
  simp only [List.forIn_cons, Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
  cases f a s d with
  | mk d' st => cases st <;> rfl

private theorem dag_forIn_nil {α β : Type} (s : β)
    (f : α → β → DagM (ForInStep β)) (d : DagB) :
    (forIn ([] : List α) s f) d = (d, s) := by
  simp only [List.forIn_nil]; rfl

private theorem schlafli_face1_step (d0 : DagB) (acc0 : Nat)
    (ia ib ic : Fin 6) (ta tb : Nat)
    (fAcc fa fb : (Fin 6 → ℝ) → ℝ)
    (hok : DagOK d0) (hp : PreludeEq d0)
    (hAcc : NodeEq d0 acc0 fAcc) (ha : NodeEq d0 ta fa) (hb : NodeEq d0 tb fb) :
    let r := (do
      let sNum ← dAdd ta tb
      let u ← buildUps (6 + ia.val) (6 + ib.val) (6 + ic.val)
      let uInv ← dInv u
      let p1 ← dMul sNum uInv
      let p2 ← dMul p1 idxC2
      dAdd acc0 p2) d0
    DagStep d0 r.1 r.2 (fun x =>
      fAcc x + (fa x + fb x) * (upsX (x ia * x ia) (x ib * x ib) (x ic * x ic))⁻¹ * 2) := by
  refine dag_step_step (step_dAdd hok ha hb) fun d1 sNum ok1 e1 hsNum => ?_
  have hp := hp.ext e1; have hAcc := hAcc.ext e1
  refine dag_step_step (buildUps_spec ok1 hp.hc2 (hp.hx ia) (hp.hx ib) (hp.hx ic)) fun d2 u ok2 e2 hu => ?_
  have hp := hp.ext e2; have hAcc := hAcc.ext e2; have hsNum := hsNum.ext e2
  refine dag_step_step (step_dInv ok2 hu) fun d3 uInv ok3 e3 huInv => ?_
  have hp := hp.ext e3; have hAcc := hAcc.ext e3; have hsNum := hsNum.ext e3
  refine dag_step_step (step_dMul ok3 hsNum huInv) fun d4 p1 ok4 e4 hp1 => ?_
  have hp := hp.ext e4; have hAcc := hAcc.ext e4
  refine dag_step_step (step_dMul ok4 hp1 hp.hc2) fun d5 p2 ok5 e5 hp2 => ?_
  have hAcc := hAcc.ext e5
  exact step_dAdd ok5 hAcc hp2

private def schlafliRun2 (r1 : DagB × (Nat × List ((Nat × Nat × Nat) × List Nat))) : DagB × Nat :=
  (do
    let mut acc := r1.2.1
    for (face, terms) in r1.2.2 do
      match terms with
      | [] => pure ()
      | t0 :: ts =>
          let mut sNum := t0
          for t in ts do
            sNum ← dAdd sNum t
          let (ia, ib, ic) := face
          let u ← buildUps (6 + ia) (6 + ib) (6 + ic)
          let uInv ← dInv u
          let p1 ← dMul sNum uInv
          let p2 ← dMul p1 idxC2
          acc ← dAdd acc p2
    pure acc) r1.1

private theorem schlafli_faces2_step (d0 : DagB) (acc0 : Nat)
    (ia1 ib1 ic1 ia2 ib2 ic2 : Fin 6) (t1a t1b t2a t2b : Nat)
    (l : List ((Nat × Nat × Nat) × List Nat))
    (hl : l = [((ia1.val, ib1.val, ic1.val), [t1a, t1b]), ((ia2.val, ib2.val, ic2.val), [t2a, t2b])])
    (fAcc f1a f1b f2a f2b : (Fin 6 → ℝ) → ℝ)
    (hok : DagOK d0) (hp : PreludeEq d0)
    (hAcc : NodeEq d0 acc0 fAcc)
    (h1a : NodeEq d0 t1a f1a) (h1b : NodeEq d0 t1b f1b)
    (h2a : NodeEq d0 t2a f2a) (h2b : NodeEq d0 t2b f2b) :
    let r := schlafliRun2 (d0, (acc0, l))
    DagStep d0 r.1 r.2 (fun x =>
      fAcc x
        + (f1a x + f1b x) * (upsX (x ia1 * x ia1) (x ib1 * x ib1) (x ic1 * x ic1))⁻¹ * 2
        + (f2a x + f2b x) * (upsX (x ia2 * x ia2) (x ib2 * x ib2) (x ic2 * x ic2))⁻¹ * 2) := by
  subst hl
  have heq : schlafliRun2 (d0, (acc0, [((ia1.val, ib1.val, ic1.val), [t1a, t1b]), ((ia2.val, ib2.val, ic2.val), [t2a, t2b])])) =
    ((do
      let sNum ← dAdd t1a t1b
      let u ← buildUps (6 + ia1.val) (6 + ib1.val) (6 + ic1.val)
      let uInv ← dInv u
      let p1 ← dMul sNum uInv
      let p2 ← dMul p1 idxC2
      dAdd acc0 p2) >>= fun acc1 =>
     (do
      let sNum ← dAdd t2a t2b
      let u ← buildUps (6 + ia2.val) (6 + ib2.val) (6 + ic2.val)
      let uInv ← dInv u
      let p1 ← dMul sNum uInv
      let p2 ← dMul p1 idxC2
      dAdd acc1 p2)) d0 := by
    unfold schlafliRun2
    simp only [List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
  dsimp only
  rw [heq]
  refine dag_step_step (schlafli_face1_step d0 acc0 ia1 ib1 ic1 t1a t1b fAcc f1a f1b hok hp hAcc h1a h1b) fun d1 acc1 ok1 e1 hacc1 => ?_
  exact schlafli_face1_step d1 acc1 ia2 ib2 ic2 t2a t2b _ f2a f2b ok1 (hp.ext e1) hacc1 (h2a.ext e1) (h2b.ext e1)

private theorem schlafli_alg_ring (a0 o3 d1a x1a z1a d1b x1b z1b d2a x2a z2a d2b x2b z2b u1 u2 : ℝ) :
    (a0 + o3 * 2) + (-d1a * x1a * z1a + -d1b * x1b * z1b) * u1 * 2 +
      (-d2a * x2a * z2a + -d2b * x2b * z2b) * u2 * 2 =
      a0 + (o3 - (d1a * x1a * z1a + d1b * x1b * z1b) * u1 -
        (d2a * x2a * z2a + d2b * x2b * z2b) * u2) * 2 := by ring

private theorem schlafli_alg_spec (axis : Fin 6) (lmMask : Fin 6 → Bool)
    (dCur : DagB) (C : RestConsts) (dxs : Fin 6 → Nat) (acc0 : Nat)
    (fDiffC : Fin 6 → DagM Nat)
    (hfDiffC : ∀ {d : DagB} (k : Fin 6), DagOK d → PreludeEq d → RestConstsEq d C →
      let r := fDiffC k d
      DagStep d r.1 r.2 (fun x =>
        let ck := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi)
        let ca := -(1 / 2 : ℝ) * (if lmMask axis then gchi0R + x axis * gchi1R else 4 * mm1 / Real.pi)
        ck * x axis - ca * x k))
    (hok : DagOK dCur) (hpc : PreludeEq dCur) (hCc : RestConstsEq dCur C)
    (hdxs : ∀ j : Fin 6, NodeEq dCur (dxs j) (dXPartY j))
    (hacc0 : NodeEq dCur acc0 (fun x => x axis * dXPartY axis x * (1 / 24 : ℝ))) :
    let r := (do
      let mut acc := acc0
      let mut faces : List ((Nat × Nat × Nat) × List Nat) := []
      for k in List.finRange 6 do
        if k != axis then
          let diffC ← fDiffC k
          match schlafliSlotInfo axis k with
          | none =>
              let dk ← dMul diffC k.val
              let t ← dMul dk idxC2
              acc ← dAdd acc t
          | some (face, dxEdge) =>
              let ndc ← dNeg diffC
              let ndck ← dMul ndc k.val
              let term ← dMul ndck (dxs dxEdge)
              if faces.any (fun (p : (Nat × Nat × Nat) × List Nat) => p.1 == face) then
                faces := faces.map (fun (p : (Nat × Nat × Nat) × List Nat) => if p.1 == face then (p.1, p.2 ++ [term]) else p)
              else
                faces := faces ++ [(face, [term])]
      for (face, terms) in faces do
        match terms with
        | [] => pure ()
        | t0 :: ts =>
            let mut sNum := t0
            for t in ts do
              sNum ← dAdd sNum t
            let (ia, ib, ic) := face
            let u ← buildUps (6 + ia) (6 + ib) (6 + ic)
            let uInv ← dInv u
            let p1 ← dMul sNum uInv
            let p2 ← dMul p1 idxC2
            acc ← dAdd acc p2
      pure acc) dCur
    DagStep dCur r.1 r.2 (fun x =>
      let c (k : Fin 6) : ℝ := -(1 / 2 : ℝ) * (if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi)
      let dc (k : Fin 6) : ℝ := c k * x axis - c axis * x k
      match axis with
      | 0 => (x 0 * dXPartY 0 x) * (1/24 : ℝ) + (dc 3 * x 3 - (dc 1 * x 1 * dXPartY 2 x + dc 5 * x 5 * dXPartY 4 x) * (upsX (x 0*x 0) (x 1*x 1) (x 5*x 5))⁻¹ - (dc 2 * x 2 * dXPartY 1 x + dc 4 * x 4 * dXPartY 5 x) * (upsX (x 0*x 0) (x 2*x 2) (x 4*x 4))⁻¹) * 2
      | 1 => (x 1 * dXPartY 1 x) * (1/24 : ℝ) + (dc 4 * x 4 - (dc 0 * x 0 * dXPartY 2 x + dc 5 * x 5 * dXPartY 3 x) * (upsX (x 0*x 0) (x 1*x 1) (x 5*x 5))⁻¹ - (dc 2 * x 2 * dXPartY 0 x + dc 3 * x 3 * dXPartY 5 x) * (upsX (x 1*x 1) (x 2*x 2) (x 3*x 3))⁻¹) * 2
      | 2 => (x 2 * dXPartY 2 x) * (1/24 : ℝ) + (dc 5 * x 5 - (dc 0 * x 0 * dXPartY 1 x + dc 4 * x 4 * dXPartY 3 x) * (upsX (x 0*x 0) (x 2*x 2) (x 4*x 4))⁻¹ - (dc 1 * x 1 * dXPartY 0 x + dc 3 * x 3 * dXPartY 4 x) * (upsX (x 1*x 1) (x 2*x 2) (x 3*x 3))⁻¹) * 2
      | 3 => (x 3 * dXPartY 3 x) * (1/24 : ℝ) + (dc 0 * x 0 - (dc 1 * x 1 * dXPartY 5 x + dc 2 * x 2 * dXPartY 4 x) * (upsX (x 1*x 1) (x 2*x 2) (x 3*x 3))⁻¹ - (dc 4 * x 4 * dXPartY 2 x + dc 5 * x 5 * dXPartY 1 x) * (upsX (x 3*x 3) (x 4*x 4) (x 5*x 5))⁻¹) * 2
      | 4 => (x 4 * dXPartY 4 x) * (1/24 : ℝ) + (dc 1 * x 1 - (dc 0 * x 0 * dXPartY 5 x + dc 2 * x 2 * dXPartY 3 x) * (upsX (x 0*x 0) (x 2*x 2) (x 4*x 4))⁻¹ - (dc 3 * x 3 * dXPartY 2 x + dc 5 * x 5 * dXPartY 0 x) * (upsX (x 3*x 3) (x 4*x 4) (x 5*x 5))⁻¹) * 2
      | 5 => (x 5 * dXPartY 5 x) * (1/24 : ℝ) + (dc 2 * x 2 - (dc 0 * x 0 * dXPartY 4 x + dc 1 * x 1 * dXPartY 3 x) * (upsX (x 0*x 0) (x 1*x 1) (x 5*x 5))⁻¹ - (dc 3 * x 3 * dXPartY 1 x + dc 4 * x 4 * dXPartY 0 x) * (upsX (x 3*x 3) (x 4*x 4) (x 5*x 5))⁻¹) * 2) := by
  let dcFun (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
    (-(1 / 2 : ℝ) * (if lmMask k then gchi0R + x k * gchi1R else 4 * mm1 / Real.pi)) * x axis
    - (-(1 / 2 : ℝ) * (if lmMask axis then gchi0R + x axis * gchi1R else 4 * mm1 / Real.pi)) * x k
  have mkFaceT : ∀ {d0 : DagB} (k dxE : Fin 6), DagOK d0 → PreludeEq d0 → RestConstsEq d0 C →
      NodeEq d0 (dxs dxE) (dXPartY dxE) →
      let r := (do let dc ← fDiffC k; let ndc ← dNeg dc; let ndck ← dMul ndc k.val; dMul ndck (dxs dxE)) d0
      DagStep d0 r.1 r.2 (fun x => -(dcFun k x) * x k * dXPartY dxE x) := by
    intro d0 k dxE ok0 p0 c0 dx0
    dsimp only
    refine dag_step_step (hfDiffC k ok0 p0 c0) fun d1 dc ok1 e1 hdc => ?_
    have p0 := p0.ext e1; have dx0 := dx0.ext e1
    refine dag_step_step (step_dNeg ok1 p0.hc0 hdc) fun d2 ndc ok2 e2 hndc => ?_
    have p0 := p0.ext e2; have dx0 := dx0.ext e2
    refine dag_step_step (step_dMul ok2 hndc (p0.hy k)) fun d3 ndck ok3 e3 hndck => ?_
    have dx0 := dx0.ext e3
    exact step_dMul ok3 hndck dx0
  have mkOppT : ∀ {d0 : DagB} (k : Fin 6) (accI : Nat) {fA : (Fin 6 → ℝ) → ℝ},
      DagOK d0 → PreludeEq d0 → RestConstsEq d0 C → NodeEq d0 accI fA →
      let r := (do let dc ← fDiffC k; let dk ← dMul dc k.val; let t ← dMul dk idxC2; dAdd accI t) d0
      DagStep d0 r.1 r.2 (fun x => fA x + dcFun k x * x k * 2) := by
    intro d0 k accI fA ok0 p0 c0 ha0
    dsimp only
    refine dag_step_step (hfDiffC k ok0 p0 c0) fun d1 dc ok1 e1 hdc => ?_
    have p0 := p0.ext e1; have ha0 := ha0.ext e1
    refine dag_step_step (step_dMul ok1 hdc (p0.hy k)) fun d2 dk ok2 e2 hdk => ?_
    have p0 := p0.ext e2; have ha0 := ha0.ext e2
    refine dag_step_step (step_dMul ok2 hdk p0.hc2) fun d3 t ok3 e3 ht => ?_
    have ha0 := ha0.ext e3
    exact step_dAdd ok3 ha0 ht
  have hfr6 : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [hfr6]
  let body1 : Fin 6 → Nat × List ((Nat × Nat × Nat) × List Nat) → DagM (ForInStep (Nat × List ((Nat × Nat × Nat) × List Nat))) :=
    fun k r => do
      let mut acc := r.1
      let mut faces := r.2
      if k != axis then
        let diffC ← fDiffC k
        match schlafliSlotInfo axis k with
        | none =>
            let dk ← dMul diffC k.val
            let t ← dMul dk idxC2
            acc ← dAdd acc t
        | some (face, dxEdge) =>
            let ndc ← dNeg diffC
            let ndck ← dMul ndc k.val
            let term ← dMul ndck (dxs dxEdge)
            if faces.any (fun (p : (Nat × Nat × Nat) × List Nat) => p.1 == face) then
              faces := faces.map (fun (p : (Nat × Nat × Nat) × List Nat) => if p.1 == face then (p.1, p.2 ++ [term]) else p)
            else
              faces := faces ++ [(face, [term])]
      pure (ForInStep.yield (acc, faces))
  have step_skip : ∀ (k : Fin 6) (ks : List (Fin 6)) (acc : Nat) (faces : List ((Nat × Nat × Nat) × List Nat)) (d : DagB),
      (k != axis) = false →
      (forIn (k :: ks) (acc, faces) body1) d = (forIn ks (acc, faces) body1) d := by
    intro k ks acc faces d hne
    rw [dag_forIn_cons]; dsimp only [body1, Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have loop_opp : ∀ {k : Fin 6} {ks : List (Fin 6)} {acc : Nat} {faces : List ((Nat × Nat × Nat) × List Nat)}
      {d : DagB} {fA fOut : (Fin 6 → ℝ) → ℝ},
      (k != axis) = true → schlafliSlotInfo axis k = none →
      DagOK d → PreludeEq d → RestConstsEq d C → NodeEq d acc fA →
      (∀ d1 a1, DagOK d1 → DagExt d d1 → NodeEq d1 a1 (fun x => fA x + dcFun k x * x k * 2) →
        DagStep d1 (schlafliRun2 ((forIn ks (a1, faces) body1) d1)).1 (schlafliRun2 ((forIn ks (a1, faces) body1) d1)).2 fOut) →
      DagStep d (schlafliRun2 ((forIn (k :: ks) (acc, faces) body1) d)).1 (schlafliRun2 ((forIn (k :: ks) (acc, faces) body1) d)).2 fOut := by
    intro k ks acc faces d fA fOut hne hslot ok0 p0 c0 ha0 hk
    rw [dag_forIn_cons]; dsimp only [body1, Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
    simp only [hne, ↓reduceIte, hslot]
    have s := mkOppT k acc ok0 p0 c0 ha0
    dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure] at s ⊢
    rcases hr : (let r := fDiffC k d; let r := dMul r.2 k.val r.1; let r := dMul r.2 idxC2 r.1; dAdd acc r.2 r.1) with ⟨d1, a1⟩
    rw [hr] at s
    have hrest := hk d1 a1 s.1 s.2.1 s.2.2.2
    exact ⟨hrest.1, s.2.1.trans hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩
  have loop_face : ∀ {k dxE : Fin 6} {ks : List (Fin 6)} {acc : Nat} {faces : List ((Nat × Nat × Nat) × List Nat)}
      {d : DagB} {face : Nat × Nat × Nat} {fOut : (Fin 6 → ℝ) → ℝ}
      (faces' : Nat → List ((Nat × Nat × Nat) × List Nat)),
      (k != axis) = true → schlafliSlotInfo axis k = some (face, dxE) →
      (∀ t1, (if faces.any (fun (p : (Nat × Nat × Nat) × List Nat) => p.1 == face) then
          faces.map (fun (p : (Nat × Nat × Nat) × List Nat) => if p.1 == face then (p.1, p.2 ++ [t1]) else p)
        else faces ++ [(face, [t1])]) = faces' t1) →
      DagOK d → PreludeEq d → RestConstsEq d C → NodeEq d (dxs dxE) (dXPartY dxE) →
      (∀ d1 t1, DagOK d1 → DagExt d d1 → NodeEq d1 t1 (fun x => -(dcFun k x) * x k * dXPartY dxE x) →
        DagStep d1 (schlafliRun2 ((forIn ks (acc, faces' t1) body1) d1)).1 (schlafliRun2 ((forIn ks (acc, faces' t1) body1) d1)).2 fOut) →
      DagStep d (schlafliRun2 ((forIn (k :: ks) (acc, faces) body1) d)).1 (schlafliRun2 ((forIn (k :: ks) (acc, faces) body1) d)).2 fOut := by
    intro k dxE ks acc faces d face fOut faces' hne hslot hfaces ok0 p0 c0 hdx0 hk
    rw [dag_forIn_cons]; dsimp only [body1, Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
    simp only [hne, ↓reduceIte, hslot]
    have s := mkFaceT k dxE ok0 p0 c0 hdx0
    dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure] at s ⊢
    rcases hr : (let r := fDiffC k d; let r := dNeg r.2 r.1; let r := dMul r.2 k.val r.1; dMul r.2 (dxs dxE) r.1) with ⟨d1, t1⟩
    rw [hr] at s
    have hrest := hk d1 t1 s.1 s.2.1 s.2.2.2
    have hf1 := hfaces t1
    by_cases hany : (faces.any (fun (p : (Nat × Nat × Nat) × List Nat) => p.1 == face)) = true
    · simp only [hany, ↓reduceIte] at hf1 ⊢
      rw [hf1]
      exact ⟨hrest.1, s.2.1.trans hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩
    · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hf1 ⊢
      rw [hf1]
      exact ⟨hrest.1, s.2.1.trans hrest.2.1, hrest.2.2.1, hrest.2.2.2⟩
  change DagStep dCur (schlafliRun2 ((forIn ([0, 1, 2, 3, 4, 5] : List (Fin 6)) (acc0, []) body1) dCur)).1
    (schlafliRun2 ((forIn ([0, 1, 2, 3, 4, 5] : List (Fin 6)) (acc0, []) body1) dCur)).2 _
  fin_cases axis
  · -- axis = 0
    rw [step_skip 0 _ _ _ _ (by decide)]
    refine loop_face (fun t1 => [((0, 1, 5), [t1])]) (by decide) rfl (fun _ => rfl) hok hpc hCc (hdxs 2) fun d1 t1 ok1 e1 ht1 => ?_
    have hpc := hpc.ext e1; have hCc := hCc.ext e1; have hdxs := fun j => (hdxs j).ext e1; have hacc0 := hacc0.ext e1
    refine loop_face (fun t2 => [((0, 1, 5), [t1]), ((0, 2, 4), [t2])]) (by decide) rfl (fun _ => rfl) ok1 hpc hCc (hdxs 1) fun d2 t2 ok2 e2 ht2 => ?_
    have hpc := hpc.ext e2; have hCc := hCc.ext e2; have hdxs := fun j => (hdxs j).ext e2; have hacc0 := hacc0.ext e2; have ht1 := ht1.ext e2
    refine loop_opp (by decide) rfl ok2 hpc hCc hacc0 fun d3 a3 ok3 e3 ha3 => ?_
    have hpc := hpc.ext e3; have hCc := hCc.ext e3; have hdxs := fun j => (hdxs j).ext e3; have ht1 := ht1.ext e3; have ht2 := ht2.ext e3
    refine loop_face (fun t4 => [((0, 1, 5), [t1]), ((0, 2, 4), [t2, t4])]) (by decide) rfl (fun _ => rfl) ok3 hpc hCc (hdxs 5) fun d4 t4 ok4 e4 ht4 => ?_
    have hpc := hpc.ext e4; have hCc := hCc.ext e4; have hdxs := fun j => (hdxs j).ext e4; have ht1 := ht1.ext e4; have ht2 := ht2.ext e4; have ha3 := ha3.ext e4
    refine loop_face (fun t5 => [((0, 1, 5), [t1, t5]), ((0, 2, 4), [t2, t4])]) (by decide) rfl (fun _ => rfl) ok4 hpc hCc (hdxs 4) fun d5 t5 ok5 e5 ht5 => ?_
    have hpc := hpc.ext e5; have ht1 := ht1.ext e5; have ht2 := ht2.ext e5; have ha3 := ha3.ext e5; have ht4 := ht4.ext e5
    rw [dag_forIn_nil]
    have u := schlafli_faces2_step d5 a3 0 1 5 0 2 4 t1 t5 t2 t4 [((0, 1, 5), [t1, t5]), ((0, 2, 4), [t2, t4])] rfl _ _ _ _ _ ok5 hpc ha3 ht1 ht5 ht2 ht4
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.congr fun x =>
      schlafli_alg_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · -- axis = 1
    refine loop_face (fun t0 => [((0, 1, 5), [t0])]) (by decide) rfl (fun _ => rfl) hok hpc hCc (hdxs 2) fun d0 t0 ok0 e0 ht0 => ?_
    have hpc := hpc.ext e0; have hCc := hCc.ext e0; have hdxs := fun j => (hdxs j).ext e0; have hacc0 := hacc0.ext e0
    rw [step_skip 1 _ _ _ _ (by decide)]
    refine loop_face (fun t2 => [((0, 1, 5), [t0]), ((1, 2, 3), [t2])]) (by decide) rfl (fun _ => rfl) ok0 hpc hCc (hdxs 0) fun d2 t2 ok2 e2 ht2 => ?_
    have hpc := hpc.ext e2; have hCc := hCc.ext e2; have hdxs := fun j => (hdxs j).ext e2; have hacc0 := hacc0.ext e2; have ht0 := ht0.ext e2
    refine loop_face (fun t3 => [((0, 1, 5), [t0]), ((1, 2, 3), [t2, t3])]) (by decide) rfl (fun _ => rfl) ok2 hpc hCc (hdxs 5) fun d3 t3 ok3 e3 ht3 => ?_
    have hpc := hpc.ext e3; have hCc := hCc.ext e3; have hdxs := fun j => (hdxs j).ext e3; have hacc0 := hacc0.ext e3; have ht0 := ht0.ext e3; have ht2 := ht2.ext e3
    refine loop_opp (by decide) rfl ok3 hpc hCc hacc0 fun d4 a4 ok4 e4 ha4 => ?_
    have hpc := hpc.ext e4; have hCc := hCc.ext e4; have hdxs := fun j => (hdxs j).ext e4; have ht0 := ht0.ext e4; have ht2 := ht2.ext e4; have ht3 := ht3.ext e4
    refine loop_face (fun t5 => [((0, 1, 5), [t0, t5]), ((1, 2, 3), [t2, t3])]) (by decide) rfl (fun _ => rfl) ok4 hpc hCc (hdxs 3) fun d5 t5 ok5 e5 ht5 => ?_
    have hpc := hpc.ext e5; have ht0 := ht0.ext e5; have ht2 := ht2.ext e5; have ht3 := ht3.ext e5; have ha4 := ha4.ext e5
    rw [dag_forIn_nil]
    have u := schlafli_faces2_step d5 a4 0 1 5 1 2 3 t0 t5 t2 t3 [((0, 1, 5), [t0, t5]), ((1, 2, 3), [t2, t3])] rfl _ _ _ _ _ ok5 hpc ha4 ht0 ht5 ht2 ht3
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.congr fun x =>
      schlafli_alg_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · -- axis = 2
    refine loop_face (fun t0 => [((0, 2, 4), [t0])]) (by decide) rfl (fun _ => rfl) hok hpc hCc (hdxs 1) fun d0 t0 ok0 e0 ht0 => ?_
    have hpc := hpc.ext e0; have hCc := hCc.ext e0; have hdxs := fun j => (hdxs j).ext e0; have hacc0 := hacc0.ext e0
    refine loop_face (fun t1 => [((0, 2, 4), [t0]), ((1, 2, 3), [t1])]) (by decide) rfl (fun _ => rfl) ok0 hpc hCc (hdxs 0) fun d1 t1 ok1 e1 ht1 => ?_
    have hpc := hpc.ext e1; have hCc := hCc.ext e1; have hdxs := fun j => (hdxs j).ext e1; have hacc0 := hacc0.ext e1; have ht0 := ht0.ext e1
    rw [step_skip 2 _ _ _ _ (by decide)]
    refine loop_face (fun t3 => [((0, 2, 4), [t0]), ((1, 2, 3), [t1, t3])]) (by decide) rfl (fun _ => rfl) ok1 hpc hCc (hdxs 4) fun d3 t3 ok3 e3 ht3 => ?_
    have hpc := hpc.ext e3; have hCc := hCc.ext e3; have hdxs := fun j => (hdxs j).ext e3; have hacc0 := hacc0.ext e3; have ht0 := ht0.ext e3; have ht1 := ht1.ext e3
    refine loop_face (fun t4 => [((0, 2, 4), [t0, t4]), ((1, 2, 3), [t1, t3])]) (by decide) rfl (fun _ => rfl) ok3 hpc hCc (hdxs 3) fun d4 t4 ok4 e4 ht4 => ?_
    have hpc := hpc.ext e4; have hCc := hCc.ext e4; have hacc0 := hacc0.ext e4; have ht0 := ht0.ext e4; have ht1 := ht1.ext e4; have ht3 := ht3.ext e4
    refine loop_opp (by decide) rfl ok4 hpc hCc hacc0 fun d5 a5 ok5 e5 ha5 => ?_
    have hpc := hpc.ext e5; have ht0 := ht0.ext e5; have ht1 := ht1.ext e5; have ht3 := ht3.ext e5; have ht4 := ht4.ext e5
    rw [dag_forIn_nil]
    have u := schlafli_faces2_step d5 a5 0 2 4 1 2 3 t0 t4 t1 t3 [((0, 2, 4), [t0, t4]), ((1, 2, 3), [t1, t3])] rfl _ _ _ _ _ ok5 hpc ha5 ht0 ht4 ht1 ht3
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.congr fun x =>
      schlafli_alg_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · -- axis = 3
    refine loop_opp (by decide) rfl hok hpc hCc hacc0 fun d0 a0 ok0 e0 ha0 => ?_
    have hpc := hpc.ext e0; have hCc := hCc.ext e0; have hdxs := fun j => (hdxs j).ext e0
    refine loop_face (fun t1 => [((1, 2, 3), [t1])]) (by decide) rfl (fun _ => rfl) ok0 hpc hCc (hdxs 5) fun d1 t1 ok1 e1 ht1 => ?_
    have hpc := hpc.ext e1; have hCc := hCc.ext e1; have hdxs := fun j => (hdxs j).ext e1; have ha0 := ha0.ext e1
    refine loop_face (fun t2 => [((1, 2, 3), [t1, t2])]) (by decide) rfl (fun _ => rfl) ok1 hpc hCc (hdxs 4) fun d2 t2 ok2 e2 ht2 => ?_
    have hpc := hpc.ext e2; have hCc := hCc.ext e2; have hdxs := fun j => (hdxs j).ext e2; have ha0 := ha0.ext e2; have ht1 := ht1.ext e2
    rw [step_skip 3 _ _ _ _ (by decide)]
    refine loop_face (fun t4 => [((1, 2, 3), [t1, t2]), ((3, 4, 5), [t4])]) (by decide) rfl (fun _ => rfl) ok2 hpc hCc (hdxs 2) fun d4 t4 ok4 e4 ht4 => ?_
    have hpc := hpc.ext e4; have hCc := hCc.ext e4; have hdxs := fun j => (hdxs j).ext e4; have ha0 := ha0.ext e4; have ht1 := ht1.ext e4; have ht2 := ht2.ext e4
    refine loop_face (fun t5 => [((1, 2, 3), [t1, t2]), ((3, 4, 5), [t4, t5])]) (by decide) rfl (fun _ => rfl) ok4 hpc hCc (hdxs 1) fun d5 t5 ok5 e5 ht5 => ?_
    have hpc := hpc.ext e5; have ha0 := ha0.ext e5; have ht1 := ht1.ext e5; have ht2 := ht2.ext e5; have ht4 := ht4.ext e5
    rw [dag_forIn_nil]
    have u := schlafli_faces2_step d5 a0 1 2 3 3 4 5 t1 t2 t4 t5 [((1, 2, 3), [t1, t2]), ((3, 4, 5), [t4, t5])] rfl _ _ _ _ _ ok5 hpc ha0 ht1 ht2 ht4 ht5
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.congr fun x =>
      schlafli_alg_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · -- axis = 4
    refine loop_face (fun t0 => [((0, 2, 4), [t0])]) (by decide) rfl (fun _ => rfl) hok hpc hCc (hdxs 5) fun d0 t0 ok0 e0 ht0 => ?_
    have hpc := hpc.ext e0; have hCc := hCc.ext e0; have hdxs := fun j => (hdxs j).ext e0; have hacc0 := hacc0.ext e0
    refine loop_opp (by decide) rfl ok0 hpc hCc hacc0 fun d1 a1 ok1 e1 ha1 => ?_
    have hpc := hpc.ext e1; have hCc := hCc.ext e1; have hdxs := fun j => (hdxs j).ext e1; have ht0 := ht0.ext e1
    refine loop_face (fun t2 => [((0, 2, 4), [t0, t2])]) (by decide) rfl (fun _ => rfl) ok1 hpc hCc (hdxs 3) fun d2 t2 ok2 e2 ht2 => ?_
    have hpc := hpc.ext e2; have hCc := hCc.ext e2; have hdxs := fun j => (hdxs j).ext e2; have ht0 := ht0.ext e2; have ha1 := ha1.ext e2
    refine loop_face (fun t3 => [((0, 2, 4), [t0, t2]), ((3, 4, 5), [t3])]) (by decide) rfl (fun _ => rfl) ok2 hpc hCc (hdxs 2) fun d3 t3 ok3 e3 ht3 => ?_
    have hpc := hpc.ext e3; have hCc := hCc.ext e3; have hdxs := fun j => (hdxs j).ext e3; have ht0 := ht0.ext e3; have ha1 := ha1.ext e3; have ht2 := ht2.ext e3
    rw [step_skip 4 _ _ _ _ (by decide)]
    refine loop_face (fun t5 => [((0, 2, 4), [t0, t2]), ((3, 4, 5), [t3, t5])]) (by decide) rfl (fun _ => rfl) ok3 hpc hCc (hdxs 0) fun d5 t5 ok5 e5 ht5 => ?_
    have hpc := hpc.ext e5; have ht0 := ht0.ext e5; have ha1 := ha1.ext e5; have ht2 := ht2.ext e5; have ht3 := ht3.ext e5
    rw [dag_forIn_nil]
    have u := schlafli_faces2_step d5 a1 0 2 4 3 4 5 t0 t2 t3 t5 [((0, 2, 4), [t0, t2]), ((3, 4, 5), [t3, t5])] rfl _ _ _ _ _ ok5 hpc ha1 ht0 ht2 ht3 ht5
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.congr fun x =>
      schlafli_alg_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩
  · -- axis = 5
    refine loop_face (fun t0 => [((0, 1, 5), [t0])]) (by decide) rfl (fun _ => rfl) hok hpc hCc (hdxs 4) fun d0 t0 ok0 e0 ht0 => ?_
    have hpc := hpc.ext e0; have hCc := hCc.ext e0; have hdxs := fun j => (hdxs j).ext e0; have hacc0 := hacc0.ext e0
    refine loop_face (fun t1 => [((0, 1, 5), [t0, t1])]) (by decide) rfl (fun _ => rfl) ok0 hpc hCc (hdxs 3) fun d1 t1 ok1 e1 ht1 => ?_
    have hpc := hpc.ext e1; have hCc := hCc.ext e1; have hdxs := fun j => (hdxs j).ext e1; have hacc0 := hacc0.ext e1; have ht0 := ht0.ext e1
    refine loop_opp (by decide) rfl ok1 hpc hCc hacc0 fun d2 a2 ok2 e2 ha2 => ?_
    have hpc := hpc.ext e2; have hCc := hCc.ext e2; have hdxs := fun j => (hdxs j).ext e2; have ht0 := ht0.ext e2; have ht1 := ht1.ext e2
    refine loop_face (fun t3 => [((0, 1, 5), [t0, t1]), ((3, 4, 5), [t3])]) (by decide) rfl (fun _ => rfl) ok2 hpc hCc (hdxs 1) fun d3 t3 ok3 e3 ht3 => ?_
    have hpc := hpc.ext e3; have hCc := hCc.ext e3; have hdxs := fun j => (hdxs j).ext e3; have ht0 := ht0.ext e3; have ht1 := ht1.ext e3; have ha2 := ha2.ext e3
    refine loop_face (fun t4 => [((0, 1, 5), [t0, t1]), ((3, 4, 5), [t3, t4])]) (by decide) rfl (fun _ => rfl) ok3 hpc hCc (hdxs 0) fun d4 t4 ok4 e4 ht4 => ?_
    have hpc := hpc.ext e4; have ht0 := ht0.ext e4; have ht1 := ht1.ext e4; have ha2 := ha2.ext e4; have ht3 := ht3.ext e4
    rw [step_skip 5 _ _ _ _ (by decide), dag_forIn_nil]
    have u := schlafli_faces2_step d4 a2 0 1 5 3 4 5 t0 t1 t3 t4 [((0, 1, 5), [t0, t1]), ((3, 4, 5), [t3, t4])] rfl _ _ _ _ _ ok4 hpc ha2 ht0 ht1 ht3 ht4
    exact ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.congr fun x =>
      schlafli_alg_ring _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

theorem mkSchlafliAdapter_sound (axis : Fin 6) (lmMask : Fin 6 → Bool) (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hd : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (ht : lmMask axis = true → ∀ x, (tBox root).mem x → dihRatio axis x < 1) :
    (∀ tags sqrts nd, nd ∈ mkSchlafliAdapter axis 2 lmMask tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkSchlafliAdapter axis 2 lmMask tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkSchlafliAdapter axis 2 lmMask tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = schlafliTarget axis lmMask x) := by
  have hbuild : ∀ sm sqrts, sm ≤ 1 →
      let out := runDag (buildSchlafliM axis 2 lmMask sm) sqrts
      (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = schlafliTarget axis lmMask x := by
    intro sm sqrts hsm
    suffices hstep : ∃ f, (let r := buildSchlafliM axis 2 lmMask sm (DagB.init sqrts);
        DagStep (DagB.init sqrts) r.1 r.2 f) ∧
        ∀ x, (tBox root).mem x → f x = schlafliTarget axis lmMask x by
      obtain ⟨f, hs, hfeq⟩ := hstep
      obtain ⟨hv, ff, fs, hf, hff⟩ := runDag_sound_of_step sqrts hs
      exact ⟨hv, ff, fs, hf, fun x hx => by rw [hff x, hfeq x hx]⟩
    have hd0 := dagInit_ok sqrts; have hp := preludeEq_init sqrts
    -- Common prelude of `buildSchlafliM`: constants, delta & dxs, initial `acc = y_axis * dx_axis * (1/24)`
    have hdx_eq : ∀ (j : Fin 6) (x : Fin 6 → ℝ),
        (let k : Fin 6 := ⟨(j.val + 3) % 6, by omega⟩; let p := restDihPerm k.val
         deltaX4 (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2))
           (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5))) = dXPartY j x := by
      intro j x; fin_cases j
      · dsimp only [Fin.val_mk]; rw [← dXPartY_eq_dX4_0]; simp only [restDihPerm, vec6, deltaX4, Fin.isValue]
      · dsimp only [Fin.val_mk]; rw [← dXPartY_eq_dX4_1]; simp only [restDihPerm, vec6, deltaX4, Fin.isValue]
      · dsimp only [Fin.val_mk]; rw [← dXPartY_eq_dX4_2]; simp only [restDihPerm, vec6, deltaX4, Fin.isValue]
      · dsimp only [Fin.val_mk]; rw [← dXPartY_eq_dX4_3]; simp only [restDihPerm, vec6, deltaX4, Fin.isValue]
      · dsimp only [Fin.val_mk]; rw [← dXPartY_eq_dX4_4]; simp only [restDihPerm, vec6, deltaX4, Fin.isValue]
      · dsimp only [Fin.val_mk]; rw [← dXPartY_eq_dX4_5]; simp only [restDihPerm, vec6, deltaX4, Fin.isValue]
    -- Handle the optional trailing `if lmMask axis` step generically!
    have htail : ∀ (dCur : DagB) (accIdx : Nat) (fAlg : (Fin 6 → ℝ) → ℝ)
        (C : RestConsts) (dNode dxA cNegG : Nat),
        DagOK dCur → PreludeEq dCur → RestConstsEq dCur C →
        NodeEq dCur accIdx fAlg → accIdx = dCur.len - 1 →
        NodeEq dCur dNode deltaXY →
        NodeEq dCur dxA (fun x => let p := restDihPerm axis.val
          deltaX4 (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2))
            (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5))) →
        NodeEq dCur cNegG (fun _ => -(1 / 2 : ℝ)) →
        let r := (do
          let mut acc := accIdx
          if lmMask axis then
            let sD ← dSqrt dNode
            let twoSD ← dMul idxC2 sD
            let dihA ← buildDihFromDx4 axis.val dxA twoSD sm C.pi2 C.pi4
            let sdDih ← dMul sD dihA
            let gc ← dMul C.gchi1 cNegG
            let t ← dMul sdDih gc
            acc ← dAdd acc t
          pure acc) dCur
        ∃ fOut, DagStep dCur r.1 r.2 fOut ∧
          ∀ x, (tBox root).mem x →
            fOut x = if lmMask axis then fAlg x - Real.sqrt (deltaXY x) * dihYPerm axis x * (gchi1R / 2) else fAlg x := by
      intro dCur accIdx fAlg C dNode dxA cNegG hok hpc hCc hacc htop hdN hdxA hng
      cases hlma : lmMask axis
      · simp only [hlma, Bool.false_eq_true, ↓reduceIte]
        dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
        exact ⟨fAlg, ⟨hok, DagExt.refl dCur, htop, hacc⟩, fun _ _ => rfl⟩
      · simp only [hlma, ↓reduceIte]
        refine dag_ex_step (step_dSqrt hok hdN) fun dSD sD okSD eSD hsD => ?_
        have hpc := hpc.ext eSD; have hCc := hCc.ext eSD; have hacc := hacc.ext eSD; have hdxA := hdxA.ext eSD; have hng := hng.ext eSD
        refine dag_ex_step (step_dMul okSD hpc.hc2 hsD) fun dTwo twoSD okTwo eTwo hTwo => ?_
        have hpc := hpc.ext eTwo; have hCc := hCc.ext eTwo; have hacc := hacc.ext eTwo; have hsD := hsD.ext eTwo; have hdxA := hdxA.ext eTwo; have hng := hng.ext eTwo
        have hpa : NodeEq dTwo axis.val (fun x => x (restDihPerm axis.val 0)) := by
          have : (restDihPerm axis.val 0) = axis := by fin_cases axis <;> rfl
          rw [this]; exact hpc.hy axis
        refine dag_ex_step (buildDihFromDx4_spec okTwo hpc.hc0 hpc.hc1 hpa hdxA hTwo hCc.hpi2 hCc.hpi4 sm) fun dDih dihA okDih eDih hdihA => ?_
        have hCc := hCc.ext eDih; have hacc := hacc.ext eDih; have hsD := hsD.ext eDih; have hng := hng.ext eDih
        refine dag_ex_step (step_dMul okDih hsD hdihA) fun dSDD sdDih okSDD eSDD hsdDih => ?_
        have hCc := hCc.ext eSDD; have hacc := hacc.ext eSDD; have hng := hng.ext eSDD
        refine dag_ex_step (step_dMul okSDD hCc.hgchi1 hng) fun dGC gc okGC eGC hgc => ?_
        have hacc := hacc.ext eGC; have hsdDih := hsdDih.ext eGC
        refine dag_ex_step (step_dMul okGC hsdDih hgc) fun dT tN okT eT htN => ?_
        have hacc := hacc.ext eT
        refine dag_ex_step_top (step_dAdd okT hacc htN) fun dFin accFin okFin eFin htopFin haccFin => ?_
        dsimp only [Pure.pure, Monad.toApplicative, Applicative.toPure]
        refine ⟨_, ⟨okFin, DagExt.refl dFin, htopFin, haccFin⟩, fun x hx => ?_⟩
        have hmode : _ := dih_mode_eq (t := dihRatio axis x) (sm := sm) (fun _ => ht hlma x hx) (fun h0 h1 => by omega)
        have hdih := dihYPerm_eq_pi2_add_arctan axis x (hpos x hx) (hd x hx)
        dsimp only
        have harg : (let t := -(let p := restDihPerm axis.val; deltaX4 (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2)) (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5))) * (x (restDihPerm axis.val 0) * (2 * Real.sqrt (deltaXY x)))⁻¹
            if sm == 0 then Real.pi / 2 + Real.arctan t
            else if sm == 1 then Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹)
            else (Real.pi / 2 + Real.pi / 4) + Real.arctan ((t - 1) * (1 + t)⁻¹)) = dihYPerm axis x := by
          rw [hdih]; exact hmode
        rw [harg]; ring
    -- Combine prelude + `schlafli_alg_spec` + `htail`!
    unfold buildSchlafliM
    refine dag_ex_bind fun dC C hC => ?_
    have sC := buildRestConsts_spec hd0 hp; rw [hC] at sC
    refine ⟨sC.2.1, ?_⟩
    have hp := hp.ext sC.2.1; have hCe := sC.2.2
    refine dag_ex_bind fun dD pD hD => ?_
    have sD := buildDeltaAndDxs_spec sC.1 (xs := vec6 6 7 8 9 10 11) (fs := fun i x => x i * x i)
      (fun i => by fin_cases i; exact hp.hx 0; exact hp.hx 1; exact hp.hx 2; exact hp.hx 3; exact hp.hx 4; exact hp.hx 5)
    rw [hD] at sD
    rcases pD with ⟨dNode, dxByDih, dxs⟩
    refine ⟨sD.2.1, ?_⟩
    have hp := hp.ext sD.2.1; have hCe := hCe.ext sD.2.1
    have hdNode := sD.2.2.1; have hdxByDih := sD.2.2.2.1; have hdxs := sD.2.2.2.2
    refine dag_ex_step (step_dRat sD.1 (mkQR (-1) 2)) fun dNegG cNegG okNegG eNegG hcNegG => ?_
    have hp := hp.ext eNegG; have hCe := hCe.ext eNegG; have hdNode := hdNode.ext eNegG
    have hdxByDih := fun k => (hdxByDih k).ext eNegG; have hdxs := fun k => (hdxs k).ext eNegG
    refine dag_ex_step (step_dMul okNegG (hp.hy axis) (hdxs axis)) fun dYdx ydx okYdx eYdx hydx => ?_
    have hp := hp.ext eYdx; have hCe := hCe.ext eYdx; have hdNode := hdNode.ext eYdx; have hcNegG := hcNegG.ext eYdx
    have hdxByDih := fun k => (hdxByDih k).ext eYdx; have hdxs := fun k => (hdxs k).ext eYdx
    refine dag_ex_step (step_dRat okYdx (mkQR 1 24)) fun dG12 cG12 okG12 eG12 hcG12 => ?_
    have hp := hp.ext eG12; have hCe := hCe.ext eG12; have hdNode := hdNode.ext eG12; have hcNegG := hcNegG.ext eG12; have hydx := hydx.ext eG12
    have hdxByDih := fun k => (hdxByDih k).ext eG12; have hdxs := fun k => (hdxs k).ext eG12
    refine dag_ex_step (step_dMul okG12 hydx hcG12) fun dAcc0 acc0 okAcc0 eAcc0 hacc0 => ?_
    have hp := hp.ext eAcc0; have hCe := hCe.ext eAcc0; have hdNode := hdNode.ext eAcc0; have hcNegG := hcNegG.ext eAcc0
    have hdxByDih := fun k => (hdxByDih k).ext eAcc0; have hdxs := fun k => (hdxs k).ext eAcc0
    have hdxs0 : ∀ j : Fin 6, NodeEq dAcc0 (dxs j) (dXPartY j) := fun j => (hdxs j).congr (hdx_eq j)
    have hacc0_eq : NodeEq dAcc0 acc0 (fun x => x axis * dXPartY axis x * (1 / 24 : ℝ)) :=
      hacc0.congr fun x => by rw [hdx_eq axis x, qrToQ_mkQR 1 24 (by omega)]; norm_num
    have sAlg := schlafli_alg_spec axis lmMask dAcc0 C dxs acc0
      (buildDiffC C 2 lmMask axis)
      (fun k hok' hp' hC' => buildDiffC_spec hok' hp' hC' lmMask axis k)
      okAcc0 hp hCe hdxs0 hacc0_eq
    have dag_ex_bind2 : ∀ {α β : Type} {m1 : DagM α} {m2 : α → DagM β} {k : β → DagM Nat}
        {d0 : DagB} {P : ((Fin 6 → ℝ) → ℝ) → Prop},
        (∀ d2 b, ((m1 >>= fun a => m2 a >>= pure) d0) = (d2, b) →
          DagExt d0 d2 ∧ ∃ f, DagStep d2 (k b d2).1 (k b d2).2 f ∧ P f) →
        ∃ f, DagStep d0 ((m1 >>= fun a => m2 a >>= k) d0).1 ((m1 >>= fun a => m2 a >>= k) d0).2 f ∧ P f := by
      intro α β m1 m2 k d0 P h
      dsimp only [Bind.bind, Monad.toBind]
      rcases h1 : m1 d0 with ⟨d1, a⟩
      rcases h2 : m2 a d1 with ⟨d2, b⟩
      obtain ⟨he, f, hs, hp'⟩ := h d2 b (by
        dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
        rw [h1, h2])
      exact ⟨f, ⟨hs.1, he.trans hs.2.1, hs.2.2.1, hs.2.2.2⟩, hp'⟩
    refine dag_ex_bind2 fun dAlg accAlg hAlg => ?_
    have sAlg' : DagStep dAcc0 (dAlg, accAlg).1 (dAlg, accAlg).2 _ := hAlg ▸ sAlg
    refine ⟨sAlg'.2.1, ?_⟩
    obtain ⟨fOut, sTail, hfOut⟩ := htail dAlg accAlg _ C dNode (dxByDih axis) cNegG
      sAlg'.1 (hp.ext sAlg'.2.1) (hCe.ext sAlg'.2.1) sAlg'.2.2.2 sAlg'.2.2.1
      (hdNode.ext sAlg'.2.1) ((hdxByDih axis).ext sAlg'.2.1)
      ((hcNegG.ext sAlg'.2.1).congr fun _ => by rw [qrToQ_mkQR (-1) 2 (by omega)]; norm_num)
    exact ⟨fOut, sTail, fun x hx => by rw [hfOut x hx]; fin_cases axis <;> rfl⟩
  refine ⟨fun tags sqrts nd hnd => ?_, fun tags sqrts hne => ?_⟩
  · unfold mkSchlafliAdapter at hnd
    split at hnd
    · exact (hbuild tags sqrts ‹_›).1 nd hnd
    · simp at hnd
  · unfold mkSchlafliAdapter at hne ⊢
    by_cases hsig : tags ≤ 1
    · simp only [hsig, ↓reduceIte]; exact (hbuild tags sqrts hsig).2
    · simp only [hsig, ↓reduceIte] at hne; exact absurd rfl hne

end Kepler.Nli.Masters
