/-
Kepler.Nli.Masters.RestDagSound — Soundness Bridges for `RestDagCore` (`RM2_5400b_g3f`, `RM3b`, `RM5`).

Provides:
1. `NodeEq` compositional `DagM` soundness combinators (`O(N)` compile time, zero `Option`/`FoldI` boilerplate).
2. `FoldI evalLpFunI` soundness for all 6 `RestDagCore` adapters (`mkDeltaPosAdapter`, `mkRad2Gt2Adapter`,
   `mkEta126GtAdapter`, `mkGamma4Adapter`, `mkSchlafliAdapter`, `mkGamma3fAdapter`).
3. Exact 6-axis monotonicity of `H(x) = rhoX x - 8 * deltaX x` on `[4, 8]^6` (`rhoSub8DeltaY_mono_axis`).
4. Exact `HasDerivAt` & `ContinuousOn` of `gamma4fgcy / 2` along ALL 6 coordinates (`gamma4Div2_hasDerivAt`).
5. 1D Pointwise Downward-Fermat Lemma with Monotone Guard (`downward_fermat_guarded`).

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.DagBuilderSound
public import Kepler.Nli.Masters.RestDagCore
public import Kepler.Nli.Engines.OxCompact.Y4Mono
public import Kepler.Nli.Engines.OxCompact.ShapeBank
public import Kepler.Text.Packing.Tskajxy.Cell3Gamma

public import Kepler.Text.Packing.PA21.Tsk034Capstone


@[expose] public section

namespace Kepler.Nli.Masters

open Kepler.Text
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.LpCompact (evalLpFunI arctan_shift_hi lpPreludeNodes)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 2000000

theorem oxGenFCfg_eq_sum (cfg : OxDebtCfg) (x : Fin 6 → ℝ) :
    oxGenFCfg cfg x =
      let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
      gR * volY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      + (8 * mm1) * gR
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 0 / 2)) + (qrToQ cfg.cB : ℝ)) * dihYPerm 0 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 1 / 2))) * dihYPerm 1 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 2 / 2))) * dihYPerm 2 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 3 / 2))) * dihYPerm 3 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 4 / 2))) * dihYPerm 4 x
      + (-gR * (4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (x 5 / 2))) * dihYPerm 5 x
      + (if cfg.hasBump then bump (x 0 / 2) - bump (x 3 / 2) else 0)
      + ((qrToQ cfg.cA : ℝ) * x 0 + (qrToQ cfg.cBb : ℝ) * (x 1 + x 2 + x 4 + x 5) + (qrToQ cfg.cC : ℝ)) := by
  unfold oxGenFCfg oxGenF gamma4fgcy dihYPerm vol4f solY; simp only [qrToQ_def]
  have hdih_sym : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a c b d f e := by
    intro a b c d e f; unfold dihY dihXf
    have ha : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX; ring
    have hb : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX4; ring
    rw [ha, hb]
  have hdih_opp : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a e f d b c := by
    intro a b c d e f; unfold dihY dihXf
    have ha : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (e*e) (f*f) (d*d) (b*b) (c*c) := by unfold deltaX; ring
    have hb : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (e*e) (f*f) (d*d) (b*b) (c*c) := by unfold deltaX4; ring
    rw [ha, hb]
  have e0 : dihY (x 0) (x 4) (x 5) (x 3) (x 1) (x 2) = dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := hdih_opp _ _ _ _ _ _
  have e1 : dihY (x 1) (x 5) (x 3) (x 4) (x 2) (x 0) = dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) := by rw [hdih_opp, hdih_sym]
  have e2 : dihY (x 2) (x 3) (x 4) (x 5) (x 0) (x 1) = dihY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) := by rw [hdih_opp, hdih_sym]
  have e3a : dihY (x 3) (x 4) (x 2) (x 0) (x 1) (x 5) = dihY (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) := hdih_sym _ _ _ _ _ _
  have e3b : dihY (x 3) (x 1) (x 5) (x 0) (x 4) (x 2) = dihY (x 3) (x 2) (x 4) (x 0) (x 5) (x 1) := by rw [hdih_opp, hdih_sym]
  have e4a : dihY (x 4) (x 5) (x 0) (x 1) (x 2) (x 3) = dihY (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) := hdih_sym _ _ _ _ _ _
  have e4b : dihY (x 4) (x 2) (x 3) (x 1) (x 5) (x 0) = dihY (x 4) (x 0) (x 5) (x 1) (x 3) (x 2) := by rw [hdih_opp, hdih_sym]
  have e5 : dihY (x 5) (x 3) (x 1) (x 2) (x 0) (x 4) = dihY (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) := by rw [hdih_opp, hdih_sym]
  rw [e0, e1, e2, e3a, e3b, e4a, e4b, e5]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  cases cfg.gHalf <;> cases cfg.hasBump <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> field_simp [hpi] <;> ring

/-! ## 1. `NodeEq` Compositional Combinators for `DagM` -/

/-- A node index `i` in `d : DagB` is in-bounds and evaluates to `f` at every `x : Fin 6 → ℝ`. -/
def NodeEq (d : DagB) (i : Nat) (f : (Fin 6 → ℝ) → ℝ) : Prop :=
  i < d.len ∧ ∀ x, d.val i x = f x

theorem NodeEq.ext {d d' : DagB} (he : DagExt d d') {i : Nat} {f : (Fin 6 → ℝ) → ℝ}
    (h : NodeEq d i f) : NodeEq d' i f :=
  ⟨lt_of_lt_of_le h.1 he.1, fun x => by rw [he.2 i h.1 x, h.2 x]⟩

theorem NodeEq.congr {d : DagB} {i : Nat} {f g : (Fin 6 → ℝ) → ℝ}
    (h : NodeEq d i f) (hfg : ∀ x, f x = g x) : NodeEq d i g :=
  ⟨h.1, fun x => by rw [h.2 x, hfg x]⟩

/-- Postcondition for a `DagM Nat` step that leaves the result at the top of the DAG (`r.2 = r.1.len - 1`). -/
def DagStep (d d' : DagB) (idx : Nat) (f : (Fin 6 → ℝ) → ℝ) : Prop :=
  DagOK d' ∧ DagExt d d' ∧ idx = d'.len - 1 ∧ NodeEq d' idx f

theorem qrToQ_mkQR (n : Int) (den : Nat) (hd : 0 < den) :
    (qrToQ (mkQR n den) : ℝ) = (n : ℝ) / (den : ℝ) := by
  simp only [mkQR, qrToQ_def]
  have h1 : (den - 1 : Nat) + 1 = den := Nat.sub_add_cancel hd
  push_cast
  have h2 : ((den - 1 : Nat) : ℝ) + 1 = (den : ℝ) := by exact_mod_cast h1
  rw [h2]

theorem step_dRat {d : DagB} (hd : DagOK d) (q : OxI.QR) :
    let r := dRat q d; DagStep d r.1 r.2 (fun _ => (qrToQ q : ℝ)) := by
  obtain ⟨ok, ex, e, lt, v⟩ := dagRat_spec d hd q
  have htop : (dRat q d).2 = (dRat q d).1.len - 1 := by simp [dRat, DagB.rat, DagB.push]
  exact ⟨ok, ex, htop, lt, v⟩

theorem step_dAdd {d : DagB} (hd : DagOK d) {a b : Nat} {fa fb : (Fin 6 → ℝ) → ℝ}
    (ha : NodeEq d a fa) (hb : NodeEq d b fb) :
    let r := dAdd a b d; DagStep d r.1 r.2 (fun x => fa x + fb x) := by
  obtain ⟨ok, ex, e, lt, v⟩ := dagAdd_spec d hd ha.1 hb.1
  have htop : (dAdd a b d).2 = (dAdd a b d).1.len - 1 := by simp [dAdd, DagB.add, DagB.push]
  exact ⟨ok, ex, htop, lt, fun x => by dsimp only [dAdd]; rw [v x, ha.2 x, hb.2 x]⟩

theorem step_dSub {d : DagB} (hd : DagOK d) {a b : Nat} {fa fb : (Fin 6 → ℝ) → ℝ}
    (ha : NodeEq d a fa) (hb : NodeEq d b fb) :
    let r := dSub a b d; DagStep d r.1 r.2 (fun x => fa x - fb x) := by
  obtain ⟨ok, ex, e, lt, v⟩ := dagSub_spec d hd ha.1 hb.1
  have htop : (dSub a b d).2 = (dSub a b d).1.len - 1 := by simp [dSub, DagB.sub, DagB.push]
  exact ⟨ok, ex, htop, lt, fun x => by dsimp only [dSub]; rw [v x, ha.2 x, hb.2 x]⟩

theorem step_dMul {d : DagB} (hd : DagOK d) {a b : Nat} {fa fb : (Fin 6 → ℝ) → ℝ}
    (ha : NodeEq d a fa) (hb : NodeEq d b fb) :
    let r := dMul a b d; DagStep d r.1 r.2 (fun x => fa x * fb x) := by
  obtain ⟨ok, ex, e, lt, v⟩ := dagMul_spec d hd ha.1 hb.1
  have htop : (dMul a b d).2 = (dMul a b d).1.len - 1 := by simp [dMul, DagB.mul, DagB.push]
  exact ⟨ok, ex, htop, lt, fun x => by dsimp only [dMul]; rw [v x, ha.2 x, hb.2 x]⟩

theorem step_dInv {d : DagB} (hd : DagOK d) {a : Nat} {fa : (Fin 6 → ℝ) → ℝ}
    (ha : NodeEq d a fa) :
    let r := dInv a d; DagStep d r.1 r.2 (fun x => (fa x)⁻¹) := by
  obtain ⟨ok, ex, e, lt, v⟩ := dagInv_spec d hd ha.1
  have htop : (dInv a d).2 = (dInv a d).1.len - 1 := by simp [dInv, DagB.inv, DagB.push]
  exact ⟨ok, ex, htop, lt, fun x => by dsimp only [dInv]; rw [v x, ha.2 x]⟩

theorem step_dSqrt {d : DagB} (hd : DagOK d) {a : Nat} {fa : (Fin 6 → ℝ) → ℝ}
    (ha : NodeEq d a fa) :
    let r := dSqrt a d; DagStep d r.1 r.2 (fun x => Real.sqrt (fa x)) := by
  obtain ⟨ok, ex, e, lt, v⟩ := dagSqrt_spec d hd ha.1
  have htop : (dSqrt a d).2 = (dSqrt a d).1.len - 1 := by
    unfold dSqrt DagB.sqrt
    cases d.sqrts with
    | nil => simp
    | cons _ r1 => cases r1 with
      | nil => simp
      | cons _ r2 => cases r2 with
        | nil => simp
        | cons _ r3 => cases r3 with
          | nil => simp
          | cons _ _ => simp
  exact ⟨ok, ex, htop, lt, fun x => by dsimp only [dSqrt]; rw [v x, ha.2 x]⟩

theorem step_dAtan {d : DagB} (hd : DagOK d) {a : Nat} {fa : (Fin 6 → ℝ) → ℝ}
    (ha : NodeEq d a fa) :
    let r := dAtan a d; DagStep d r.1 r.2 (fun x => Real.arctan (fa x)) := by
  obtain ⟨ok, ex, e, lt, v⟩ := dagAtan_spec d hd ha.1
  have htop : (dAtan a d).2 = (dAtan a d).1.len - 1 := by simp [dAtan, DagB.atan, DagB.push]
  exact ⟨ok, ex, htop, lt, fun x => by dsimp only [dAtan]; rw [v x, ha.2 x]⟩

theorem step_dNeg {d : DagB} (hd : DagOK d) (hc0 : NodeEq d idxC0 (fun _ => 0))
    {a : Nat} {fa : (Fin 6 → ℝ) → ℝ} (ha : NodeEq d a fa) :
    let r := dNeg a d; DagStep d r.1 r.2 (fun x => -(fa x)) := by
  have h := step_dSub hd hc0 ha
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.congr fun x => by ring⟩

theorem step_dRho {d : DagB} (hd : DagOK d)
    (hc1 : NodeEq d idxC1 (fun _ => 1))
    (hc2 : NodeEq d idxC2 (fun _ => 2))
    (hrs : NodeEq d idxRhoSlope (fun _ => (25 / 13 : ℝ) * const1))
    {a : Nat} {fa : (Fin 6 → ℝ) → ℝ} (ha : NodeEq d a fa) :
    let r := dRho a d; DagStep d r.1 r.2 (fun x => rho (fa x)) := by
  dsimp only [dRho, DagB.rho]
  have s1 := step_dSub hd ha hc2
  have s2 := step_dMul s1.1 s1.2.2.2 (hrs.ext s1.2.1)
  have s3 := step_dAdd s2.1 (hc1.ext (s1.2.1.trans s2.2.1)) s2.2.2.2
  refine ⟨s3.1, s1.2.1.trans (s2.2.1.trans s3.2.1), s3.2.2.1, s3.2.2.2.congr fun x => ?_⟩
  have hc1 : const1 = sol0 / Real.pi := by
    have hm := Kepler.Nli.Kc.pi_mul_const1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at hm ⊢; linarith
  unfold rho; rw [hc1]; norm_num [h0]; ring

/-- Prelude `NodeEq` package valid on `DagB.init sqrts` and ANY `DagExt` extension of it! -/
structure PreludeEq (d : DagB) : Prop where
  hy : ∀ i : Fin 6, NodeEq d i.val (fun x => x i)
  hx : ∀ i : Fin 6, NodeEq d (6 + i.val) (fun x => x i * x i)
  hc0 : NodeEq d idxC0 (fun _ => 0)
  hc1 : NodeEq d idxC1 (fun _ => 1)
  hc2 : NodeEq d idxC2 (fun _ => 2)
  hc3 : NodeEq d idxC3 (fun _ => 3)
  hc4 : NodeEq d idxC4 (fun _ => 4)
  hpi2 : NodeEq d idxPi2 (fun _ => Real.pi / 2)
  hpi4 : NodeEq d idxPi4 (fun _ => Real.pi / 4)
  hpi : NodeEq d idxPi (fun _ => Real.pi)
  hsol0 : NodeEq d idxSol0 (fun _ => sol0)
  hconst1 : NodeEq d idxConst1 (fun _ => const1)
  hrhoSlope : NodeEq d idxRhoSlope (fun _ => (25 / 13 : ℝ) * const1)
  hsqrt8 : NodeEq d idxSqrt8 (fun _ => Real.sqrt 8)

theorem PreludeEq.ext {d d' : DagB} (he : DagExt d d') (hp : PreludeEq d) : PreludeEq d' :=
  ⟨fun i => (hp.hy i).ext he, fun i => (hp.hx i).ext he,
   hp.hc0.ext he, hp.hc1.ext he, hp.hc2.ext he, hp.hc3.ext he, hp.hc4.ext he,
   hp.hpi2.ext he, hp.hpi4.ext he, hp.hpi.ext he, hp.hsol0.ext he, hp.hconst1.ext he,
   hp.hrhoSlope.ext he, hp.hsqrt8.ext he⟩

theorem preludeEq_init (sqrts : List OxI.QR) : PreludeEq (DagB.init sqrts) := by
  have hl : (DagB.init sqrts).len = 24 := dagInit_len sqrts
  refine ⟨fun i => ⟨by omega, fun x => dagInit_val_y sqrts i x⟩,
    fun i => ⟨by omega, fun x => dagInit_val_x sqrts i x⟩,
    ⟨by unfold idxC0; omega, fun x => (dagInit_val_consts sqrts x).1⟩,
    ⟨by unfold idxC1; omega, fun x => (dagInit_val_consts sqrts x).2.1⟩,
    ⟨by unfold idxC2; omega, fun x => (dagInit_val_consts sqrts x).2.2.1⟩,
    ⟨by unfold idxC3; omega, fun x => (dagInit_val_consts sqrts x).2.2.2.1⟩,
    ⟨by unfold idxC4; omega, fun x => (dagInit_val_consts sqrts x).2.2.2.2.1⟩,
    ⟨by unfold idxPi2; omega, fun x => (dagInit_val_consts sqrts x).2.2.2.2.2.1⟩,
    ⟨by unfold idxPi4; omega, fun x => (dagInit_val_consts sqrts x).2.2.2.2.2.2.1⟩,
    ⟨by unfold idxPi; omega, fun x => (dagInit_val_consts sqrts x).2.2.2.2.2.2.2.1⟩,
    ⟨by unfold idxSol0; omega, fun x => (dagInit_val_consts sqrts x).2.2.2.2.2.2.2.2.1⟩,
    ⟨by unfold idxConst1; omega, fun x => (dagInit_val_consts sqrts x).2.2.2.2.2.2.2.2.2.1⟩,
    ⟨by unfold idxRhoSlope; omega, fun x => (dagInit_val_consts sqrts x).2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨by unfold idxSqrt8; omega, fun x => (dagInit_val_consts sqrts x).2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- Convert any `DagStep (DagB.init sqrts) ...` into the exact `(vocab ∧ ∃ ff fs, FoldI ...)`
conclusion needed by `checkLpTreeFlat56_sound`! -/
theorem runDag_sound_of_step {m : DagM Nat} {f : (Fin 6 → ℝ) → ℝ} (sqrts : List OxI.QR)
    (hstep : let r := m (DagB.init sqrts); DagStep (DagB.init sqrts) r.1 r.2 f) :
    let out := runDag m sqrts
    (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
    ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧ ∀ x, ff x = f x := by
  have hne : (m (DagB.init sqrts)).1.rev ≠ [] := by
    intro hempty
    have h0 : (m (DagB.init sqrts)).1.len = 0 := by rw [hstep.1.len_eq, hempty]; rfl
    have hge : 24 ≤ (m (DagB.init sqrts)).1.len := hstep.2.1.1
    omega
  obtain ⟨hvoc, ff, fs, hfold, hval⟩ := foldI_evalLpFunI_of_revWF hstep.1.wf hne
  refine ⟨hvoc, ff, fs, hfold, fun x => ?_⟩
  rw [hval x, ← hstep.1.len_eq, ← hstep.2.2.1]
  exact hstep.2.2.2.2 x

/-! ## 2. Exact Constants & Algebraic Sub-block Specifications -/

theorem rest_gchi0_eq :
    4 * mm1 / Real.pi - (63 / 13 : ℝ) * (8 * mm2 / Real.pi) = gchi0R := by
  unfold gchi0R; ring

theorem rest_gchi1_eq :
    (25 / 13 : ℝ) * (8 * mm2 / Real.pi) = gchi1R := by
  unfold gchi1R; ring

theorem rest_mm1_eq : sol0 * Real.sqrt 8 * (4 * Real.pi - 20 * sol0)⁻¹ = mm1 := by
  unfold mm1 tau0; rw [div_eq_mul_inv]

theorem rest_mm2_eq :
    (6 * sol0 - Real.pi) * Real.sqrt 8 * ((1 / 12 : ℝ) * (4 * Real.pi - 20 * sol0)⁻¹) = mm2 := by
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  unfold mm2 tau0
  rw [h8, show (6 * sol0 - Real.pi) * Real.sqrt 2 / (6 * (4 * Real.pi - 20 * sol0)) =
      (6 * sol0 - Real.pi) * Real.sqrt 2 * (6 * (4 * Real.pi - 20 * sol0))⁻¹ from div_eq_mul_inv _ _, mul_inv]
  ring

structure RestConstsEq (d : DagB) (C : RestConsts) : Prop where
  hpi2 : NodeEq d C.pi2 (fun _ => Real.pi / 2)
  hpi4 : NodeEq d C.pi4 (fun _ => Real.pi / 4)
  hc8mm1 : NodeEq d C.c8mm1 (fun _ => 8 * mm1)
  hc4mm1 : NodeEq d C.c4mm1_pi (fun _ => 4 * mm1 / Real.pi)
  hc8mm2 : NodeEq d C.c8mm2_pi (fun _ => 8 * mm2 / Real.pi)
  hgchi0 : NodeEq d C.gchi0 (fun _ => gchi0R)
  hgchi1 : NodeEq d C.gchi1 (fun _ => gchi1R)

theorem RestConstsEq.ext {d d' : DagB} (he : DagExt d d') {C : RestConsts} (h : RestConstsEq d C) :
    RestConstsEq d' C :=
  ⟨h.hpi2.ext he, h.hpi4.ext he, h.hc8mm1.ext he, h.hc4mm1.ext he,
   h.hc8mm2.ext he, h.hgchi0.ext he, h.hgchi1.ext he⟩

theorem buildRestConsts_spec {d : DagB} (hd : DagOK d) (hp : PreludeEq d) :
    let r := buildRestConsts d
    DagOK r.1 ∧ DagExt d r.1 ∧ RestConstsEq r.1 r.2 := by
  unfold buildRestConsts
  dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
  have s1 := step_dRat hd (mkQR 1 2)
  have s2 := step_dMul s1.1 (hp.hpi.ext s1.2.1) s1.2.2.2
  have e2 := s1.2.1.trans s2.2.1
  have s3 := step_dRat s2.1 (mkQR 1 4)
  have s4 := step_dMul s3.1 (hp.hpi.ext (e2.trans s3.2.1)) s3.2.2.2
  have e4 := e2.trans (s3.2.1.trans s4.2.1)
  have s5 := step_dRat s4.1 (mkQR 20 1)
  have s6 := step_dMul s5.1 (hp.hc4.ext (e4.trans s5.2.1)) (hp.hpi.ext (e4.trans s5.2.1))
  have e6 := e4.trans (s5.2.1.trans s6.2.1)
  have s7 := step_dMul s6.1 (s5.2.2.2.ext s6.2.1) (hp.hsol0.ext e6)
  have s8 := step_dSub s7.1 (s6.2.2.2.ext s7.2.1) s7.2.2.2
  have s9 := step_dInv s8.1 s8.2.2.2
  have e9 := e6.trans (s7.2.1.trans (s8.2.1.trans s9.2.1))
  have s10 := step_dInv s9.1 (hp.hpi.ext e9)
  have e10 := e9.trans s10.2.1
  have s11 := step_dMul s10.1 (hp.hsol0.ext e10) (hp.hsqrt8.ext e10)
  have s12 := step_dMul s11.1 s11.2.2.2 (s9.2.2.2.ext (s10.2.1.trans s11.2.1))
  have e12 := e10.trans (s11.2.1.trans s12.2.1)
  have s13 := step_dRat s12.1 (mkQR 6 1)
  have s14 := step_dMul s13.1 s13.2.2.2 (hp.hsol0.ext (e12.trans s13.2.1))
  have e14 := e12.trans (s13.2.1.trans s14.2.1)
  have s15 := step_dSub s14.1 s14.2.2.2 (hp.hpi.ext e14)
  have s16 := step_dMul s15.1 s15.2.2.2 (hp.hsqrt8.ext (e14.trans s15.2.1))
  have e16 := e14.trans (s15.2.1.trans s16.2.1)
  have s17 := step_dRat s16.1 (mkQR 1 12)
  have e17 := e16.trans s17.2.1
  have s18 := step_dMul s17.1 s17.2.2.2 (s9.2.2.2.ext (s10.2.1.trans (s11.2.1.trans (s12.2.1.trans (s13.2.1.trans (s14.2.1.trans (s15.2.1.trans (s16.2.1.trans s17.2.1))))))))
  have s19 := step_dMul s18.1 (s16.2.2.2.ext (s17.2.1.trans s18.2.1)) s18.2.2.2
  have e19 := e17.trans (s18.2.1.trans s19.2.1)
  have s20 := step_dRat s19.1 (mkQR 8 1)
  have e12_20 := s13.2.1.trans (s14.2.1.trans (s15.2.1.trans (s16.2.1.trans (s17.2.1.trans (s18.2.1.trans (s19.2.1.trans s20.2.1))))))
  have s21 := step_dMul s20.1 s20.2.2.2 (s12.2.2.2.ext e12_20)
  have e21 := e19.trans (s20.2.1.trans s21.2.1)
  have s22 := step_dMul s21.1 (hp.hc4.ext e21) (s12.2.2.2.ext (e12_20.trans s21.2.1))
  have e10_22 := s11.2.1.trans (s12.2.1.trans (e12_20.trans (s21.2.1.trans s22.2.1)))
  have s23 := step_dMul s22.1 s22.2.2.2 (s10.2.2.2.ext e10_22)
  have s24 := step_dMul s23.1 (s20.2.2.2.ext (s21.2.1.trans (s22.2.1.trans s23.2.1))) (s19.2.2.2.ext (s20.2.1.trans (s21.2.1.trans (s22.2.1.trans s23.2.1))))
  have s25 := step_dMul s24.1 s24.2.2.2 (s10.2.2.2.ext (e10_22.trans (s23.2.1.trans s24.2.1)))
  have s26 := step_dRat s25.1 (mkQR 63 13)
  have s27 := step_dMul s26.1 s26.2.2.2 (s25.2.2.2.ext s26.2.1)
  have s28 := step_dSub s27.1 (s23.2.2.2.ext (s24.2.1.trans (s25.2.1.trans (s26.2.1.trans s27.2.1)))) s27.2.2.2
  have s29 := step_dRat s28.1 (mkQR 25 13)
  have s30 := step_dMul s29.1 s29.2.2.2 (s25.2.2.2.ext (s26.2.1.trans (s27.2.1.trans (s28.2.1.trans s29.2.1))))
  have e23_30 := s24.2.1.trans (s25.2.1.trans (s26.2.1.trans (s27.2.1.trans (s28.2.1.trans (s29.2.1.trans s30.2.1)))))
  have e21_30 := s22.2.1.trans (s23.2.1.trans e23_30)
  have e4_30 := s5.2.1.trans (s6.2.1.trans (s7.2.1.trans (s8.2.1.trans (s9.2.1.trans (s10.2.1.trans
    (s11.2.1.trans (s12.2.1.trans (e12_20.trans (s21.2.1.trans e21_30)))))))))
  have e2_30 := s3.2.1.trans (s4.2.1.trans e4_30)
  have hq : ∀ (n : Int) (den : Nat), 0 < den → (qrToQ (mkQR n den) : ℝ) = (n : ℝ) / (den : ℝ) := qrToQ_mkQR
  have hmm1 : sol0 * Real.sqrt 8 * (4 * Real.pi - (qrToQ (mkQR 20 1) : ℝ) * sol0)⁻¹ = mm1 := by
    rw [hq 20 1 (by omega)]; norm_num; exact rest_mm1_eq
  have hmm2 : ((qrToQ (mkQR 6 1) : ℝ) * sol0 - Real.pi) * Real.sqrt 8 *
      ((qrToQ (mkQR 1 12) : ℝ) * (4 * Real.pi - (qrToQ (mkQR 20 1) : ℝ) * sol0)⁻¹) = mm2 := by
    rw [hq 6 1 (by omega), hq 1 12 (by omega), hq 20 1 (by omega)]; norm_num; exact rest_mm2_eq
  refine ⟨s30.1, e2.trans e2_30, ?_⟩
  refine ⟨(s2.2.2.2.ext e2_30).congr fun _ => by rw [hq 1 2 (by omega)]; ring,
    (s4.2.2.2.ext e4_30).congr fun _ => by rw [hq 1 4 (by omega)]; ring,
    (s21.2.2.2.ext e21_30).congr fun _ => by rw [hq 8 1 (by omega), hmm1]; norm_num,
    (s23.2.2.2.ext e23_30).congr fun _ => by rw [hmm1, div_eq_mul_inv],
    (s25.2.2.2.ext (s26.2.1.trans (s27.2.1.trans (s28.2.1.trans (s29.2.1.trans s30.2.1))))).congr fun _ => by
      rw [hq 8 1 (by omega), hmm2]; norm_num; rw [div_eq_mul_inv],
    (s28.2.2.2.ext (s29.2.1.trans s30.2.1)).congr fun _ => by
      rw [hq 63 13 (by omega), hq 8 1 (by omega), hmm1, hmm2]; norm_num; rw [← div_eq_mul_inv, ← div_eq_mul_inv]; exact rest_gchi0_eq,
    s30.2.2.2.congr fun _ => by
      rw [hq 25 13 (by omega), hq 8 1 (by omega), hmm2]; norm_num; rw [← div_eq_mul_inv]; exact rest_gchi1_eq⟩

theorem buildDeltaOnly_spec {d : DagB} (hd : DagOK d)
    {xs : Fin 6 → Nat} {fs : Fin 6 → (Fin 6 → ℝ) → ℝ}
    (hxs : ∀ i : Fin 6, NodeEq d (xs i) (fs i)) :
    let r := buildDeltaOnly xs d
    DagStep d r.1 r.2 (fun x => deltaX (fs 0 x) (fs 1 x) (fs 2 x) (fs 3 x) (fs 4 x) (fs 5 x)) := by
  unfold buildDeltaOnly
  dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
  have s1 := step_dAdd hd (hxs 1) (hxs 2)
  have s2 := step_dAdd s1.1 ((hxs 4).ext s1.2.1) ((hxs 5).ext s1.2.1)
  have e2 := s1.2.1.trans s2.2.1
  have s3 := step_dAdd s2.1 (s1.2.2.2.ext s2.2.1) s2.2.2.2
  have e3 := e2.trans s3.2.1
  have s4 := step_dAdd s3.1 ((hxs 0).ext e3) ((hxs 3).ext e3)
  have s5 := step_dSub s4.1 (s3.2.2.2.ext s4.2.1) s4.2.2.2
  have e5 := e3.trans (s4.2.1.trans s5.2.1)
  have s6 := step_dAdd s5.1 ((hxs 0).ext e5) ((hxs 2).ext e5)
  have e6 := e5.trans s6.2.1
  have s7 := step_dAdd s6.1 ((hxs 3).ext e6) ((hxs 5).ext e6)
  have e7 := e6.trans s7.2.1
  have s8 := step_dAdd s7.1 (s6.2.2.2.ext s7.2.1) s7.2.2.2
  have e8 := e7.trans s8.2.1
  have s9 := step_dAdd s8.1 ((hxs 1).ext e8) ((hxs 4).ext e8)
  have s10 := step_dSub s9.1 (s8.2.2.2.ext s9.2.1) s9.2.2.2
  have e10 := e8.trans (s9.2.1.trans s10.2.1)
  have s11 := step_dAdd s10.1 ((hxs 0).ext e10) ((hxs 1).ext e10)
  have e11 := e10.trans s11.2.1
  have s12 := step_dAdd s11.1 ((hxs 3).ext e11) ((hxs 4).ext e11)
  have e12 := e11.trans s12.2.1
  have s13 := step_dAdd s12.1 (s11.2.2.2.ext s12.2.1) s12.2.2.2
  have e13 := e12.trans s13.2.1
  have s14 := step_dAdd s13.1 ((hxs 2).ext e13) ((hxs 5).ext e13)
  have s15 := step_dSub s14.1 (s13.2.2.2.ext s14.2.1) s14.2.2.2
  have e15 := e13.trans (s14.2.1.trans s15.2.1)
  have e5_15 := s6.2.1.trans (s7.2.1.trans (s8.2.1.trans (s9.2.1.trans (s10.2.1.trans (s11.2.1.trans (s12.2.1.trans (s13.2.1.trans (s14.2.1.trans s15.2.1))))))))
  have e10_15 := s11.2.1.trans (s12.2.1.trans (s13.2.1.trans (s14.2.1.trans s15.2.1)))
  have s16 := step_dMul s15.1 ((hxs 0).ext e15) ((hxs 3).ext e15)
  have s17 := step_dMul s16.1 s16.2.2.2 (s5.2.2.2.ext (e5_15.trans s16.2.1))
  have e17 := e15.trans (s16.2.1.trans s17.2.1)
  have s18 := step_dMul s17.1 ((hxs 1).ext e17) ((hxs 4).ext e17)
  have s19 := step_dMul s18.1 s18.2.2.2 (s10.2.2.2.ext (e10_15.trans (s16.2.1.trans (s17.2.1.trans s18.2.1))))
  have e19 := e17.trans (s18.2.1.trans s19.2.1)
  have s20 := step_dMul s19.1 ((hxs 2).ext e19) ((hxs 5).ext e19)
  have s21 := step_dMul s20.1 s20.2.2.2 (s15.2.2.2.ext (s16.2.1.trans (s17.2.1.trans (s18.2.1.trans (s19.2.1.trans s20.2.1)))))
  have e21 := e19.trans (s20.2.1.trans s21.2.1)
  have s22 := step_dMul s21.1 ((hxs 1).ext e21) ((hxs 2).ext e21)
  have s23 := step_dMul s22.1 s22.2.2.2 ((hxs 3).ext (e21.trans s22.2.1))
  have e23 := e21.trans (s22.2.1.trans s23.2.1)
  have s24 := step_dMul s23.1 ((hxs 0).ext e23) ((hxs 2).ext e23)
  have s25 := step_dMul s24.1 s24.2.2.2 ((hxs 4).ext (e23.trans s24.2.1))
  have e25 := e23.trans (s24.2.1.trans s25.2.1)
  have s26 := step_dMul s25.1 ((hxs 0).ext e25) ((hxs 1).ext e25)
  have s27 := step_dMul s26.1 s26.2.2.2 ((hxs 5).ext (e25.trans s26.2.1))
  have e27 := e25.trans (s26.2.1.trans s27.2.1)
  have s28 := step_dMul s27.1 ((hxs 3).ext e27) ((hxs 4).ext e27)
  have s29 := step_dMul s28.1 s28.2.2.2 ((hxs 5).ext (e27.trans s28.2.1))
  have e21_29 := s22.2.1.trans (s23.2.1.trans (s24.2.1.trans (s25.2.1.trans (s26.2.1.trans (s27.2.1.trans (s28.2.1.trans s29.2.1))))))
  have e19_29 := s20.2.1.trans (s21.2.1.trans e21_29)
  have e17_29 := s18.2.1.trans (s19.2.1.trans e19_29)
  have s30 := step_dAdd s29.1 (s17.2.2.2.ext e17_29) (s19.2.2.2.ext e19_29)
  have s31 := step_dAdd s30.1 s30.2.2.2 (s21.2.2.2.ext (e21_29.trans s30.2.1))
  have e29_31 := s30.2.1.trans s31.2.1
  have s32 := step_dAdd s31.1 (s23.2.2.2.ext (s24.2.1.trans (s25.2.1.trans (s26.2.1.trans (s27.2.1.trans (s28.2.1.trans (s29.2.1.trans e29_31)))))))
    (s25.2.2.2.ext (s26.2.1.trans (s27.2.1.trans (s28.2.1.trans (s29.2.1.trans e29_31)))))
  have s33 := step_dAdd s32.1 (s27.2.2.2.ext (s28.2.1.trans (s29.2.1.trans (e29_31.trans s32.2.1))))
    (s29.2.2.2.ext (e29_31.trans s32.2.1))
  have s34 := step_dAdd s33.1 (s32.2.2.2.ext s33.2.1) s33.2.2.2
  have s35 := step_dSub s34.1 (s31.2.2.2.ext (s32.2.1.trans (s33.2.1.trans s34.2.1))) s34.2.2.2
  refine ⟨s35.1, e21.trans (e21_29.trans (e29_31.trans (s32.2.1.trans (s33.2.1.trans (s34.2.1.trans s35.2.1))))),
    s35.2.2.1, s35.2.2.2.congr fun x => by unfold deltaX; ring⟩

theorem buildDx4Perm_spec {d : DagB} (hd : DagOK d)
    {xs : Fin 6 → Nat} {fs : Fin 6 → (Fin 6 → ℝ) → ℝ}
    (hxs : ∀ i : Fin 6, NodeEq d (xs i) (fs i)) (p : Fin 6 → Fin 6) :
    let r := buildDx4Perm xs p d
    DagStep d r.1 r.2 (fun x => deltaX4 (fs (p 0) x) (fs (p 1) x) (fs (p 2) x)
      (fs (p 3) x) (fs (p 4) x) (fs (p 5) x)) := by
  unfold buildDx4Perm
  dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
  have s1 := step_dAdd hd (hxs (p 1)) (hxs (p 2))
  have s2 := step_dAdd s1.1 ((hxs (p 4)).ext s1.2.1) ((hxs (p 5)).ext s1.2.1)
  have e2 := s1.2.1.trans s2.2.1
  have s3 := step_dAdd s2.1 (s1.2.2.2.ext s2.2.1) s2.2.2.2
  have e3 := e2.trans s3.2.1
  have s4 := step_dAdd s3.1 ((hxs (p 0)).ext e3) ((hxs (p 3)).ext e3)
  have s5 := step_dSub s4.1 (s3.2.2.2.ext s4.2.1) s4.2.2.2
  have e5 := e3.trans (s4.2.1.trans s5.2.1)
  have s6 := step_dMul s5.1 ((hxs (p 0)).ext e5) s5.2.2.2
  have e6 := e5.trans s6.2.1
  have s7 := step_dMul s6.1 ((hxs (p 1)).ext e6) ((hxs (p 4)).ext e6)
  have e7 := e6.trans s7.2.1
  have s8 := step_dMul s7.1 ((hxs (p 2)).ext e7) ((hxs (p 5)).ext e7)
  have s9 := step_dAdd s8.1 (s7.2.2.2.ext s8.2.1) s8.2.2.2
  have s10 := step_dAdd s9.1 (s6.2.2.2.ext (s7.2.1.trans (s8.2.1.trans s9.2.1))) s9.2.2.2
  have e10 := e7.trans (s8.2.1.trans (s9.2.1.trans s10.2.1))
  have s11 := step_dMul s10.1 ((hxs (p 1)).ext e10) ((hxs (p 2)).ext e10)
  have e11 := e10.trans s11.2.1
  have s12 := step_dMul s11.1 ((hxs (p 0)).ext e11) ((hxs (p 3)).ext e11)
  have e12 := e11.trans s12.2.1
  have s13 := step_dMul s12.1 ((hxs (p 4)).ext e12) ((hxs (p 5)).ext e12)
  have s14 := step_dAdd s13.1 (s12.2.2.2.ext s13.2.1) s13.2.2.2
  have s15 := step_dAdd s14.1 (s11.2.2.2.ext (s12.2.1.trans (s13.2.1.trans s14.2.1))) s14.2.2.2
  have s16 := step_dSub s15.1 (s10.2.2.2.ext (s11.2.1.trans (s12.2.1.trans (s13.2.1.trans (s14.2.1.trans s15.2.1))))) s15.2.2.2
  refine ⟨s16.1, e12.trans (s13.2.1.trans (s14.2.1.trans (s15.2.1.trans s16.2.1))),
    s16.2.2.1, s16.2.2.2.congr fun x => by unfold deltaX4; ring⟩

theorem buildUps_spec {d : DagB} (hd : DagOK d) (hc2 : NodeEq d idxC2 (fun _ => 2))
    {ia ib ic : Nat} {fa fb fc : (Fin 6 → ℝ) → ℝ}
    (ha : NodeEq d ia fa) (hb : NodeEq d ib fb) (hc : NodeEq d ic fc) :
    let r := buildUps ia ib ic d
    DagStep d r.1 r.2 (fun x => upsX (fa x) (fb x) (fc x)) := by
  unfold buildUps
  dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
  have s1 := step_dMul hd ha hb
  have s2 := step_dMul s1.1 (hb.ext s1.2.1) (hc.ext s1.2.1)
  have e2 := s1.2.1.trans s2.2.1
  have s3 := step_dMul s2.1 (hc.ext e2) (ha.ext e2)
  have s4 := step_dAdd s3.1 (s1.2.2.2.ext (s2.2.1.trans s3.2.1)) (s2.2.2.2.ext s3.2.1)
  have s5 := step_dAdd s4.1 s4.2.2.2 (s3.2.2.2.ext s4.2.1)
  have e5 := e2.trans (s3.2.1.trans (s4.2.1.trans s5.2.1))
  have s6 := step_dMul s5.1 (hc2.ext e5) s5.2.2.2
  have e6 := e5.trans s6.2.1
  have s7 := step_dMul s6.1 (ha.ext e6) (ha.ext e6)
  have e7 := e6.trans s7.2.1
  have s8 := step_dMul s7.1 (hb.ext e7) (hb.ext e7)
  have e8 := e7.trans s8.2.1
  have s9 := step_dMul s8.1 (hc.ext e8) (hc.ext e8)
  have s10 := step_dAdd s9.1 (s7.2.2.2.ext (s8.2.1.trans s9.2.1)) (s8.2.2.2.ext s9.2.1)
  have s11 := step_dAdd s10.1 s10.2.2.2 (s9.2.2.2.ext s10.2.1)
  have s12 := step_dSub s11.1 (s6.2.2.2.ext (s7.2.1.trans (s8.2.1.trans (s9.2.1.trans (s10.2.1.trans s11.2.1))))) s11.2.2.2
  refine ⟨s12.1, e8.trans (s9.2.1.trans (s10.2.1.trans (s11.2.1.trans s12.2.1))),
    s12.2.2.1, s12.2.2.2.congr fun x => by unfold upsX; ring⟩

theorem buildDeltaAndDxs_spec {d : DagB} (hd : DagOK d)
    {xs : Fin 6 → Nat} {fs : Fin 6 → (Fin 6 → ℝ) → ℝ}
    (hxs : ∀ i : Fin 6, NodeEq d (xs i) (fs i)) :
    let r := buildDeltaAndDxs xs d
    DagOK r.1 ∧ DagExt d r.1 ∧
    NodeEq r.1 r.2.1 (fun x => deltaX (fs 0 x) (fs 1 x) (fs 2 x) (fs 3 x) (fs 4 x) (fs 5 x)) ∧
    (∀ k : Fin 6, NodeEq r.1 (r.2.2.1 k) (fun x =>
      let p := restDihPerm k.val
      deltaX4 (fs (p 0) x) (fs (p 1) x) (fs (p 2) x) (fs (p 3) x) (fs (p 4) x) (fs (p 5) x))) ∧
    (∀ j : Fin 6, NodeEq r.1 (r.2.2.2 j) (fun x =>
      let k : Fin 6 := ⟨(j.val + 3) % 6, by omega⟩
      let p := restDihPerm k.val
      deltaX4 (fs (p 0) x) (fs (p 1) x) (fs (p 2) x) (fs (p 3) x) (fs (p 4) x) (fs (p 5) x))) := by
  unfold buildDeltaAndDxs
  dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
  have sD := buildDeltaOnly_spec hd hxs
  have s0 := buildDx4Perm_spec sD.1 (fun i => (hxs i).ext sD.2.1) (restDihPerm 0)
  have e0 := sD.2.1.trans s0.2.1
  have s1 := buildDx4Perm_spec s0.1 (fun i => (hxs i).ext e0) (restDihPerm 1)
  have e1 := e0.trans s1.2.1
  have s2 := buildDx4Perm_spec s1.1 (fun i => (hxs i).ext e1) (restDihPerm 2)
  have e2 := e1.trans s2.2.1
  have s3 := buildDx4Perm_spec s2.1 (fun i => (hxs i).ext e2) (restDihPerm 3)
  have e3 := e2.trans s3.2.1
  have s4 := buildDx4Perm_spec s3.1 (fun i => (hxs i).ext e3) (restDihPerm 4)
  have e4 := e3.trans s4.2.1
  have s5 := buildDx4Perm_spec s4.1 (fun i => (hxs i).ext e4) (restDihPerm 5)
  have e5 := e4.trans s5.2.1
  refine ⟨s5.1, e5,
    sD.2.2.2.ext (s0.2.1.trans (s1.2.1.trans (s2.2.1.trans (s3.2.1.trans (s4.2.1.trans s5.2.1))))),
    ?_, ?_⟩
  · intro k
    fin_cases k
    · exact s0.2.2.2.ext (s1.2.1.trans (s2.2.1.trans (s3.2.1.trans (s4.2.1.trans s5.2.1))))
    · exact s1.2.2.2.ext (s2.2.1.trans (s3.2.1.trans (s4.2.1.trans s5.2.1)))
    · exact s2.2.2.2.ext (s3.2.1.trans (s4.2.1.trans s5.2.1))
    · exact s3.2.2.2.ext (s4.2.1.trans s5.2.1)
    · exact s4.2.2.2.ext s5.2.1
    · exact s5.2.2.2
  · intro j
    fin_cases j
    · exact s3.2.2.2.ext (s4.2.1.trans s5.2.1)
    · exact s4.2.2.2.ext s5.2.1
    · exact s5.2.2.2
    · exact s0.2.2.2.ext (s1.2.1.trans (s2.2.1.trans (s3.2.1.trans (s4.2.1.trans s5.2.1))))
    · exact s1.2.2.2.ext (s2.2.1.trans (s3.2.1.trans (s4.2.1.trans s5.2.1)))
    · exact s2.2.2.2.ext (s3.2.1.trans (s4.2.1.trans s5.2.1))

theorem buildDihFromDx4_spec {d : DagB} (hd : DagOK d)
    (hc0 : NodeEq d idxC0 (fun _ => 0)) (hc1 : NodeEq d idxC1 (fun _ => 1))
    {yEdge dx4 twoSD pi2 pi4 : Nat}
    {fy fdx f2s : (Fin 6 → ℝ) → ℝ}
    (hy : NodeEq d yEdge fy) (hdx : NodeEq d dx4 fdx) (h2s : NodeEq d twoSD f2s)
    (hpi2 : NodeEq d pi2 (fun _ => Real.pi / 2))
    (hpi4 : NodeEq d pi4 (fun _ => Real.pi / 4))
    (sm : Nat) :
    let r := buildDihFromDx4 yEdge dx4 twoSD sm pi2 pi4 d
    DagStep d r.1 r.2 (fun x =>
      let t := -(fdx x) * (fy x * f2s x)⁻¹
      if sm == 0 then Real.pi / 2 + Real.arctan t
      else if sm == 1 then Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹)
      else (Real.pi / 2 + Real.pi / 4) + Real.arctan ((t - 1) * (1 + t)⁻¹)) := by
  unfold buildDihFromDx4
  dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
  have s1 := step_dNeg hd hc0 hdx
  have s2 := step_dMul s1.1 (hy.ext s1.2.1) (h2s.ext s1.2.1)
  have s3 := step_dInv s2.1 s2.2.2.2
  have s4 := step_dMul s3.1 (s1.2.2.2.ext (s2.2.1.trans s3.2.1)) s3.2.2.2
  have e4 := s1.2.1.trans (s2.2.1.trans (s3.2.1.trans s4.2.1))
  by_cases h0 : (sm == 0) = true
  · simp only [h0, ↓reduceIte]
    have s5 := step_dAtan s4.1 s4.2.2.2
    have s6 := step_dAdd s5.1 (hpi2.ext (e4.trans s5.2.1)) s5.2.2.2
    exact ⟨s6.1, e4.trans (s5.2.1.trans s6.2.1), s6.2.2.1, s6.2.2.2⟩
  · simp only [Bool.not_eq_true] at h0
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (sm == 1) = true
    · simp only [h1, ↓reduceIte]
      have s5 := step_dAdd s4.1 s4.2.2.2 (hc1.ext e4)
      have s6 := step_dSub s5.1 (hc1.ext (e4.trans s5.2.1)) (s4.2.2.2.ext s5.2.1)
      have s7 := step_dInv s6.1 s6.2.2.2
      have s8 := step_dMul s7.1 (s5.2.2.2.ext (s6.2.1.trans s7.2.1)) s7.2.2.2
      have s9 := step_dAtan s8.1 s8.2.2.2
      have e9 := e4.trans (s5.2.1.trans (s6.2.1.trans (s7.2.1.trans (s8.2.1.trans s9.2.1))))
      have s10 := step_dAdd s9.1 (hpi4.ext e9) s9.2.2.2
      exact ⟨s10.1, e9.trans s10.2.1, s10.2.2.1, s10.2.2.2⟩
    · simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have s5 := step_dSub s4.1 s4.2.2.2 (hc1.ext e4)
      have s6 := step_dAdd s5.1 (hc1.ext (e4.trans s5.2.1)) (s4.2.2.2.ext s5.2.1)
      have s7 := step_dInv s6.1 s6.2.2.2
      have s8 := step_dMul s7.1 (s5.2.2.2.ext (s6.2.1.trans s7.2.1)) s7.2.2.2
      have e8 := e4.trans (s5.2.1.trans (s6.2.1.trans (s7.2.1.trans s8.2.1)))
      have s9 := step_dAdd s8.1 (hpi2.ext e8) (hpi4.ext e8)
      have s10 := step_dAtan s9.1 (s8.2.2.2.ext s9.2.1)
      have s11 := step_dAdd s10.1 (s9.2.2.2.ext s10.2.1) s10.2.2.2
      exact ⟨s11.1, e8.trans (s9.2.1.trans (s10.2.1.trans s11.2.1)), s11.2.2.1, s11.2.2.2.congr fun x => by ring⟩

theorem dih_mode_eq {t : ℝ} {sm : Nat}
    (hlo : sm = 1 → t < 1) (hhi : sm ≠ 0 → sm ≠ 1 → -1 < t) :
    (if sm == 0 then Real.pi / 2 + Real.arctan t
     else if sm == 1 then Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹)
     else (Real.pi / 2 + Real.pi / 4) + Real.arctan ((t - 1) * (1 + t)⁻¹)) =
    Real.pi / 2 + Real.arctan t := by
  by_cases h0 : sm = 0
  · subst h0; simp
  · have h0b : (sm == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : sm = 1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
      have ha := arctan_shift_lo (hlo rfl)
      have harg : (t + 1) * (1 - t)⁻¹ = (t + 1) / (1 - t) := by rw [div_eq_mul_inv]
      rw [← ha, harg]
    · have h1b : (sm == 1) = false := beq_false_of_ne h1
      simp only [h1b, Bool.false_eq_true, ↓reduceIte]
      have ha := arctan_shift_hi (hhi h0 h1)
      have harg : (t - 1) * (1 + t)⁻¹ = (t - 1) * (t + 1)⁻¹ := by congr 2; ring
      rw [harg]
      linarith

theorem sigModeOK_slot {allowHi : Fin 6 → Bool} {sig : Nat} (hok : sigModeOK allowHi sig = true)
    (k : Fin 6) :
    let sm := (sig >>> (2 * k.val)) &&& 3
    if allowHi k then sm = 0 ∨ sm = 2 else sm = 0 ∨ sm = 1 := by
  unfold sigModeOK at hok
  rw [List.all_eq_true] at hok
  have hk := hok k (List.mem_finRange k)
  dsimp only at hk ⊢
  cases ha : allowHi k <;> simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hk ⊢ <;> exact hk

/-! ## 3. Pure Mathematical Targets & Adapter Soundness (`mkDeltaPos`, `mkRad2Gt2`, `mkEta126Gt`) -/

noncomputable def rhoSub8Delta (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  rhoX x1 x2 x3 x4 x5 x6 - 8 * deltaX x1 x2 x3 x4 x5 x6

noncomputable def rhoSub8DeltaY (x : Fin 6 → ℝ) : ℝ :=
  rhoSub8Delta (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)

noncomputable def eta126GtTarget (x : Fin 6 → ℝ) : ℝ :=
  x 0 * x 0 * (x 1 * x 1) * (x 5 * x 5) -
    (4489 / 2500 : ℝ) * upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)

noncomputable def gamma4DivTarget (w : Nat) (cC : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun / (w : ℝ) + cC

noncomputable def gamma3fTarget (cC : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  gamma3f (x 0) (x 1) (x 5) (Real.sqrt 2) lmfun + cC

noncomputable def dihRatio (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  let p := restDihPerm k.val
  let dx4 := deltaX4 (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2))
    (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5))
  (-dx4) * (x (p 0) * (2 * Real.sqrt (deltaXY x)))⁻¹

private theorem atn2_eq_arctan_div {a b : ℝ} (ha : 0 < a) : atn2 a b = Real.arctan (b / a) := by
  rw [atn2]
  split_ifs with h1 h2 h3
  · rfl
  · have hba : 0 < b / a := div_pos h2 ha
    rw [show a / b = (b / a)⁻¹ from by field_simp, Real.arctan_inv_of_pos hba]; ring
  · have hz : 0 < -(b / a) := by rw [neg_pos]; exact div_neg_of_neg_of_pos h3 ha
    have h1' : a / b = -(-(b / a))⁻¹ := by field_simp
    have h2' : b / a = -(-(b / a)) := by ring
    rw [h1', Real.arctan_neg, Real.arctan_inv_of_pos hz, h2', Real.arctan_neg]; ring
  · have hb0 : b = 0 := by linarith
    rw [hb0] at h1; simp at h1; linarith

theorem dihY_eq_pi2_add_arctan {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    dihY y1 y2 y3 y4 y5 y6 =
      Real.pi / 2 + Real.arctan
        (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
          (y1 * (2 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)))⁻¹) := by
  unfold dihY dihXf deltaY at *
  have hden : 0 < Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) =
      y1 * (2 * Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))) := by
    have h4 : (4 : ℝ) * (y1 * y1) = (2 * y1) ^ 2 := by ring
    rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]; ring
  rw [atn2_eq_arctan_div hden, hsq]; congr 1

theorem dihYPerm_eq_pi2_add_arctan (k : Fin 6) (x : Fin 6 → ℝ)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x) :
    dihYPerm k x = Real.pi / 2 + Real.arctan (dihRatio k x) := by
  have hd_perm : ∀ p : Fin 6 → Fin 6,
      deltaX (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2))
        (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5)) = deltaXY x →
      dihY (x (p 0)) (x (p 1)) (x (p 2)) (x (p 3)) (x (p 4)) (x (p 5)) =
        Real.pi / 2 + Real.arctan
          (-(deltaX4 (x (p 0) * x (p 0)) (x (p 1) * x (p 1)) (x (p 2) * x (p 2))
            (x (p 3) * x (p 3)) (x (p 4) * x (p 4)) (x (p 5) * x (p 5))) *
            (x (p 0) * (2 * Real.sqrt (deltaXY x)))⁻¹) := by
    intro p hp
    have hd' : 0 < deltaY (x (p 0)) (x (p 1)) (x (p 2)) (x (p 3)) (x (p 4)) (x (p 5)) := by
      unfold deltaY; rw [hp]; exact hd
    rw [dihY_eq_pi2_add_arctan (hpos (p 0)) hd']; unfold deltaY; rw [hp]
  fin_cases k
  · exact hd_perm (restDihPerm 0) (by simp only [deltaX, deltaXY, restDihPerm, vec6])
  · exact hd_perm (restDihPerm 1) (by simp only [deltaX, deltaXY, restDihPerm, vec6]; ring)
  · exact hd_perm (restDihPerm 2) (by simp only [deltaX, deltaXY, restDihPerm, vec6]; ring)
  · exact hd_perm (restDihPerm 3) (by simp only [deltaX, deltaXY, restDihPerm, vec6]; ring)
  · exact hd_perm (restDihPerm 4) (by simp only [deltaX, deltaXY, restDihPerm, vec6]; ring)
  · exact hd_perm (restDihPerm 5) (by simp only [deltaX, deltaXY, restDihPerm, vec6]; ring)

theorem mkDeltaPosAdapter_sound (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkDeltaPosAdapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkDeltaPosAdapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkDeltaPosAdapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = deltaXY x) := by
  have h1 : ∀ sqrts,
      (∀ nd ∈ runDag buildDeltaPosM sqrts, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI (runDag buildDeltaPosM sqrts) [] = some (ff :: fs) ∧
        ∀ x, ff x = deltaXY x := by
    intro sqrts
    apply runDag_sound_of_step sqrts
    have hp := preludeEq_init sqrts
    have hstep := buildDeltaOnly_spec (dagInit_ok sqrts) (xs := vec6 6 7 8 9 10 11)
      (fs := fun i x => x i * x i) (fun i => by fin_cases i; exact hp.hx 0; exact hp.hx 1; exact hp.hx 2; exact hp.hx 3; exact hp.hx 4; exact hp.hx 5)
    exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.congr fun _ => rfl⟩
  exact ⟨fun _ sqrts => (h1 sqrts).1, fun _ sqrts _ =>
    let ⟨ff, fs, hf, heq⟩ := (h1 sqrts).2; ⟨ff, fs, hf, fun x _ => heq x⟩⟩

theorem mkRad2Gt2Adapter_sound (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkRad2Gt2Adapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkRad2Gt2Adapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkRad2Gt2Adapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = rhoSub8DeltaY x) := by
  have h1 : ∀ sqrts,
      (∀ nd ∈ runDag buildRad2Gt2M sqrts, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI (runDag buildRad2Gt2M sqrts) [] = some (ff :: fs) ∧
        ∀ x, ff x = rhoSub8DeltaY x := by
    intro sqrts
    apply runDag_sound_of_step sqrts
    unfold buildRad2Gt2M
    dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
    have hd0 := dagInit_ok sqrts; have hp := preludeEq_init sqrts
    have s1 := step_dMul hd0 (hp.hx 0) (hp.hx 3)
    have s2 := step_dMul s1.1 ((hp.hx 1).ext s1.2.1) ((hp.hx 4).ext s1.2.1)
    have e2 := s1.2.1.trans s2.2.1
    have s3 := step_dMul s2.1 ((hp.hx 2).ext e2) ((hp.hx 5).ext e2)
    have e3 := e2.trans s3.2.1
    have s4 := step_dMul s3.1 (s1.2.2.2.ext (s2.2.1.trans s3.2.1)) (s2.2.2.2.ext s3.2.1)
    have s5 := step_dMul s4.1 (s1.2.2.2.ext (s2.2.1.trans (s3.2.1.trans s4.2.1))) (s3.2.2.2.ext s4.2.1)
    have s6 := step_dMul s5.1 (s2.2.2.2.ext (s3.2.1.trans (s4.2.1.trans s5.2.1))) (s3.2.2.2.ext (s4.2.1.trans s5.2.1))
    have s7 := step_dAdd s6.1 (s4.2.2.2.ext (s5.2.1.trans s6.2.1)) (s5.2.2.2.ext s6.2.1)
    have s8 := step_dAdd s7.1 s7.2.2.2 (s6.2.2.2.ext s7.2.1)
    have e8 := e3.trans (s4.2.1.trans (s5.2.1.trans (s6.2.1.trans (s7.2.1.trans s8.2.1))))
    have s9 := step_dMul s8.1 (hp.hc2.ext e8) s8.2.2.2
    have e3_9 := s4.2.1.trans (s5.2.1.trans (s6.2.1.trans (s7.2.1.trans (s8.2.1.trans s9.2.1))))
    have s10 := step_dMul s9.1 (s1.2.2.2.ext (s2.2.1.trans (s3.2.1.trans e3_9))) (s1.2.2.2.ext (s2.2.1.trans (s3.2.1.trans e3_9)))
    have s11 := step_dMul s10.1 (s2.2.2.2.ext (s3.2.1.trans (e3_9.trans s10.2.1))) (s2.2.2.2.ext (s3.2.1.trans (e3_9.trans s10.2.1)))
    have s12 := step_dMul s11.1 (s3.2.2.2.ext (e3_9.trans (s10.2.1.trans s11.2.1))) (s3.2.2.2.ext (e3_9.trans (s10.2.1.trans s11.2.1)))
    have s13 := step_dAdd s12.1 (s10.2.2.2.ext (s11.2.1.trans s12.2.1)) (s11.2.2.2.ext s12.2.1)
    have s14 := step_dAdd s13.1 s13.2.2.2 (s12.2.2.2.ext s13.2.1)
    have s15 := step_dSub s14.1 (s9.2.2.2.ext (s10.2.1.trans (s11.2.1.trans (s12.2.1.trans (s13.2.1.trans s14.2.1))))) s14.2.2.2
    have e15 := e8.trans (s9.2.1.trans (s10.2.1.trans (s11.2.1.trans (s12.2.1.trans (s13.2.1.trans (s14.2.1.trans s15.2.1))))))
    have s16 := buildDeltaAndDxs_spec s15.1 (xs := vec6 6 7 8 9 10 11) (fs := fun i x => x i * x i)
      (fun i => by fin_cases i; exact (hp.hx 0).ext e15; exact (hp.hx 1).ext e15; exact (hp.hx 2).ext e15; exact (hp.hx 3).ext e15; exact (hp.hx 4).ext e15; exact (hp.hx 5).ext e15)
    have s17 := step_dRat s16.1 (mkQR 8 1)
    have s18 := step_dMul s17.1 s17.2.2.2 (s16.2.2.1.ext s17.2.1)
    have s19 := step_dSub s18.1 (s15.2.2.2.ext (s16.2.1.trans (s17.2.1.trans s18.2.1))) s18.2.2.2
    refine ⟨s19.1, e15.trans (s16.2.1.trans (s17.2.1.trans (s18.2.1.trans s19.2.1))),
      s19.2.2.1, s19.2.2.2.congr fun x => by
        rw [qrToQ_mkQR 8 1 (by omega)]; unfold rhoSub8DeltaY rhoSub8Delta rhoX deltaX; norm_num; ring⟩
  exact ⟨fun _ sqrts => (h1 sqrts).1, fun _ sqrts _ =>
    let ⟨ff, fs, hf, heq⟩ := (h1 sqrts).2; ⟨ff, fs, hf, fun x _ => heq x⟩⟩

theorem mkEta126GtAdapter_sound (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkEta126GtAdapter tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkEta126GtAdapter tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkEta126GtAdapter tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = eta126GtTarget x) := by
  have h1 : ∀ sqrts,
      (∀ nd ∈ runDag buildEta126GtM sqrts, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI (runDag buildEta126GtM sqrts) [] = some (ff :: fs) ∧
        ∀ x, ff x = eta126GtTarget x := by
    intro sqrts
    apply runDag_sound_of_step sqrts
    unfold buildEta126GtM
    dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
    have hd0 := dagInit_ok sqrts; have hp := preludeEq_init sqrts
    have s1 := step_dMul hd0 (hp.hx 0) (hp.hx 1)
    have s2 := step_dMul s1.1 s1.2.2.2 ((hp.hx 5).ext s1.2.1)
    have e2 := s1.2.1.trans s2.2.1
    have s3 := buildUps_spec s2.1 (hp.hc2.ext e2) ((hp.hx 0).ext e2) ((hp.hx 1).ext e2) ((hp.hx 5).ext e2)
    have s4 := step_dRat s3.1 (mkQR 4489 2500)
    have s5 := step_dMul s4.1 s4.2.2.2 (s3.2.2.2.ext s4.2.1)
    have s6 := step_dSub s5.1 (s2.2.2.2.ext (s3.2.1.trans (s4.2.1.trans s5.2.1))) s5.2.2.2
    refine ⟨s6.1, e2.trans (s3.2.1.trans (s4.2.1.trans (s5.2.1.trans s6.2.1))),
      s6.2.2.1, s6.2.2.2.congr fun x => by
        rw [qrToQ_mkQR 4489 2500 (by omega)]; unfold eta126GtTarget; norm_num⟩
  exact ⟨fun _ sqrts => (h1 sqrts).1, fun _ sqrts _ =>
    let ⟨ff, fs, hf, heq⟩ := (h1 sqrts).2; ⟨ff, fs, hf, fun x _ => heq x⟩⟩

/-! ## 4. Monotonicity of `H(x) = rhoX x - 8 * deltaX x` on `[4, 8]^6` & Downward-Fermat -/

theorem rhoSub8Delta_mono_0 {a b x2 x3 x4 x5 x6 : ℝ}
    (hab : a ≤ b) (ha : 4 ≤ a) (hb : b ≤ 8)
    (h2 : 4 ≤ x2) (h3 : 4 ≤ x3) (h4l : 4 ≤ x4) (h4h : x4 ≤ 8)
    (h5 : 4 ≤ x5) (h6 : 4 ≤ x6) :
    rhoSub8Delta a x2 x3 x4 x5 x6 ≤ rhoSub8Delta b x2 x3 x4 x5 x6 := by
  have hdiff : rhoSub8Delta b x2 x3 x4 x5 x6 - rhoSub8Delta a x2 x3 x4 x5 x6 =
      (b - a) * (2 * (x2 - 4) * (x4 - 4) * (x5 - 4) +
                 2 * (x3 - 4) * (x4 - 4) * (x6 - 4) +
                 8 * (x2 - 4) * (x6 - 4) +
                 8 * (x3 - 4) * (x5 - 4) +
                 x4 * (8 - x4) * (a + b - 8)) := by
    unfold rhoSub8Delta rhoX deltaX; ring
  have hnonneg : 0 ≤ (b - a) * (2 * (x2 - 4) * (x4 - 4) * (x5 - 4) +
                 2 * (x3 - 4) * (x4 - 4) * (x6 - 4) +
                 8 * (x2 - 4) * (x6 - 4) +
                 8 * (x3 - 4) * (x5 - 4) +
                 x4 * (8 - x4) * (a + b - 8)) := by
    apply mul_nonneg (by linarith)
    have t1 : 0 ≤ 2 * (x2 - 4) * (x4 - 4) * (x5 - 4) := by
      have : 0 ≤ (x2 - 4) * (x4 - 4) := mul_nonneg (by linarith) (by linarith); nlinarith
    have t2 : 0 ≤ 2 * (x3 - 4) * (x4 - 4) * (x6 - 4) := by
      have : 0 ≤ (x3 - 4) * (x4 - 4) := mul_nonneg (by linarith) (by linarith); nlinarith
    have t3 : 0 ≤ 8 * (x2 - 4) * (x6 - 4) := by nlinarith
    have t4 : 0 ≤ 8 * (x3 - 4) * (x5 - 4) := by nlinarith
    have t5 : 0 ≤ x4 * (8 - x4) * (a + b - 8) := by
      have : 0 ≤ x4 * (8 - x4) := mul_nonneg (by linarith) (by linarith); nlinarith
    linarith
  linarith

theorem rhoSub8DeltaY_mono_axis (axis : Fin 6) (y : Fin 6 → ℝ) (t : ℝ)
    (hy_lo : ∀ i : Fin 6, 2 ≤ y i) (hy_hi : ∀ i : Fin 6, y i ≤ Real.sqrt 8)
    (ht_lo : 2 ≤ t) (ht_le : t ≤ y axis) :
    rhoSub8DeltaY (Function.update y axis t) ≤ rhoSub8DeltaY y := by
  have hsq_b : ∀ i : Fin 6, 4 ≤ y i * y i ∧ y i * y i ≤ 8 := fun i => by
    have h1 := hy_lo i; have h2 := hy_hi i
    have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    exact ⟨by nlinarith, by nlinarith [Real.sqrt_nonneg 8]⟩
  have htsq_lo : 4 ≤ t * t := by nlinarith
  have htsq_le : t * t ≤ y axis * y axis := by have := hy_lo axis; nlinarith
  have htsq_hi : y axis * y axis ≤ 8 := (hsq_b axis).2
  fin_cases axis
  · simpa [rhoSub8DeltaY, Function.update] using
      rhoSub8Delta_mono_0 htsq_le htsq_lo htsq_hi (hsq_b 1).1 (hsq_b 2).1 (hsq_b 3).1 (hsq_b 3).2 (hsq_b 4).1 (hsq_b 5).1
  · have hsym : ∀ a b c d e f : ℝ, rhoSub8Delta a b c d e f = rhoSub8Delta b c a e f d := by
      intros; unfold rhoSub8Delta rhoX deltaX; ring
    simp [rhoSub8DeltaY, Function.update]
    rw [hsym (y 0 * y 0) (t * t), hsym (y 0 * y 0) (y 1 * y 1)]
    exact rhoSub8Delta_mono_0 htsq_le htsq_lo htsq_hi (hsq_b 2).1 (hsq_b 0).1 (hsq_b 4).1 (hsq_b 4).2 (hsq_b 5).1 (hsq_b 3).1
  · have hsym : ∀ a b c d e f : ℝ, rhoSub8Delta a b c d e f = rhoSub8Delta c a b f d e := by
      intros; unfold rhoSub8Delta rhoX deltaX; ring
    simp [rhoSub8DeltaY, Function.update]
    rw [hsym (y 0 * y 0) (y 1 * y 1) (t * t), hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2)]
    exact rhoSub8Delta_mono_0 htsq_le htsq_lo htsq_hi (hsq_b 0).1 (hsq_b 1).1 (hsq_b 5).1 (hsq_b 5).2 (hsq_b 3).1 (hsq_b 4).1
  · have hsym : ∀ a b c d e f : ℝ, rhoSub8Delta a b c d e f = rhoSub8Delta d c e a f b := by
      intros; unfold rhoSub8Delta rhoX deltaX; ring
    simp [rhoSub8DeltaY, Function.update]
    rw [hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (t * t), hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3)]
    exact rhoSub8Delta_mono_0 htsq_le htsq_lo htsq_hi (hsq_b 2).1 (hsq_b 4).1 (hsq_b 0).1 (hsq_b 0).2 (hsq_b 5).1 (hsq_b 1).1
  · have hsym : ∀ a b c d e f : ℝ, rhoSub8Delta a b c d e f = rhoSub8Delta e a f b d c := by
      intros; unfold rhoSub8Delta rhoX deltaX; ring
    simp [rhoSub8DeltaY, Function.update]
    rw [hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (t * t),
        hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4)]
    exact rhoSub8Delta_mono_0 htsq_le htsq_lo htsq_hi (hsq_b 0).1 (hsq_b 5).1 (hsq_b 1).1 (hsq_b 1).2 (hsq_b 3).1 (hsq_b 2).1
  · have hsym : ∀ a b c d e f : ℝ, rhoSub8Delta a b c d e f = rhoSub8Delta f a e c d b := by
      intros; unfold rhoSub8Delta rhoX deltaX; ring
    simp [rhoSub8DeltaY, Function.update]
    rw [hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (t * t),
        hsym (y 0 * y 0) (y 1 * y 1) (y 2 * y 2) (y 3 * y 3) (y 4 * y 4) (y 5 * y 5)]
    exact rhoSub8Delta_mono_0 htsq_le htsq_lo htsq_hi (hsq_b 0).1 (hsq_b 4).1 (hsq_b 2).1 (hsq_b 2).2 (hsq_b 3).1 (hsq_b 1).1

theorem downward_fermat_guarded {f f' H : ℝ → ℝ} {lo b : ℝ}
    (hle : lo ≤ b)
    (hcont : ContinuousOn f (Set.Icc lo b))
    (hf'_cont : ContinuousWithinAt f' (Set.Icc lo b) b)
    (hderiv : ∀ t ∈ Set.Ioo lo b, HasDerivAt f (f' t) t)
    (hHmono : ∀ t ∈ Set.Icc lo b, H t ≤ H b)
    (hstep : ∀ t ∈ Set.Ioc lo b, 0 < H t ∨ 0 < f' t ∨ 0 < f t)
    (hbase : 0 < H lo ∨ 0 < f lo) :
    0 < H b ∨ 0 < f b := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨hHb, hfb⟩ := hneg
  have hHle : ∀ t ∈ Set.Icc lo b, H t ≤ 0 := fun t ht => le_trans (hHmono t ht) hHb
  have hflo : 0 < f lo := by
    rcases hbase with h1 | h2
    · linarith [hHle lo ⟨le_refl lo, hle⟩]
    · exact h2
  have hlo_lt_b : lo < b := by
    by_contra hge
    have heq : lo = b := le_antisymm hle (not_lt.mp hge)
    rw [heq] at hflo; linarith
  obtain ⟨t0, ht0_mem, ht0_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hle) hcont
  have hft0_le : f t0 ≤ 0 := le_trans (ht0_min ⟨hle, le_refl b⟩) hfb
  have ht0_ne_lo : t0 ≠ lo := by intro heq; rw [heq] at hft0_le; linarith
  have ht0_gt : lo < t0 := lt_of_le_of_ne ht0_mem.1 (Ne.symm ht0_ne_lo)
  have ht0_ioc : t0 ∈ Set.Ioc lo b := ⟨ht0_gt, ht0_mem.2⟩
  have hf'_pos : 0 < f' t0 := by
    rcases hstep t0 ht0_ioc with h1 | h2 | h3
    · linarith [hHle t0 ht0_mem]
    · exact h2
    · linarith
  by_cases ht0_eq_b : t0 = b
  · -- Right endpoint `t0 = b`: use continuity of `f'` at `b` + MVT on `[c, b]`!
    subst ht0_eq_b
    rw [ContinuousWithinAt, Metric.tendsto_nhds] at hf'_cont
    have hev := hf'_cont (f' t0 / 2) (by linarith)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set c : ℝ := max lo (t0 - δ / 2)
    have hc_lt : c < t0 := max_lt hlo_lt_b (by linarith)
    have hc_ge : lo ≤ c := le_max_left _ _
    have hcont_cb : ContinuousOn f (Set.Icc c t0) :=
      hcont.mono (Set.Icc_subset_Icc_left hc_ge)
    have hderiv_cb : ∀ t ∈ Set.Ioo c t0, HasDerivAt f (f' t) t :=
      fun t ht => hderiv t ⟨lt_of_le_of_lt hc_ge ht.1, ht.2⟩
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope f f' hc_lt hcont_cb hderiv_cb
    have hξ_dist : dist ξ t0 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ_mem.2)]
      have : t0 - δ / 2 ≤ c := le_max_right _ _
      linarith [hξ_mem.1]
    have hξ_icc : ξ ∈ Set.Icc lo t0 := ⟨le_trans hc_ge (le_of_lt hξ_mem.1), le_of_lt hξ_mem.2⟩
    have hξ_pos : 0 < f' ξ := by
      have h1 : dist (f' ξ) (f' t0) < f' t0 / 2 := hδ ⟨hξ_dist, hξ_icc⟩
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
    have hft0_gt : f c < f t0 := by
      have hmul : 0 < f' ξ * (t0 - c) := mul_pos hξ_pos (by linarith)
      rw [hξ_slope, div_mul_cancel₀ _ (ne_of_gt (by linarith : 0 < t0 - c))] at hmul
      linarith
    have hmin_c : f t0 ≤ f c := ht0_min ⟨hc_ge, le_of_lt hc_lt⟩
    linarith
  · -- Interior minimum `t0 ∈ (lo, b)`: `HasDerivAt` directly contradicts `IsMinOn`!
    have ht0_ioo : t0 ∈ Set.Ioo lo b := ⟨ht0_gt, lt_of_le_of_ne ht0_mem.2 ht0_eq_b⟩
    have htend := hasDerivAt_iff_tendsto_slope.mp (hderiv t0 ht0_ioo)
    rw [Metric.tendsto_nhds] at htend
    have hev := htend (f' t0 / 2) (by linarith)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    set t1 : ℝ := max lo (t0 - δ / 2)
    have ht1_lt : t1 < t0 := max_lt ht0_gt (by linarith)
    have ht1_mem : t1 ∈ Set.Icc lo b := ⟨le_max_left _ _, le_trans (le_of_lt ht1_lt) ht0_mem.2⟩
    have ht1_dist : dist t1 t0 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht1_lt)]
      have : t0 - δ / 2 ≤ t1 := le_max_right _ _
      linarith
    have hslope : dist (slope f t0 t1) (f' t0) < f' t0 / 2 := hδ ⟨ht1_dist, ne_of_lt ht1_lt⟩
    rw [Real.dist_eq, slope_def_field] at hslope
    have hpos_slope : f' t0 / 2 < (f t1 - f t0) / (t1 - t0) := by
      have := (abs_lt.mp hslope).1; linarith
    have hneg_dt : t1 - t0 < 0 := sub_neg.mpr ht1_lt
    have hft1_lt : f t1 < f t0 := by
      have hmul : (f t1 - f t0) / (t1 - t0) * (t1 - t0) < (f' t0 / 2) * (t1 - t0) :=
        mul_lt_mul_of_neg_right hpos_slope hneg_dt
      rw [div_mul_cancel₀ _ (ne_of_lt hneg_dt)] at hmul
      have : (f' t0 / 2) * (t1 - t0) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg_dt
      linarith
    have hmin_t1 : f t0 ≤ f t1 := ht0_min ht1_mem
    linarith

end Kepler.Nli.Masters
