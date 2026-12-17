/-
Kepler.Nli.Masters.RestDagSoundExt — Soundness of `mkGamma4Adapter`, `mkGamma3fAdapter`,
`mkSchlafliAdapter`, and All-6-Axis `HasDerivAt` / `ContinuousOn` of `gamma4fgcy / 2`.

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.RestDagGamma4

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

/-! ## 2. 3D `gamma3f` Target (`mkGamma3fAdapter_sound`) -/

/-- Total real function matching `buildGamma3fM lm1 cC 0` on ALL of `root` (even where `deltaX ≤ 0`!). -/
noncomputable def gamma3fTotal (lm1 : Bool) (cC : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let r : ℝ := (1 / 2 : ℝ) * Real.sqrt 8
  let ysT : Fin 6 → ℝ := vec6 r r r (x 0) (x 1) (x 5)
  let xsT : Fin 6 → ℝ := vec6 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
  let D : ℝ := deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
  let sD : ℝ := Real.sqrt D
  let dihT (k : Fin 6) : ℝ :=
    let p := restDihPerm k.val
    let dx4 := deltaX4 (xsT (p 0)) (xsT (p 1)) (xsT (p 2)) (xsT (p 3)) (xsT (p 4)) (xsT (p 5))
    Real.pi / 2 + Real.arctan (-dx4 * (ysT (p 0) * (2 * sD))⁻¹)
  let sumSol := 2 * (dihT 3 + dihT 4 + dihT 5) + (dihT 0 + dihT 1 + dihT 2) - 3 * Real.pi
  let lmTerm (y d : ℝ) : ℝ := ((63 / 13 : ℝ) - (25 / 13 : ℝ) * y) * d
  let lmSum := if lm1 then lmTerm (x 0) (dihT 3) + (lmTerm (x 1) (dihT 4) + lmTerm (x 5) (dihT 5))
               else lmTerm (x 1) (dihT 4) + lmTerm (x 5) (dihT 5)
  sD * (1 / 12) - (((1 / 2) * (4 * mm1 / Real.pi)) * sumSol - (8 * mm2 / Real.pi) * lmSum) + cC

/-- When `0 < deltaX 2 2 2 (x 0^2) (x 1^2) (x 5^2)` and `lm` signs hold, `gamma3fTotal` equals
the exact verbatim `gamma3f (x 0) (x 1) (x 5) (Real.sqrt 2) lmfun + cC`! -/
theorem gamma3fTotal_eq_gamma3f (lm1 : Bool) (cC : ℝ) (x : Fin 6 → ℝ)
    (hx0 : 0 < x 0) (h1 : 0 < x 1) (h5 : 0 < x 5)
    (hlm0 : if lm1 then x 0 ≤ 2 * h0 else 2 * h0 ≤ x 0)
    (hlm1 : x 1 ≤ 2 * h0) (hlm5 : x 5 ≤ 2 * h0)
    (hd : 0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) :
    gamma3fTotal lm1 cC x = gamma3f (x 0) (x 1) (x 5) (Real.sqrt 2) lmfun + cC := by
  have hr : (1 / 2 : ℝ) * Real.sqrt 8 = Real.sqrt 2 := by
    have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hr2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hrpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  -- Identify all 6 `dihT k` with `dihY` on the tetrahedron `(√2, √2, √2, x0, x1, x5)`
  have hd_eq : ∀ a b c d e f : ℝ,
      deltaX (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) =
        deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) →
      0 < a →
      dihY a b c d e f = Real.pi / 2 + Real.arctan
        (-(deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f)) *
          (a * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    intro a b c d e f hde ha
    have hdy : 0 < deltaY a b c d e f := by unfold deltaY; rw [hde]; exact hd
    rw [dihY_eq_pi2_add_arctan ha hdy]; unfold deltaY; rw [hde]
  -- Check `dihY` symmetry: `dihY y1 y2 y3 y4 y5 y6 = dihY y1 y3 y2 y4 y6 y5`
  have hdih_sw : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a c b d f e := by
    intro a b c d e f; unfold dihY dihXf
    have h1 : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX; ring
    have h2 : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX4; ring
    rw [h1, h2]
  -- Now unfold `gamma3f`, `vol3r`, `vol3f`, `solY`, `volY`, `volXf` and match every term!
  unfold gamma3fTotal gamma3f vol3r vol3f solY volY volXf
  simp only [hr, hr2, vec6, restDihPerm,
    show ((0 : Fin 6) : Nat) = 0 from rfl, show ((1 : Fin 6) : Nat) = 1 from rfl,
    show ((2 : Fin 6) : Nat) = 2 from rfl, show ((3 : Fin 6) : Nat) = 3 from rfl,
    show ((4 : Fin 6) : Nat) = 4 from rfl, show ((5 : Fin 6) : Nat) = 5 from rfl]
  -- Match each of the 9 `dihY` terms in `vol3f` to the 6 `dihT` terms via `hd_eq` + `deltaX4` `ring`!
  have d_r0 : dihY (Real.sqrt 2) (x 5) (x 1) (x 0) (Real.sqrt 2) (Real.sqrt 2) =
      Real.pi / 2 + Real.arctan (-(deltaX4 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) *
        (Real.sqrt 2 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    rw [hd_eq _ _ _ _ _ _ (by rw [hr2]; unfold deltaX; ring) hrpos]
    congr 3; rw [hr2]; unfold deltaX4; ring
  have d_r1 : dihY (Real.sqrt 2) (x 0) (x 5) (x 1) (Real.sqrt 2) (Real.sqrt 2) =
      Real.pi / 2 + Real.arctan (-(deltaX4 2 2 2 (x 1 * x 1) (x 5 * x 5) (x 0 * x 0)) *
        (Real.sqrt 2 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    rw [hd_eq _ _ _ _ _ _ (by rw [hr2]; unfold deltaX; ring) hrpos]
    congr 3; rw [hr2]; unfold deltaX4; ring
  have d_r2 : dihY (Real.sqrt 2) (x 1) (x 0) (x 5) (Real.sqrt 2) (Real.sqrt 2) =
      Real.pi / 2 + Real.arctan (-(deltaX4 2 2 2 (x 5 * x 5) (x 0 * x 0) (x 1 * x 1)) *
        (Real.sqrt 2 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    rw [hd_eq _ _ _ _ _ _ (by rw [hr2]; unfold deltaX; ring) hrpos]
    congr 3; rw [hr2]; unfold deltaX4; ring
  have d_y0 : dihY (x 0) (x 1) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 5) =
      Real.pi / 2 + Real.arctan (-(deltaX4 (x 0 * x 0) 2 (x 1 * x 1) 2 (x 5 * x 5) 2) *
        (x 0 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    rw [hd_eq _ _ _ _ _ _ (by rw [hr2]; unfold deltaX; ring) hx0]
    congr 3; rw [hr2]; unfold deltaX4; ring
  have d_y1 : dihY (x 1) (x 5) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 0) =
      Real.pi / 2 + Real.arctan (-(deltaX4 (x 1 * x 1) 2 (x 5 * x 5) 2 (x 0 * x 0) 2) *
        (x 1 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    rw [hd_eq _ _ _ _ _ _ (by rw [hr2]; unfold deltaX; ring) h1]
    congr 3; rw [hr2]; unfold deltaX4; ring
  have d_y5 : dihY (x 5) (x 0) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 1) =
      Real.pi / 2 + Real.arctan (-(deltaX4 (x 5 * x 5) 2 (x 1 * x 1) 2 (x 0 * x 0) 2) *
        (x 5 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹) := by
    rw [hd_eq _ _ _ _ _ _ (by rw [hr2]; unfold deltaX; ring) h5]
    congr 3; rw [hr2]; unfold deltaX4; ring
  have d_y0b : dihY (x 0) (Real.sqrt 2) (x 5) (Real.sqrt 2) (x 1) (Real.sqrt 2) = dihY (x 0) (x 1) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 5) := by
    unfold dihY dihXf
    have hD : deltaX (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) =
        deltaX (x 0 * x 0) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) := by
      rw [hr2]; unfold deltaX; ring
    have h4 : deltaX4 (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) =
        deltaX4 (x 0 * x 0) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) := by
      rw [hr2]; unfold deltaX4; ring
    rw [hD, h4]
  have d_y1b : dihY (x 1) (Real.sqrt 2) (x 0) (Real.sqrt 2) (x 5) (Real.sqrt 2) = dihY (x 1) (x 5) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 0) := by
    unfold dihY dihXf
    have hD : deltaX (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) =
        deltaX (x 1 * x 1) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) := by
      rw [hr2]; unfold deltaX; ring
    have h4 : deltaX4 (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) =
        deltaX4 (x 1 * x 1) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) := by
      rw [hr2]; unfold deltaX4; ring
    rw [hD, h4]
  have d_y5b : dihY (x 5) (Real.sqrt 2) (x 1) (Real.sqrt 2) (x 0) (Real.sqrt 2) = dihY (x 5) (x 0) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 1) := by
    unfold dihY dihXf
    have hD : deltaX (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) =
        deltaX (x 5 * x 5) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) := by
      rw [hr2]; unfold deltaX; ring
    have h4 : deltaX4 (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) =
        deltaX4 (x 5 * x 5) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) := by
      rw [hr2]; unfold deltaX4; ring
    rw [hD, h4]
  have d_r0b : dihY (Real.sqrt 2) (x 1) (x 5) (x 0) (Real.sqrt 2) (Real.sqrt 2) = dihY (Real.sqrt 2) (x 5) (x 1) (x 0) (Real.sqrt 2) (Real.sqrt 2) := hdih_sw _ _ _ _ _ _
  have d_r1b : dihY (Real.sqrt 2) (x 5) (x 0) (x 1) (Real.sqrt 2) (Real.sqrt 2) = dihY (Real.sqrt 2) (x 0) (x 5) (x 1) (Real.sqrt 2) (Real.sqrt 2) := hdih_sw _ _ _ _ _ _
  have d_r2b : dihY (Real.sqrt 2) (x 0) (x 1) (x 5) (Real.sqrt 2) (Real.sqrt 2) = dihY (Real.sqrt 2) (x 1) (x 0) (x 5) (Real.sqrt 2) (Real.sqrt 2) := hdih_sw _ _ _ _ _ _
  -- Check `lmfun` evaluations
  have hlm_eq : ∀ y : ℝ, y ≤ 2 * h0 → lmfun (y / 2) = (63 / 13 : ℝ) - (25 / 13 : ℝ) * y := by
    intro y hy; unfold lmfun; rw [if_pos (by linarith)]; norm_num [h0]; ring
  rw [d_y0b, d_y1b, d_y5b, d_r0b, d_r1b, d_r2b, d_r0, d_r1, d_r2, d_y0, d_y1, d_y5,
      hlm_eq (x 1) hlm1, hlm_eq (x 5) hlm5]
  cases lm1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hlm0 ⊢
    have hlm0' : lmfun (x 0 / 2) = 0 := by
      unfold lmfun
      by_cases hle : x 0 / 2 ≤ h0
      · rw [if_pos hle]
        have heq : x 0 / 2 = h0 := by linarith
        rw [heq]; ring
      · rw [if_neg hle]
    rw [hlm0']; ring
  · simp only [↓reduceIte] at hlm0 ⊢
    rw [hlm_eq (x 0) hlm0]; ring

theorem mkGamma3fAdapter_sound (lm1 : Bool) (cC : OxI.QR) (root : CBox6)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 5)
    (hdx_neg : ∀ x, (tBox root).mem x →
      deltaX4 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) ≤ 0 ∧
      deltaX4 2 2 2 (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) ≤ 0 ∧
      deltaX4 2 2 2 (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) ≤ 0)
    (hdx_pos : ∀ x, (tBox root).mem x →
      0 ≤ deltaX4 (x 0 * x 0) 2 (x 1 * x 1) 2 (x 5 * x 5) 2 ∧
      0 ≤ deltaX4 (x 1 * x 1) 2 (x 5 * x 5) 2 (x 0 * x 0) 2 ∧
      0 ≤ deltaX4 (x 5 * x 5) 2 (x 1 * x 1) 2 (x 0 * x 0) 2) :
    (∀ tags sqrts nd, nd ∈ mkGamma3fAdapter lm1 cC tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ tags sqrts, mkGamma3fAdapter lm1 cC tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkGamma3fAdapter lm1 cC tags sqrts) [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = gamma3fTotal lm1 (qrToQ cC : ℝ) x) := by
  have hbuild : ∀ sig sqrts, sigModeOK (vec6 true true true false false false) sig = true →
      let out := runDag (buildGamma3fM lm1 cC sig) sqrts
      (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
      ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧
        ∀ x, (tBox root).mem x → ff x = gamma3fTotal lm1 (qrToQ cC : ℝ) x := by
    intro sig sqrts hsig
    suffices hstep : ∃ f, DagStep (DagB.init sqrts) (buildGamma3fM lm1 cC sig (DagB.init sqrts)).1
        (buildGamma3fM lm1 cC sig (DagB.init sqrts)).2 f ∧
        ∀ x, (tBox root).mem x → f x = gamma3fTotal lm1 (qrToQ cC : ℝ) x by
      obtain ⟨f, hs, hfeq⟩ := hstep
      obtain ⟨hv, ff, fs, hf, hff⟩ := runDag_sound_of_step sqrts hs
      exact ⟨hv, ff, fs, hf, fun x hx => by rw [hff x, hfeq x hx]⟩
    have hd0 := dagInit_ok sqrts; have hp := preludeEq_init sqrts
    unfold buildGamma3fM
    refine dag_ex_bind fun dC C hC => ?_
    have sC := buildRestConsts_spec hd0 hp; rw [hC] at sC
    refine ⟨sC.2.1, ?_⟩
    have hp := hp.ext sC.2.1; have hCe := sC.2.2
    refine dag_ex_step (step_dRat sC.1 (mkQR 1 2)) fun dH cHalf okH eH hcHalf => ?_
    have hp := hp.ext eH; have hCe := hCe.ext eH
    refine dag_ex_step (step_dMul okH hcHalf hp.hsqrt8) fun dR rN okR eR hrN => ?_
    have hp := hp.ext eR; have hCe := hCe.ext eR
    refine dag_ex_bind fun dD pD hD => ?_
    have sD := buildDeltaAndDxs_spec okR (xs := vec6 idxC2 idxC2 idxC2 6 7 11)
      (fs := fun i x => vec6 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) i)
      (fun i => by fin_cases i; exact hp.hc2; exact hp.hc2; exact hp.hc2; exact hp.hx 0; exact hp.hx 1; exact hp.hx 5)
    rw [hD] at sD
    rcases pD with ⟨dNode, dx4T, _⟩
    refine ⟨sD.2.1, ?_⟩
    have hp := hp.ext sD.2.1; have hCe := hCe.ext sD.2.1; have hrN := hrN.ext sD.2.1
    have hdNode : NodeEq dD dNode (fun x => deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) :=
      sD.2.2.1.congr fun x => by simp only [vec6]
    have hdx := sD.2.2.2.1
    refine dag_ex_step (step_dSqrt sD.1 hdNode) fun dSD sD okSD eSD hsD => ?_
    have hp := hp.ext eSD; have hCe := hCe.ext eSD; have hrN := hrN.ext eSD; have hdx := fun k => (hdx k).ext eSD
    refine dag_ex_step (step_dMul okSD hp.hc2 hsD) fun dTwo twoSD okTwo eTwo hTwo => ?_
    have hp := hp.ext eTwo; have hCe := hCe.ext eTwo; have hrN := hrN.ext eTwo; have hsD := hsD.ext eTwo; have hdx := fun k => (hdx k).ext eTwo
    have hys : ∀ i : Fin 6, NodeEq dTwo (vec6 rN rN rN 0 1 5 i)
        (fun x => vec6 ((1 / 2 : ℝ) * Real.sqrt 8) ((1 / 2 : ℝ) * Real.sqrt 8) ((1 / 2 : ℝ) * Real.sqrt 8) (x 0) (x 1) (x 5) i) := by
      intro i; fin_cases i
      · exact hrN.congr fun _ => by simp only [vec6]; rw [qrToQ_mkQR 1 2 (by omega)]; push_cast; ring
      · exact hrN.congr fun _ => by simp only [vec6]; rw [qrToQ_mkQR 1 2 (by omega)]; push_cast; ring
      · exact hrN.congr fun _ => by simp only [vec6]; rw [qrToQ_mkQR 1 2 (by omega)]; push_cast; ring
      · exact hp.hy 0
      · exact hp.hy 1
      · exact hp.hy 5
    let gDih (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
      let r : ℝ := (1 / 2 : ℝ) * Real.sqrt 8
      let ysT : Fin 6 → ℝ := vec6 r r r (x 0) (x 1) (x 5)
      let xsT : Fin 6 → ℝ := vec6 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      let p := restDihPerm k.val
      let dx4 := deltaX4 (xsT (p 0)) (xsT (p 1)) (xsT (p 2)) (xsT (p 3)) (xsT (p 4)) (xsT (p 5))
      let t := -dx4 * (ysT (p 0) * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹
      let sm := (sig >>> (2 * k.val)) &&& 3
      if sm == 0 then Real.pi / 2 + Real.arctan t
      else if sm == 1 then Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹)
      else (Real.pi / 2 + Real.pi / 4) + Real.arctan ((t - 1) * (1 + t)⁻¹)
    refine dag_ex_step (buildDihFromDx4_spec okTwo hp.hc0 hp.hc1 (hys (restDihPerm 0 0)) (hdx 0) hTwo hCe.hpi2 hCe.hpi4 ((sig >>> 0) &&& 3)) fun d0 n0 ok0 e0 hn0 => ?_
    have hn0 : NodeEq d0 n0 (gDih 0) := hn0
    have hp := hp.ext e0; have hCe := hCe.ext e0; have hsD := hsD.ext e0; have hTwo := hTwo.ext e0; have hys := fun i => (hys i).ext e0; have hdx := fun k => (hdx k).ext e0
    refine dag_ex_step (buildDihFromDx4_spec ok0 hp.hc0 hp.hc1 (hys (restDihPerm 1 0)) (hdx 1) hTwo hCe.hpi2 hCe.hpi4 ((sig >>> 2) &&& 3)) fun d1 n1 ok1 e1 hn1 => ?_
    have hn1 : NodeEq d1 n1 (gDih 1) := hn1
    have hp := hp.ext e1; have hCe := hCe.ext e1; have hsD := hsD.ext e1; have hTwo := hTwo.ext e1; have hys := fun i => (hys i).ext e1; have hdx := fun k => (hdx k).ext e1; have hn0 := hn0.ext e1
    refine dag_ex_step (buildDihFromDx4_spec ok1 hp.hc0 hp.hc1 (hys (restDihPerm 2 0)) (hdx 2) hTwo hCe.hpi2 hCe.hpi4 ((sig >>> 4) &&& 3)) fun d2 n2 ok2 e2 hn2 => ?_
    have hn2 : NodeEq d2 n2 (gDih 2) := hn2
    have hp := hp.ext e2; have hCe := hCe.ext e2; have hsD := hsD.ext e2; have hTwo := hTwo.ext e2; have hys := fun i => (hys i).ext e2; have hdx := fun k => (hdx k).ext e2; have hn0 := hn0.ext e2; have hn1 := hn1.ext e2
    refine dag_ex_step (buildDihFromDx4_spec ok2 hp.hc0 hp.hc1 (hys (restDihPerm 3 0)) (hdx 3) hTwo hCe.hpi2 hCe.hpi4 ((sig >>> 6) &&& 3)) fun d3 n3 ok3 e3 hn3 => ?_
    have hn3 : NodeEq d3 n3 (gDih 3) := hn3
    have hp := hp.ext e3; have hCe := hCe.ext e3; have hsD := hsD.ext e3; have hTwo := hTwo.ext e3; have hys := fun i => (hys i).ext e3; have hdx := fun k => (hdx k).ext e3; have hn0 := hn0.ext e3; have hn1 := hn1.ext e3; have hn2 := hn2.ext e3
    refine dag_ex_step (buildDihFromDx4_spec ok3 hp.hc0 hp.hc1 (hys (restDihPerm 4 0)) (hdx 4) hTwo hCe.hpi2 hCe.hpi4 ((sig >>> 8) &&& 3)) fun d4 n4 ok4 e4 hn4 => ?_
    have hn4 : NodeEq d4 n4 (gDih 4) := hn4
    have hp := hp.ext e4; have hCe := hCe.ext e4; have hsD := hsD.ext e4; have hTwo := hTwo.ext e4; have hys := fun i => (hys i).ext e4; have hdx := fun k => (hdx k).ext e4; have hn0 := hn0.ext e4; have hn1 := hn1.ext e4; have hn2 := hn2.ext e4; have hn3 := hn3.ext e4
    refine dag_ex_step (buildDihFromDx4_spec ok4 hp.hc0 hp.hc1 (hys (restDihPerm 5 0)) (hdx 5) hTwo hCe.hpi2 hCe.hpi4 ((sig >>> 10) &&& 3)) fun d5 n5 ok5 e5 hn5 => ?_
    have hn5 : NodeEq d5 n5 (gDih 5) := hn5
    have hp := hp.ext e5; have hCe := hCe.ext e5; have hsD := hsD.ext e5
    have hn0 := hn0.ext e5; have hn1 := hn1.ext e5; have hn2 := hn2.ext e5; have hn3 := hn3.ext e5; have hn4 := hn4.ext e5
    refine dag_ex_step (step_dAdd ok5 hn0 hn1) fun dr01 sr01 okr01 er01 hsr01 => ?_
    have hp := hp.ext er01; have hCe := hCe.ext er01; have hsD := hsD.ext er01; have hn2 := hn2.ext er01; have hn3 := hn3.ext er01; have hn4 := hn4.ext er01; have hn5 := hn5.ext er01
    refine dag_ex_step (step_dAdd okr01 hsr01 hn2) fun dSR sumR okSR eSR hsumR => ?_
    have hp := hp.ext eSR; have hCe := hCe.ext eSR; have hsD := hsD.ext eSR; have hn3 := hn3.ext eSR; have hn4 := hn4.ext eSR; have hn5 := hn5.ext eSR
    refine dag_ex_step (step_dAdd okSR hn3 hn4) fun dy01 sy01 oky01 ey01 hsy01 => ?_
    have hp := hp.ext ey01; have hCe := hCe.ext ey01; have hsD := hsD.ext ey01; have hsumR := hsumR.ext ey01; have hn3 := hn3.ext ey01; have hn4 := hn4.ext ey01; have hn5 := hn5.ext ey01
    refine dag_ex_step (step_dAdd oky01 hsy01 hn5) fun dSY sumY okSY eSY hsumY => ?_
    have hp := hp.ext eSY; have hCe := hCe.ext eSY; have hsD := hsD.ext eSY; have hsumR := hsumR.ext eSY; have hn3 := hn3.ext eSY; have hn4 := hn4.ext eSY; have hn5 := hn5.ext eSY
    refine dag_ex_step (step_dMul okSY hp.hc2 hsumY) fun d2SY twoSY ok2SY e2SY h2SY => ?_
    have hp := hp.ext e2SY; have hCe := hCe.ext e2SY; have hsD := hsD.ext e2SY; have hsumR := hsumR.ext e2SY; have hn3 := hn3.ext e2SY; have hn4 := hn4.ext e2SY; have hn5 := hn5.ext e2SY
    refine dag_ex_step (step_dAdd ok2SY h2SY hsumR) fun dSA sumAll okSA eSA hsumAll => ?_
    have hp := hp.ext eSA; have hCe := hCe.ext eSA; have hsD := hsD.ext eSA; have hn3 := hn3.ext eSA; have hn4 := hn4.ext eSA; have hn5 := hn5.ext eSA
    refine dag_ex_step (step_dRat okSA (mkQR 3 1)) fun d3c c3 ok3c e3c hc3 => ?_
    have hp := hp.ext e3c; have hCe := hCe.ext e3c; have hsD := hsD.ext e3c; have hsumAll := hsumAll.ext e3c; have hn3 := hn3.ext e3c; have hn4 := hn4.ext e3c; have hn5 := hn5.ext e3c
    refine dag_ex_step (step_dMul ok3c hc3 hp.hpi) fun d3p p3pi ok3p e3p hp3pi => ?_
    have hp := hp.ext e3p; have hCe := hCe.ext e3p; have hsD := hsD.ext e3p; have hsumAll := hsumAll.ext e3p; have hn3 := hn3.ext e3p; have hn4 := hn4.ext e3p; have hn5 := hn5.ext e3p
    refine dag_ex_step (step_dSub ok3p hsumAll hp3pi) fun dSS sumSol okSS eSS hsumSol => ?_
    have hp := hp.ext eSS; have hCe := hCe.ext eSS; have hsD := hsD.ext eSS; have hn3 := hn3.ext eSS; have hn4 := hn4.ext eSS; have hn5 := hn5.ext eSS
    refine dag_ex_step (step_dRat okSS (mkQR 1 12)) fun d12 c12 ok12 e12 hc12 => ?_
    have hp := hp.ext e12; have hCe := hCe.ext e12; have hsD := hsD.ext e12; have hsumSol := hsumSol.ext e12; have hn3 := hn3.ext e12; have hn4 := hn4.ext e12; have hn5 := hn5.ext e12
    refine dag_ex_step (step_dMul ok12 hsD hc12) fun dV3r vol3r okV3r eV3r hvol3r => ?_
    have hp := hp.ext eV3r; have hCe := hCe.ext eV3r; have hsumSol := hsumSol.ext eV3r; have hn3 := hn3.ext eV3r; have hn4 := hn4.ext eV3r; have hn5 := hn5.ext eV3r
    refine dag_ex_step (step_dRat okV3r (mkQR 1 2)) fun dH2 cH2 okH2 eH2 hcH2 => ?_
    have hp := hp.ext eH2; have hCe := hCe.ext eH2; have hsumSol := hsumSol.ext eH2; have hvol3r := hvol3r.ext eH2; have hn3 := hn3.ext eH2; have hn4 := hn4.ext eH2; have hn5 := hn5.ext eH2
    refine dag_ex_step (step_dMul okH2 hcH2 hCe.hc4mm1) fun d2m c2mm1 ok2m e2m hc2mm1 => ?_
    have hp := hp.ext e2m; have hCe := hCe.ext e2m; have hsumSol := hsumSol.ext e2m; have hvol3r := hvol3r.ext e2m; have hn3 := hn3.ext e2m; have hn4 := hn4.ext e2m; have hn5 := hn5.ext e2m
    -- Helper for `lmTerm`
    have mkLm : ∀ {dCur : DagB} (yIdx dIdx : Nat) {fy fd : (Fin 6 → ℝ) → ℝ},
        DagOK dCur → NodeEq dCur yIdx fy → NodeEq dCur dIdx fd →
        let r := (do let c63 ← dRat (mkQR 63 13); let c25 ← dRat (mkQR 25 13); let py ← dMul c25 yIdx; let lm ← dSub c63 py; dMul lm dIdx) dCur
        DagStep dCur r.1 r.2 (fun x => ((63 / 13 : ℝ) - (25 / 13 : ℝ) * fy x) * fd x) := by
      intro dCur yIdx dIdx fy fd hok hy hd'
      dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
      have q1 := step_dRat hok (mkQR 63 13)
      have q2 := step_dRat q1.1 (mkQR 25 13)
      have q3 := step_dMul q2.1 q2.2.2.2 (hy.ext (q1.2.1.trans q2.2.1))
      have q4 := step_dSub q3.1 (q1.2.2.2.ext (q2.2.1.trans q3.2.1)) q3.2.2.2
      have q5 := step_dMul q4.1 q4.2.2.2 (hd'.ext (q1.2.1.trans (q2.2.1.trans (q3.2.1.trans q4.2.1))))
      refine ⟨q5.1, q1.2.1.trans (q2.2.1.trans (q3.2.1.trans (q4.2.1.trans q5.2.1))), q5.2.2.1,
        q5.2.2.2.congr fun x => by rw [qrToQ_mkQR 63 13 (by omega), qrToQ_mkQR 25 13 (by omega)]; push_cast; ring⟩
    refine dag_ex_step (mkLm 1 n4 ok2m (hp.hy 1) hn4) fun dlY2 lY2 oklY2 elY2 hlY2 => ?_
    have hp := hp.ext elY2; have hCe := hCe.ext elY2; have hsumSol := hsumSol.ext elY2; have hvol3r := hvol3r.ext elY2; have hc2mm1 := hc2mm1.ext elY2; have hn3 := hn3.ext elY2; have hn5 := hn5.ext elY2
    refine dag_ex_step (mkLm 5 n5 oklY2 (hp.hy 5) hn5) fun dlY6 lY6 oklY6 elY6 hlY6 => ?_
    have hp := hp.ext elY6; have hCe := hCe.ext elY6; have hsumSol := hsumSol.ext elY6; have hvol3r := hvol3r.ext elY6; have hc2mm1 := hc2mm1.ext elY6; have hn3 := hn3.ext elY6; have hlY2 := hlY2.ext elY6
    have htail : ∀ (dLm : DagB) (lmSum : Nat),
        DagOK dLm → DagExt dlY6 dLm →
        NodeEq dLm lmSum (fun x =>
          if lm1 then ((63/13 : ℝ) - (25/13 : ℝ) * x 0) * gDih 3 x + (((63/13 : ℝ) - (25/13 : ℝ) * x 1) * gDih 4 x + ((63/13 : ℝ) - (25/13 : ℝ) * x 5) * gDih 5 x)
          else ((63/13 : ℝ) - (25/13 : ℝ) * x 1) * gDih 4 x + ((63/13 : ℝ) - (25/13 : ℝ) * x 5) * gDih 5 x) →
        ∃ f, DagStep dLm ((do
            let v1 ← dMul c2mm1 sumSol
            let v2 ← dMul C.c8mm2_pi lmSum
            let vol3f ← dSub v1 v2
            let g3f ← dSub vol3r vol3f
            if (cC.n != 0) = true then do
              let cNode ← dRat cC
              dAdd g3f cNode
            else pure g3f) dLm).1
          ((do
            let v1 ← dMul c2mm1 sumSol
            let v2 ← dMul C.c8mm2_pi lmSum
            let vol3f ← dSub v1 v2
            let g3f ← dSub vol3r vol3f
            if (cC.n != 0) = true then do
              let cNode ← dRat cC
              dAdd g3f cNode
            else pure g3f) dLm).2 f ∧
          ∀ x, (tBox root).mem x → f x = gamma3fTotal lm1 (qrToQ cC : ℝ) x := by
      intro dLm lmSum okLm eLm hlmSum
      have hCe := hCe.ext eLm; have hsumSol := hsumSol.ext eLm; have hvol3r := hvol3r.ext eLm; have hc2mm1 := hc2mm1.ext eLm
      refine dag_ex_step (step_dMul okLm hc2mm1 hsumSol) fun dv1 v1 okv1 ev1 hv1 => ?_
      have hCe := hCe.ext ev1; have hvol3r := hvol3r.ext ev1; have hlmSum := hlmSum.ext ev1
      refine dag_ex_step (step_dMul okv1 hCe.hc8mm2 hlmSum) fun dv2 v2 okv2 ev2 hv2 => ?_
      have hvol3r := hvol3r.ext ev2; have hv1 := hv1.ext ev2
      refine dag_ex_step (step_dSub okv2 hv1 hv2) fun dv3f vol3f okv3f ev3f hvol3f => ?_
      have hvol3r := hvol3r.ext ev3f
      refine dag_ex_step_top (step_dSub okv3f hvol3r hvol3f) fun dg3f g3f okg3f eg3f htopg3f hg3f => ?_
      -- Verify each `dih_mode_eq` collapses to `Real.pi / 2 + Real.arctan t` on `root` (even when `D ≤ 0`, where `t = 0`!)
      have hslot := sigModeOK_slot hsig
      have hmode_g3f : ∀ (k : Fin 6) (x : Fin 6 → ℝ), (tBox root).mem x →
          gDih k x =
          (let r : ℝ := (1 / 2 : ℝ) * Real.sqrt 8
           let ysT : Fin 6 → ℝ := vec6 r r r (x 0) (x 1) (x 5)
           let xsT : Fin 6 → ℝ := vec6 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
           let p := restDihPerm k.val
           let dx4 := deltaX4 (xsT (p 0)) (xsT (p 1)) (xsT (p 2)) (xsT (p 3)) (xsT (p 4)) (xsT (p 5))
           Real.pi / 2 + Real.arctan (-dx4 * (ysT (p 0) * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹)) := by
        intro k x hx
        have hk := hslot k
        have hrp : 0 < (1 / 2 : ℝ) * Real.sqrt 8 := by positivity
        have hsd_nn : 0 ≤ Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) := Real.sqrt_nonneg _
        apply dih_mode_eq
        · intro h1; fin_cases k
          · dsimp only [vec6, Fin.isValue] at hk h1; simp only [↓reduceIte] at hk; rcases hk with h | h <;> (rw [h] at h1; exact absurd h1 (by decide))
          · dsimp only [vec6, Fin.isValue] at hk h1; simp only [↓reduceIte] at hk; rcases hk with h | h <;> (rw [h] at h1; exact absurd h1 (by decide))
          · dsimp only [vec6, Fin.isValue] at hk h1; simp only [↓reduceIte] at hk; rcases hk with h | h <;> (rw [h] at h1; exact absurd h1 (by decide))
          · have hdx := (hdx_pos x hx).1; have hy := (hpos x hx).1
            have hden : 0 ≤ x 0 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))) := by positivity
            have : -(deltaX4 (x 0 * x 0) 2 (x 1 * x 1) 2 (x 5 * x 5) 2) * (x 0 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹ ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.mpr hden)
            simpa [vec6, restDihPerm] using lt_of_le_of_lt this (by norm_num : (0 : ℝ) < 1)
          · have hdx := (hdx_pos x hx).2.1; have hy := (hpos x hx).2.1
            have hden : 0 ≤ x 1 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))) := by positivity
            have : -(deltaX4 (x 1 * x 1) 2 (x 5 * x 5) 2 (x 0 * x 0) 2) * (x 1 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹ ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.mpr hden)
            simpa [vec6, restDihPerm] using lt_of_le_of_lt this (by norm_num : (0 : ℝ) < 1)
          · have hdx := (hdx_pos x hx).2.2; have hy := (hpos x hx).2.2
            have hden : 0 ≤ x 5 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))) := by positivity
            have : -(deltaX4 (x 5 * x 5) 2 (x 1 * x 1) 2 (x 0 * x 0) 2) * (x 5 * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹ ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.mpr hden)
            simpa [vec6, restDihPerm] using lt_of_le_of_lt this (by norm_num : (0 : ℝ) < 1)
        · intro h0 h1; fin_cases k
          · have hdx := (hdx_neg x hx).1
            have hden : 0 ≤ ((1 / 2 : ℝ) * Real.sqrt 8) * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))) := by positivity
            have : 0 ≤ -(deltaX4 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) * (((1 / 2 : ℝ) * Real.sqrt 8) * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹ :=
              mul_nonneg (by linarith) (inv_nonneg.mpr hden)
            simpa [vec6, restDihPerm] using lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) this
          · have hdx := (hdx_neg x hx).2.1
            have hden : 0 ≤ ((1 / 2 : ℝ) * Real.sqrt 8) * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))) := by positivity
            have : 0 ≤ -(deltaX4 2 2 2 (x 1 * x 1) (x 5 * x 5) (x 0 * x 0)) * (((1 / 2 : ℝ) * Real.sqrt 8) * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹ :=
              mul_nonneg (by linarith) (inv_nonneg.mpr hden)
            simpa [vec6, restDihPerm] using lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) this
          · have hdx := (hdx_neg x hx).2.2
            have hden : 0 ≤ ((1 / 2 : ℝ) * Real.sqrt 8) * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))) := by positivity
            have : 0 ≤ -(deltaX4 2 2 2 (x 5 * x 5) (x 0 * x 0) (x 1 * x 1)) * (((1 / 2 : ℝ) * Real.sqrt 8) * (2 * Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))))⁻¹ :=
              mul_nonneg (by linarith) (inv_nonneg.mpr hden)
            simpa [vec6, restDihPerm] using lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) this
          · dsimp only [vec6, Fin.isValue] at hk h0 h1; simp only [Bool.false_eq_true, ↓reduceIte] at hk; rcases hk with h | h <;> [exact absurd h h0; exact absurd h h1]
          · dsimp only [vec6, Fin.isValue] at hk h0 h1; simp only [Bool.false_eq_true, ↓reduceIte] at hk; rcases hk with h | h <;> [exact absurd h h0; exact absurd h h1]
          · dsimp only [vec6, Fin.isValue] at hk h0 h1; simp only [Bool.false_eq_true, ↓reduceIte] at hk; rcases hk with h | h <;> [exact absurd h h0; exact absurd h h1]
      by_cases hcn : (cC.n != 0) = true
      · simp only [hcn, ↓reduceIte]
        dsimp only [Bind.bind, Pure.pure, Monad.toBind, Monad.toApplicative, Applicative.toPure]
        have sc := step_dRat okg3f cC
        have sfin := step_dAdd sc.1 (hg3f.ext sc.2.1) sc.2.2.2
        refine ⟨_, ⟨sfin.1, sc.2.1.trans sfin.2.1, sfin.2.2.1, sfin.2.2.2⟩, fun x hx => ?_⟩
        rw [qrToQ_mkQR 3 1 (by omega), qrToQ_mkQR 1 12 (by omega), qrToQ_mkQR 1 2 (by omega)]
        rw [hmode_g3f 0 x hx, hmode_g3f 1 x hx, hmode_g3f 2 x hx, hmode_g3f 3 x hx, hmode_g3f 4 x hx, hmode_g3f 5 x hx]
        unfold gamma3fTotal
        cases lm1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring)
      · simp only [Bool.not_eq_true] at hcn
        have hc0 : cC.n = 0 := by simpa using hcn
        have hcq0 : (qrToQ cC : ℝ) = 0 := by
          simp [qrToQ_def, hc0]
        simp only [hcn, Bool.false_eq_true, ↓reduceIte]
        dsimp only [Pure.pure, Applicative.toPure, Monad.toApplicative]
        refine ⟨_, ⟨okg3f, DagExt.refl dg3f, htopg3f, hg3f⟩, fun x hx => ?_⟩
        rw [qrToQ_mkQR 3 1 (by omega), qrToQ_mkQR 1 12 (by omega), qrToQ_mkQR 1 2 (by omega), hcq0]
        rw [hmode_g3f 0 x hx, hmode_g3f 1 x hx, hmode_g3f 2 x hx, hmode_g3f 3 x hx, hmode_g3f 4 x hx, hmode_g3f 5 x hx]
        unfold gamma3fTotal
        cases lm1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring)
    cases hlm1 : lm1
    · simp only [hlm1, Bool.false_eq_true, ↓reduceIte] at htail ⊢
      refine dag_ex_step (step_dAdd oklY6 hlY2 hlY6) fun dLm lmSum okLm eLm hlmSum => ?_
      exact htail dLm lmSum okLm eLm hlmSum
    · simp only [hlm1, ↓reduceIte] at htail ⊢
      refine dag_ex_step (mkLm 0 n3 oklY6 (hp.hy 0) hn3) fun dlY1 lY1 oklY1 elY1 hlY1 => ?_
      have hlY2 := hlY2.ext elY1; have hlY6 := hlY6.ext elY1
      refine dag_ex_step (step_dAdd oklY1 hlY2 hlY6) fun ds26 s26 oks26 es26 hs26 => ?_
      have hlY1 := hlY1.ext es26
      refine dag_ex_step (step_dAdd oks26 hlY1 hs26) fun dLm lmSum okLm eLm hlmSum => ?_
      exact htail dLm lmSum okLm (elY1.trans (es26.trans eLm)) hlmSum
  refine ⟨fun tags sqrts nd hnd => ?_, fun tags sqrts hne => ?_⟩
  · unfold mkGamma3fAdapter at hnd
    split at hnd
    · exact (hbuild tags sqrts ‹_›).1 nd hnd
    · simp at hnd
  · unfold mkGamma3fAdapter at hne ⊢
    by_cases hsig : sigModeOK (vec6 true true true false false false) tags = true
    · simp only [hsig, ↓reduceIte]; exact (hbuild tags sqrts hsig).2
    · simp only [hsig, Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne


end Kepler.Nli.Masters
