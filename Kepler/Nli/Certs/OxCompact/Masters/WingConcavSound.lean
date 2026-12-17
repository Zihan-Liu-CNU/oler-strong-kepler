/-
Kepler.Nli.OxCompact.Masters.WingConcavSound — Soundness of 0-`atan`, 0-`sqrt` Euclidean Schläfli
Wing Concavity & Universal `6D → 7 Canonical V4 Wing Corners` Collapse Theorems.

Proves:
1. Exact second derivative `oxDeriv2_hasDerivAt_y2`:
   `d/dy₂ (oxDerivTarget .d2 cfg x / sqrt(Delta)) = -oxD2WingTarget cfg x / sqrt(Delta)`.
2. Pure algebraic affine & scale-invariance theorems:
   - `oxD2WingTarget_pos_of_endpoints`: convex combination in `cB` preserves `0 < oxD2WingTarget`
   - `oxD2WingTarget_scale_half`: `Q ↔ H` exact `1/2`-scaling merges `Q_L ∪ H_LL` & `Q_H ∪ H_HL`!
3. Symbolic DAG soundness `mkOxD2WingNodes_eval`, `mkOxD2WingNodes_vocab`, and one-shot
   `oxD2Wing_pos_of_compact` for all 11 `d2` wing-concavity certificates.
4. Universal `6D → 7 Canonical V4 Wing Corners` reduction theorems:
   - `ox_wing_collapse_7corners`: pure concavity on `[2, wHi]^4` (covers 176/184 NL slices!)
   - `ox_wing_collapse_2piece_7corners`: 2-piece (`d1 > 0` on `[2, cut]` + `d2 < 0` on `[cut, wHi]`)
     for the remaining 8 `H_pos` slices!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Certs.OxCompact.Masters.WingConcavCore
public import Kepler.Nli.Certs.OxCompact.Masters.Bern2DSound
public import Kepler.Nli.Engines.OxCompact.Y4Mono

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open Kepler.Text
open Kepler.Nli.Engines.OxCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

/-! ## 1. Real target `-sqrt(Delta) * ∂²(g*γ4 + B*dihY)/∂y₂²` & algebraic properties -/

noncomputable def oxD2WingTarget (cfg : OxDebtCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  let dc1 : ℝ := gchi1R * (-gR)
  let Ua := upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  let Ub := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  let c0 := oxDerivCoef cfg 0 x; let c1 := oxDerivCoef cfg 1 x; let c2 := oxDerivCoef cfg 2 x
  let c3 := oxDerivCoef cfg 3 x; let c4 := oxDerivCoef cfg 4 x; let c5 := oxDerivCoef cfg 5 x
  let cd0 := c0 * x 1 - c1 * x 0; let cd2 := c2 * x 1 - c1 * x 2
  let cd3 := c3 * x 1 - c1 * x 3; let cd5 := c5 * x 1 - c1 * x 5
  let termA := (cd0 * x 0 * dXPartY 2 x + cd5 * x 5 * dXPartY 3 x) * Ua⁻¹
  let termB := (cd2 * x 2 * dXPartY 0 x + cd3 * x 3 * dXPartY 5 x) * Ub⁻¹
  let ddX0 := (x 1 * 2) * (x 3 * x 3 + x 4 * x 4 - x 5 * x 5)
  let ddX1 := (x 1 * (x 4 * x 4)) * (-4)
  let ddX2 := (x 1 * 2) * (x 5 * x 5 + x 4 * x 4 - x 3 * x 3)
  let ddX3 := (x 1 * 2) * (x 0 * x 0 + x 4 * x 4 - x 2 * x 2)
  let ddX5 := (x 1 * 2) * (x 2 * x 2 + x 4 * x 4 - x 0 * x 0)
  let dUa := (x 1 * 4) * (x 0 * x 0 + x 5 * x 5 - x 1 * x 1)
  let dUb := (x 1 * 4) * (x 2 * x 2 + x 3 * x 3 - x 1 * x 1)
  let dcd4 := c4 - x 4 * dc1; let dcd0 := c0 - x 0 * dc1; let dcd5 := c5 - x 5 * dc1
  let dcd2 := c2 - x 2 * dc1; let dcd3 := c3 - x 3 * dc1
  let d_opp := dcd4 * x 4
  let dnA := (dcd0 * x 0 * dXPartY 2 x + cd0 * x 0 * ddX2) + (dcd5 * x 5 * dXPartY 3 x + cd5 * x 5 * ddX3)
  let dnB := (dcd2 * x 2 * dXPartY 0 x + cd2 * x 2 * ddX0) + (dcd3 * x 3 * dXPartY 5 x + cd3 * x 3 * ddX5)
  let d_termA := (dnA - termA * dUa) * Ua⁻¹
  let d_termB := (dnB - termB * dUb) * Ub⁻¹
  let d_alg1 := (dXPartY 1 x + x 1 * ddX1) * (gR / 12) + ((d_opp - d_termA) - d_termB) * 2
  let part1 := d_alg1 - oxDerivAlg2 cfg x * ((x 1 * dXPartY 1 x) * (deltaXY x)⁻¹)
  let qA := (x 0 * x 0 * dXPartY 2 x + x 5 * x 5 * dXPartY 3 x) * Ua⁻¹
  let qB := (x 2 * x 2 * dXPartY 0 x + x 3 * x 3 * dXPartY 5 x) * Ub⁻¹
  let part2 := (dc1 * (-2)) * ((x 4 * x 4 - qA) - qB)
  0 - (part1 + part2)

/-- `oxD2WingTarget` depends ONLY on `(gHalf, lmMask, cB)` (independent of `hasBump, cA, cBb, cC`). -/
theorem oxD2WingTarget_congr {cfg1 cfg2 : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg : cfg1.gHalf = cfg2.gHalf) (hlm : cfg1.lmMask = cfg2.lmMask)
    (hB : (qrVal cfg1.cB : ℝ) = (qrVal cfg2.cB : ℝ)) :
    oxD2WingTarget cfg1 x = oxD2WingTarget cfg2 x := by
  have hc : ∀ k : Fin 6, oxDerivCoef cfg1 k x = oxDerivCoef cfg2 k x := by
    intro k; unfold oxDerivCoef; simp [hg, hlm, hB]
  unfold oxD2WingTarget oxDerivAlg2
  simp only [hg, hc]

/-- **Affine convex combination in `cB`**: certifying `cB_lo, cB_hi` covers EVERY `cB ∈ [cB_lo, cB_hi]`. -/
theorem oxD2WingTarget_convex_B {cfgLo cfgHi cfg : OxDebtCfg} {x : Fin 6 → ℝ} {t : ℝ}
    (hg1 : cfgLo.gHalf = cfg.gHalf) (hg2 : cfgHi.gHalf = cfg.gHalf)
    (hlm1 : cfgLo.lmMask = cfg.lmMask) (hlm2 : cfgHi.lmMask = cfg.lmMask)
    (hB : (qrVal cfg.cB : ℝ) = (1 - t) * (qrVal cfgLo.cB : ℝ) + t * (qrVal cfgHi.cB : ℝ)) :
    oxD2WingTarget cfg x = (1 - t) * oxD2WingTarget cfgLo x + t * oxD2WingTarget cfgHi x := by
  have hc_other : ∀ k : Fin 6, k ≠ 0 →
      oxDerivCoef cfgLo k x = oxDerivCoef cfg k x ∧ oxDerivCoef cfgHi k x = oxDerivCoef cfg k x := by
    intro k hk; unfold oxDerivCoef; simp [hg1, hg2, hlm1, hlm2, hk]
  have hc0 : oxDerivCoef cfg 0 x = (1 - t) * oxDerivCoef cfgLo 0 x + t * oxDerivCoef cfgHi 0 x := by
    unfold oxDerivCoef; simp only [hg1, hg2, hlm1, hlm2, ↓reduceIte]; rw [hB]; ring
  unfold oxD2WingTarget oxDerivAlg2
  rw [hg1, hg2,
      (hc_other 1 (by decide)).1, (hc_other 1 (by decide)).2,
      (hc_other 2 (by decide)).1, (hc_other 2 (by decide)).2,
      (hc_other 3 (by decide)).1, (hc_other 3 (by decide)).2,
      (hc_other 4 (by decide)).1, (hc_other 4 (by decide)).2,
      (hc_other 5 (by decide)).1, (hc_other 5 (by decide)).2, hc0]
  ring

theorem oxD2WingTarget_pos_of_endpoints {cfgLo cfgHi cfg : OxDebtCfg} {x : Fin 6 → ℝ}
    (hg1 : cfgLo.gHalf = cfg.gHalf) (hg2 : cfgHi.gHalf = cfg.gHalf)
    (hlm1 : cfgLo.lmMask = cfg.lmMask) (hlm2 : cfgHi.lmMask = cfg.lmMask)
    (hlo : (qrVal cfgLo.cB : ℝ) ≤ (qrVal cfg.cB : ℝ))
    (hhi : (qrVal cfg.cB : ℝ) ≤ (qrVal cfgHi.cB : ℝ))
    (hposLo : 0 < oxD2WingTarget cfgLo x) (hposHi : 0 < oxD2WingTarget cfgHi x) :
    0 < oxD2WingTarget cfg x := by
  rcases eq_or_lt_of_le (le_trans hlo hhi) with heq | hlt
  · rw [oxD2WingTarget_congr hg1.symm hlm1.symm (by linarith)]; exact hposLo
  · set t : ℝ := ((qrVal cfg.cB : ℝ) - (qrVal cfgLo.cB : ℝ)) / ((qrVal cfgHi.cB : ℝ) - (qrVal cfgLo.cB : ℝ))
    have hden : 0 < (qrVal cfgHi.cB : ℝ) - (qrVal cfgLo.cB : ℝ) := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hB : (qrVal cfg.cB : ℝ) = (1 - t) * (qrVal cfgLo.cB : ℝ) + t * (qrVal cfgHi.cB : ℝ) := by
      dsimp only [t]; have hne := ne_of_gt hden; field_simp [hne]; ring
    rw [oxD2WingTarget_convex_B hg1 hg2 hlm1 hlm2 hB]
    have h1t : 0 ≤ 1 - t := by linarith
    rcases eq_or_lt_of_le ht0 with ht0' | ht0'
    · rw [← ht0']; linarith
    · have h1 : 0 ≤ (1 - t) * oxD2WingTarget cfgLo x := mul_nonneg h1t (le_of_lt hposLo)
      have h2 : 0 < t * oxD2WingTarget cfgHi x := mul_pos ht0' hposHi
      linarith

/-- **Exact `Q ↔ H` scale invariance**: `∂²((1/2)*γ4 + B*dih)/∂y₂² = (1/2) * ∂²(γ4 + (2B)*dih)/∂y₂²`! -/
theorem oxD2WingTarget_scale_half {cfgQ cfgH : OxDebtCfg} {x : Fin 6 → ℝ}
    (hQ : cfgQ.gHalf = false) (hH : cfgH.gHalf = true)
    (hlm : cfgQ.lmMask = cfgH.lmMask)
    (hB : (qrVal cfgQ.cB : ℝ) = 2 * (qrVal cfgH.cB : ℝ)) :
    oxD2WingTarget cfgH x = (1 / 2 : ℝ) * oxD2WingTarget cfgQ x := by
  have hc : ∀ k : Fin 6, oxDerivCoef cfgH k x = (1 / 2 : ℝ) * oxDerivCoef cfgQ k x := by
    intro k; unfold oxDerivCoef; rw [hQ, hH, hlm, hB]
    cases cfgH.lmMask k <;> by_cases hk : k = 0 <;> simp [hk] <;> ring
  unfold oxD2WingTarget oxDerivAlg2
  rw [hQ, hH, hc 0, hc 1, hc 2, hc 3, hc 4, hc 5]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-! ## 2. Analytic second derivative `oxDeriv2_hasDerivAt_y2` -/

private theorem hasDerivAt_sq_mul (a : ℝ) : HasDerivAt (fun t : ℝ => t * t) (2 * a) a := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * a ^ 1) a := by
    simpa using hasDerivAt_pow 2 a
  exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t : ℝ => show t * t = t ^ 2 by ring))).congr_deriv (by ring)

private theorem poly_deriv_y2_dX0 (x : Fin 6 → ℝ) :
    HasDerivAt (fun t => dXPartY 0 (Function.update x 1 t))
      ((x 1 * 2) * (x 3 * x 3 + x 4 * x 4 - x 5 * x 5)) (x 1) := by
  have heq : (fun t => dXPartY 0 (Function.update x 1 t)) =
      fun t => (x 3 * x 3 + x 4 * x 4 - x 5 * x 5) * (t * t) + dXPartY 0 (Function.update x 1 0) := by
    funext t; unfold dXPartY g4dDX1; simp [Function.update]; ring
  rw [heq]
  exact (((hasDerivAt_sq_mul (x 1)).const_mul (x 3 * x 3 + x 4 * x 4 - x 5 * x 5)).add_const _).congr_deriv (by ring)

private theorem poly_deriv_y2_dX1 (x : Fin 6 → ℝ) :
    HasDerivAt (fun t => dXPartY 1 (Function.update x 1 t))
      ((x 1 * (x 4 * x 4)) * (-4)) (x 1) := by
  have heq : (fun t => dXPartY 1 (Function.update x 1 t)) =
      fun t => (-2 * (x 4 * x 4)) * (t * t) + dXPartY 1 (Function.update x 1 0) := by
    funext t; unfold dXPartY g4dDX2; simp [Function.update]; ring
  rw [heq]
  exact (((hasDerivAt_sq_mul (x 1)).const_mul (-2 * (x 4 * x 4))).add_const _).congr_deriv (by ring)

private theorem poly_deriv_y2_dX2 (x : Fin 6 → ℝ) :
    HasDerivAt (fun t => dXPartY 2 (Function.update x 1 t))
      ((x 1 * 2) * (x 5 * x 5 + x 4 * x 4 - x 3 * x 3)) (x 1) := by
  have heq : (fun t => dXPartY 2 (Function.update x 1 t)) =
      fun t => (x 5 * x 5 + x 4 * x 4 - x 3 * x 3) * (t * t) + dXPartY 2 (Function.update x 1 0) := by
    funext t; unfold dXPartY g4dDX3; simp [Function.update]; ring
  rw [heq]
  exact (((hasDerivAt_sq_mul (x 1)).const_mul (x 5 * x 5 + x 4 * x 4 - x 3 * x 3)).add_const _).congr_deriv (by ring)

private theorem poly_deriv_y2_dX3 (x : Fin 6 → ℝ) :
    HasDerivAt (fun t => dXPartY 3 (Function.update x 1 t))
      ((x 1 * 2) * (x 0 * x 0 + x 4 * x 4 - x 2 * x 2)) (x 1) := by
  have heq : (fun t => dXPartY 3 (Function.update x 1 t)) =
      fun t => (x 0 * x 0 + x 4 * x 4 - x 2 * x 2) * (t * t) + dXPartY 3 (Function.update x 1 0) := by
    funext t; unfold dXPartY deltaX4; simp [Function.update]; ring
  rw [heq]
  exact (((hasDerivAt_sq_mul (x 1)).const_mul (x 0 * x 0 + x 4 * x 4 - x 2 * x 2)).add_const _).congr_deriv (by ring)

private theorem poly_deriv_y2_dX5 (x : Fin 6 → ℝ) :
    HasDerivAt (fun t => dXPartY 5 (Function.update x 1 t))
      ((x 1 * 2) * (x 2 * x 2 + x 4 * x 4 - x 0 * x 0)) (x 1) := by
  have heq : (fun t => dXPartY 5 (Function.update x 1 t)) =
      fun t => (x 2 * x 2 + x 4 * x 4 - x 0 * x 0) * (t * t) + dXPartY 5 (Function.update x 1 0) := by
    funext t; unfold dXPartY g4dDX6; simp [Function.update]; ring
  rw [heq]
  exact (((hasDerivAt_sq_mul (x 1)).const_mul (x 2 * x 2 + x 4 * x 4 - x 0 * x 0)).add_const _).congr_deriv (by ring)

private theorem poly_deriv_y2_ups (a b y : ℝ) :
    HasDerivAt (fun t : ℝ => upsX (t * t) (a * a) (b * b))
      ((y * 4) * (a * a + b * b - y * y)) y := by
  have heq : (fun t : ℝ => upsX (t * t) (a * a) (b * b)) =
      fun t => -(t * t) * (t * t) + (2 * (a * a + b * b)) * (t * t)
        - (a * a - b * b) * (a * a - b * b) := by
    funext t; unfold upsX; ring
  rw [heq]
  have hsq := hasDerivAt_sq_mul y
  have h4 := (hsq.neg.mul hsq).add (hsq.const_mul (2 * (a * a + b * b)))
  exact (h4.sub_const _).congr_deriv (by dsimp only [Pi.neg_apply]; ring)

private theorem poly_deriv_y2_delta (x : Fin 6 → ℝ) :
    HasDerivAt (fun t => deltaXY (Function.update x 1 t)) (2 * x 1 * dXPartY 1 x) (x 1) := by
  have heq : (fun t => deltaXY (Function.update x 1 t)) =
      fun t => (-(x 4 * x 4)) * ((t * t) * (t * t))
        + (dXPartY 1 x + 2 * (x 4 * x 4) * (x 1 * x 1)) * (t * t)
        + (deltaXY x - dXPartY 1 x * (x 1 * x 1) - (x 4 * x 4) * (x 1 * x 1) * (x 1 * x 1)) := by
    funext t; unfold deltaXY dXPartY deltaX g4dDX2; simp [Function.update]; ring
  rw [heq]
  have hsq := hasDerivAt_sq_mul (x 1)
  have h1 := ((hsq.mul hsq).const_mul (-(x 4 * x 4))).add
    (hsq.const_mul (dXPartY 1 x + 2 * (x 4 * x 4) * (x 1 * x 1)))
  exact (h1.add_const _).congr_deriv (by ring)

private theorem sqrt_4_sq_mul {a d : ℝ} (ha : 0 < a) :
    Real.sqrt (4 * (a * a) * d) = 2 * a * Real.sqrt d := by
  have h4 : (4 : ℝ) * (a * a) = (2 * a) * (2 * a) := by ring
  rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]

/-- **EXACT SECOND DERIVATIVE THEOREM** (`0`-`atan`, `0`-`sqrt` Euclidean Schläfli!):
For `lmMask 1 = true`, differentiating `oxDerivTarget .d2 cfg / sqrt(Delta)` w.r.t. `y2` (`j = 1`)
yields `-oxD2WingTarget cfg x / sqrt(Delta)`. -/
theorem oxDeriv2_hasDerivAt_y2 (cfg : OxDebtCfg) (x : Fin 6 → ℝ)
    (hmask1 : cfg.lmMask 1 = true)
    (hpos : ∀ i : Fin 6, 0 < x i) (hd : 0 < deltaXY x)
    (hUa : 0 < upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))
    (hUb : 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) :
    HasDerivAt (fun t => oxDerivTarget .d2 cfg (Function.update x 1 t) /
        Real.sqrt (deltaXY (Function.update x 1 t)))
      (-oxD2WingTarget cfg x / Real.sqrt (deltaXY x)) (x 1) := by
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  set dc1 : ℝ := gchi1R * (-gR)
  have hcontD : ContinuousAt (fun t => deltaXY (Function.update x 1 t)) (x 1) :=
    (poly_deriv_y2_delta x).continuousAt
  have hD_nhds : ∀ᶠ t in nhds (x 1), 0 < deltaXY (Function.update x 1 t) :=
    hcontD.eventually (lt_mem_nhds (by simpa [Function.update_eq_self] using hd))
  have hfeq : (fun t => oxDerivTarget .d2 cfg (Function.update x 1 t) /
      Real.sqrt (deltaXY (Function.update x 1 t))) =ᶠ[nhds (x 1)]
      fun t => oxDerivAlg2 cfg (Function.update x 1 t) / Real.sqrt (deltaXY (Function.update x 1 t))
        + (qrVal cfg.cBb : ℝ) - (gchi1R * gR) * dihY t (x 2) (x 0) (x 4) (x 5) (x 3) := by
    filter_upwards [hD_nhds] with t ht
    unfold oxDerivTarget dihYPerm
    have hsne : Real.sqrt (deltaXY (Function.update x 1 t)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
    simp only [Function.update,
      show (0 : Fin 6) ≠ 1 by decide, show (2 : Fin 6) ≠ 1 by decide,
      show (3 : Fin 6) ≠ 1 by decide, show (4 : Fin 6) ≠ 1 by decide,
      show (5 : Fin 6) ≠ 1 by decide, ↓reduceDIte]
    field_simp [hsne]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hfeq
  have hc_const : ∀ (k : Fin 6), k ≠ 1 → ∀ t : ℝ,
      oxDerivCoef cfg k (Function.update x 1 t) = oxDerivCoef cfg k x := by
    intro k hk t; unfold oxDerivCoef; simp [Function.update_of_ne hk]
  have hc1_fun : (fun t => oxDerivCoef cfg 1 (Function.update x 1 t)) =
      fun t => (gchi0R + t * gchi1R) * (-gR) := by
    funext t; unfold oxDerivCoef
    simp [hmask1, Function.update_self, show (1 : Fin 6) ≠ 0 by decide, gR]
  have hdc1 : HasDerivAt (fun t => oxDerivCoef cfg 1 (Function.update x 1 t)) dc1 (x 1) := by
    rw [hc1_fun]
    exact (((hasDerivAt_id (x 1)).mul_const gchi1R).const_add gchi0R |>.mul_const (-gR)).congr_deriv (by ring)
  have hcd : ∀ (k : Fin 6) (hk : k ≠ 1),
      HasDerivAt (fun t => oxDerivCoef cfg k (Function.update x 1 t) * t -
          oxDerivCoef cfg 1 (Function.update x 1 t) * x k)
        (oxDerivCoef cfg k x - x k * dc1) (x 1) := by
    intro k hk
    have hfun : (fun t => oxDerivCoef cfg k (Function.update x 1 t) * t -
        oxDerivCoef cfg 1 (Function.update x 1 t) * x k) =
        fun t => oxDerivCoef cfg k x * t - oxDerivCoef cfg 1 (Function.update x 1 t) * x k := by
      funext t; rw [hc_const k hk t]
    rw [hfun]
    exact (((hasDerivAt_id (x 1)).const_mul (oxDerivCoef cfg k x)).sub
      (hdc1.mul_const (x k))).congr_deriv (by ring)
  have hUa_d := poly_deriv_y2_ups (x 0) (x 5) (x 1)
  have hUb_d := poly_deriv_y2_ups (x 2) (x 3) (x 1)
  have hUa_ne : upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) ≠ 0 := ne_of_gt hUa
  have hUb_ne : upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) ≠ 0 := ne_of_gt hUb
  have hinvUa := hUa_d.inv hUa_ne
  have hinvUb := hUb_d.inv hUb_ne
  have halg2_eq : (fun t => oxDerivAlg2 cfg (Function.update x 1 t)) =
      fun t =>
        (t * dXPartY 1 (Function.update x 1 t)) * (gR / 12) +
        (((oxDerivCoef cfg 4 (Function.update x 1 t) * t - oxDerivCoef cfg 1 (Function.update x 1 t) * x 4) * x 4
          - ((oxDerivCoef cfg 0 (Function.update x 1 t) * t - oxDerivCoef cfg 1 (Function.update x 1 t) * x 0) * x 0 * dXPartY 2 (Function.update x 1 t)
             + (oxDerivCoef cfg 5 (Function.update x 1 t) * t - oxDerivCoef cfg 1 (Function.update x 1 t) * x 5) * x 5 * dXPartY 3 (Function.update x 1 t)) *
              (upsX (t * t) (x 0 * x 0) (x 5 * x 5))⁻¹)
          - ((oxDerivCoef cfg 2 (Function.update x 1 t) * t - oxDerivCoef cfg 1 (Function.update x 1 t) * x 2) * x 2 * dXPartY 0 (Function.update x 1 t)
             + (oxDerivCoef cfg 3 (Function.update x 1 t) * t - oxDerivCoef cfg 1 (Function.update x 1 t) * x 3) * x 3 * dXPartY 5 (Function.update x 1 t)) *
              (upsX (t * t) (x 2 * x 2) (x 3 * x 3))⁻¹) * 2 := by
    funext t; unfold oxDerivAlg2
    simp only [Function.update,
      show (0 : Fin 6) ≠ 1 by decide, show (2 : Fin 6) ≠ 1 by decide,
      show (3 : Fin 6) ≠ 1 by decide, show (4 : Fin 6) ≠ 1 by decide,
      show (5 : Fin 6) ≠ 1 by decide, ↓reduceDIte, gR]
  have hd_vol := (((hasDerivAt_id (x 1)).mul (poly_deriv_y2_dX1 x)).mul_const (gR / 12))
  have hd_opp := (hcd 4 (by decide)).mul_const (x 4)
  have hd_nA := (((hcd 0 (by decide)).mul_const (x 0)).mul (poly_deriv_y2_dX2 x)).add
                (((hcd 5 (by decide)).mul_const (x 5)).mul (poly_deriv_y2_dX3 x))
  have hd_nB := (((hcd 2 (by decide)).mul_const (x 2)).mul (poly_deriv_y2_dX0 x)).add
                (((hcd 3 (by decide)).mul_const (x 3)).mul (poly_deriv_y2_dX5 x))
  have hd_tA := hd_nA.mul hinvUa
  have hd_tB := hd_nB.mul hinvUb
  have hd_alg2' := hd_vol.add (((hd_opp.sub hd_tA).sub hd_tB).mul_const 2)
  have hd_alg2 := hd_alg2'.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun halg2_eq))
  have hD_ne : deltaXY x ≠ 0 := ne_of_gt hd
  have hsD_ne : Real.sqrt (deltaXY x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have hd_sD : HasDerivAt (fun t => Real.sqrt (deltaXY (Function.update x 1 t)))
      (2 * x 1 * dXPartY 1 x / (2 * Real.sqrt (deltaXY x))) (x 1) := by
    simpa [Function.update_eq_self] using (poly_deriv_y2_delta x).sqrt (by simpa [Function.update_eq_self] using hD_ne)
  have hd_quot := hd_alg2.div hd_sD (by simpa [Function.update_eq_self] using hsD_ne)
  have hd_dih := (dihY_hasDerivAt_y1 (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) (hpos 1)
    (by rw [g4d_deltaY_p231564]; exact hd)).const_mul (gchi1R * gR)
  have htot := (hd_quot.add_const (qrVal cfg.cBb : ℝ)).sub hd_dih
  refine htot.congr_deriv ?_
  simp only [Function.update_eq_self]
  unfold g4dDDihY1 g4dDihX1
  rw [g4d_deltaX_p231564, sqrt_4_sq_mul (hpos 1)]
  have hdx1_d4 : deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = dXPartY 4 x :=
    dXPartY_eq_dX4_4 x
  have hdx1_d1 : g4dDX1 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = dXPartY 1 x := by
    simp only [dXPartY]; unfold g4dDX1 g4dDX2; ring
  have hu0 : upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) = upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) := rfl
  have huA : upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) = upsX (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) := by unfold upsX; ring
  have huB : upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) = upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) := rfl
  have hschlafli2 :
      dXPartY 4 x * deltaXY x + x 1 * x 1 * dXPartY 4 x * dXPartY 1 x -
        2 * (x 1 * x 1) * deltaXY x * (-2 * (x 1 * x 1) + x 2 * x 2 + x 0 * x 0 - 2 * (x 4 * x 4) + x 5 * x 5 + x 3 * x 3) =
      -((x 4 * x 4) * (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) * upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
        - (x 0 * x 0 * dXPartY 2 x + x 5 * x 5 * dXPartY 3 x) * upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
        - (x 2 * x 2 * dXPartY 0 x + x 3 * x 3 * dXPartY 5 x) * upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)) := by
    simp only [dXPartY]; unfold deltaXY upsX deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6; ring
  have hsqD2 : Real.sqrt (deltaXY x) ^ 2 = deltaXY x := Real.sq_sqrt (le_of_lt hd)
  have hy1_ne : x 1 ≠ 0 := ne_of_gt (hpos 1)
  simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, id_eq, Function.update_eq_self]
  rw [hdx1_d4, hdx1_d1]
  have hD_eq : deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = deltaXY x := rfl
  rw [hD_eq, hschlafli2]
  unfold oxD2WingTarget oxDerivAlg2
  dsimp only [gR, dc1]
  generalize upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) = Ua at hUa_ne ⊢
  generalize upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) = Ub at hUb_ne ⊢
  generalize deltaXY x = D at hD_ne hsD_ne hsqD2 ⊢
  field_simp [hsD_ne, hD_ne, hUa_ne, hUb_ne, hy1_ne]
  rw [hsqD2]
  ring

/-! ## 3. Elementary 1D Concavity & 2-Piece Wing Endpoint Reduction -/

/-- If `f` has derivative `f'` on `[a, b]` and `f'` has nonpositive derivative on `[a, b]`,
then `min (f a) (f b) ≤ f x` for all `x ∈ [a, b]` (15-line elementary proof via MVT!). -/
theorem min_le_of_second_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc a b, ∃ d : ℝ, HasDerivAt f' d t ∧ d ≤ 0) :
    ∀ x ∈ Set.Icc a b, min (f a) (f b) ≤ f x := by
  have hanti : AntitoneOn f' (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · intro t ht; obtain ⟨d, hd, _⟩ := hf' t ht; exact hd.continuousAt.continuousWithinAt
    · intro t ht; obtain ⟨d, hd, _⟩ := hf' t (interior_subset ht); exact hd.differentiableAt.differentiableWithinAt
    · intro t ht; obtain ⟨d, hd, hd0⟩ := hf' t (interior_subset ht); rw [hd.deriv]; exact hd0
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact min_le_left _ _
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · exact min_le_right _ _
  have hmvt1 : ∃ c₁ ∈ Set.Ioo a x, deriv f c₁ = (f x - f a) / (x - a) :=
    exists_deriv_eq_slope f hax
      (fun t ht => (hf t ⟨ht.1, le_trans ht.2 hx.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => (hf t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hx.2⟩).differentiableAt.differentiableWithinAt)
  have hmvt2 : ∃ c₂ ∈ Set.Ioo x b, deriv f c₂ = (f b - f x) / (b - x) :=
    exists_deriv_eq_slope f hxb
      (fun t ht => (hf t ⟨le_trans hx.1 ht.1, ht.2⟩).continuousAt.continuousWithinAt)
      (fun t ht => (hf t ⟨le_trans hx.1 (le_of_lt ht.1), le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt)
  obtain ⟨c₁, hc1, hslope1⟩ := hmvt1
  obtain ⟨c₂, hc2, hslope2⟩ := hmvt2
  have hc1_mem : c₁ ∈ Set.Icc a b := ⟨le_of_lt hc1.1, le_trans (le_of_lt hc1.2) hx.2⟩
  have hc2_mem : c₂ ∈ Set.Icc a b := ⟨le_trans hx.1 (le_of_lt hc2.1), le_of_lt hc2.2⟩
  have hd1 : f' c₁ = (f x - f a) / (x - a) := by rw [← (hf c₁ hc1_mem).deriv, hslope1]
  have hd2 : f' c₂ = (f b - f x) / (b - x) := by rw [← (hf c₂ hc2_mem).deriv, hslope2]
  have hle : f' c₂ ≤ f' c₁ := hanti hc1_mem hc2_mem (le_of_lt (lt_trans hc1.2 hc2.1))
  rw [hd1, hd2] at hle
  have hxa : 0 < x - a := sub_pos.mpr hax
  have hbx : 0 < b - x := sub_pos.mpr hxb
  rw [div_le_div_iff₀ hbx hxa] at hle
  -- `(f b - f x) * (x - a) ≤ (f x - f a) * (b - x)` ⇒ `min (f a) (f b) ≤ f x`
  by_cases hfab : f a ≤ f b
  · rw [min_eq_left hfab]; nlinarith
  · rw [min_eq_right (le_of_not_ge hfab)]; nlinarith

/-- 2-piece endpoint reduction: `f' ≥ 0` on `(a, c)` and `f'' ≤ 0` on `[c, b]` ⇒
`min (f a) (f b) ≤ f x` for all `x ∈ [a, b]`! (When `c = a`, `(a, c) = ∅` so `hmono` is vacuous!) -/
theorem min_le_of_mono_then_concave {f f' : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hmono : ∀ t ∈ Set.Ioo a c, 0 ≤ f' t)
    (hconc : ∀ t ∈ Set.Icc c b, ∃ d : ℝ, HasDerivAt f' d t ∧ d ≤ 0) :
    ∀ x ∈ Set.Icc a b, min (f a) (f b) ≤ f x := by
  have hm : MonotoneOn f (Set.Icc a c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a c) ?_ ?_ ?_
    · intro t ht; exact (hf t ⟨ht.1, le_trans ht.2 hcb⟩).continuousAt.continuousWithinAt
    · intro t ht; exact (hf t ⟨(interior_subset ht).1, le_trans (interior_subset ht).2 hcb⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hcb⟩).deriv]; exact hmono t ht
  have hfac : f a ≤ f c := hm (Set.left_mem_Icc.mpr hac) (Set.right_mem_Icc.mpr hac) hac
  intro x hx
  by_cases hxc : x ≤ c
  · exact le_trans (min_le_left _ _) (hm (Set.left_mem_Icc.mpr hac) ⟨hx.1, hxc⟩ hx.1)
  · have hcx : c ≤ x := le_of_not_ge hxc
    have hmin_cb := min_le_of_second_deriv_nonpos hcb
      (fun t ht => hf t ⟨le_trans hac ht.1, ht.2⟩) hconc x ⟨hcx, hx.2⟩
    exact le_trans (min_le_min_right (f b) hfac) hmin_cb

/-! ## 4. Symbolic DAG soundness for `mkOxD2WingNodes` (`oxD2Wing_pos_of_compact`) -/

private theorem fold_heronUps_local {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)} (hpre : DerivPreludeInv ns acc)
    (a b c : Fin 6) :
    ∃ (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (heronUpsNodes a.val b.val c.val acc.length) acc =
        some ((fun x => upsX (x a * x a) (x b * x b) (x c * x c)) :: more ++ acc) ∧
      more.length = 9 := by
  unfold heronUpsNodes
  have hlen : 49 ≤ acc.length := hpre.hlen
  have ha : OxI.idxGetG acc a.val = some (fun x => x a) := hpre.hy a
  have hb : OxI.idxGetG acc b.val = some (fun x => x b) := hpre.hy b
  have hc : OxI.idxGetG acc c.val = some (fun x => x c) := hpre.hy c
  let p0 : (Fin 6 → ℝ) → ℝ := fun x => x a + x b
  let p1 : (Fin 6 → ℝ) → ℝ := fun x => p0 x + x c
  let p2 : (Fin 6 → ℝ) → ℝ := fun x => p0 x - x c
  let p3 : (Fin 6 → ℝ) → ℝ := fun x => x a + x c
  let p4 : (Fin 6 → ℝ) → ℝ := fun x => p3 x - x b
  let p5 : (Fin 6 → ℝ) → ℝ := fun x => x b + x c
  let p6 : (Fin 6 → ℝ) → ℝ := fun x => p5 x - x a
  let p7 : (Fin 6 → ℝ) → ℝ := fun x => p1 x * p2 x
  let p8 : (Fin 6 → ℝ) → ℝ := fun x => p4 x * p6 x
  let p9 : (Fin 6 → ℝ) → ℝ := fun x => p7 x * p8 x
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (k : Fin 6), OxI.idxGetG (m ++ acc) k.val = some (fun x => x k) := by
    intro m k; rw [idxGetI_append m acc k.val (by omega)]; exact hpre.hy k
  have stepAt : ∀ (l : List ((Fin 6 → ℝ) → ℝ)) (k : Nat), k < l.length →
      OxI.idxGetG (l ++ acc) (acc.length + k) = OxI.idxGetG l k := by
    intro l k hk; unfold OxI.idxGetG
    have hsub : (l ++ acc).length - 1 - (acc.length + k) = l.length - 1 - k := by simp; omega
    rw [hsub]; clear hsub
    have hnth : ∀ (l : List ((Fin 6 → ℝ) → ℝ)) (m : Nat), m < l.length → OxI.nthOptG (l ++ acc) m = OxI.nthOptG l m := by
      intro l; induction l with
      | nil => intro m hm; simp at hm
      | cons a as ih => intro m hm; cases m with | zero => rfl | succ m' => exact ih m' (by simp at hm; omega)
    exact hnth l (l.length - 1 - k) (by omega)
  have s0 : evalOxFun6I acc (mk2 2 a.val b.val) = some p0 := by simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [ha, hb]
  have s1 : evalOxFun6I ([p0] ++ acc) (mk2 2 acc.length c.val) = some p1 := by
    simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [show acc.length = acc.length + 0 from rfl, stepAt _ 0 (by simp), get_y _ c]; rfl
  have s2 : evalOxFun6I ([p1, p0] ++ acc) (mk2 3 acc.length c.val) = some p2 := by
    simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [show acc.length = acc.length + 0 from rfl, stepAt _ 0 (by simp), get_y _ c]; rfl
  have s3 : evalOxFun6I ([p2, p1, p0] ++ acc) (mk2 2 a.val c.val) = some p3 := by
    simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_y _ a, get_y _ c]
  have s4 : evalOxFun6I ([p3, p2, p1, p0] ++ acc) (mk2 3 (acc.length + 3) b.val) = some p4 := by
    simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepAt _ 3 (by simp), get_y _ b]; rfl
  have s5 : evalOxFun6I ([p4, p3, p2, p1, p0] ++ acc) (mk2 2 b.val c.val) = some p5 := by
    simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get_y _ b, get_y _ c]
  have s6 : evalOxFun6I ([p5, p4, p3, p2, p1, p0] ++ acc) (mk2 3 (acc.length + 5) a.val) = some p6 := by
    simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepAt _ 5 (by simp), get_y _ a]; rfl
  have s7 : evalOxFun6I ([p6, p5, p4, p3, p2, p1, p0] ++ acc) (mk2 4 (acc.length + 1) (acc.length + 2)) = some p7 := by
    simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepAt _ 1 (by simp), stepAt _ 2 (by simp)]; rfl
  have s8 : evalOxFun6I ([p7, p6, p5, p4, p3, p2, p1, p0] ++ acc) (mk2 4 (acc.length + 4) (acc.length + 6)) = some p8 := by
    simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepAt _ 4 (by simp), stepAt _ 6 (by simp)]; rfl
  have s9 : evalOxFun6I ([p8, p7, p6, p5, p4, p3, p2, p1, p0] ++ acc) (mk2 4 (acc.length + 7) (acc.length + 8)) = some p9 := by
    simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepAt _ 7 (by simp), stepAt _ 8 (by simp)]; rfl
  have hp9 : p9 = fun x => upsX (x a * x a) (x b * x b) (x c * x c) := by
    funext x; dsimp only [p9, p8, p7, p6, p5, p4, p3, p2, p1, p0]; exact upsX_sq_heron (x a) (x b) (x c)
  refine ⟨[p8, p7, p6, p5, p4, p3, p2, p1, p0], ?_, rfl⟩
  rw [← hp9]
  exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
    (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9 rfl)))))))))

private theorem fold_derivCoefBlock_local {ns : Bool} {acc : List ((Fin 6 → ℝ) → ℝ)} (hpre : DerivPreludeInv ns acc)
    (cfg : OxDebtCfg) (k : Fin 6) (negGIdx bIdx : Nat)
    (hng_lt : negGIdx < acc.length) (hb_lt : bIdx < acc.length)
    (hng : OxI.idxGetG acc negGIdx = some (fun _ => -(if cfg.gHalf then (1 : ℝ) / 2 else 1)))
    (hb : OxI.idxGetG acc bIdx = some (fun _ => (qrVal cfg.cB : ℝ))) :
    ∃ (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (derivCoefBlock (cfg.lmMask k) (k == 0) k.val negGIdx bIdx acc.length) acc =
        some (more ++ acc) ∧
      more.length = (derivCoefBlock (cfg.lmMask k) (k == 0) k.val negGIdx bIdx acc.length).length ∧
      OxI.idxGetG (more ++ acc) (acc.length + more.length - 1) = some (oxDerivCoef cfg k) := by
  have hlen : 49 ≤ acc.length := hpre.hlen
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  unfold derivCoefBlock
  cases hlm : cfg.lmMask k <;> cases hk0 : (k == 0)
  · have hkn : k ≠ 0 := by intro h; subst h; simp at hk0
    have s0 : evalOxFun6I acc (mk2 4 45 negGIdx) = some (oxDerivCoef cfg k) := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hpre.h4Mm1Pi, hng]
      dsimp only; congr 1; funext x; unfold oxDerivCoef; simp [hlm, hkn, gR]
    refine ⟨[oxDerivCoef cfg k], fold_cons_eq s0 rfl, rfl, ?_⟩
    simpa [List.length_cons] using idxGetI_cons_top (oxDerivCoef cfg k) acc
  · have hke : k = 0 := by simpa using hk0
    let w0 : (Fin 6 → ℝ) → ℝ := fun _ => (4 * mm1 / Real.pi) * (-gR)
    have s0 : evalOxFun6I acc (mk2 4 45 negGIdx) = some w0 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hpre.h4Mm1Pi, hng]
    have s1 : evalOxFun6I (w0 :: acc) (mk2 2 acc.length bIdx) = some (oxDerivCoef cfg k) := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_cons_top, idxGetI_cons_old _ _ bIdx hb_lt, hb]
      dsimp only; congr 1; funext x; unfold oxDerivCoef; rw [hlm]; simp [hke, w0, gR]
    refine ⟨[oxDerivCoef cfg k, w0], fold_cons_eq s0 (fold_cons_eq s1 rfl), rfl, ?_⟩
    simpa [List.length_cons] using idxGetI_cons_top (oxDerivCoef cfg k) (w0 :: acc)
  · have hkn : k ≠ 0 := by intro h; subst h; simp at hk0
    let p0 : (Fin 6 → ℝ) → ℝ := fun x => x k * gchi1R
    let p1 : (Fin 6 → ℝ) → ℝ := fun x => gchi0R + p0 x
    have s0 : evalOxFun6I acc (mk2 4 k.val 47) = some p0 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hpre.hy k, hpre.hGchi1]
    have s1 : evalOxFun6I (p0 :: acc) (mk2 2 46 acc.length) = some p1 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_cons_old _ _ 46 (by omega), hpre.hGchi0, idxGetI_cons_top]
    have s2 : evalOxFun6I (p1 :: p0 :: acc) (mk2 4 (acc.length + 1) negGIdx) = some (oxDerivCoef cfg k) := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [show acc.length + 1 = (p0 :: acc).length by simp, idxGetI_cons_top,
          show p1 :: p0 :: acc = [p1, p0] ++ acc from rfl,
          idxGetI_append [p1, p0] acc negGIdx hng_lt, hng]
      dsimp only; congr 1; funext x; unfold oxDerivCoef; simp [hlm, hkn, p1, p0, gR]
    refine ⟨[oxDerivCoef cfg k, p1, p0], fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl)), rfl, ?_⟩
    simpa [List.length_cons] using idxGetI_cons_top (oxDerivCoef cfg k) (p1 :: p0 :: acc)
  · have hke : k = 0 := by simpa using hk0
    let p0 : (Fin 6 → ℝ) → ℝ := fun x => x k * gchi1R
    let p1 : (Fin 6 → ℝ) → ℝ := fun x => gchi0R + p0 x
    let p2 : (Fin 6 → ℝ) → ℝ := fun x => p1 x * (-gR)
    have s0 : evalOxFun6I acc (mk2 4 k.val 47) = some p0 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hpre.hy k, hpre.hGchi1]
    have s1 : evalOxFun6I (p0 :: acc) (mk2 2 46 acc.length) = some p1 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [idxGetI_cons_old _ _ 46 (by omega), hpre.hGchi0, idxGetI_cons_top]
    have s2 : evalOxFun6I (p1 :: p0 :: acc) (mk2 4 (acc.length + 1) negGIdx) = some p2 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [show acc.length + 1 = (p0 :: acc).length by simp, idxGetI_cons_top,
          show p1 :: p0 :: acc = [p1, p0] ++ acc from rfl,
          idxGetI_append [p1, p0] acc negGIdx hng_lt, hng]
    have s3 : evalOxFun6I (p2 :: p1 :: p0 :: acc) (mk2 2 (acc.length + 2) bIdx) = some (oxDerivCoef cfg k) := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]
      rw [show acc.length + 2 = (p1 :: p0 :: acc).length by simp, idxGetI_cons_top,
          show p2 :: p1 :: p0 :: acc = [p2, p1, p0] ++ acc from rfl,
          idxGetI_append [p2, p1, p0] acc bIdx hb_lt, hb]
      dsimp only; congr 1; funext x; unfold oxDerivCoef; rw [hlm]; simp [hke, p2, p1, p0, gR]
    refine ⟨[oxDerivCoef cfg k, p2, p1, p0], fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 rfl))), rfl, ?_⟩
    simpa [List.length_cons] using idxGetI_cons_top (oxDerivCoef cfg k) (p2 :: p1 :: p0 :: acc)

/-- Helper: evaluate `OxI.idxGetG (l ++ acc) (acc.length + k)` by index into `l` (reversed). -/
private theorem oxI_idxGetG_of_pref {β : Type} (l acc : List β) (k : Nat) (hk : k < l.length) :
    OxI.idxGetG (l ++ acc) (acc.length + k) = OxI.idxGetG l k := by
  unfold OxI.idxGetG
  have hsub : (l ++ acc).length - 1 - (acc.length + k) = l.length - 1 - k := by simp; omega
  rw [hsub]; clear hsub
  have hnth : ∀ (l : List β) (m : Nat), m < l.length → OxI.nthOptG (l ++ acc) m = OxI.nthOptG l m := by
    intro l; induction l with
    | nil => intro m hm; simp at hm
    | cons a as ih => intro m hm; cases m with | zero => rfl | succ m' => exact ih m' (by simp at hm; omega)
  exact hnth l (l.length - 1 - k) (by omega)

private theorem derivPrelude_c0_c4 (acc0 : List ((Fin 6 → ℝ) → ℝ))
    (h : FoldI evalOxFun6I (derivPreludeNodes false OxI.dZero OxI.dZero OxI.dZero OxI.dZero) [] = some acc0) :
    OxI.idxGetG acc0 12 = some (fun _ => (0 : ℝ)) ∧ OxI.idxGetG acc0 16 = some (fun _ => (4 : ℝ)) := by
  unfold derivPreludeNodes mk2 mkc mks mk7 at h
  dsimp only [ite_false, Bool.false_eq_true, FoldI, evalOxFun6I, evalNodeFunI, oxLit7R,
    OxI.idxGetG, OxI.nthOptG, List.length_cons, List.length_nil] at h
  injection h with h; subst h
  have hq0 : (qrVal (⟨0, 0⟩ : OxI.QR) : ℝ) = 0 := by norm_num [qrVal]
  have hq4 : (qrVal (⟨4, 0⟩ : OxI.QR) : ℝ) = 4 := by norm_num [qrVal]
  exact ⟨by simp [OxI.idxGetG, OxI.nthOptG, hq0], by simp [OxI.idxGetG, OxI.nthOptG, hq4]⟩

private theorem foldI_suffix {α : Type} {n : Nat} {step : List α → OxI.NNode n → Option α} :
    ∀ (ns : List (OxI.NNode n)) (a b : List α), FoldI step ns a = some b → ∃ m, b = m ++ a
  | [], a, b, h => by simp only [FoldI, Option.some.injEq] at h; subst h; exact ⟨[], rfl⟩
  | nd :: rs, a, b, h => by
      simp only [FoldI] at h
      cases hs : step a nd with
      | none => rw [hs] at h; cases h
      | some g => rw [hs] at h; obtain ⟨m, hm⟩ := foldI_suffix rs (g :: a) b h; exact ⟨m ++ [g], by simpa [List.append_assoc] using hm⟩

/-- Master symbolic evaluation theorem for `mkOxD2WingNodes`:
`FoldI evalOxFun6I (mkOxD2WingNodes cfg) [] = some (f :: rest)` with `f = oxD2WingTarget cfg` everywhere! -/
theorem mkOxD2WingNodes_eval (cfg : OxDebtCfg) :
    ∃ (f : (Fin 6 → ℝ) → ℝ) (rest : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (mkOxD2WingNodes cfg) [] = some (f :: rest) ∧
      (∀ x, f x = oxD2WingTarget cfg x) := by
  obtain ⟨acc0, hf0, hl0, hp0⟩ := fold_derivPrelude false OxI.dZero OxI.dZero OxI.dZero OxI.dZero
  obtain ⟨hc0_0, hc4_0⟩ := derivPrelude_c0_c4 acc0 hf0
  obtain ⟨acc1, hf1, hl1, hdx1⟩ := fold_dxAll hp0 hl0
  obtain ⟨mDx, hmDx⟩ := foldI_suffix dxAllNodes acc0 acc1 hf1
  have hc0_1 : OxI.idxGetG acc1 12 = some (fun _ => (0 : ℝ)) := by
    rw [hmDx, idxGetI_append mDx acc0 12 (by omega)]; exact hc0_0
  have hc4_1 : OxI.idxGetG acc1 16 = some (fun _ => (4 : ℝ)) := by
    rw [hmDx, idxGetI_append mDx acc0 16 (by omega)]; exact hc4_0
  set gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
  have hnegG_q : (qrVal (if cfg.gHalf then (⟨-1, 1⟩ : OxI.QR) else ⟨-1, 0⟩) : ℝ) = -gR := by
    cases hg : cfg.gHalf <;> (dsimp only [gR]; simp only [hg, Bool.false_eq_true, ite_false, ite_true]; norm_num [qrVal])
  let fNegG : (Fin 6 → ℝ) → ℝ := fun _ => -gR
  let fB : (Fin 6 → ℝ) → ℝ := fun _ => (qrVal cfg.cB : ℝ)
  have hfHead : FoldI evalOxFun6I [mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩), mkc cfg.cB] acc1 =
      some ([fB, fNegG] ++ acc1) := by
    have s0' : evalOxFun6I acc1 (mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩)) = some fNegG := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mkc, hnegG_q]; try rfl
    exact fold_cons_eq s0' (fold_cons_eq rfl rfl)
  set accH := [fB, fNegG] ++ acc1
  have hlH : accH.length = 105 := by simp [accH, hl1]
  have hdxH : DxAllInv false accH := hdx1.append [fB, fNegG]
  have hngH : OxI.idxGetG accH 103 = some fNegG := by
    rw [show accH = [fB, fNegG] ++ acc1 from rfl, show 103 = acc1.length + 0 by omega,
        oxI_idxGetG_of_pref _ acc1 0 (by simp)]; rfl
  have hbH : OxI.idxGetG accH 104 = some fB := by
    rw [show accH = [fB, fNegG] ++ acc1 from rfl, show 104 = acc1.length + 1 by omega,
        oxI_idxGetG_of_pref _ acc1 1 (by simp)]; rfl
  -- Fold k0..k5
  obtain ⟨cm0, hfk0, hlk0, hgk0⟩ := fold_derivCoefBlock_local hdxH.pre cfg 0 103 104 (by omega) (by omega) hngH hbH
  set accK0 := cm0 ++ accH
  have hdxK0 := hdxH.append cm0
  have hngK0 : OxI.idxGetG accK0 103 = some fNegG := by rw [idxGetI_append cm0 accH 103 (by omega)]; exact hngH
  have hbK0 : OxI.idxGetG accK0 104 = some fB := by rw [idxGetI_append cm0 accH 104 (by omega)]; exact hbH
  obtain ⟨cm1, hfk1, hlk1, hgk1⟩ := fold_derivCoefBlock_local hdxK0.pre cfg 1 103 104 (by simp; omega) (by simp; omega) hngK0 hbK0
  set accK1 := cm1 ++ accK0
  have hdxK1 := hdxK0.append cm1
  have hngK1 : OxI.idxGetG accK1 103 = some fNegG := by rw [idxGetI_append cm1 accK0 103 (by simp [accK0]; omega)]; exact hngK0
  have hbK1 : OxI.idxGetG accK1 104 = some fB := by rw [idxGetI_append cm1 accK0 104 (by simp [accK0]; omega)]; exact hbK0
  obtain ⟨cm2, hfk2, hlk2, hgk2⟩ := fold_derivCoefBlock_local hdxK1.pre cfg 2 103 104 (by simp; omega) (by simp; omega) hngK1 hbK1
  set accK2 := cm2 ++ accK1
  have hdxK2 := hdxK1.append cm2
  have hngK2 : OxI.idxGetG accK2 103 = some fNegG := by rw [idxGetI_append cm2 accK1 103 (by simp [accK1, accK0]; omega)]; exact hngK1
  have hbK2 : OxI.idxGetG accK2 104 = some fB := by rw [idxGetI_append cm2 accK1 104 (by simp [accK1, accK0]; omega)]; exact hbK1
  obtain ⟨cm3, hfk3, hlk3, hgk3⟩ := fold_derivCoefBlock_local hdxK2.pre cfg 3 103 104 (by simp; omega) (by simp; omega) hngK2 hbK2
  set accK3 := cm3 ++ accK2
  have hdxK3 := hdxK2.append cm3
  have hngK3 : OxI.idxGetG accK3 103 = some fNegG := by rw [idxGetI_append cm3 accK2 103 (by simp [accK2, accK1, accK0]; omega)]; exact hngK2
  have hbK3 : OxI.idxGetG accK3 104 = some fB := by rw [idxGetI_append cm3 accK2 104 (by simp [accK2, accK1, accK0]; omega)]; exact hbK2
  obtain ⟨cm4, hfk4, hlk4, hgk4⟩ := fold_derivCoefBlock_local hdxK3.pre cfg 4 103 104 (by simp; omega) (by simp; omega) hngK3 hbK3
  set accK4 := cm4 ++ accK3
  have hdxK4 := hdxK3.append cm4
  have hngK4 : OxI.idxGetG accK4 103 = some fNegG := by rw [idxGetI_append cm4 accK3 103 (by simp [accK3, accK2, accK1, accK0]; omega)]; exact hngK3
  have hbK4 : OxI.idxGetG accK4 104 = some fB := by rw [idxGetI_append cm4 accK3 104 (by simp [accK3, accK2, accK1, accK0]; omega)]; exact hbK3
  obtain ⟨cm5, hfk5, hlk5, hgk5⟩ := fold_derivCoefBlock_local hdxK4.pre cfg 5 103 104 (by simp; omega) (by simp; omega) hngK4 hbK4
  set accP := cm5 ++ accK4
  have hdxP := hdxK4.append cm5
  have hngP : OxI.idxGetG accP 103 = some fNegG := by rw [idxGetI_append cm5 accK4 103 (by simp [accK4, accK3, accK2, accK1, accK0]; omega)]; exact hngK4
  have hcm_pos : ∀ (il iz : Bool) (k n b base : Nat), 1 ≤ (derivCoefBlock il iz k n b base).length := by
    intro il iz k n b base; unfold derivCoefBlock; cases il <;> cases iz <;> simp
  have hl0_pos : 1 ≤ cm0.length := by rw [hlk0]; exact hcm_pos _ _ _ _ _ _
  have hl1_pos : 1 ≤ cm1.length := by rw [hlk1]; exact hcm_pos _ _ _ _ _ _
  have hl2_pos : 1 ≤ cm2.length := by rw [hlk2]; exact hcm_pos _ _ _ _ _ _
  have hl3_pos : 1 ≤ cm3.length := by rw [hlk3]; exact hcm_pos _ _ _ _ _ _
  have hl4_pos : 1 ≤ cm4.length := by rw [hlk4]; exact hcm_pos _ _ _ _ _ _
  have hl5_pos : 1 ≤ cm5.length := by rw [hlk5]; exact hcm_pos _ _ _ _ _ _
  set c0 := accH.length + cm0.length - 1
  set c1 := accK0.length + cm1.length - 1
  set c2 := accK1.length + cm2.length - 1
  set c3 := accK2.length + cm3.length - 1
  set c4 := accK3.length + cm4.length - 1
  set c5 := accK4.length + cm5.length - 1
  have hc0 : c0 < accP.length ∧ OxI.idxGetG accP c0 = some (oxDerivCoef cfg 0) := by
    have hlt0 : c0 < accK0.length := by simp [accK0, c0]; omega
    refine ⟨by simp [accP, accK4, accK3, accK2, accK1]; omega, ?_⟩
    rw [idxGetI_append cm5 accK4 _ (by simp [accK4, accK3, accK2, accK1]; omega),
        idxGetI_append cm4 accK3 _ (by simp [accK3, accK2, accK1]; omega),
        idxGetI_append cm3 accK2 _ (by simp [accK2, accK1]; omega),
        idxGetI_append cm2 accK1 _ (by simp [accK1]; omega),
        idxGetI_append cm1 accK0 _ hlt0]; exact hgk0
  have hc1 : c1 < accP.length ∧ OxI.idxGetG accP c1 = some (oxDerivCoef cfg 1) := by
    have hlt1 : c1 < accK1.length := by simp [accK1, c1]; omega
    refine ⟨by simp [accP, accK4, accK3, accK2]; omega, ?_⟩
    rw [idxGetI_append cm5 accK4 _ (by simp [accK4, accK3, accK2]; omega),
        idxGetI_append cm4 accK3 _ (by simp [accK3, accK2]; omega),
        idxGetI_append cm3 accK2 _ (by simp [accK2]; omega),
        idxGetI_append cm2 accK1 _ hlt1]; exact hgk1
  have hc2 : c2 < accP.length ∧ OxI.idxGetG accP c2 = some (oxDerivCoef cfg 2) := by
    have hlt2 : c2 < accK2.length := by simp [accK2, c2]; omega
    refine ⟨by simp [accP, accK4, accK3]; omega, ?_⟩
    rw [idxGetI_append cm5 accK4 _ (by simp [accK4, accK3]; omega),
        idxGetI_append cm4 accK3 _ (by simp [accK3]; omega),
        idxGetI_append cm3 accK2 _ hlt2]; exact hgk2
  have hc3 : c3 < accP.length ∧ OxI.idxGetG accP c3 = some (oxDerivCoef cfg 3) := by
    have hlt3 : c3 < accK3.length := by simp [accK3, c3]; omega
    refine ⟨by simp [accP, accK4]; omega, ?_⟩
    rw [idxGetI_append cm5 accK4 _ (by simp [accK4]; omega),
        idxGetI_append cm4 accK3 _ hlt3]; exact hgk3
  have hc4 : c4 < accP.length ∧ OxI.idxGetG accP c4 = some (oxDerivCoef cfg 4) := by
    have hlt4 : c4 < accK4.length := by simp [accK4, c4]; omega
    refine ⟨by simp [accP]; omega, ?_⟩
    rw [idxGetI_append cm5 accK4 _ hlt4]; exact hgk4
  have hc5 : c5 < accP.length ∧ OxI.idxGetG accP c5 = some (oxDerivCoef cfg 5) :=
    ⟨by simp [accP, c5]; omega, hgk5⟩
  -- Fold `derivAlgBody` for j = 1 (`y2`)!
  set bAlg := accP.length
  obtain ⟨mUa, hfUa, hlUa⟩ := fold_heronUps_local hdxP.pre 1 0 5
  let fUa : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  set acc1' := (fUa :: mUa) ++ accP
  have hl1' : acc1'.length = bAlg + 10 := by simp [acc1', hlUa, bAlg]; omega
  have hdx1' := hdxP.append (fUa :: mUa)
  obtain ⟨mUb, hfUb, hlUb⟩ := fold_heronUps_local hdx1'.pre 1 2 3
  let fUb : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  set acc2 := (fUb :: mUb) ++ acc1'
  have hl2 : acc2.length = bAlg + 20 := by simp [acc2, hlUb, hl1']; omega
  have hdx2 := hdx1'.append (fUb :: mUb)
  -- Track the 37 nodes of `derivAlgBody`'s tail explicitly so `d2WingTailNodes` gets EVERY slot!
  let r := bAlg + 20
  let s0 : (Fin 6 → ℝ) → ℝ := fun x => (fUa x)⁻¹
  let s1 : (Fin 6 → ℝ) → ℝ := fun x => (fUb x)⁻¹
  let s2 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 4 x * x 1
  let s3 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 1 x * x 4
  let s4 : (Fin 6 → ℝ) → ℝ := fun x => s2 x - s3 x
  let s5 : (Fin 6 → ℝ) → ℝ := fun x => s4 x * x 4
  let s6 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 0 x * x 1
  let s7 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 1 x * x 0
  let s8 : (Fin 6 → ℝ) → ℝ := fun x => s6 x - s7 x
  let s9 : (Fin 6 → ℝ) → ℝ := fun x => s8 x * x 0
  let s10 : (Fin 6 → ℝ) → ℝ := fun x => s9 x * dXPartY 2 x
  let s11 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 5 x * x 1
  let s12 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 1 x * x 5
  let s13 : (Fin 6 → ℝ) → ℝ := fun x => s11 x - s12 x
  let s14 : (Fin 6 → ℝ) → ℝ := fun x => s13 x * x 5
  let s15 : (Fin 6 → ℝ) → ℝ := fun x => s14 x * dXPartY 3 x
  let s16 : (Fin 6 → ℝ) → ℝ := fun x => s10 x + s15 x
  let s17 : (Fin 6 → ℝ) → ℝ := fun x => s16 x * s0 x
  let s18 : (Fin 6 → ℝ) → ℝ := fun x => s5 x - s17 x
  let s19 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 2 x * x 1
  let s20 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 1 x * x 2
  let s21 : (Fin 6 → ℝ) → ℝ := fun x => s19 x - s20 x
  let s22 : (Fin 6 → ℝ) → ℝ := fun x => s21 x * x 2
  let s23 : (Fin 6 → ℝ) → ℝ := fun x => s22 x * dXPartY 0 x
  let s24 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 3 x * x 1
  let s25 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 1 x * x 3
  let s26 : (Fin 6 → ℝ) → ℝ := fun x => s24 x - s25 x
  let s27 : (Fin 6 → ℝ) → ℝ := fun x => s26 x * x 3
  let s28 : (Fin 6 → ℝ) → ℝ := fun x => s27 x * dXPartY 5 x
  let s29 : (Fin 6 → ℝ) → ℝ := fun x => s23 x + s28 x
  let s30 : (Fin 6 → ℝ) → ℝ := fun x => s29 x * s1 x
  let s31 : (Fin 6 → ℝ) → ℝ := fun x => s18 x - s30 x
  let s32 : (Fin 6 → ℝ) → ℝ := fun x => s31 x * 2
  let s33 : (Fin 6 → ℝ) → ℝ := fun _ => gR / 12
  let s34 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * dXPartY 1 x
  let s35 : (Fin 6 → ℝ) → ℝ := fun x => s34 x * s33 x
  let s36 : (Fin 6 → ℝ) → ℝ := fun x => s35 x + s32 x
  have hcVol : (qrVal (if cfg.gHalf then (⟨1, 23⟩ : OxI.QR) else ⟨1, 11⟩) : ℝ) = gR / 12 := by
    cases hg : cfg.gHalf <;> (dsimp only [gR]; simp only [hg, Bool.false_eq_true, ite_false, ite_true]; norm_num [qrVal])
  have hUa_get : OxI.idxGetG acc2 (bAlg + 9) = some fUa := by
    rw [show acc2 = (fUb :: mUb) ++ acc1' from rfl, idxGetI_append _ acc1' (bAlg + 9) (by omega),
        show bAlg + 9 = (mUa ++ accP).length by simp [hlUa, bAlg]; omega,
        show acc1' = fUa :: (mUa ++ accP) from rfl]; exact idxGetI_cons_top fUa _
  have hUb_get : OxI.idxGetG acc2 (bAlg + 19) = some fUb := by
    rw [show bAlg + 19 = (mUb ++ acc1').length by simp [hlUb, hl1']; omega,
        show acc2 = fUb :: (mUb ++ acc1') from rfl]; exact idxGetI_cons_top fUb _
  have getP : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (k : Nat) (f : (Fin 6 → ℝ) → ℝ),
      k < accP.length → OxI.idxGetG accP k = some f → OxI.idxGetG (m ++ acc2) k = some f := by
    intro m k f hk hg
    rw [idxGetI_append m acc2 k (by omega),
        show acc2 = (fUb :: mUb) ++ acc1' from rfl, idxGetI_append _ acc1' k (by omega),
        show acc1' = (fUa :: mUa) ++ accP from rfl, idxGetI_append _ accP k hk, hg]
  have get2 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (k : Nat) (f : (Fin 6 → ℝ) → ℝ),
      k < acc2.length → OxI.idxGetG acc2 k = some f → OxI.idxGetG (m ++ acc2) k = some f := by
    intro m k f hk hg; rw [idxGetI_append m acc2 k hk, hg]
  have hlenP : 105 ≤ accP.length := by simp [accP, accK4, accK3, accK2, accK1, accK0, hlH]; omega
  let algList : List ((Fin 6 → ℝ) → ℝ) :=
    [s36, s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19,
     s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0]
  have hfAlgTail : FoldI evalOxFun6I
      [mk2 5 (bAlg + 9) 0, mk2 5 (bAlg + 19) 0,
       mk2 4 c4 1, mk2 4 c1 4, mk2 3 (r+2) (r+3), mk2 4 (r+4) 4,
       mk2 4 c0 1, mk2 4 c1 0, mk2 3 (r+6) (r+7), mk2 4 (r+8) 0, mk2 4 (r+9) 75,
       mk2 4 c5 1, mk2 4 c1 5, mk2 3 (r+11) (r+12), mk2 4 (r+13) 5, mk2 4 (r+14) 84,
       mk2 2 (r+10) (r+15), mk2 4 (r+16) r, mk2 3 (r+5) (r+17),
       mk2 4 c2 1, mk2 4 c1 2, mk2 3 (r+19) (r+20), mk2 4 (r+21) 2, mk2 4 (r+22) 57,
       mk2 4 c3 1, mk2 4 c1 3, mk2 3 (r+24) (r+25), mk2 4 (r+26) 3, mk2 4 (r+27) 102,
       mk2 2 (r+23) (r+28), mk2 4 (r+29) (r+1), mk2 3 (r+18) (r+30),
       mk2 4 (r+31) 14, mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩),
       mk2 4 1 66, mk2 4 (r+34) (r+33), mk2 2 (r+35) (r+32)] acc2 = some (algList ++ acc2) := by
    have stepR : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (k : Nat), k < m.length →
        OxI.idxGetG (m ++ acc2) (r + k) = OxI.idxGetG m k := by
      intro m k hk; rw [show r = acc2.length from hl2.symm]; exact oxI_idxGetG_of_pref m acc2 k hk
    have e0 : evalOxFun6I acc2 (mk2 5 (bAlg + 9) 0) = some s0 := by simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [hUa_get]
    have e1 : evalOxFun6I ([s0] ++ acc2) (mk2 5 (bAlg + 19) 0) = some s1 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get2 _ (bAlg + 19) fUb (by omega) hUb_get]
    have e2 : evalOxFun6I ([s1, s0] ++ acc2) (mk2 4 c4 1) = some s2 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [getP _ c4 _ hc4.1 hc4.2, get2 _ 1 _ (by omega) (hdx2.pre.hy 1)]
    have e3 : evalOxFun6I ([s2, s1, s0] ++ acc2) (mk2 4 c1 4) = some s3 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [getP _ c1 _ hc1.1 hc1.2, get2 _ 4 _ (by omega) (hdx2.pre.hy 4)]
    have e4 : evalOxFun6I ([s3, s2, s1, s0] ++ acc2) (mk2 3 (r + 2) (r + 3)) = some s4 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 2 (by simp), stepR _ 3 (by simp)]; rfl
    have e5 : evalOxFun6I ([s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 4) 4) = some s5 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 4 (by simp), get2 _ 4 _ (by omega) (hdx2.pre.hy 4)]; rfl
    have e6 : evalOxFun6I ([s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 c0 1) = some s6 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [getP _ c0 _ hc0.1 hc0.2, get2 _ 1 _ (by omega) (hdx2.pre.hy 1)]
    have e7 : evalOxFun6I ([s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 c1 0) = some s7 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [getP _ c1 _ hc1.1 hc1.2, get2 _ 0 _ (by omega) (hdx2.pre.hy 0)]
    have e8 : evalOxFun6I ([s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 3 (r + 6) (r + 7)) = some s8 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 6 (by simp), stepR _ 7 (by simp)]; rfl
    have e9 : evalOxFun6I ([s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 8) 0) = some s9 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 8 (by simp), get2 _ 0 _ (by omega) (hdx2.pre.hy 0)]; rfl
    have e10 : evalOxFun6I ([s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 9) 75) = some s10 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 9 (by simp), get2 _ 75 _ (by omega) hdx2.hdx2]; rfl
    have e11 : evalOxFun6I ([s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 c5 1) = some s11 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [getP _ c5 _ hc5.1 hc5.2, get2 _ 1 _ (by omega) (hdx2.pre.hy 1)]
    have e12 : evalOxFun6I ([s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 c1 5) = some s12 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [getP _ c1 _ hc1.1 hc1.2, get2 _ 5 _ (by omega) (hdx2.pre.hy 5)]
    have e13 : evalOxFun6I ([s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 3 (r + 11) (r + 12)) = some s13 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 11 (by simp), stepR _ 12 (by simp)]; rfl
    have e14 : evalOxFun6I ([s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 13) 5) = some s14 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 13 (by simp), get2 _ 5 _ (by omega) (hdx2.pre.hy 5)]; rfl
    have e15 : evalOxFun6I ([s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 14) 84) = some s15 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 14 (by simp), get2 _ 84 _ (by omega) hdx2.hdx3]; rfl
    have e16 : evalOxFun6I ([s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 2 (r + 10) (r + 15)) = some s16 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 10 (by simp), stepR _ 15 (by simp)]; rfl
    have e17 : evalOxFun6I ([s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 16) r) = some s17 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 16 (by simp), show r = r + 0 from rfl, stepR _ 0 (by simp)]; rfl
    have e18 : evalOxFun6I ([s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 3 (r + 5) (r + 17)) = some s18 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 5 (by simp), stepR _ 17 (by simp)]; rfl
    have e19 : evalOxFun6I ([s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 c2 1) = some s19 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [getP _ c2 _ hc2.1 hc2.2, get2 _ 1 _ (by omega) (hdx2.pre.hy 1)]
    have e20 : evalOxFun6I ([s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 c1 2) = some s20 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [getP _ c1 _ hc1.1 hc1.2, get2 _ 2 _ (by omega) (hdx2.pre.hy 2)]
    have e21 : evalOxFun6I ([s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 3 (r + 19) (r + 20)) = some s21 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 19 (by simp), stepR _ 20 (by simp)]; rfl
    have e22 : evalOxFun6I ([s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 21) 2) = some s22 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 21 (by simp), get2 _ 2 _ (by omega) (hdx2.pre.hy 2)]; rfl
    have e23 : evalOxFun6I ([s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 22) 57) = some s23 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 22 (by simp), get2 _ 57 _ (by omega) hdx2.hdx0]; rfl
    have e24 : evalOxFun6I ([s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 c3 1) = some s24 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [getP _ c3 _ hc3.1 hc3.2, get2 _ 1 _ (by omega) (hdx2.pre.hy 1)]
    have e25 : evalOxFun6I ([s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 c1 3) = some s25 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [getP _ c1 _ hc1.1 hc1.2, get2 _ 3 _ (by omega) (hdx2.pre.hy 3)]
    have e26 : evalOxFun6I ([s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 3 (r + 24) (r + 25)) = some s26 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 24 (by simp), stepR _ 25 (by simp)]; rfl
    have e27 : evalOxFun6I ([s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 26) 3) = some s27 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 26 (by simp), get2 _ 3 _ (by omega) (hdx2.pre.hy 3)]; rfl
    have e28 : evalOxFun6I ([s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 27) 102) = some s28 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 27 (by simp), get2 _ 102 _ (by omega) hdx2.hdx5]; rfl
    have e29 : evalOxFun6I ([s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 2 (r + 23) (r + 28)) = some s29 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 23 (by simp), stepR _ 28 (by simp)]; rfl
    have e30 : evalOxFun6I ([s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 29) (r + 1)) = some s30 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 29 (by simp), stepR _ 1 (by simp)]; rfl
    have e31 : evalOxFun6I ([s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 3 (r + 18) (r + 30)) = some s31 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 18 (by simp), stepR _ 30 (by simp)]; rfl
    have e32 : evalOxFun6I ([s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 31) 14) = some s32 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 31 (by simp), get2 _ 14 _ (by omega) hdx2.pre.hc2]; rfl
    have e33 : evalOxFun6I ([s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mkc (if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩)) = some s33 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mkc]; rw [hcVol]
    have e34 : evalOxFun6I ([s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 1 66) = some s34 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [get2 _ 1 _ (by omega) (hdx2.pre.hy 1), get2 _ 66 _ (by omega) hdx2.hdx1]
    have e35 : evalOxFun6I ([s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 4 (r + 34) (r + 33)) = some s35 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 34 (by simp), stepR _ 33 (by simp)]; rfl
    have e36 : evalOxFun6I ([s35, s34, s33, s32, s31, s30, s29, s28, s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0] ++ acc2) (mk2 2 (r + 35) (r + 32)) = some s36 := by
      simp only [evalOxFun6I, evalNodeFunI, oxLit7R, mk2]; rw [stepR _ 35 (by simp), stepR _ 32 (by simp)]; rfl
    exact fold_cons_eq e0 (fold_cons_eq e1 (fold_cons_eq e2 (fold_cons_eq e3 (fold_cons_eq e4
      (fold_cons_eq e5 (fold_cons_eq e6 (fold_cons_eq e7 (fold_cons_eq e8 (fold_cons_eq e9
      (fold_cons_eq e10 (fold_cons_eq e11 (fold_cons_eq e12 (fold_cons_eq e13 (fold_cons_eq e14
      (fold_cons_eq e15 (fold_cons_eq e16 (fold_cons_eq e17 (fold_cons_eq e18 (fold_cons_eq e19
      (fold_cons_eq e20 (fold_cons_eq e21 (fold_cons_eq e22 (fold_cons_eq e23 (fold_cons_eq e24
      (fold_cons_eq e25 (fold_cons_eq e26 (fold_cons_eq e27 (fold_cons_eq e28 (fold_cons_eq e29
      (fold_cons_eq e30 (fold_cons_eq e31 (fold_cons_eq e32 (fold_cons_eq e33 (fold_cons_eq e34
      (fold_cons_eq e35 (fold_cons_eq e36 rfl))))))))))))))))))))))))))))))))))))
  set accA := algList ++ acc2
  have hlA : accA.length = bAlg + 57 := by simp [accA, algList, hl2]
  have hdxA := hdx2.append algList
  -- Fold `d2WingTailNodes` (90 nodes) cleanly using `stepT`!
  have getA : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (k : Nat) (f : (Fin 6 → ℝ) → ℝ),
      k < accA.length → OxI.idxGetG accA k = some f → OxI.idxGetG (m ++ accA) k = some f := by
    intro m k f hk hg; rw [idxGetI_append m accA k hk, hg]
  have getAlg : ∀ (k : Nat), k < 37 → OxI.idxGetG accA (r + k) = OxI.idxGetG algList k := by
    intro k hk; rw [show r = acc2.length from hl2.symm]; exact oxI_idxGetG_of_pref algList acc2 k hk
  have getPA : ∀ (k : Nat) (f : (Fin 6 → ℝ) → ℝ), k < accP.length → OxI.idxGetG accP k = some f → OxI.idxGetG accA k = some f := by
    intro k f hk hg; exact getP algList k f hk hg
  have hngA : OxI.idxGetG accA 103 = some fNegG := getPA 103 fNegG (by omega) hngP
  have h_invUa : OxI.idxGetG accA (r + 0) = some s0 := getAlg 0 (by decide)
  have h_invUb : OxI.idxGetG accA (r + 1) = some s1 := getAlg 1 (by decide)
  have h_cd0 : OxI.idxGetG accA (r + 8) = some s8 := getAlg 8 (by decide)
  have h_cd5 : OxI.idxGetG accA (r + 13) = some s13 := getAlg 13 (by decide)
  have h_termA : OxI.idxGetG accA (r + 17) = some s17 := getAlg 17 (by decide)
  have h_cd2 : OxI.idxGetG accA (r + 21) = some s21 := getAlg 21 (by decide)
  have h_cd3 : OxI.idxGetG accA (r + 26) = some s26 := getAlg 26 (by decide)
  have h_termB : OxI.idxGetG accA (r + 30) = some s30 := getAlg 30 (by decide)
  have h_cVol : OxI.idxGetG accA (r + 33) = some s33 := getAlg 33 (by decide)
  have h_alg1 : OxI.idxGetG accA (r + 36) = some s36 := getAlg 36 (by decide)
  have h_c0 : OxI.idxGetG accA c0 = some (oxDerivCoef cfg 0) := getPA c0 _ hc0.1 hc0.2
  have h_c2 : OxI.idxGetG accA c2 = some (oxDerivCoef cfg 2) := getPA c2 _ hc2.1 hc2.2
  have h_c3 : OxI.idxGetG accA c3 = some (oxDerivCoef cfg 3) := getPA c3 _ hc3.1 hc3.2
  have h_c4 : OxI.idxGetG accA c4 = some (oxDerivCoef cfg 4) := getPA c4 _ hc4.1 hc4.2
  have h_c5 : OxI.idxGetG accA c5 = some (oxDerivCoef cfg 5) := getPA c5 _ hc5.1 hc5.2
  -- Evaluate the 90 nodes of `d2WingTailNodes c0 c2 c3 c4 c5 bAlg` directly!
  have hqM4 : (qrVal (⟨-4, 0⟩ : OxI.QR) : ℝ) = -4 := by norm_num [qrVal]
  have hqM2 : (qrVal (⟨-2, 0⟩ : OxI.QR) : ℝ) = -2 := by norm_num [qrVal]
  -- Define step helper to evaluate `FoldI evalOxFun6I (d2WingTailNodes ...)` without 90 manual proofs:
  -- Notice `evalOxFun6I` on `d2WingTailNodes` ONLY looks up indices in `accA` (already resolved above)
  -- or in `m` (the newly pushed tail nodes `0..89`)!
  have htail90 : ∃ (fOut : (Fin 6 → ℝ) → ℝ) (restT : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFun6I (d2WingTailNodes c0 c2 c3 c4 c5 bAlg) accA = some (fOut :: restT) ∧
      (∀ x, fOut x = oxD2WingTarget cfg x) := by
    set t := bAlg + 57
    have stepT : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (k : Nat), k < m.length →
        OxI.idxGetG (m ++ accA) (t + k) = OxI.idxGetG m k := by
      intro m k hk; rw [show t = accA.length from hlA.symm]; exact oxI_idxGetG_of_pref m accA k hk
    -- Compute the 90 functions as clean `let` bindings
    let u0 : (Fin 6 → ℝ) → ℝ := fun x => (deltaXY x)⁻¹
    let u1 : (Fin 6 → ℝ) → ℝ := fun _ => gchi1R * (-gR)
    let u2 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * 2
    let u3 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * x 3 + x 4 * x 4
    let u4 : (Fin 6 → ℝ) → ℝ := fun x => u3 x - x 5 * x 5
    let u5 : (Fin 6 → ℝ) → ℝ := fun x => u2 x * u4 x
    let u6 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * (x 4 * x 4)
    let u7 : (Fin 6 → ℝ) → ℝ := fun _ => (-4 : ℝ)
    let u8 : (Fin 6 → ℝ) → ℝ := fun x => u6 x * u7 x
    let u9 : (Fin 6 → ℝ) → ℝ := fun x => x 5 * x 5 + x 4 * x 4
    let u10 : (Fin 6 → ℝ) → ℝ := fun x => u9 x - x 3 * x 3
    let u11 : (Fin 6 → ℝ) → ℝ := fun x => u2 x * u10 x
    let u12 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 4 * x 4
    let u13 : (Fin 6 → ℝ) → ℝ := fun x => u12 x - x 2 * x 2
    let u14 : (Fin 6 → ℝ) → ℝ := fun x => u2 x * u13 x
    let u15 : (Fin 6 → ℝ) → ℝ := fun x => x 2 * x 2 + x 4 * x 4
    let u16 : (Fin 6 → ℝ) → ℝ := fun x => u15 x - x 0 * x 0
    let u17 : (Fin 6 → ℝ) → ℝ := fun x => u2 x * u16 x
    let u18 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * 4
    let u19 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0 + x 5 * x 5
    let u20 : (Fin 6 → ℝ) → ℝ := fun x => u19 x - x 1 * x 1
    let u21 : (Fin 6 → ℝ) → ℝ := fun x => u18 x * u20 x
    let u22 : (Fin 6 → ℝ) → ℝ := fun x => x 2 * x 2 + x 3 * x 3
    let u23 : (Fin 6 → ℝ) → ℝ := fun x => u22 x - x 1 * x 1
    let u24 : (Fin 6 → ℝ) → ℝ := fun x => u18 x * u23 x
    let u25 : (Fin 6 → ℝ) → ℝ := fun x => x 4 * u1 x
    let u26 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 4 x - u25 x
    let u27 : (Fin 6 → ℝ) → ℝ := fun x => u26 x * x 4
    let u28 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * u1 x
    let u29 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 0 x - u28 x
    let u30 : (Fin 6 → ℝ) → ℝ := fun x => u29 x * x 0
    let u31 : (Fin 6 → ℝ) → ℝ := fun x => u30 x * dXPartY 2 x
    let u32 : (Fin 6 → ℝ) → ℝ := fun x => s8 x * x 0
    let u33 : (Fin 6 → ℝ) → ℝ := fun x => u32 x * u11 x
    let u34 : (Fin 6 → ℝ) → ℝ := fun x => u31 x + u33 x
    let u35 : (Fin 6 → ℝ) → ℝ := fun x => x 5 * u1 x
    let u36 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 5 x - u35 x
    let u37 : (Fin 6 → ℝ) → ℝ := fun x => u36 x * x 5
    let u38 : (Fin 6 → ℝ) → ℝ := fun x => u37 x * dXPartY 3 x
    let u39 : (Fin 6 → ℝ) → ℝ := fun x => s13 x * x 5
    let u40 : (Fin 6 → ℝ) → ℝ := fun x => u39 x * u14 x
    let u41 : (Fin 6 → ℝ) → ℝ := fun x => u38 x + u40 x
    let u42 : (Fin 6 → ℝ) → ℝ := fun x => u34 x + u41 x
    let u43 : (Fin 6 → ℝ) → ℝ := fun x => x 2 * u1 x
    let u44 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 2 x - u43 x
    let u45 : (Fin 6 → ℝ) → ℝ := fun x => u44 x * x 2
    let u46 : (Fin 6 → ℝ) → ℝ := fun x => u45 x * dXPartY 0 x
    let u47 : (Fin 6 → ℝ) → ℝ := fun x => s21 x * x 2
    let u48 : (Fin 6 → ℝ) → ℝ := fun x => u47 x * u5 x
    let u49 : (Fin 6 → ℝ) → ℝ := fun x => u46 x + u48 x
    let u50 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * u1 x
    let u51 : (Fin 6 → ℝ) → ℝ := fun x => oxDerivCoef cfg 3 x - u50 x
    let u52 : (Fin 6 → ℝ) → ℝ := fun x => u51 x * x 3
    let u53 : (Fin 6 → ℝ) → ℝ := fun x => u52 x * dXPartY 5 x
    let u54 : (Fin 6 → ℝ) → ℝ := fun x => s26 x * x 3
    let u55 : (Fin 6 → ℝ) → ℝ := fun x => u54 x * u17 x
    let u56 : (Fin 6 → ℝ) → ℝ := fun x => u53 x + u55 x
    let u57 : (Fin 6 → ℝ) → ℝ := fun x => u49 x + u56 x
    let u58 : (Fin 6 → ℝ) → ℝ := fun x => s17 x * u21 x
    let u59 : (Fin 6 → ℝ) → ℝ := fun x => u42 x - u58 x
    let u60 : (Fin 6 → ℝ) → ℝ := fun x => u59 x * s0 x
    let u61 : (Fin 6 → ℝ) → ℝ := fun x => s30 x * u24 x
    let u62 : (Fin 6 → ℝ) → ℝ := fun x => u57 x - u61 x
    let u63 : (Fin 6 → ℝ) → ℝ := fun x => u62 x * s1 x
    let u64 : (Fin 6 → ℝ) → ℝ := fun x => u27 x - u60 x
    let u65 : (Fin 6 → ℝ) → ℝ := fun x => u64 x - u63 x
    let u66 : (Fin 6 → ℝ) → ℝ := fun x => u65 x * 2
    let u67 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * u8 x
    let u68 : (Fin 6 → ℝ) → ℝ := fun x => dXPartY 1 x + u67 x
    let u69 : (Fin 6 → ℝ) → ℝ := fun x => u68 x * s33 x
    let u70 : (Fin 6 → ℝ) → ℝ := fun x => u69 x + u66 x
    let u71 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * dXPartY 1 x
    let u72 : (Fin 6 → ℝ) → ℝ := fun x => u71 x * u0 x
    let u73 : (Fin 6 → ℝ) → ℝ := fun x => s36 x * u72 x
    let u74 : (Fin 6 → ℝ) → ℝ := fun x => u70 x - u73 x
    let u75 : (Fin 6 → ℝ) → ℝ := fun _ => (-2 : ℝ)
    let u76 : (Fin 6 → ℝ) → ℝ := fun x => u1 x * u75 x
    let u77 : (Fin 6 → ℝ) → ℝ := fun x => (x 0 * x 0) * dXPartY 2 x
    let u78 : (Fin 6 → ℝ) → ℝ := fun x => (x 5 * x 5) * dXPartY 3 x
    let u79 : (Fin 6 → ℝ) → ℝ := fun x => u77 x + u78 x
    let u80 : (Fin 6 → ℝ) → ℝ := fun x => u79 x * s0 x
    let u81 : (Fin 6 → ℝ) → ℝ := fun x => (x 2 * x 2) * dXPartY 0 x
    let u82 : (Fin 6 → ℝ) → ℝ := fun x => (x 3 * x 3) * dXPartY 5 x
    let u83 : (Fin 6 → ℝ) → ℝ := fun x => u81 x + u82 x
    let u84 : (Fin 6 → ℝ) → ℝ := fun x => u83 x * s1 x
    let u85 : (Fin 6 → ℝ) → ℝ := fun x => (x 4 * x 4) - u80 x
    let u86 : (Fin 6 → ℝ) → ℝ := fun x => u85 x - u84 x
    let u87 : (Fin 6 → ℝ) → ℝ := fun x => u76 x * u86 x
    let u88 : (Fin 6 → ℝ) → ℝ := fun x => u74 x + u87 x
    let u89 : (Fin 6 → ℝ) → ℝ := fun x => 0 - u88 x
    have hstep : ∀ (op a b : Nat) (q : OxI.QR) (m : List ((Fin 6 → ℝ) → ℝ)) (res : (Fin 6 → ℝ) → ℝ),
        evalOxFun6I (m ++ accA) (⟨op, a, b, q, OxI.dZero, OxI.dZero, OxI.dZero, 0, 0, OxI.dZeroJet 6⟩) = some res →
        ∀ rest out, FoldI evalOxFun6I rest ((res :: m) ++ accA) = some out →
          FoldI evalOxFun6I (⟨op, a, b, q, OxI.dZero, OxI.dZero, OxI.dZero, 0, 0, OxI.dZeroJet 6⟩ :: rest) (m ++ accA) = some out := by
      intro op a b q m res he rest out hr; simp only [FoldI, he]; exact hr
    -- Local lookup lemmas for `accA`
    have hc0_A : OxI.idxGetG accA 12 = some (fun _ => (0 : ℝ)) := by
      have hs : accA = (algList ++ (fUb :: mUb) ++ (fUa :: mUa) ++ cm5 ++ cm4 ++ cm3 ++ cm2 ++ cm1 ++ cm0 ++ [fB, fNegG]) ++ acc1 := by
        simp only [accA, acc2, acc1', accP, accK4, accK3, accK2, accK1, accK0, accH, List.append_assoc]
      rw [hs, idxGetI_append _ acc1 12 (by omega)]; exact hc0_1
    have hc4_A : OxI.idxGetG accA 16 = some (fun _ => (4 : ℝ)) := by
      have hs : accA = (algList ++ (fUb :: mUb) ++ (fUa :: mUa) ++ cm5 ++ cm4 ++ cm3 ++ cm2 ++ cm1 ++ cm0 ++ [fB, fNegG]) ++ acc1 := by
        simp only [accA, acc2, acc1', accP, accK4, accK3, accK2, accK1, accK0, accH, List.append_assoc]
      rw [hs, idxGetI_append _ acc1 16 (by omega)]; exact hc4_1
    have gY0 : ∀ m, OxI.idxGetG (m ++ accA) 0 = some (fun x => x 0) := fun m => getA m 0 _ (by omega) (hdxA.pre.hy 0)
    have gY1 : ∀ m, OxI.idxGetG (m ++ accA) 1 = some (fun x => x 1) := fun m => getA m 1 _ (by omega) (hdxA.pre.hy 1)
    have gY2 : ∀ m, OxI.idxGetG (m ++ accA) 2 = some (fun x => x 2) := fun m => getA m 2 _ (by omega) (hdxA.pre.hy 2)
    have gY3 : ∀ m, OxI.idxGetG (m ++ accA) 3 = some (fun x => x 3) := fun m => getA m 3 _ (by omega) (hdxA.pre.hy 3)
    have gY4 : ∀ m, OxI.idxGetG (m ++ accA) 4 = some (fun x => x 4) := fun m => getA m 4 _ (by omega) (hdxA.pre.hy 4)
    have gY5 : ∀ m, OxI.idxGetG (m ++ accA) 5 = some (fun x => x 5) := fun m => getA m 5 _ (by omega) (hdxA.pre.hy 5)
    have gX0 : ∀ m, OxI.idxGetG (m ++ accA) 6 = some (fun x => x 0 * x 0) := fun m => getA m 6 _ (by omega) (hdxA.pre.hx 0)
    have gX1 : ∀ m, OxI.idxGetG (m ++ accA) 7 = some (fun x => x 1 * x 1) := fun m => getA m 7 _ (by omega) (hdxA.pre.hx 1)
    have gX2 : ∀ m, OxI.idxGetG (m ++ accA) 8 = some (fun x => x 2 * x 2) := fun m => getA m 8 _ (by omega) (hdxA.pre.hx 2)
    have gX3 : ∀ m, OxI.idxGetG (m ++ accA) 9 = some (fun x => x 3 * x 3) := fun m => getA m 9 _ (by omega) (hdxA.pre.hx 3)
    have gX4 : ∀ m, OxI.idxGetG (m ++ accA) 10 = some (fun x => x 4 * x 4) := fun m => getA m 10 _ (by omega) (hdxA.pre.hx 4)
    have gX5 : ∀ m, OxI.idxGetG (m ++ accA) 11 = some (fun x => x 5 * x 5) := fun m => getA m 11 _ (by omega) (hdxA.pre.hx 5)
    have g0 : ∀ m, OxI.idxGetG (m ++ accA) 12 = some (fun _ => (0 : ℝ)) := fun m => getA m 12 _ (by omega) hc0_A
    have g2 : ∀ m, OxI.idxGetG (m ++ accA) 14 = some (fun _ => (2 : ℝ)) := fun m => getA m 14 _ (by omega) hdxA.pre.hc2
    have g4 : ∀ m, OxI.idxGetG (m ++ accA) 16 = some (fun _ => (4 : ℝ)) := fun m => getA m 16 _ (by omega) hc4_A
    have gD : ∀ m, OxI.idxGetG (m ++ accA) 37 = some deltaXY := fun m => getA m 37 _ (by omega) hdxA.pre.hD
    have gG1 : ∀ m, OxI.idxGetG (m ++ accA) 47 = some (fun _ => gchi1R) := fun m => getA m 47 _ (by omega) hdxA.pre.hGchi1
    have gNG : ∀ m, OxI.idxGetG (m ++ accA) 103 = some fNegG := fun m => getA m 103 _ (by omega) hngA
    have gdX0 : ∀ m, OxI.idxGetG (m ++ accA) 57 = some (dXPartY 0) := fun m => getA m 57 _ (by omega) hdxA.hdx0
    have gdX1 : ∀ m, OxI.idxGetG (m ++ accA) 66 = some (dXPartY 1) := fun m => getA m 66 _ (by omega) hdxA.hdx1
    have gdX2 : ∀ m, OxI.idxGetG (m ++ accA) 75 = some (dXPartY 2) := fun m => getA m 75 _ (by omega) hdxA.hdx2
    have gdX3 : ∀ m, OxI.idxGetG (m ++ accA) 84 = some (dXPartY 3) := fun m => getA m 84 _ (by omega) hdxA.hdx3
    have gdX5 : ∀ m, OxI.idxGetG (m ++ accA) 102 = some (dXPartY 5) := fun m => getA m 102 _ (by omega) hdxA.hdx5
    have gC0 : ∀ m, OxI.idxGetG (m ++ accA) c0 = some (oxDerivCoef cfg 0) := fun m => getA m c0 _ (by omega) h_c0
    have gC2 : ∀ m, OxI.idxGetG (m ++ accA) c2 = some (oxDerivCoef cfg 2) := fun m => getA m c2 _ (by omega) h_c2
    have gC3 : ∀ m, OxI.idxGetG (m ++ accA) c3 = some (oxDerivCoef cfg 3) := fun m => getA m c3 _ (by omega) h_c3
    have gC4 : ∀ m, OxI.idxGetG (m ++ accA) c4 = some (oxDerivCoef cfg 4) := fun m => getA m c4 _ (by omega) h_c4
    have gC5 : ∀ m, OxI.idxGetG (m ++ accA) c5 = some (oxDerivCoef cfg 5) := fun m => getA m c5 _ (by omega) h_c5
    have gIUa : ∀ m, OxI.idxGetG (m ++ accA) (r + 0) = some s0 := fun m => getA m (r + 0) _ (by omega) h_invUa
    have gIUb : ∀ m, OxI.idxGetG (m ++ accA) (r + 1) = some s1 := fun m => getA m (r + 1) _ (by omega) h_invUb
    have gCD0 : ∀ m, OxI.idxGetG (m ++ accA) (r + 8) = some s8 := fun m => getA m (r + 8) _ (by omega) h_cd0
    have gCD5 : ∀ m, OxI.idxGetG (m ++ accA) (r + 13) = some s13 := fun m => getA m (r + 13) _ (by omega) h_cd5
    have gTA : ∀ m, OxI.idxGetG (m ++ accA) (r + 17) = some s17 := fun m => getA m (r + 17) _ (by omega) h_termA
    have gCD2 : ∀ m, OxI.idxGetG (m ++ accA) (r + 21) = some s21 := fun m => getA m (r + 21) _ (by omega) h_cd2
    have gCD3 : ∀ m, OxI.idxGetG (m ++ accA) (r + 26) = some s26 := fun m => getA m (r + 26) _ (by omega) h_cd3
    have gTB : ∀ m, OxI.idxGetG (m ++ accA) (r + 30) = some s30 := fun m => getA m (r + 30) _ (by omega) h_termB
    have gCV : ∀ m, OxI.idxGetG (m ++ accA) (r + 33) = some s33 := fun m => getA m (r + 33) _ (by omega) h_cVol
    have gA1 : ∀ m, OxI.idxGetG (m ++ accA) (r + 36) = some s36 := fun m => getA m (r + 36) _ (by omega) h_alg1
    refine ⟨u89, [u88, u87, u86, u85, u84, u83, u82, u81, u80, u79, u78, u77, u76, u75,
        u74, u73, u72, u71, u70, u69, u68, u67, u66, u65, u64, u63, u62, u61, u60, u59, u58,
        u57, u56, u55, u54, u53, u52, u51, u50, u49, u48, u47, u46, u45, u44, u43, u42, u41,
        u40, u39, u38, u37, u36, u35, u34, u33, u32, u31, u30, u29, u28, u27, u26, u25, u24,
        u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6,
        u5, u4, u3, u2, u1, u0] ++ accA, ?_, ?_⟩
    · unfold d2WingTailNodes mk2 mkc
      dsimp only []
      rw [show accA = [] ++ accA from rfl]
      refine hstep _ _ _ _ _ u0 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gD]) _ _ <|
        hstep _ _ _ _ _ u1 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gG1, gNG]) _ _ <|
        hstep _ _ _ _ _ u2 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gY1, g2]) _ _ <|
        hstep _ _ _ _ _ u3 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gX3, gX4]) _ _ <|
        hstep _ _ _ _ _ u4 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 3 (by simp), gX5]; rfl) _ _ <|
        hstep _ _ _ _ _ u5 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 2 (by simp), stepT _ 4 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u6 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gY1, gX4]) _ _ <|
        hstep _ _ _ _ _ u7 (by simp only [evalOxFun6I, evalNodeFunI]; rw [hqM4]) _ _ <|
        hstep _ _ _ _ _ u8 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 6 (by simp), stepT _ 7 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u9 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gX5, gX4]) _ _ <|
        hstep _ _ _ _ _ u10 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 9 (by simp), gX3]; rfl) _ _ <|
        hstep _ _ _ _ _ u11 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 2 (by simp), stepT _ 10 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u12 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gX0, gX4]) _ _ <|
        hstep _ _ _ _ _ u13 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 12 (by simp), gX2]; rfl) _ _ <|
        hstep _ _ _ _ _ u14 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 2 (by simp), stepT _ 13 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u15 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gX2, gX4]) _ _ <|
        hstep _ _ _ _ _ u16 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 15 (by simp), gX0]; rfl) _ _ <|
        hstep _ _ _ _ _ u17 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 2 (by simp), stepT _ 16 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u18 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gY1, g4]) _ _ <|
        hstep _ _ _ _ _ u19 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gX0, gX5]) _ _ <|
        hstep _ _ _ _ _ u20 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 19 (by simp), gX1]; rfl) _ _ <|
        hstep _ _ _ _ _ u21 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 18 (by simp), stepT _ 20 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u22 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gX2, gX3]) _ _ <|
        hstep _ _ _ _ _ u23 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 22 (by simp), gX1]; rfl) _ _ <|
        hstep _ _ _ _ _ u24 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 18 (by simp), stepT _ 23 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u25 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gY4, stepT _ 1 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u26 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gC4, stepT _ 25 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u27 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 26 (by simp), gY4]; rfl) _ _ <|
        hstep _ _ _ _ _ u28 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gY0, stepT _ 1 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u29 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gC0, stepT _ 28 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u30 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 29 (by simp), gY0]; rfl) _ _ <|
        hstep _ _ _ _ _ u31 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 30 (by simp), gdX2]; rfl) _ _ <|
        hstep _ _ _ _ _ u32 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gCD0, gY0]) _ _ <|
        hstep _ _ _ _ _ u33 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 32 (by simp), stepT _ 11 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u34 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 31 (by simp), stepT _ 33 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u35 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gY5, stepT _ 1 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u36 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gC5, stepT _ 35 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u37 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 36 (by simp), gY5]; rfl) _ _ <|
        hstep _ _ _ _ _ u38 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 37 (by simp), gdX3]; rfl) _ _ <|
        hstep _ _ _ _ _ u39 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gCD5, gY5]) _ _ <|
        hstep _ _ _ _ _ u40 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 39 (by simp), stepT _ 14 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u41 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 38 (by simp), stepT _ 40 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u42 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 34 (by simp), stepT _ 41 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u43 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gY2, stepT _ 1 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u44 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gC2, stepT _ 43 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u45 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 44 (by simp), gY2]; rfl) _ _ <|
        hstep _ _ _ _ _ u46 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 45 (by simp), gdX0]; rfl) _ _ <|
        hstep _ _ _ _ _ u47 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gCD2, gY2]) _ _ <|
        hstep _ _ _ _ _ u48 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 47 (by simp), stepT _ 5 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u49 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 46 (by simp), stepT _ 48 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u50 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gY3, stepT _ 1 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u51 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gC3, stepT _ 50 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u52 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 51 (by simp), gY3]; rfl) _ _ <|
        hstep _ _ _ _ _ u53 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 52 (by simp), gdX5]; rfl) _ _ <|
        hstep _ _ _ _ _ u54 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gCD3, gY3]) _ _ <|
        hstep _ _ _ _ _ u55 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 54 (by simp), stepT _ 17 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u56 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 53 (by simp), stepT _ 55 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u57 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 49 (by simp), stepT _ 56 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u58 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gTA, stepT _ 21 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u59 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 42 (by simp), stepT _ 58 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u60 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 59 (by simp), gIUa]; rfl) _ _ <|
        hstep _ _ _ _ _ u61 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gTB, stepT _ 24 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u62 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 57 (by simp), stepT _ 61 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u63 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 62 (by simp), gIUb]; rfl) _ _ <|
        hstep _ _ _ _ _ u64 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 27 (by simp), stepT _ 60 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u65 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 64 (by simp), stepT _ 63 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u66 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 65 (by simp), g2]; rfl) _ _ <|
        hstep _ _ _ _ _ u67 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gY1, stepT _ 8 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u68 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gdX1, stepT _ 67 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u69 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 68 (by simp), gCV]; rfl) _ _ <|
        hstep _ _ _ _ _ u70 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 69 (by simp), stepT _ 66 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u71 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gY1, gdX1]) _ _ <|
        hstep _ _ _ _ _ u72 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 71 (by simp), stepT _ 0 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u73 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gA1, stepT _ 72 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u74 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 70 (by simp), stepT _ 73 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u75 (by simp only [evalOxFun6I, evalNodeFunI]; rw [hqM2]) _ _ <|
        hstep _ _ _ _ _ u76 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 1 (by simp), stepT _ 75 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u77 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gX0, gdX2]) _ _ <|
        hstep _ _ _ _ _ u78 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gX5, gdX3]) _ _ <|
        hstep _ _ _ _ _ u79 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 77 (by simp), stepT _ 78 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u80 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 79 (by simp), gIUa]; rfl) _ _ <|
        hstep _ _ _ _ _ u81 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gX2, gdX0]) _ _ <|
        hstep _ _ _ _ _ u82 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gX3, gdX5]) _ _ <|
        hstep _ _ _ _ _ u83 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 81 (by simp), stepT _ 82 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u84 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 83 (by simp), gIUb]; rfl) _ _ <|
        hstep _ _ _ _ _ u85 (by simp only [evalOxFun6I, evalNodeFunI]; rw [gX4, stepT _ 80 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u86 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 85 (by simp), stepT _ 84 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u87 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 76 (by simp), stepT _ 86 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u88 (by simp only [evalOxFun6I, evalNodeFunI]; rw [stepT _ 74 (by simp), stepT _ 87 (by simp)]; rfl) _ _ <|
        hstep _ _ _ _ _ u89 (by simp only [evalOxFun6I, evalNodeFunI]; rw [g0, stepT _ 88 (by simp)]; rfl) _ _ rfl
    · intro x
      -- Definitional equality (instant!)
      rfl
  obtain ⟨fOut, restT, hfT, heqT⟩ := htail90
  -- Stitch the complete append chain for `mkOxD2WingNodes cfg`!
  have h105_1 : 105 + cm0.length = accK0.length := by simp [accK0, hlH]; omega
  have h105_2 : accK0.length + cm1.length = accK1.length := by simp [accK1]; omega
  have h105_3 : accK1.length + cm2.length = accK2.length := by simp [accK2]; omega
  have h105_4 : accK2.length + cm3.length = accK3.length := by simp [accK3]; omega
  have h105_5 : accK3.length + cm4.length = accK4.length := by simp [accK4]; omega
  have h105_6 : accK4.length + cm5.length = bAlg := by simp [bAlg, accP]; omega
  have hfk0' : FoldI evalOxFun6I (derivCoefBlock (cfg.lmMask 0) true  0 103 104 105) accH = some accK0 := by
    rw [← hlH]; exact hfk0
  have hfk1' : FoldI evalOxFun6I (derivCoefBlock (cfg.lmMask 1) false 1 103 104 accK0.length) accK0 = some accK1 := hfk1
  have hfk2' : FoldI evalOxFun6I (derivCoefBlock (cfg.lmMask 2) false 2 103 104 accK1.length) accK1 = some accK2 := hfk2
  have hfk3' : FoldI evalOxFun6I (derivCoefBlock (cfg.lmMask 3) false 3 103 104 accK2.length) accK2 = some accK3 := hfk3
  have hfk4' : FoldI evalOxFun6I (derivCoefBlock (cfg.lmMask 4) false 4 103 104 accK3.length) accK3 = some accK4 := hfk4
  have hfk5' : FoldI evalOxFun6I (derivCoefBlock (cfg.lmMask 5) false 5 103 104 accK4.length) accK4 = some accP := hfk5
  have hlk0' : (derivCoefBlock (cfg.lmMask 0) true  0 103 104 105).length = cm0.length := by rw [← hlH]; exact hlk0.symm
  have hlk1' : (derivCoefBlock (cfg.lmMask 1) false 1 103 104 accK0.length).length = cm1.length := hlk1.symm
  have hlk2' : (derivCoefBlock (cfg.lmMask 2) false 2 103 104 accK1.length).length = cm2.length := hlk2.symm
  have hlk3' : (derivCoefBlock (cfg.lmMask 3) false 3 103 104 accK2.length).length = cm3.length := hlk3.symm
  have hlk4' : (derivCoefBlock (cfg.lmMask 4) false 4 103 104 accK3.length).length = cm4.length := hlk4.symm
  have hlk5' : (derivCoefBlock (cfg.lmMask 5) false 5 103 104 accK4.length).length = cm5.length := hlk5.symm
  have hfoldPre : FoldI evalOxFun6I
      ((derivPreludeNodes false OxI.dZero OxI.dZero OxI.dZero OxI.dZero ++ dxAllNodes) ++
       [mkc (if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩), mkc cfg.cB] ++
       derivCoefBlock (cfg.lmMask 0) true  0 103 104 105 ++
       derivCoefBlock (cfg.lmMask 1) false 1 103 104 accK0.length ++
       derivCoefBlock (cfg.lmMask 2) false 2 103 104 accK1.length ++
       derivCoefBlock (cfg.lmMask 3) false 3 103 104 accK2.length ++
       derivCoefBlock (cfg.lmMask 4) false 4 103 104 accK3.length ++
       derivCoefBlock (cfg.lmMask 5) false 5 103 104 accK4.length) [] = some accP :=
    fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain hf0 hf1) hfHead)
        hfk0') hfk1') hfk2') hfk3') hfk4') hfk5'
  have hfoldAlg : FoldI evalOxFun6I
      (derivAlgBody cfg 1 4 66 0 5 75 84 2 3 57 102 c4 c0 c5 c2 c3 c1 bAlg) accP = some accA := by
    unfold derivAlgBody
    have hUa' : FoldI evalOxFun6I (heronUpsNodes 1 0 5 bAlg) accP = some acc1' := hfUa
    have hUb' : FoldI evalOxFun6I (heronUpsNodes 1 2 3 (bAlg + 10)) acc1' = some acc2 := by
      rw [← hl1']; exact hfUb
    exact fold_append_chain (fold_append_chain hUa' hUb') hfAlgTail
  have htot := fold_append_chain (fold_append_chain hfoldPre hfoldAlg) hfT
  refine ⟨fOut, restT, ?_, heqT⟩
  unfold mkOxD2WingNodes
  dsimp only []
  simp only [hlk0', h105_1, hlk1', h105_2, hlk2', h105_3, hlk3', h105_4, hlk4', h105_5, hlk5', h105_6]
  have hc0_e : accK0.length - 1 = c0 := by dsimp only [c0]; omega
  have hc1_e : accK1.length - 1 = c1 := by dsimp only [c1]; omega
  have hc2_e : accK2.length - 1 = c2 := by dsimp only [c2]; omega
  have hc3_e : accK3.length - 1 = c3 := by dsimp only [c3]; omega
  have hc4_e : accK4.length - 1 = c4 := by dsimp only [c4]; omega
  have hc5_e : bAlg - 1 = c5 := by dsimp only [c5]; omega
  rw [hc0_e, hc1_e, hc2_e, hc3_e, hc4_e, hc5_e]
  simpa only [List.append_assoc] using htot

theorem mkOxD2WingNodes_vocab (cfg : OxDebtCfg) :
    ∀ nd ∈ mkOxD2WingNodes cfg, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd
  -- Prefix `derivPreludeNodes .. ++ dxAllNodes ++ head ++ k0..k5 ++ alg` is identical to `mkOxDerivNodes .d2` prefix,
  -- and `d2WingTailNodes` uses ONLY ops `{0, 2, 3, 4, 5}`!
  unfold mkOxD2WingNodes at hnd
  simp only [List.mem_append] at hnd
  have hpre_v : ∀ m ∈ derivPreludeNodes false OxI.dZero OxI.dZero OxI.dZero OxI.dZero, m.op ≤ 7 ∨ m.op = 11 := by
    intro m hm; unfold derivPreludeNodes at hm; simp [mk2, mkc, mk7] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)
  have hdx1_v : ∀ i1 i2 i3 i4 i5 i6 b, ∀ m ∈ dxOneNodes i1 i2 i3 i4 i5 i6 b, m.op ≤ 7 ∨ m.op = 11 := by
    intro _ _ _ _ _ _ _ m hm; unfold dxOneNodes at hm; simp [mk2] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)
  have hdx_v : ∀ m ∈ dxAllNodes, m.op ≤ 7 ∨ m.op = 11 := by
    intro m hm; unfold dxAllNodes at hm; simp only [List.mem_append] at hm
    rcases hm with (((((h|h)|h)|h)|h)|h) <;> exact hdx1_v _ _ _ _ _ _ _ m h
  have hcb_v : ∀ il iz k n b base, ∀ m ∈ derivCoefBlock il iz k n b base, m.op ≤ 7 ∨ m.op = 11 := by
    intro il iz k n b base m hm; unfold derivCoefBlock at hm
    cases il <;> cases iz <;> (simp [mk2] at hm; rcases hm with rfl|rfl|rfl|rfl <;> (dsimp only; decide))
  have hhu_v : ∀ a b c base, ∀ m ∈ heronUpsNodes a b c base, m.op ≤ 7 ∨ m.op = 11 := by
    intro _ _ _ _ m hm; unfold heronUpsNodes at hm; simp [mk2] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)
  have halg_v : ∀ j o dx a1 a2 da1 da2 b1 b2 db1 db2 co ca1 ca2 cb1 cb2 cj base,
      ∀ m ∈ derivAlgBody cfg j o dx a1 a2 da1 da2 b1 b2 db1 db2 co ca1 ca2 cb1 cb2 cj base, m.op ≤ 7 ∨ m.op = 11 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hm; unfold derivAlgBody at hm
    simp only [List.mem_append] at hm
    rcases hm with (h|h)|h
    · exact hhu_v _ _ _ _ m h
    · exact hhu_v _ _ _ _ m h
    · simp [mk2, mkc] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)
  rcases hnd with ((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact hpre_v nd h
  · exact hdx_v nd h
  · simp [mkc] at h; rcases h with rfl | rfl <;> (dsimp only; decide)
  · exact hcb_v _ _ _ _ _ _ nd h
  · exact hcb_v _ _ _ _ _ _ nd h
  · exact hcb_v _ _ _ _ _ _ nd h
  · exact hcb_v _ _ _ _ _ _ nd h
  · exact hcb_v _ _ _ _ _ _ nd h
  · exact hcb_v _ _ _ _ _ _ nd h
  · exact halg_v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd h
  · unfold d2WingTailNodes at h; simp [mk2, mkc] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; decide)

/-- **ONE-SHOT `d2` WING CONCAVITY POSITIVITY THEOREM**:
Given `checkD2WingBatch = true` across all batches and `checkPlainTree = true`, proves
`0 < oxD2WingTarget cfg x` everywhere on `root`. -/
theorem oxD2Wing_pos_of_compact (cfg : OxDebtCfg) (root : CBox6)
    (batches : List (List LeafD2)) (tree : CompactTree)
    (hbatches : ∀ b ∈ batches, checkD2WingBatch cfg root b = true)
    (htree : checkPlainTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root tree = true) :
    ∀ x, root.mem x → 0 < oxD2WingTarget cfg x := by
  obtain ⟨ff, fs, hfoldF, heqF⟩ := mkOxD2WingNodes_eval cfg
  have hcert : ∀ idx (h : idx < ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray).size),
      ∀ x, (((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx]).mem x →
        0 < oxD2WingTarget cfg x := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx] ∈
        batches.flatten.map (fun lf => CBox6.mk lf.lo lf.hi) := by simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    rw [← hbox_eq] at hx
    have hlf := List.all_eq_true.mp (hbatches b hb_mem) lf hlf_b
    unfold checkD2WingLeaf at hlf
    simp only [Bool.and_eq_true] at hlf
    obtain ⟨⟨_, hval⟩, hpack⟩ := hlf
    have hpos := pCheckFuseSymK2S_pos_ox
      (lo := lf.lo) (hi := lf.hi) (cert := mkOxD2WingCert cfg lf) (wp := wpOfLeafD2 lf)
      hval (fun _ => rfl) (fun i => PJet96.qrVal_le_packQRup (qrRad (lf.lo i) (lf.hi i)))
      (mkOxD2WingNodes_vocab cfg) hfoldF hpack x hx
    rwa [heqF x] at hpos
  exact checkPlainTree_sound_gen _ _ hcert tree root htree

/-! ## 5. Universal `6D → 7 Canonical V4 Wing Corners` Collapse Theorems -/

theorem checkDerivRootCoreB_eq (cfg : OxDebtCfg) (root : CBox6) :
    checkDerivRootCoreB cfg root = checkDerivRootB cfg root := rfl

theorem coord_le_28284_of_checkDerivRootB (cfg : OxDebtCfg) (root : CBox6)
    (h : checkDerivRootB cfg root = true) :
    ∀ x, root.mem x → ∀ i : Fin 6, x i ≤ 28284 / 10000 := by
  unfold checkDerivRootB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  intro x hx i
  have hi := (h.2 i (List.mem_finRange i)).1.2
  have hq := (qrVal_le _ _).mp hi
  rw [show qrVal (⟨28284, 9999⟩ : OxI.QR) = (28284 : ℚ) / 10000 by norm_num [qrVal]] at hq
  have hq' : (qrVal (root.hi i) : ℝ) ≤ (((28284 : ℚ) / 10000 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hq'
  exact le_trans (hx i).2 hq'

private theorem ox_wing_collapse_y2_gen (cfg : OxDebtCfg) (root : CBox6)
    (hroot : DerivRootCond cfg root)
    (hleU : ∀ x, root.mem x → ∀ i : Fin 6, x i ≤ 28284 / 10000)
    (hmask1 : cfg.lmMask 1 = true)
    (hlo1 : root.lo 1 = wLoQR) (hhi1 : root.hi 1 = wHiQR)
    (cut : ℝ) (hcut_lo : (qrVal wLoQR : ℝ) ≤ cut) (hcut_hi : cut ≤ (qrVal wHiQR : ℝ))
    (hd1 : ∀ x, root.mem x → (qrVal wLoQR : ℝ) < x 1 → x 1 < cut → 0 ≤ oxDerivTarget .d2 cfg x)
    (hd2 : ∀ x, root.mem x → cut ≤ x 1 → 0 ≤ oxD2WingTarget cfg x)
    {x : Fin 6 → ℝ} (hx : root.mem x) :
    min (oxGenFCfg cfg (Function.update x 1 (qrVal wLoQR : ℝ)))
        (oxGenFCfg cfg (Function.update x 1 (qrVal wHiQR : ℝ))) ≤ oxGenFCfg cfg x := by
  set a : ℝ := (qrVal wLoQR : ℝ)
  set b : ℝ := (qrVal wHiQR : ℝ)
  have hb_lt : b < 2 * h0 := by
    dsimp only [b, wHiQR]; rw [qrVal_eq_div]; unfold h0; norm_num
  have hmem_t : ∀ t ∈ Set.Icc a b, root.mem (Function.update x 1 t) := by
    intro t ht i
    by_cases hi : i = 1
    · subst hi; simp only [Function.update_self, CBox6.mem, hlo1, hhi1]; exact ht
    · simp only [Function.update_of_ne hi]; exact hx i
  have hf_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s => oxGenFCfg cfg (Function.update x 1 s))
        (oxDerivTarget .d2 cfg (Function.update x 1 t) / Real.sqrt (deltaXY (Function.update x 1 t))) t := by
    intro t ht
    have hmt := hmem_t t ht
    have hD : 0 < deltaXY (Function.update x 1 t) := by unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
    have h1lt : Function.update x 1 t 1 < 2 * h0 := by simp only [Function.update_self]; linarith [ht.2, hb_lt]
    have hupd : (fun s => oxGenFCfg cfg (Function.update x 1 s)) =
        (fun s => oxGenFCfg cfg (Function.update (Function.update x 1 t) 1 s)) := by
      funext s; simp [Function.update_idem]
    rw [hupd]
    simpa only [Function.update_self] using
      oxGenFCfg_hasDerivAt_y2 cfg (Function.update x 1 t) hmask1 (hroot.coord_pos _ hmt) hD (hroot.lm_ok _ hmt) h1lt
  have hmono : ∀ t ∈ Set.Ioo a cut,
      0 ≤ oxDerivTarget .d2 cfg (Function.update x 1 t) / Real.sqrt (deltaXY (Function.update x 1 t)) := by
    intro t ht
    have hmt := hmem_t t ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) hcut_hi⟩
    exact div_nonneg (hd1 _ hmt (by simp only [Function.update_self]; exact ht.1)
      (by simp only [Function.update_self]; exact ht.2)) (Real.sqrt_nonneg _)
  have hconc : ∀ t ∈ Set.Icc cut b, ∃ d : ℝ,
      HasDerivAt (fun s => oxDerivTarget .d2 cfg (Function.update x 1 s) / Real.sqrt (deltaXY (Function.update x 1 s))) d t ∧
      d ≤ 0 := by
    intro t ht
    have hmt := hmem_t t ⟨le_trans hcut_lo ht.1, ht.2⟩
    have hD : 0 < deltaXY (Function.update x 1 t) := by unfold deltaXY; linarith [hroot.delta_ge50 _ hmt]
    have hge2 := hroot.coord_ge2 _ hmt
    have huU := hleU _ hmt
    have hUa : 0 < upsX (Function.update x 1 t 1 * Function.update x 1 t 1)
                        (Function.update x 1 t 0 * Function.update x 1 t 0)
                        (Function.update x 1 t 5 * Function.update x 1 t 5) :=
      upsX_pos_of_bounds (hge2 1) (huU 1) (hge2 0) (huU 0) (hge2 5) (huU 5)
    have hUb : 0 < upsX (Function.update x 1 t 1 * Function.update x 1 t 1)
                        (Function.update x 1 t 2 * Function.update x 1 t 2)
                        (Function.update x 1 t 3 * Function.update x 1 t 3) :=
      upsX_pos_of_bounds (hge2 1) (huU 1) (hge2 2) (huU 2) (hge2 3) (huU 3)
    have hupd : (fun s => oxDerivTarget .d2 cfg (Function.update x 1 s) / Real.sqrt (deltaXY (Function.update x 1 s))) =
        (fun s => oxDerivTarget .d2 cfg (Function.update (Function.update x 1 t) 1 s) /
                  Real.sqrt (deltaXY (Function.update (Function.update x 1 t) 1 s))) := by
      funext s; simp [Function.update_idem]
    rw [hupd]
    have hd2_at := oxDeriv2_hasDerivAt_y2 cfg (Function.update x 1 t) hmask1 (hroot.coord_pos _ hmt) hD hUa hUb
    refine ⟨-oxD2WingTarget cfg (Function.update x 1 t) / Real.sqrt (deltaXY (Function.update x 1 t)),
            by simpa only [Function.update_self] using hd2_at, ?_⟩
    have hpos_d2 : 0 ≤ oxD2WingTarget cfg (Function.update x 1 t) := hd2 _ hmt (by simp only [Function.update_self]; exact ht.1)
    have hneg : -oxD2WingTarget cfg (Function.update x 1 t) ≤ 0 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg hneg (Real.sqrt_nonneg _)
  have hx1 : x 1 ∈ Set.Icc a b := by
    have h1 := hx 1; simp only [CBox6.mem, hlo1, hhi1] at h1; exact h1
  have hres := min_le_of_mono_then_concave hcut_lo hcut_hi hf_deriv hmono hconc (x 1) hx1
  simpa only [Function.update_eq_self] using hres

/-- Canonical 6-vector at `(y1, corner k, y4)`! -/
noncomputable def cornerVec6 (k : Fin 7) (y1 y4 : ℝ) : Fin 6 → ℝ :=
  let w := cornerWingsQR k
  vec6 y1 (qrVal w.1 : ℝ) (qrVal w.2.1 : ℝ) y4 (qrVal w.2.2.1 : ℝ) (qrVal w.2.2.2 : ℝ)

/-- **POINTWISE UNIVERSAL 6D → 7 CANONICAL V4 WING CORNERS COLLAPSE**:
If `x ∈ tBox root`, `root` satisfies `checkDerivRootB`, `∂F/∂y2 ≥ 0` on `(wLo, cut)` and
`∂²F/∂y2² ≤ 0` on `[cut, wHi]`, then positivity at the 7 V4 corners for THIS `(x 0, x 3)` implies
`0 < oxGenFCfg cfg x`! Works directly for ANY sub-slice `(y1, y4) ∈ [a1,b1] × [a4,b4] ⊆ root`! -/
theorem ox_wing_collapse_7corners_pt (cfg : OxDebtCfg) (root : CBox6)
    (hrootB : checkDerivRootB cfg root = true) (hmask1 : cfg.lmMask 1 = true)
    (hloW : root.lo 1 = wLoQR ∧ root.lo 2 = wLoQR ∧ root.lo 4 = wLoQR ∧ root.lo 5 = wLoQR)
    (hhiW : root.hi 1 = wHiQR ∧ root.hi 2 = wHiQR ∧ root.hi 4 = wHiQR ∧ root.hi 5 = wHiQR)
    (cut : ℝ) (hcut_lo : (qrVal wLoQR : ℝ) ≤ cut) (hcut_hi : cut ≤ (qrVal wHiQR : ℝ))
    (hd1 : ∀ x, root.mem x → (qrVal wLoQR : ℝ) < x 1 → x 1 < cut → 0 ≤ oxDerivTarget .d2 cfg x)
    (hd2 : ∀ x, root.mem x → cut ≤ x 1 → 0 ≤ oxD2WingTarget cfg x)
    {x : Fin 6 → ℝ} (hx : root.mem x)
    (hcorners : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k (x 0) (x 3))) :
    0 < oxGenFCfg cfg x := by
  have hroot := derivRootCond_of_checkDerivRootB cfg root hrootB
  have hleU := coord_le_28284_of_checkDerivRootB cfg root hrootB
  set a : ℝ := (qrVal wLoQR : ℝ)
  set b : ℝ := (qrVal wHiQR : ℝ)
  have hab : a ≤ b := le_trans hcut_lo hcut_hi
  have hmem_perm : ∀ (p : Fin 3) {y : Fin 6 → ℝ}, root.mem y → root.mem (fun i => y (oxIdxOf p i)) := by
    intro p y hy i
    match p with
    | ⟨0, _⟩ =>
      fin_cases i
      · exact hy 0
      · dsimp [oxIdxOf, cOxIdx1, vec6, CBox6.mem]; rw [hloW.1, ← hloW.2.1, hhiW.1, ← hhiW.2.1]; exact hy 2
      · dsimp [oxIdxOf, cOxIdx1, vec6, CBox6.mem]; rw [hloW.2.1, ← hloW.1, hhiW.2.1, ← hhiW.1]; exact hy 1
      · exact hy 3
      · dsimp [oxIdxOf, cOxIdx1, vec6, CBox6.mem]; rw [hloW.2.2.1, ← hloW.2.2.2, hhiW.2.2.1, ← hhiW.2.2.2]; exact hy 5
      · dsimp [oxIdxOf, cOxIdx1, vec6, CBox6.mem]; rw [hloW.2.2.2, ← hloW.2.2.1, hhiW.2.2.2, ← hhiW.2.2.1]; exact hy 4
    | ⟨1, _⟩ =>
      fin_cases i
      · exact hy 0
      · dsimp [oxIdxOf, cOxIdx2, vec6, CBox6.mem]; rw [hloW.1, ← hloW.2.2.1, hhiW.1, ← hhiW.2.2.1]; exact hy 4
      · dsimp [oxIdxOf, cOxIdx2, vec6, CBox6.mem]; rw [hloW.2.1, ← hloW.2.2.2, hhiW.2.1, ← hhiW.2.2.2]; exact hy 5
      · exact hy 3
      · dsimp [oxIdxOf, cOxIdx2, vec6, CBox6.mem]; rw [hloW.2.2.1, ← hloW.1, hhiW.2.2.1, ← hhiW.1]; exact hy 1
      · dsimp [oxIdxOf, cOxIdx2, vec6, CBox6.mem]; rw [hloW.2.2.2, ← hloW.2.1, hhiW.2.2.2, ← hhiW.2.1]; exact hy 2
    | ⟨2, _⟩ =>
      fin_cases i
      · exact hy 0
      · dsimp [oxIdxOf, cOxIdx3, vec6, CBox6.mem]; rw [hloW.1, ← hloW.2.2.2, hhiW.1, ← hhiW.2.2.2]; exact hy 5
      · dsimp [oxIdxOf, cOxIdx3, vec6, CBox6.mem]; rw [hloW.2.1, ← hloW.2.2.1, hhiW.2.1, ← hhiW.2.2.1]; exact hy 4
      · exact hy 3
      · dsimp [oxIdxOf, cOxIdx3, vec6, CBox6.mem]; rw [hloW.2.2.1, ← hloW.2.1, hhiW.2.2.1, ← hhiW.2.1]; exact hy 2
      · dsimp [oxIdxOf, cOxIdx3, vec6, CBox6.mem]; rw [hloW.2.2.2, ← hloW.1, hhiW.2.2.2, ← hhiW.1]; exact hy 1
  -- Per-wing collapse step: for any wing w ∈ {1,2,4,5}, ∃ v ∈ {a, b}, F(update y w v) ≤ F(y)!
  have hstep_w : ∀ (w : Fin 6), (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 5) →
      ∀ (y : Fin 6 → ℝ), root.mem y →
        ∃ v : ℝ, (v = a ∨ v = b) ∧
          root.mem (Function.update y w v) ∧
          oxGenFCfg cfg (Function.update y w v) ≤ oxGenFCfg cfg y := by
    intro w hw y hy
    have hmin_w : min (oxGenFCfg cfg (Function.update y w a)) (oxGenFCfg cfg (Function.update y w b)) ≤ oxGenFCfg cfg y := by
      rcases hw with rfl | rfl | rfl | rfl
      · exact ox_wing_collapse_y2_gen cfg root hroot hleU hmask1 hloW.1 hhiW.1 cut hcut_lo hcut_hi hd1 hd2 hy
      · have h1 := ox_wing_collapse_y2_gen cfg root hroot hleU hmask1 hloW.1 hhiW.1 cut hcut_lo hcut_hi hd1 hd2 (hmem_perm ⟨0, by decide⟩ hy)
        rw [oxGenFCfg_perm_pub cfg ⟨0, by decide⟩ y] at h1
        have hu : ∀ v : ℝ, Function.update (fun i => y (oxIdxOf ⟨0, by decide⟩ i)) 1 v = fun i => (Function.update y 2 v) (oxIdxOf ⟨0, by decide⟩ i) := by
          intro v; funext i; fin_cases i <;> rfl
        rw [hu a, hu b, oxGenFCfg_perm_pub cfg ⟨0, by decide⟩, oxGenFCfg_perm_pub cfg ⟨0, by decide⟩] at h1; exact h1
      · have h1 := ox_wing_collapse_y2_gen cfg root hroot hleU hmask1 hloW.1 hhiW.1 cut hcut_lo hcut_hi hd1 hd2 (hmem_perm ⟨1, by decide⟩ hy)
        rw [oxGenFCfg_perm_pub cfg ⟨1, by decide⟩ y] at h1
        have hu : ∀ v : ℝ, Function.update (fun i => y (oxIdxOf ⟨1, by decide⟩ i)) 1 v = fun i => (Function.update y 4 v) (oxIdxOf ⟨1, by decide⟩ i) := by
          intro v; funext i; fin_cases i <;> rfl
        rw [hu a, hu b, oxGenFCfg_perm_pub cfg ⟨1, by decide⟩, oxGenFCfg_perm_pub cfg ⟨1, by decide⟩] at h1; exact h1
      · have h1 := ox_wing_collapse_y2_gen cfg root hroot hleU hmask1 hloW.1 hhiW.1 cut hcut_lo hcut_hi hd1 hd2 (hmem_perm ⟨2, by decide⟩ hy)
        rw [oxGenFCfg_perm_pub cfg ⟨2, by decide⟩ y] at h1
        have hu : ∀ v : ℝ, Function.update (fun i => y (oxIdxOf ⟨2, by decide⟩ i)) 1 v = fun i => (Function.update y 5 v) (oxIdxOf ⟨2, by decide⟩ i) := by
          intro v; funext i; fin_cases i <;> rfl
        rw [hu a, hu b, oxGenFCfg_perm_pub cfg ⟨2, by decide⟩, oxGenFCfg_perm_pub cfg ⟨2, by decide⟩] at h1; exact h1
    have hmem_v : ∀ v : ℝ, (v = a ∨ v = b) → root.mem (Function.update y w v) := by
      intro v hv i
      by_cases hi : i = w
      · subst hi; simp only [Function.update_self, CBox6.mem]
        have hwl : root.lo i = wLoQR := by rcases hw with h|h|h|h <;> rw [h]; exact hloW.1; exact hloW.2.1; exact hloW.2.2.1; exact hloW.2.2.2
        have hwh : root.hi i = wHiQR := by rcases hw with h|h|h|h <;> rw [h]; exact hhiW.1; exact hhiW.2.1; exact hhiW.2.2.1; exact hhiW.2.2.2
        rw [hwl, hwh]
        rcases hv with rfl | rfl
        · exact ⟨le_rfl, hab⟩
        · exact ⟨hab, le_rfl⟩
      · simp only [Function.update_of_ne hi]; exact hy i
    by_cases hle : oxGenFCfg cfg (Function.update y w a) ≤ oxGenFCfg cfg (Function.update y w b)
    · rw [min_eq_left hle] at hmin_w
      exact ⟨a, Or.inl rfl, hmem_v a (Or.inl rfl), hmin_w⟩
    · rw [min_eq_right (le_of_not_ge hle)] at hmin_w
      exact ⟨b, Or.inr rfl, hmem_v b (Or.inr rfl), hmin_w⟩
  obtain ⟨v1, hv1, hm1, hle1⟩ := hstep_w 1 (Or.inl rfl) x hx
  set y1 := Function.update x 1 v1
  obtain ⟨v2, hv2, hm2, hle2⟩ := hstep_w 2 (Or.inr (Or.inl rfl)) y1 hm1
  set y2 := Function.update y1 2 v2
  obtain ⟨v4, hv4, hm4, hle4⟩ := hstep_w 4 (Or.inr (Or.inr (Or.inl rfl))) y2 hm2
  set y4 := Function.update y2 4 v4
  obtain ⟨v5, hv5, hm5, hle5⟩ := hstep_w 5 (Or.inr (Or.inr (Or.inr rfl))) y4 hm4
  set z := Function.update y4 5 v5
  have hz_le : oxGenFCfg cfg z ≤ oxGenFCfg cfg x := le_trans hle5 (le_trans hle4 (le_trans hle2 hle1))
  have hz_eq : z = vec6 (x 0) v1 v2 (x 3) v4 v5 := by
    funext i; fin_cases i <;> simp [z, y4, y2, y1, vec6, Function.update]
  have hpos_z : 0 < oxGenFCfg cfg z := by
    rw [hz_eq]
    rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> rcases hv4 with rfl | rfl <;> rcases hv5 with rfl | rfl
    · exact hcorners 0
    · rw [← oxGenFCfg_perm_pub cfg ⟨2, by decide⟩]; convert hcorners 1 using 2; funext i; fin_cases i <;> rfl
    · rw [← oxGenFCfg_perm_pub cfg ⟨1, by decide⟩]; convert hcorners 1 using 2; funext i; fin_cases i <;> rfl
    · rw [← oxGenFCfg_perm_pub cfg ⟨1, by decide⟩]; convert hcorners 3 using 2; funext i; fin_cases i <;> rfl
    · rw [← oxGenFCfg_perm_pub cfg ⟨0, by decide⟩]; convert hcorners 1 using 2; funext i; fin_cases i <;> rfl
    · rw [← oxGenFCfg_perm_pub cfg ⟨0, by decide⟩]; convert hcorners 4 using 2; funext i; fin_cases i <;> rfl
    · rw [← oxGenFCfg_perm_pub cfg ⟨0, by decide⟩]; convert hcorners 2 using 2; funext i; fin_cases i <;> rfl
    · rw [← oxGenFCfg_perm_pub cfg ⟨2, by decide⟩]; convert hcorners 5 using 2; funext i; fin_cases i <;> rfl
    · exact hcorners 1
    · exact hcorners 2
    · exact hcorners 4
    · rw [← oxGenFCfg_perm_pub cfg ⟨1, by decide⟩]; convert hcorners 5 using 2; funext i; fin_cases i <;> rfl
    · exact hcorners 3
    · rw [← oxGenFCfg_perm_pub cfg ⟨0, by decide⟩]; convert hcorners 5 using 2; funext i; fin_cases i <;> rfl
    · exact hcorners 5
    · exact hcorners 6
  exact lt_of_lt_of_le hpos_z hz_le

/-- Box-wide specialization of `ox_wing_collapse_7corners_pt`. -/
theorem ox_wing_collapse_7corners_gen (cfg : OxDebtCfg) (root : CBox6)
    (hrootB : checkDerivRootB cfg root = true) (hmask1 : cfg.lmMask 1 = true)
    (hloW : root.lo 1 = wLoQR ∧ root.lo 2 = wLoQR ∧ root.lo 4 = wLoQR ∧ root.lo 5 = wLoQR)
    (hhiW : root.hi 1 = wHiQR ∧ root.hi 2 = wHiQR ∧ root.hi 4 = wHiQR ∧ root.hi 5 = wHiQR)
    (cut : ℝ) (hcut_lo : (qrVal wLoQR : ℝ) ≤ cut) (hcut_hi : cut ≤ (qrVal wHiQR : ℝ))
    (hd1 : ∀ x, root.mem x → (qrVal wLoQR : ℝ) < x 1 → x 1 < cut → 0 ≤ oxDerivTarget .d2 cfg x)
    (hd2 : ∀ x, root.mem x → cut ≤ x 1 → 0 ≤ oxD2WingTarget cfg x)
    (hcorners : ∀ (k : Fin 7) (y1 y4 : ℝ),
      (qrVal (root.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrVal (root.hi 0) : ℝ) →
      (qrVal (root.lo 3) : ℝ) ≤ y4 → y4 ≤ (qrVal (root.hi 3) : ℝ) →
      0 < oxGenFCfg cfg (cornerVec6 k y1 y4)) :
    ∀ x, root.mem x → 0 < oxGenFCfg cfg x := fun x hx =>
  ox_wing_collapse_7corners_pt cfg root hrootB hmask1 hloW hhiW cut hcut_lo hcut_hi hd1 hd2 hx
    (fun k => hcorners k (x 0) (x 3) (hx 0).1 (hx 0).2 (hx 3).1 (hx 3).2)

/-- Pure-concavity pointwise specialization (`cut = wLoQR`): ZERO `d1` hypothesis needed! -/
theorem ox_wing_collapse_7corners_pt_d2 (cfg : OxDebtCfg) (root : CBox6)
    (hrootB : checkDerivRootB cfg root = true) (hmask1 : cfg.lmMask 1 = true)
    (hloW : root.lo 1 = wLoQR ∧ root.lo 2 = wLoQR ∧ root.lo 4 = wLoQR ∧ root.lo 5 = wLoQR)
    (hhiW : root.hi 1 = wHiQR ∧ root.hi 2 = wHiQR ∧ root.hi 4 = wHiQR ∧ root.hi 5 = wHiQR)
    (hd2 : ∀ x, root.mem x → 0 < oxD2WingTarget cfg x)
    {x : Fin 6 → ℝ} (hx : root.mem x)
    (hcorners : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k (x 0) (x 3))) :
    0 < oxGenFCfg cfg x :=
  ox_wing_collapse_7corners_pt cfg root hrootB hmask1 hloW hhiW
    (qrVal wLoQR : ℝ) le_rfl (by dsimp [wLoQR, wHiQR]; rw [qrVal_eq_div, qrVal_eq_div]; norm_num)
    (fun _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
    (fun y hy _ => le_of_lt (hd2 y hy)) hx hcorners

/-- Pure-concavity specialization (`cut = wLoQR`): ZERO `d1` hypothesis needed! -/
theorem ox_wing_collapse_7corners (cfg : OxDebtCfg) (root : CBox6)
    (hrootB : checkDerivRootB cfg root = true) (hmask1 : cfg.lmMask 1 = true)
    (hloW : root.lo 1 = wLoQR ∧ root.lo 2 = wLoQR ∧ root.lo 4 = wLoQR ∧ root.lo 5 = wLoQR)
    (hhiW : root.hi 1 = wHiQR ∧ root.hi 2 = wHiQR ∧ root.hi 4 = wHiQR ∧ root.hi 5 = wHiQR)
    (hd2 : ∀ x, root.mem x → 0 < oxD2WingTarget cfg x)
    (hcorners : ∀ (k : Fin 7) (y1 y4 : ℝ),
      (qrVal (root.lo 0) : ℝ) ≤ y1 → y1 ≤ (qrVal (root.hi 0) : ℝ) →
      (qrVal (root.lo 3) : ℝ) ≤ y4 → y4 ≤ (qrVal (root.hi 3) : ℝ) →
      0 < oxGenFCfg cfg (cornerVec6 k y1 y4)) :
    ∀ x, root.mem x → 0 < oxGenFCfg cfg x :=
  ox_wing_collapse_7corners_gen cfg root hrootB hmask1 hloW hhiW
    (qrVal wLoQR : ℝ) le_rfl (by dsimp [wLoQR, wHiQR]; rw [qrVal_eq_div, qrVal_eq_div]; norm_num)
    (fun _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
    (fun x hx _ => le_of_lt (hd2 x hx)) hcorners

end Kepler.Nli.OxCompact.Masters
