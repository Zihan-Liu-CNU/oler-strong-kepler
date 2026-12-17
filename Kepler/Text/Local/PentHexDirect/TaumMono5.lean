/-
  Kepler.Text.Local.PentHexDirect.TaumMono5

  PURE ANALYTIC + 15-LINE `nlinarith` PROOF OF `TaumMonoY5`!
  Proves `∀ y1..y6` with `y1,y2,y3,y5',y5,y6 ∈ [2, 2.52]`, `y4 ≥ 3.01`, `y5' < y5`, `deltaY ≥ 0`:
    `taum y1 y2 y3 y4 y5' y6 < taum y1 y2 y3 y4 y5 y6`!

  ZERO interval arithmetic, ZERO certificates, ZERO `LocalAuto*` imports, ZERO `Nli` imports!
  Zero `sorry`, zero `native_decide`.
-/
module

public import Kepler.Text.Local.PentHexDirect.VarPoly5

@[expose] public section

open Kepler.Geom Kepler.Text

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Kepler.Text.Local.PentHexDirect

/-! ## 1. Elementary `atn2` & `dihY` Derivatives in `y5` -/

private lemma atn2_eq_arctan_div {x y : ℝ} (hx : 0 < x) :
    atn2 x y = Real.arctan (y / x) := by
  unfold atn2
  split_ifs with h1 h2 h3
  · rfl
  · have hxy : 0 < y / x := div_pos h2 hx
    have hinv := Real.arctan_inv_of_pos hxy
    rw [inv_div] at hinv; linarith
  · have hxy : y / x < 0 := div_neg_of_neg_of_pos h3 hx
    have hinv := Real.arctan_inv_of_neg hxy
    rw [inv_div] at hinv; linarith
  · have hy0 : y = 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h3)
    subst hy0; simp at h1; linarith

/-- Master derivative of `t ↦ π / 2 + arctan (-d4 t / sqrt (4 * c * Δ t))` when `0 < c * Δ t₀`
and `4 * c * Δ t + (d4 t)^2 = U t`! -/
private lemma hasDerivAt_dih_core {d4 Δ : ℝ → ℝ} {d4' Δ' c t₀ : ℝ}
    (hc : 0 < c) (hΔ0 : 0 < Δ t₀)
    (hd4 : HasDerivAt d4 d4' t₀) (hΔ : HasDerivAt Δ Δ' t₀) :
    HasDerivAt (fun t => Real.pi / 2 + atn2 (Real.sqrt (4 * c * Δ t)) (-(d4 t)))
      ((-d4' * (4 * c * Δ t₀) + d4 t₀ * (2 * c * Δ')) /
        (Real.sqrt (4 * c * Δ t₀) * (4 * c * Δ t₀ + d4 t₀ ^ 2))) t₀ := by
  have h4cΔ0 : 0 < 4 * c * Δ t₀ := by positivity
  have hA0 : 0 < Real.sqrt (4 * c * Δ t₀) := Real.sqrt_pos.mpr h4cΔ0
  -- Local agreement with `π / 2 + arctan (-d4 t / sqrt(4 * c * Δ t))`
  have hev : (fun t => Real.pi / 2 + atn2 (Real.sqrt (4 * c * Δ t)) (-(d4 t))) =ᶠ[nhds t₀]
      (fun t => Real.pi / 2 + Real.arctan (-(d4 t) / Real.sqrt (4 * c * Δ t))) := by
    have hcont : ContinuousAt Δ t₀ := hΔ.continuousAt
    filter_upwards [hcont.eventually (lt_mem_nhds hΔ0)] with t ht
    have hAt : 0 < Real.sqrt (4 * c * Δ t) := Real.sqrt_pos.mpr (by positivity)
    rw [atn2_eq_arctan_div hAt]
  apply HasDerivAt.congr_of_eventuallyEq _ hev
  have hA : HasDerivAt (fun t => Real.sqrt (4 * c * Δ t))
      (4 * c * Δ' / (2 * Real.sqrt (4 * c * Δ t₀))) t₀ := by
    have h1 : HasDerivAt (fun t => 4 * c * Δ t) (4 * c * Δ') t₀ := hΔ.const_mul (4 * c)
    exact (Real.hasDerivAt_sqrt h4cΔ0.ne').comp t₀ h1 |>.congr_deriv (by ring)
  have hnum : HasDerivAt (fun t => -(d4 t)) (-d4') t₀ := hd4.neg
  have hq := hnum.div hA hA0.ne'
  have hatan := (Real.hasDerivAt_arctan (-(d4 t₀) / Real.sqrt (4 * c * Δ t₀))).comp t₀ hq
  have hadd := hatan.const_add (Real.pi / 2)
  refine hadd.congr_deriv ?_
  have hAsq : Real.sqrt (4 * c * Δ t₀) ^ 2 = 4 * c * Δ t₀ := Real.sq_sqrt h4cΔ0.le
  have hsum_pos : 0 < 4 * c * Δ t₀ + d4 t₀ ^ 2 := by positivity
  field_simp [hA0.ne', hsum_pos.ne']
  rw [hAsq]; ring

private lemma hasDerivAt_mul_self (y : ℝ) : HasDerivAt (fun t : ℝ => t * t) (2 * y) y := by
  have h := (hasDerivAt_pow 2 y).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (sq t).symm)
  exact h.congr_deriv (by norm_num)

/-- Local copy of `xrr` (avoids any extra imports). -/
private noncomputable def xrr5 (a b c : ℝ) : ℝ := 4 * (c * c - (a - b) * (a - b)) / (a * b)

private lemma upsX_pos_of_edge_bounds {a b c : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) (hc1 : 2 ≤ c) (hc2 : c ≤ 3.01) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
    unfold upsX; ring
  rw [hfac]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < a + b - c := by linarith
  have h3 : 0 < a - b + c := by linarith
  have h4 : 0 < -a + b + c := by linarith
  positivity

private lemma taum_eq_rhoV_sum (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 =
      rhoV y1 * dihY y1 y2 y3 y4 y5 y6 + rhoV y2 * dihY y2 y3 y1 y5 y6 y4 +
      rhoV y3 * dihY y3 y1 y2 y6 y4 y5 - (Real.pi + sol0V) := by
  unfold taum solY lnazim rhoV ly const1 sol0V
  field_simp [Real.pi_ne_zero]
  ring

/-- Derivative of `t ↦ dihY y1 y2 y3 y4 t y6` (slot 5). -/
private lemma dihY_1_hasDerivAt_y5 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hΔ : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5)) :
    HasDerivAt (fun t => dihY y1 y2 y3 y4 t y6)
      (-(2 * y5 * y1 * deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (y5 * y5)) /
        (upsX (y1 * y1) (y3 * y3) (y5 * y5) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y5 := by
  have hx1 : 0 < y1 * y1 := mul_pos hy1 hy1
  have hsq := hasDerivAt_mul_self y5
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x4 := y4 * y4; set x6 := y6 * y6
  have hd4 : HasDerivAt (fun t => deltaX4 x1 x2 x3 x4 (t * t) x6)
      ((x1 + x2 - x6) * (2 * y5)) y5 := by
    have hfun : (fun t => deltaX4 x1 x2 x3 x4 (t * t) x6) =
        fun t => (x1 + x2 - x6) * (t * t) +
          (-x2 * x3 - x1 * x4 + x3 * x6 + x1 * (-x1 + x2 + x3 - x4 + x6)) := by
      ext t; unfold deltaX4; ring
    rw [hfun]
    exact ((hsq.const_mul (x1 + x2 - x6)).add_const _).congr_deriv (by ring)
  have hΔd : HasDerivAt (fun t => deltaX x1 x2 x3 x4 (t * t) x6)
      ((-2 * x2 * (y5 * y5) + (x1 * x4 + x2 * (x1 - x2 + x3 + x4 + x6) + x3 * x6 - x1 * x3 - x4 * x6)) * (2 * y5)) y5 := by
    have hfun : (fun t => deltaX x1 x2 x3 x4 (t * t) x6) =
        fun t => (-x2) * (t * t) ^ 2 +
          (x1 * x4 + x2 * (x1 - x2 + x3 + x4 + x6) + x3 * x6 - x1 * x3 - x4 * x6) * (t * t) +
          (x1 * x4 * (-x1 + x2 + x3 - x4 + x6) + x3 * x6 * (x1 + x2 - x3 + x4 - x6) - x2 * x3 * x4 - x1 * x2 * x6) := by
      ext t; unfold deltaX; ring
    rw [hfun]
    have h1 := ((hsq.pow 2).const_mul (-x2)).add (hsq.const_mul (x1 * x4 + x2 * (x1 - x2 + x3 + x4 + x6) + x3 * x6 - x1 * x3 - x4 * x6))
    exact (h1.add_const _).congr_deriv (by ring)
  have hcore := hasDerivAt_dih_core (Δ := fun t => deltaX x1 x2 x3 x4 (t * t) x6) hx1 hΔ hd4 hΔd
  have hfun_eq : (fun t => dihY y1 y2 y3 y4 t y6) =
      fun t => Real.pi / 2 + atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 (t * t) x6))
        (-(deltaX4 x1 x2 x3 x4 (t * t) x6)) := by
    ext t; unfold dihY dihXf; rfl
  rw [hfun_eq]
  refine hcore.congr_deriv ?_
  have hcm : 4 * x1 * deltaX x1 x2 x3 x4 (y5 * y5) x6 + deltaX4 x1 x2 x3 x4 (y5 * y5) x6 ^ 2 =
      upsX x1 x2 x6 * upsX x1 x3 (y5 * y5) := by unfold deltaX deltaX4 upsX; ring
  have hfac : -((x1 + x2 - x6) * (2 * y5)) * (4 * x1 * deltaX x1 x2 x3 x4 (y5 * y5) x6) +
      deltaX4 x1 x2 x3 x4 (y5 * y5) x6 *
        (2 * x1 * ((-2 * x2 * (y5 * y5) + (x1 * x4 + x2 * (x1 - x2 + x3 + x4 + x6) + x3 * x6 - x1 * x3 - x4 * x6)) * (2 * y5))) =
      -(4 * y5 * x1 * upsX x1 x2 x6 * deltaX4 x3 x1 x2 x6 x4 (y5 * y5)) := by
    unfold deltaX deltaX4 upsX; ring
  have hsΔ : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr hΔ
  have hrt : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 (y5 * y5) x6) =
      2 * y1 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := by
    have h4x : 4 * x1 * deltaX x1 x2 x3 x4 (y5 * y5) x6 = (2 * y1) ^ 2 * deltaY y1 y2 y3 y4 y5 y6 := by
      unfold deltaY; dsimp only [x1, x2, x3, x4, x6]; ring
    rw [h4x, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  rw [hcm, hfac, hrt]
  have hne_u1 : upsX x1 x2 x6 ≠ 0 := hu1.ne'
  have hne_u2 : upsX x1 x3 (y5 * y5) ≠ 0 := hu2.ne'
  field_simp [hy1.ne', hsΔ.ne', hne_u1, hne_u2]
  dsimp only [x1]; ring

/-- Derivative of `t ↦ dihY y2 y3 y1 t y6 y4` (slot 4: opposite edge!). -/
private lemma dihY_2_hasDerivAt_y5 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy2 : 0 < y2) (hΔ : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu1 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4))
    (hu2 : 0 < upsX (y2 * y2) (y1 * y1) (y6 * y6)) :
    HasDerivAt (fun t => dihY y2 y3 y1 t y6 y4)
      (2 * y5 * y2 / Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) y5 := by
  have hx2 : 0 < y2 * y2 := mul_pos hy2 hy2
  have hsq := hasDerivAt_mul_self y5
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x4 := y4 * y4; set x6 := y6 * y6
  have hΔ_cyc : ∀ t, deltaX x2 x3 x1 (t * t) x6 x4 = deltaX x1 x2 x3 x4 (t * t) x6 := fun t => by
    unfold deltaX; ring
  have hΔ' : 0 < deltaX x2 x3 x1 (y5 * y5) x6 x4 := by rw [hΔ_cyc]; exact hΔ
  have hd4 : HasDerivAt (fun t => deltaX4 x2 x3 x1 (t * t) x6 x4)
      ((-2 * x2) * (2 * y5)) y5 := by
    have hfun : (fun t => deltaX4 x2 x3 x1 (t * t) x6 x4) =
        fun t => (-2 * x2) * (t * t) + (-x3 * x1 + x3 * x6 + x1 * x4 - x6 * x4 + x2 * (-x2 + x3 + x1 + x6 + x4)) := by
      ext t; unfold deltaX4; ring
    rw [hfun]
    exact ((hsq.const_mul (-2 * x2)).add_const _).congr_deriv (by ring)
  have hΔd : HasDerivAt (fun t => deltaX x2 x3 x1 (t * t) x6 x4)
      ((-2 * x2 * (y5 * y5) + (x2 * (-x2 + x3 + x1 + x6 + x4) + x3 * x6 + x1 * x4 - x3 * x1 - x6 * x4)) * (2 * y5)) y5 := by
    have hfun : (fun t => deltaX x2 x3 x1 (t * t) x6 x4) =
        fun t => (-x2) * (t * t) ^ 2 +
          (x2 * (-x2 + x3 + x1 + x6 + x4) + x3 * x6 + x1 * x4 - x3 * x1 - x6 * x4) * (t * t) +
          (x3 * x6 * (x2 - x3 + x1 - x6 + x4) + x1 * x4 * (x2 + x3 - x1 + x6 - x4) - x2 * x3 * x4 - x2 * x1 * x6) := by
      ext t; unfold deltaX; ring
    rw [hfun]
    have h1 := ((hsq.pow 2).const_mul (-x2)).add (hsq.const_mul (x2 * (-x2 + x3 + x1 + x6 + x4) + x3 * x6 + x1 * x4 - x3 * x1 - x6 * x4))
    exact (h1.add_const _).congr_deriv (by ring)
  have hcore := hasDerivAt_dih_core (Δ := fun t => deltaX x2 x3 x1 (t * t) x6 x4) hx2 hΔ' hd4 hΔd
  have hfun_eq : (fun t => dihY y2 y3 y1 t y6 y4) =
      fun t => Real.pi / 2 + atn2 (Real.sqrt (4 * x2 * deltaX x2 x3 x1 (t * t) x6 x4))
        (-(deltaX4 x2 x3 x1 (t * t) x6 x4)) := by
    ext t; unfold dihY dihXf; rfl
  rw [hfun_eq]
  refine hcore.congr_deriv ?_
  have hcm : 4 * x2 * deltaX x2 x3 x1 (y5 * y5) x6 x4 + deltaX4 x2 x3 x1 (y5 * y5) x6 x4 ^ 2 =
      upsX x2 x3 x4 * upsX x2 x1 x6 := by unfold deltaX deltaX4 upsX; ring
  have hfac : -((-2 * x2) * (2 * y5)) * (4 * x2 * deltaX x2 x3 x1 (y5 * y5) x6 x4) +
      deltaX4 x2 x3 x1 (y5 * y5) x6 x4 *
        (2 * x2 * ((-2 * x2 * (y5 * y5) + (x2 * (-x2 + x3 + x1 + x6 + x4) + x3 * x6 + x1 * x4 - x3 * x1 - x6 * x4)) * (2 * y5))) =
      4 * y5 * x2 * upsX x2 x3 x4 * upsX x2 x1 x6 := by
    unfold deltaX deltaX4 upsX; ring
  have hsΔ : 0 < Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := Real.sqrt_pos.mpr hΔ
  have hrt : Real.sqrt (4 * x2 * deltaX x2 x3 x1 (y5 * y5) x6 x4) =
      2 * y2 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) := by
    rw [hΔ_cyc]
    have h4x : 4 * x2 * deltaX x1 x2 x3 x4 (y5 * y5) x6 = (2 * y2) ^ 2 * deltaY y1 y2 y3 y4 y5 y6 := by
      unfold deltaY; dsimp only [x1, x2, x3, x4, x6]; ring
    rw [h4x, Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  rw [hcm, hfac, hrt]
  have hne_u1 : upsX x2 x3 x4 ≠ 0 := hu1.ne'
  have hne_u2 : upsX x2 x1 x6 ≠ 0 := hu2.ne'
  field_simp [hy2.ne', hsΔ.ne', hne_u1, hne_u2]
  dsimp only [x2]; ring

/-- Derivative of `t ↦ dihY y3 y1 y2 y6 y4 t` (slot 6) via symmetry `dihY y3 y1 y2 y6 y4 t = dihY y3 y2 y1 y6 t y4`! -/
private lemma dihY_3_hasDerivAt_y5 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy3 : 0 < y3) (hΔ : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu1 : 0 < upsX (y3 * y3) (y2 * y2) (y4 * y4))
    (hu2 : 0 < upsX (y3 * y3) (y1 * y1) (y5 * y5)) :
    HasDerivAt (fun t => dihY y3 y1 y2 y6 y4 t)
      (-(2 * y5 * y3 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) /
        (upsX (y1 * y1) (y3 * y3) (y5 * y5) * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y5 := by
  have hfun : (fun t => dihY y3 y1 y2 y6 y4 t) = fun t => dihY y3 y2 y1 y6 t y4 := by
    ext t; unfold dihY dihXf deltaX deltaX4; congr 2 <;> ring
  rw [hfun]
  have hΔ' : 0 < deltaY y3 y2 y1 y6 y5 y4 := by
    have : deltaY y3 y2 y1 y6 y5 y4 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
    rw [this]; exact hΔ
  have h := dihY_1_hasDerivAt_y5 hy3 hΔ' hu1 hu2
  refine h.congr_deriv ?_
  have hΔeq : deltaY y3 y2 y1 y6 y5 y4 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
  have hu_eq : upsX (y3 * y3) (y1 * y1) (y5 * y5) = upsX (y1 * y1) (y3 * y3) (y5 * y5) := by unfold upsX; ring
  have hd4_eq : deltaX4 (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by unfold deltaX4; ring
  rw [hΔeq, hu_eq, hd4_eq]

/-! ## 2. Pure Algebraic Proof of `num1 > 0` for `y5, y6 ∈ [2, 3.01]`, `y4 ≥ 3.01` -/

private lemma num1_pos_of_box {e1 e2 e3 v w u e1a e1b e2a e2b e3a e3b v_hi w_lo u_lo : ℝ}
    (_he1_lo : 1 ≤ e1) (he2_lo : 1 ≤ e2) (he2_hi : e2 ≤ 1.185)
    (he3_lo : 1 ≤ e3) (he3_hi : e3 ≤ 1.185)
    (he1a_nn : 0 ≤ e1a) (h1a : e1a ≤ e1) (_h1b : e1 ≤ e1b)
    (h2a : e2a ≤ e2) (h2b : e2 ≤ e2b)
    (h3a : e3a ≤ e3) (h3b : e3 ≤ e3b)
    (hv_lo : 2.51 ≤ v) (hv_hi : v ≤ v_hi) (hv_lt : 2.51 < v_hi)
    (hw_lo : w_lo ≤ w) (hu_lo : u_lo ≤ u)
    (hL : ∀ a2 a3 : ℝ, e2a ≤ a2 → a2 ≤ e2b → e3a ≤ a3 → a3 ≤ e3b →
      0 < -(2.51 ^ 2 * e1a + 8 * (w_lo - u_lo) * (a2 - a3) -
            2.51 * (16 * e1a + (w_lo - 8) * a2 + (u_lo - 8) * a3)))
    (hR : ∀ a2 a3 : ℝ, e2a ≤ a2 → a2 ≤ e2b → e3a ≤ a3 → a3 ≤ e3b →
      0 < -(v_hi ^ 2 * e1a + 8 * (w_lo - u_lo) * (a2 - a3) -
            v_hi * (16 * e1a + (w_lo - 8) * a2 + (u_lo - 8) * a3)))
    (hv16 : v_hi ≤ 16) :
    0 < num1 e1 e2 e3 v w u := by
  unfold num1
  have hdu : 0 ≤ (v - 8) * e3 + 8 * e2 := by nlinarith only [hv_lo, he2_lo, he3_lo, he3_hi]
  have hdw : 0 ≤ (v - 8) * e2 + 8 * e3 := by nlinarith only [hv_lo, he2_lo, he2_hi, he3_lo]
  have h1 : 0 ≤ (u - u_lo) * ((v - 8) * e3 + 8 * e2) := mul_nonneg (by linarith) hdu
  have h2 : 0 ≤ (w - w_lo) * ((v - 8) * e2 + 8 * e3) := mul_nonneg (by linarith) hdw
  have h3 : 0 ≤ (e1 - e1a) * (v * (16 - v)) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have h4 : 0 ≤ e1a * ((v - 2.51) * (v_hi - v)) :=
    mul_nonneg he1a_nn (mul_nonneg (by linarith) (by linarith))
  have hL0 := hL e2 e3 h2a h2b h3a h3b
  have hR0 := hR e2 e3 h2a h2b h3a h3b
  have hd : 0 < v_hi - 2.51 := by linarith
  have hcomb : 0 < (v_hi - v) * (-(2.51 ^ 2 * e1a + 8 * (w_lo - u_lo) * (e2 - e3) -
        2.51 * (16 * e1a + (w_lo - 8) * e2 + (u_lo - 8) * e3))) +
      (v - 2.51) * (-(v_hi ^ 2 * e1a + 8 * (w_lo - u_lo) * (e2 - e3) -
        v_hi * (16 * e1a + (w_lo - 8) * e2 + (u_lo - 8) * e3))) := by
    rcases eq_or_lt_of_le hv_lo with rfl | hv_gt
    · have : 0 < (v_hi - 2.51) * (-(2.51 ^ 2 * e1a + 8 * (w_lo - u_lo) * (e2 - e3) -
          2.51 * (16 * e1a + (w_lo - 8) * e2 + (u_lo - 8) * e3))) := mul_pos hd hL0
      linarith
    · have ha : 0 ≤ (v_hi - v) * (-(2.51 ^ 2 * e1a + 8 * (w_lo - u_lo) * (e2 - e3) -
          2.51 * (16 * e1a + (w_lo - 8) * e2 + (u_lo - 8) * e3))) := mul_nonneg (by linarith) hL0.le
      have hb : 0 < (v - 2.51) * (-(v_hi ^ 2 * e1a + 8 * (w_lo - u_lo) * (e2 - e3) -
          v_hi * (16 * e1a + (w_lo - 8) * e2 + (u_lo - 8) * e3))) := mul_pos (by linarith) hR0
      linarith
  have hid : (v_hi - 2.51) * (-(v ^ 2 * e1 + 8 * (w - u) * (e2 - e3) -
        v * (16 * e1 + (w - 8) * e2 + (u - 8) * e3))) =
      (v_hi - 2.51) * ((u - u_lo) * ((v - 8) * e3 + 8 * e2) +
        (w - w_lo) * ((v - 8) * e2 + 8 * e3) +
        (e1 - e1a) * (v * (16 - v)) +
        e1a * ((v - 2.51) * (v_hi - v))) +
      ((v_hi - v) * (-(2.51 ^ 2 * e1a + 8 * (w_lo - u_lo) * (e2 - e3) -
          2.51 * (16 * e1a + (w_lo - 8) * e2 + (u_lo - 8) * e3))) +
       (v - 2.51) * (-(v_hi ^ 2 * e1a + 8 * (w_lo - u_lo) * (e2 - e3) -
          v_hi * (16 * e1a + (w_lo - 8) * e2 + (u_lo - 8) * e3)))) := by ring
  have hnn : 0 ≤ (v_hi - 2.51) * ((u - u_lo) * ((v - 8) * e3 + 8 * e2) +
      (w - w_lo) * ((v - 8) * e2 + 8 * e3) +
      (e1 - e1a) * (v * (16 - v)) +
      e1a * ((v - 2.51) * (v_hi - v))) := mul_nonneg hd.le (by linarith)
  nlinarith only [hid, hnn, hcomb, hd]

private lemma sol0V_gt_055 : (0.55 : ℝ) < solY 2 2 2 2 2 2 := by
  -- `solY 2 2 2 2 2 2 = 3 * dihY 2 2 2 2 2 2 - π`, where `dihY 2 2 2 2 2 2 = π/2 - arctan(1/√8)`!
  have hdih : dihY 2 2 2 2 2 2 = Real.pi / 2 - Real.arctan (1 / Real.sqrt 8) := by
    have hΔ : deltaX (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) = 128 := by unfold deltaX; norm_num
    have hd4 : deltaX4 (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) = 16 := by unfold deltaX4; norm_num
    unfold dihY dihXf
    rw [hΔ, hd4]
    have h2048 : (4 : ℝ) * (2 * 2) * 128 = 2048 := by norm_num
    rw [h2048]
    have hpos : (0 : ℝ) < Real.sqrt 2048 := Real.sqrt_pos.mpr (by norm_num)
    rw [atn2_eq_arctan_div hpos]
    have hrt : -16 / Real.sqrt 2048 = -(1 / Real.sqrt 8) := by
      have hsq : Real.sqrt 2048 = 16 * Real.sqrt 8 := by
        rw [show (2048 : ℝ) = 16 ^ 2 * 8 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      rw [hsq]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 8)]
    rw [hrt, Real.arctan_neg]; ring
  have hsol : solY 2 2 2 2 2 2 = 3 * dihY 2 2 2 2 2 2 - Real.pi := by unfold solY; ring
  have h1s8 : 1 / Real.sqrt 8 ≤ (0.3536 : ℝ) := by
    have hpos : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_iff₀ hpos]
    have hsq : (1 : ℝ) ^ 2 ≤ (0.3536 * Real.sqrt 8) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 8]
  have hat_ub : Real.arctan 0.3536 < 0.3401 := by
    let g : ℝ → ℝ := fun t => (t - t ^ 3 / 3 + t ^ 5 / 5) - Real.arctan t
    have hdg : ∀ t : ℝ, HasDerivAt g (t ^ 6 / (1 + t ^ 2)) t := fun t => by
      have hp : HasDerivAt (fun s : ℝ => s - s ^ 3 / 3 + s ^ 5 / 5) (1 - t ^ 2 + t ^ 4) t :=
        (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
          ((hasDerivAt_pow 5 t).div_const 5)).congr_deriv (by ring)
      refine (hp.sub (Real.hasDerivAt_arctan t)).congr_deriv ?_
      have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun t => (hdg t).continuousAt).continuousOn
        (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
        (fun t _ => by rw [(hdg t).deriv]; positivity)
    have hle := hmono Set.self_mem_Ici (by norm_num : (0 : ℝ) ≤ 0.3536) (by norm_num)
    have h0 : g 0 = 0 := by simp [g]
    rw [h0] at hle; dsimp only [g] at hle; norm_num at hle; linarith
  have hat : Real.arctan (1 / Real.sqrt 8) < 0.3401 :=
    lt_of_le_of_lt (Real.arctan_le_arctan_iff.mpr h1s8) hat_ub
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  rw [hsol, hdih]; linarith

private lemma rhoV_bounds_box {y ya yb : ℝ}
    (hy_lo : 2 ≤ y) (_hy_hi : y ≤ 2.52) (h1 : ya ≤ y) (h2 : y ≤ yb) :
    1 + 0.175 * (ya - 2) / 0.52 ≤ rhoV y ∧ rhoV y ≤ 1 + 0.185 * (yb - 2) / 0.52 := by
  unfold rhoV const1
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsol_lo : (0.55 : ℝ) < solY 2 2 2 2 2 2 := sol0V_gt_055
  have hsol_hi : solY 2 2 2 2 2 2 < (0.58 : ℝ) := sol0V_bounds.2
  have hc_lo : (0.175 : ℝ) ≤ solY 2 2 2 2 2 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; linarith
  have hc_hi : solY 2 2 2 2 2 2 / Real.pi ≤ (0.185 : ℝ) := by
    rw [div_le_iff₀ Real.pi_pos]; linarith
  have h52 : (2.52 : ℝ) - 2 = 0.52 := by norm_num
  rw [h52]
  have h052 : (0 : ℝ) < 0.52 := by norm_num
  constructor
  · have hm : 0.175 * (ya - 2) ≤ solY 2 2 2 2 2 2 / Real.pi * (y - 2) := by
      have : 0 ≤ y - 2 := by linarith
      nlinarith only [hc_lo, h1, this]
    linarith [div_le_div_of_nonneg_right hm h052.le]
  · have hm : solY 2 2 2 2 2 2 / Real.pi * (y - 2) ≤ 0.185 * (yb - 2) := by
      have : 0 ≤ y - 2 := by linarith
      nlinarith only [hc_hi, h2, this]
    linarith [div_le_div_of_nonneg_right hm h052.le]

private lemma rhoV_bounds {y : ℝ} (h1 : 2 ≤ y) (h2 : y ≤ 2.52) :
    1 ≤ rhoV y ∧ rhoV y ≤ 1.185 := by
  have hb := rhoV_bounds_box h1 h2 h1 h2
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private lemma xrr_box_hi {a b c aa ba c_hi : ℝ}
    (ha : aa ≤ a) (hb : ba ≤ b) (haa : 0 < aa) (hba : 0 < ba)
    (hc0 : 0 ≤ c) (hc : c ≤ c_hi) :
    xrr5 a b c ≤ 4 * c_hi ^ 2 / (aa * ba) := by
  unfold xrr5
  have hab : 0 < a * b := mul_pos (lt_of_lt_of_le haa ha) (lt_of_lt_of_le hba hb)
  have hba_pos : 0 < aa * ba := mul_pos haa hba
  rw [div_le_div_iff₀ hab hba_pos]
  have hsq : c * c - (a - b) * (a - b) ≤ c_hi ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hprod : aa * ba ≤ a * b := mul_le_mul ha hb hba.le (lt_of_lt_of_le haa ha).le
  have hc2 : 0 ≤ 4 * c_hi ^ 2 := by positivity
  nlinarith only [hsq, hprod, hc2, hba_pos]

private lemma xrr_box_lo {a b c ab bb c_lo d_max : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (ha : a ≤ ab) (hb : b ≤ bb)
    (hc0 : 0 ≤ c_lo) (hc : c_lo ≤ c) (hdiff : (a - b) ^ 2 ≤ d_max ^ 2)
    (hnum_nn : 0 ≤ c_lo ^ 2 - d_max ^ 2) :
    4 * (c_lo ^ 2 - d_max ^ 2) / (ab * bb) ≤ xrr5 a b c := by
  unfold xrr5
  have hab : 0 < a * b := mul_pos ha0 hb0
  have habb : 0 < ab * bb := mul_pos (lt_of_lt_of_le ha0 ha) (lt_of_lt_of_le hb0 hb)
  rw [div_le_div_iff₀ habb hab]
  have hprod : a * b ≤ ab * bb := mul_le_mul ha hb hb0.le (lt_of_lt_of_le ha0 ha).le
  have hnum : c_lo ^ 2 - d_max ^ 2 ≤ c * c - (a - b) * (a - b) := by nlinarith only [hc0, hc, hdiff]
  nlinarith only [hprod, hnum, hnum_nn, hab]

private lemma xrr_ge_251 {a b c : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52) (hc1 : 2 ≤ c) :
    2.51 ≤ xrr5 a b c := by
  unfold xrr5
  have hab : 0 < a * b := by positivity
  rw [le_div_iff₀ hab]
  have ha_c : 0 ≤ (2.52 - a) * (a - 2) := mul_nonneg (by linarith) (by linarith)
  have hb_c : 0 ≤ (2.52 - b) * (b - 2) := mul_nonneg (by linarith) (by linarith)
  have hab_c : 0 ≤ (2.52 - a) * (2.52 - b) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [ha1, ha2, hb1, hb2, hc1, ha_c, hb_c, hab_c]

private lemma num1_pos_of_subbox {y1 y2 y3 y4 y5 y6 y1a y1b y2a y2b y3a y3b : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4) (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 3.01) (hy6 : 2 ≤ y6)
    (h1a : y1a ≤ y1) (h1b : y1 ≤ y1b)
    (h2a : y2a ≤ y2) (h2b : y2 ≤ y2b)
    (h3a : y3a ≤ y3) (h3b : y3 ≤ y3b)
    (hy1a_pos : 0 < y1a) (hy2a_ge : 2 ≤ y2a) (hy3a_pos : 0 < y3a)
    (v_hi w_lo u_lo d23 d12 : ℝ)
    (hv_eq : 4 * 3.01 ^ 2 / (y1a * y3a) ≤ v_hi) (hv_lt : 2.51 < v_hi) (hv16 : v_hi ≤ 16)
    (hd23 : (y2 - y3) ^ 2 ≤ d23 ^ 2) (hu_nn : 0 ≤ 3.01 ^ 2 - d23 ^ 2)
    (hu_eq : u_lo ≤ 4 * (3.01 ^ 2 - d23 ^ 2) / (y2b * y3b))
    (hd12 : (y1 - y2) ^ 2 ≤ d12 ^ 2) (hw_nn : 0 ≤ 2 ^ 2 - d12 ^ 2)
    (hw_eq : w_lo ≤ 4 * (2 ^ 2 - d12 ^ 2) / (y1b * y2b))
    (hL : ∀ a2 a3 : ℝ, 1 + 0.175 * (y3a - 2) / 0.52 ≤ a2 → a2 ≤ 1 + 0.185 * (y3b - 2) / 0.52 →
      1 + 0.175 * (y1a - 2) / 0.52 ≤ a3 → a3 ≤ 1 + 0.185 * (y1b - 2) / 0.52 →
      0 < -(2.51 ^ 2 * (1 + 0.175 * (y2a - 2) / 0.52) + 8 * (w_lo - u_lo) * (a2 - a3) -
            2.51 * (16 * (1 + 0.175 * (y2a - 2) / 0.52) + (w_lo - 8) * a2 + (u_lo - 8) * a3)))
    (hR : ∀ a2 a3 : ℝ, 1 + 0.175 * (y3a - 2) / 0.52 ≤ a2 → a2 ≤ 1 + 0.185 * (y3b - 2) / 0.52 →
      1 + 0.175 * (y1a - 2) / 0.52 ≤ a3 → a3 ≤ 1 + 0.185 * (y1b - 2) / 0.52 →
      0 < -(v_hi ^ 2 * (1 + 0.175 * (y2a - 2) / 0.52) + 8 * (w_lo - u_lo) * (a2 - a3) -
            v_hi * (16 * (1 + 0.175 * (y2a - 2) / 0.52) + (w_lo - 8) * a2 + (u_lo - 8) * a3))) :
    0 < num1 (rhoV y2) (rhoV y3) (rhoV y1) (xrr5 y1 y3 y5) (xrr5 y1 y2 y6) (xrr5 y2 y3 y4) := by
  have hr1 := rhoV_bounds hy1 hy1'
  have hr2 := rhoV_bounds hy2 hy2'
  have hr3 := rhoV_bounds hy3 hy3'
  have hb1 := rhoV_bounds_box hy1 hy1' h1a h1b
  have hb2 := rhoV_bounds_box hy2 hy2' h2a h2b
  have hb3 := rhoV_bounds_box hy3 hy3' h3a h3b
  have hv_lo := xrr_ge_251 hy1 hy1' hy3 hy3' hy5
  have hv_hi_b : xrr5 y1 y3 y5 ≤ v_hi :=
    le_trans (xrr_box_hi h1a h3a hy1a_pos hy3a_pos (by linarith) hy5') hv_eq
  have hu_b : u_lo ≤ xrr5 y2 y3 y4 :=
    le_trans hu_eq (xrr_box_lo (by linarith) (by linarith) h2b h3b (by norm_num) hy4 hd23 hu_nn)
  have hw_b : w_lo ≤ xrr5 y1 y2 y6 :=
    le_trans hw_eq (xrr_box_lo (by linarith) (by linarith) h1b h2b (by norm_num) hy6 hd12 hw_nn)
  exact num1_pos_of_box hr2.1 hr3.1 hr3.2 hr1.1 hr1.2
    (add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by norm_num)))
    hb2.1 hb2.2 hb3.1 hb3.2 hb1.1 hb1.2
    hv_lo hv_hi_b hv_lt hw_b hu_b hL hR hv16

private lemma num1_pos_pro {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 2 ≤ y1) (hy1' : y1 ≤ 2.52)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ 2.52)
    (hy3 : 2 ≤ y3) (hy3' : y3 ≤ 2.52)
    (hy4 : 3.01 ≤ y4) (hy5 : 2 ≤ y5) (hy5' : y5 ≤ 3.01) (hy6 : 2 ≤ y6) :
    0 < num1 (rhoV y2) (rhoV y3) (rhoV y1) (xrr5 y1 y3 y5) (xrr5 y1 y2 y6) (xrr5 y2 y3 y4) := by
  by_cases h1 : y1 ≤ 2.26
  · by_cases h2 : y2 ≤ 2.26
    · by_cases h3 : y3 ≤ 2.26
      · exact num1_pos_of_subbox hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 hy5' hy6
          hy1 h1 hy2 h2 hy3 h3 (by norm_num) (by norm_num) (by norm_num) 9.07 3.07 7.03 0.26 0.26
          (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [hy2, h2, hy3, h3]) (by norm_num) (by norm_num)
          (by nlinarith only [hy1, h1, hy2, h2]) (by norm_num) (by norm_num)
          (fun _ _ _ _ _ _ => by linarith) (fun _ _ _ _ _ _ => by linarith)
      · have h3' : 2.26 ≤ y3 := le_of_not_ge h3
        exact num1_pos_of_subbox hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 hy5' hy6
          hy1 h1 hy2 h2 h3' hy3' (by norm_num) (by norm_num) (by norm_num) 8.02 3.07 6.17 0.52 0.26
          (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [hy2, h2, h3', hy3']) (by norm_num) (by norm_num)
          (by nlinarith only [hy1, h1, hy2, h2]) (by norm_num) (by norm_num)
          (fun _ _ _ _ _ _ => by linarith) (fun _ _ _ _ _ _ => by linarith)
    · have h2' : 2.26 ≤ y2 := le_of_not_ge h2
      by_cases h3a : y3 ≤ 2.13
      · exact num1_pos_of_subbox hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 hy5' hy6
          hy1 h1 h2' hy2' hy3 h3a (by norm_num) (by norm_num) (by norm_num) 9.07 2.61 6.54 0.52 0.52
          (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [h2', hy2', hy3, h3a]) (by norm_num) (by norm_num)
          (by nlinarith only [hy1, h1, h2', hy2']) (by norm_num) (by norm_num)
          (fun _ _ _ _ _ _ => by linarith) (fun _ _ _ _ _ _ => by linarith)
      · have h3a' : 2.13 ≤ y3 := le_of_not_ge h3a
        by_cases h3b : y3 ≤ 2.26
        · exact num1_pos_of_subbox hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 hy5' hy6
            hy1 h1 h2' hy2' h3a' h3b (by norm_num) (by norm_num) (by norm_num) 8.51 2.61 6.25 0.39 0.52
            (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [h2', hy2', h3a', h3b]) (by norm_num) (by norm_num)
            (by nlinarith only [hy1, h1, h2', hy2']) (by norm_num) (by norm_num)
            (fun _ _ _ _ _ _ => by linarith) (fun _ _ _ _ _ _ => by linarith)
        · have h3b' : 2.26 ≤ y3 := le_of_not_ge h3b
          exact num1_pos_of_subbox hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 hy5' hy6
            hy1 h1 h2' hy2' h3b' hy3' (by norm_num) (by norm_num) (by norm_num) 8.02 2.61 5.66 0.26 0.52
            (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [h2', hy2', h3b', hy3']) (by norm_num) (by norm_num)
            (by nlinarith only [hy1, h1, h2', hy2']) (by norm_num) (by norm_num)
            (fun _ _ _ _ _ _ => by linarith) (fun _ _ _ _ _ _ => by linarith)
  · have h1' : 2.26 ≤ y1 := le_of_not_ge h1
    by_cases h2 : y2 ≤ 2.26
    · by_cases h3 : y3 ≤ 2.26
      · exact num1_pos_of_subbox hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 hy5' hy6
          h1' hy1' hy2 h2 hy3 h3 (by norm_num) (by norm_num) (by norm_num) 8.02 2.61 7.03 0.26 0.52
          (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [hy2, h2, hy3, h3]) (by norm_num) (by norm_num)
          (by nlinarith only [h1', hy1', hy2, h2]) (by norm_num) (by norm_num)
          (fun _ _ _ _ _ _ => by linarith) (fun _ _ _ _ _ _ => by linarith)
      · have h3' : 2.26 ≤ y3 := le_of_not_ge h3
        exact num1_pos_of_subbox hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 hy5' hy6
          h1' hy1' hy2 h2 h3' hy3' (by norm_num) (by norm_num) (by norm_num) 7.10 2.61 6.17 0.52 0.52
          (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [hy2, h2, h3', hy3']) (by norm_num) (by norm_num)
          (by nlinarith only [h1', hy1', hy2, h2]) (by norm_num) (by norm_num)
          (fun _ _ _ _ _ _ => by linarith) (fun _ _ _ _ _ _ => by linarith)
    · have h2' : 2.26 ≤ y2 := le_of_not_ge h2
      by_cases h3 : y3 ≤ 2.26
      · exact num1_pos_of_subbox hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 hy5' hy6
          h1' hy1' h2' hy2' hy3 h3 (by norm_num) (by norm_num) (by norm_num) 8.02 2.47 6.17 0.52 0.26
          (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [h2', hy2', hy3, h3]) (by norm_num) (by norm_num)
          (by nlinarith only [h1', hy1', h2', hy2']) (by norm_num) (by norm_num)
          (fun _ _ _ _ _ _ => by linarith) (fun _ _ _ _ _ _ => by linarith)
      · have h3' : 2.26 ≤ y3 := le_of_not_ge h3
        exact num1_pos_of_subbox hy1 hy1' hy2 hy2' hy3 hy3' hy4 hy5 hy5' hy6
          h1' hy1' h2' hy2' h3' hy3' (by norm_num) (by norm_num) (by norm_num) 7.10 2.47 5.66 0.26 0.26
          (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [h2', hy2', h3', hy3']) (by norm_num) (by norm_num)
          (by nlinarith only [h1', hy1', h2', hy2']) (by norm_num) (by norm_num)
          (fun _ _ _ _ _ _ => by linarith) (fun _ _ _ _ _ _ => by linarith)

/-! ## 3. Concavity of `deltaY` in `y5^2` + Master Theorem `taumMonoY5_proved` -/

private lemma deltaY_pos_of_Ioo_y5 {y1 y2 y3 y4 y5' y5 y6 t : ℝ}
    (hy2 : 0 < y2) (hy5' : 0 ≤ y5') (hlt1 : y5' < t) (hlt2 : t < y5)
    (hd1 : 0 ≤ deltaY y1 y2 y3 y4 y5' y6) (hd2 : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) :
    0 < deltaY y1 y2 y3 y4 t y6 := by
  -- Write `deltaY(..., t, ...) = -y2^2 * (t^2)^2 + B * (t^2) + C`
  set s1 := y5' ^ 2; set s2 := y5 ^ 2; set s := t ^ 2
  have hs1 : s1 < s := by nlinarith
  have hs2 : s < s2 := by nlinarith
  have h12 : 0 < s2 - s1 := by linarith
  -- Exact concavity identity for any quadratic `q(z) = -a*z^2 + B*z + C`:
  -- `(s2 - s1) * q(s) = (s2 - s) * q(s1) + (s - s1) * q(s2) + a * (s2 - s1) * (s2 - s) * (s - s1)`
  have hid : (s2 - s1) * deltaY y1 y2 y3 y4 t y6 =
      (s2 - s) * deltaY y1 y2 y3 y4 y5' y6 +
      (s - s1) * deltaY y1 y2 y3 y4 y5 y6 +
      (y2 * y2) * (s2 - s1) * (s2 - s) * (s - s1) := by
    unfold deltaY deltaX; dsimp only [s1, s2, s]; ring
  have hpos : 0 < (y2 * y2) * (s2 - s1) * (s2 - s) * (s - s1) := by
    have : 0 < s2 - s := by linarith
    have : 0 < s - s1 := by linarith
    positivity
  nlinarith

private lemma continuous_atn2_of_pos_or_ne {f g : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (hg : ContinuousAt g t₀) (hnn : 0 ≤ f t₀)
    (hne : f t₀ ≠ 0 ∨ g t₀ ≠ 0) :
    ContinuousAt (fun t => atn2 (f t) (g t)) t₀ := by
  by_cases hfpos : 0 < f t₀
  · have hev : (fun t => atn2 (f t) (g t)) =ᶠ[nhds t₀] fun t => Real.arctan (g t / f t) := by
      filter_upwards [hf.eventually (lt_mem_nhds hfpos)] with t ht
      exact atn2_eq_arctan_div ht
    exact ((Real.continuous_arctan.continuousAt.comp (hg.div hf hfpos.ne'))).congr hev.symm
  · have hf0 : f t₀ = 0 := le_antisymm (le_of_not_gt hfpos) hnn
    have hgne : g t₀ ≠ 0 := hne.resolve_left (by simp [hf0])
    rcases lt_or_gt_of_ne hgne with hgneg | hgpos
    · have hev : (fun t => atn2 (f t) (g t)) =ᶠ[nhds t₀]
          fun t => -(Real.pi / 2) - Real.arctan (f t / g t) := by
        filter_upwards [hg.eventually (gt_mem_nhds hgneg)] with t hgt
        unfold atn2
        split_ifs with h1 h2
        · have hft : 0 < f t := lt_of_le_of_lt (abs_nonneg _) h1
          have hq : g t / f t < 0 := div_neg_of_neg_of_pos hgt hft
          have hinv := Real.arctan_inv_of_neg hq
          rw [inv_div] at hinv; linarith
        · linarith
        · rfl
      have hc : ContinuousAt (fun t => -(Real.pi / 2) - Real.arctan (f t / g t)) t₀ :=
        continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp (hf.div hg hgne))
      exact hc.congr hev.symm
    · have hev : (fun t => atn2 (f t) (g t)) =ᶠ[nhds t₀]
          fun t => Real.pi / 2 - Real.arctan (f t / g t) := by
        filter_upwards [hg.eventually (lt_mem_nhds hgpos)] with t hgt
        unfold atn2
        split_ifs with h1
        · have hft : 0 < f t := lt_of_le_of_lt (abs_nonneg _) h1
          have hq : 0 < g t / f t := div_pos hgt hft
          have hinv := Real.arctan_inv_of_pos hq
          rw [inv_div] at hinv; linarith
        · rfl
      have hc : ContinuousAt (fun t => Real.pi / 2 - Real.arctan (f t / g t)) t₀ :=
        continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp (hf.div hg hgne))
      exact hc.congr hev.symm

/-- **UNCONDITIONAL PROOF OF `TaumMonoY5`** (True Standard Three, 0 `sorry`, 0 certs, 0 `LocalAuto*` imports!). -/
theorem taumMonoY5_proved : TaumMonoY5 := by
  intro y1 y2 y3 y4 y5 y5' y6 hy1_lo hy1_hi hy2_lo hy2_hi hy3_lo hy3_hi hy4_lo
    hy5'_lo hlt hy5_hi hy6_lo hy6_hi h56 hd1 hd2
  have hy1 : 0 < y1 := by linarith
  have hy2 : 0 < y2 := by linarith
  have hy3 : 0 < y3 := by linarith
  have hy6 : 0 < y6 := by linarith
  have hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    upsX_pos_of_edge_bounds hy1_lo hy1_hi hy2_lo hy2_hi hy6_lo hy6_hi
  -- Prove `upsX (y2^2, y3^2, y4^2) > 0` for any point with `0 < deltaY`
  have hu234_of_Δ : ∀ t, 2 ≤ t → t ≤ y5 → 0 ≤ deltaY y1 y2 y3 y4 t y6 →
      0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) := by
    intro t ht1 ht2 hdt
    have hu135 := upsX_pos_of_edge_bounds hy1_lo hy1_hi hy3_lo hy3_hi ht1 (le_trans ht2 hy5_hi)
    -- From `4*x2*Δ + d4^2 = ups(x2,x3,x4) * ups(x2,x1,x6)`!
    have hcm := four_x1_deltaX_add_deltaX4_sq (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4)
    have hΔeq : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4) =
        deltaY y1 y2 y3 y4 t y6 := by unfold deltaY deltaX; ring
    have hu_sym : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by unfold upsX; ring
    rw [hΔeq, hu_sym] at hcm
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ 4 * (y2 * y2) * deltaY y1 y2 y3 y4 t y6 +
        deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4) ^ 2 := by positivity
    have hu0 : upsX (y2 * y2) (y3 * y3) (y4 * y4) = 0 := by nlinarith
    have hd40 : deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4) = 0 := by nlinarith
    have hfac : upsX (y2 * y2) (y3 * y3) (y4 * y4) =
        (y2 + y3 + y4) * (y2 + y3 - y4) * (y2 - y3 + y4) * (-y2 + y3 + y4) := by unfold upsX; ring
    rw [hu0] at hfac
    have hy4eq : y4 = y2 + y3 := by
      have ha : 0 < y2 + y3 + y4 := by linarith
      have hb : 0 < y2 - y3 + y4 := by linarith
      have hc : 0 < -y2 + y3 + y4 := by linarith
      have hp : 0 < (y2 + y3 + y4) * (y2 - y3 + y4) * (-y2 + y3 + y4) := by positivity
      have h0 : (y2 + y3 - y4) * ((y2 + y3 + y4) * (y2 - y3 + y4) * (-y2 + y3 + y4)) = 0 := by linarith
      have : y2 + y3 - y4 = 0 := (mul_eq_zero.mp h0).resolve_right hp.ne'
      linarith
    rw [hy4eq] at hd40
    have hpos : 0 < deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) ((y2 + y3) * (y2 + y3)) := by
      have h3 : deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) ((y2 + y3) * (y2 + y3)) =
          2 * y2 * (y2 * (y1 ^ 2 + y2 * y3 - t ^ 2) + y3 * (y1 ^ 2 + y2 * y3 - y6 ^ 2)) := by
        unfold deltaX4; ring
      rw [h3]
      have hsum_pos : 0 < y2 * (y1 ^ 2 + y2 * y3 - t ^ 2) + y3 * (y1 ^ 2 + y2 * y3 - y6 ^ 2) := by
        rcases h56 with h5_252 | h6_252
        · have ht_sq : t ^ 2 ≤ 6.3504 := by nlinarith only [ht1, ht2, h5_252]
          have h6_sq : y6 ^ 2 ≤ 9.0601 := by nlinarith only [hy6_lo, hy6_hi]
          have h12 : 4 ≤ y1 ^ 2 := by nlinarith only [hy1_lo]
          have h23 : 2 * y3 ≤ y2 * y3 := by nlinarith only [hy2_lo, hy3_lo]
          have h23' : 4 ≤ y2 * y3 := by nlinarith only [hy2_lo, hy3_lo]
          nlinarith only [hy2_lo, hy2_hi, hy3_lo, hy3_hi, ht_sq, h6_sq, h12, h23, h23']
        · have ht_sq : t ^ 2 ≤ 9.0601 := by nlinarith only [ht1, ht2, hy5_hi]
          have h6_sq : y6 ^ 2 ≤ 6.3504 := by nlinarith only [hy6_lo, h6_252]
          have h12 : 4 ≤ y1 ^ 2 := by nlinarith only [hy1_lo]
          have h23 : 2 * y2 ≤ y2 * y3 := by nlinarith only [hy2_lo, hy3_lo]
          have h23' : 4 ≤ y2 * y3 := by nlinarith only [hy2_lo, hy3_lo]
          nlinarith only [hy2_lo, hy2_hi, hy3_lo, hy3_hi, ht_sq, h6_sq, h12, h23, h23']
      positivity
    linarith
  have hu234 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) := hu234_of_Δ y5' hy5'_lo hlt.le hd1
  -- Apply `strictMonoOn_of_deriv_pos` on `[y5', y5]`!
  have hcont : ContinuousOn (fun t => taum y1 y2 y3 y4 t y6) (Set.Icc y5' y5) := by
    intro t ht
    have ht_lo : 2 ≤ t := le_trans hy5'_lo ht.1
    have ht_hi : t ≤ 3.01 := le_trans ht.2 hy5_hi
    have hΔ_nn : 0 ≤ deltaY y1 y2 y3 y4 t y6 := by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt1
      · exact hd1
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
        · exact hd2
        · exact (deltaY_pos_of_Ioo_y5 hy2 (by linarith) hgt1 hlt2 hd1 hd2).le
    have hu135 : 0 < upsX (y1 * y1) (y3 * y3) (t * t) :=
      upsX_pos_of_edge_bounds hy1_lo hy1_hi hy3_lo hy3_hi ht_lo ht_hi
    have htaum_eq : (fun s => taum y1 y2 y3 y4 s y6) =
        fun s => rhoV y1 * dihY y1 y2 y3 y4 s y6 + rhoV y2 * dihY y2 y3 y1 s y6 y4 +
          rhoV y3 * dihY y3 y1 y2 y6 y4 s - (Real.pi + sol0V) := by
      ext s; exact taum_eq_rhoV_sum y1 y2 y3 y4 s y6
    rw [htaum_eq]
    have hc1 : ContinuousAt (fun s => dihY y1 y2 y3 y4 s y6) t := by
      unfold dihY dihXf
      refine continuousAt_const.add (continuous_atn2_of_pos_or_ne ?_ ?_ (Real.sqrt_nonneg _) ?_)
      · exact Real.continuous_sqrt.continuousAt.comp (Continuous.continuousAt (by unfold deltaX; fun_prop))
      · exact Continuous.continuousAt (by unfold deltaX4; fun_prop)
      · by_contra hboth; push Not at hboth
        have hsq0 : 4 * (y1 * y1) * deltaY y1 y2 y3 y4 t y6 = 0 := by
          have hΔx : 0 ≤ deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (t * t) (y6 * y6) := hΔ_nn
          have := congrArg (· ^ 2) hboth.1
          rwa [zero_pow (by norm_num), Real.sq_sqrt (mul_nonneg (by positivity) hΔx)] at this
        have hd40 : deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (t * t) (y6 * y6) = 0 := by linarith [hboth.2]
        have hcm := four_x1_deltaX_add_deltaX4_sq (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (t * t) (y6 * y6)
        have hprod : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) * upsX (y1 * y1) (y3 * y3) (t * t) := mul_pos hu126 hu135
        unfold deltaY at hsq0; nlinarith
    have hc2 : ContinuousAt (fun s => dihY y2 y3 y1 s y6 y4) t := by
      unfold dihY dihXf
      refine continuousAt_const.add (continuous_atn2_of_pos_or_ne ?_ ?_ (Real.sqrt_nonneg _) ?_)
      · exact Real.continuous_sqrt.continuousAt.comp (Continuous.continuousAt (by unfold deltaX; fun_prop))
      · exact Continuous.continuousAt (by unfold deltaX4; fun_prop)
      · by_contra hboth; push Not at hboth
        have hΔeq : deltaX (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4) =
            deltaY y1 y2 y3 y4 t y6 := by unfold deltaY deltaX; ring
        have hsq0 : 4 * (y2 * y2) * deltaX (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4) = 0 := by
          have := congrArg (· ^ 2) hboth.1; rwa [zero_pow (by norm_num), Real.sq_sqrt (by rw [hΔeq]; positivity)] at this
        have hd40 : deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4) = 0 := by linarith [hboth.2]
        have hcm := four_x1_deltaX_add_deltaX4_sq (y2 * y2) (y3 * y3) (y1 * y1) (t * t) (y6 * y6) (y4 * y4)
        have hu_sym : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by unfold upsX; ring
        have hprod : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) * upsX (y2 * y2) (y1 * y1) (y6 * y6) := by
          rw [hu_sym]; exact mul_pos hu234 hu126
        nlinarith
    have hc3 : ContinuousAt (fun s => dihY y3 y1 y2 y6 y4 s) t := by
      unfold dihY dihXf
      refine continuousAt_const.add (continuous_atn2_of_pos_or_ne ?_ ?_ (Real.sqrt_nonneg _) ?_)
      · exact Real.continuous_sqrt.continuousAt.comp (Continuous.continuousAt (by unfold deltaX; fun_prop))
      · exact Continuous.continuousAt (by unfold deltaX4; fun_prop)
      · by_contra hboth; push Not at hboth
        have hΔeq : deltaX (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (t * t) =
            deltaY y1 y2 y3 y4 t y6 := by unfold deltaY deltaX; ring
        have hsq0 : 4 * (y3 * y3) * deltaX (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (t * t) = 0 := by
          have := congrArg (· ^ 2) hboth.1; rwa [zero_pow (by norm_num), Real.sq_sqrt (by rw [hΔeq]; positivity)] at this
        have hd40 : deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (t * t) = 0 := by linarith [hboth.2]
        have hcm := four_x1_deltaX_add_deltaX4_sq (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (t * t)
        have hu_s1 : upsX (y3 * y3) (y1 * y1) (t * t) = upsX (y1 * y1) (y3 * y3) (t * t) := by unfold upsX; ring
        have hu_s2 : upsX (y3 * y3) (y2 * y2) (y4 * y4) = upsX (y2 * y2) (y3 * y3) (y4 * y4) := by unfold upsX; ring
        have hprod : 0 < upsX (y3 * y3) (y1 * y1) (t * t) * upsX (y3 * y3) (y2 * y2) (y4 * y4) := by
          rw [hu_s1, hu_s2]; exact mul_pos hu135 hu234
        nlinarith
    exact (((continuousAt_const.mul hc1).add (continuousAt_const.mul hc2)).add
      (continuousAt_const.mul hc3)).sub continuousAt_const |>.continuousWithinAt
  have hmono : StrictMonoOn (fun t => taum y1 y2 y3 y4 t y6) (Set.Icc y5' y5) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc y5' y5) hcont
    intro t ht
    rw [interior_Icc] at ht
    have ht_lo : 2 ≤ t := le_trans hy5'_lo ht.1.le
    have ht_hi : t ≤ 3.01 := le_trans ht.2.le hy5_hi
    have ht_pos : 0 < t := by linarith
    have hΔt : 0 < deltaY y1 y2 y3 y4 t y6 := deltaY_pos_of_Ioo_y5 hy2 (by linarith) ht.1 ht.2 hd1 hd2
    have hu135 : 0 < upsX (y1 * y1) (y3 * y3) (t * t) :=
      upsX_pos_of_edge_bounds hy1_lo hy1_hi hy3_lo hy3_hi ht_lo ht_hi
    have hu216 : 0 < upsX (y2 * y2) (y1 * y1) (y6 * y6) := by
      have : upsX (y2 * y2) (y1 * y1) (y6 * y6) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by unfold upsX; ring
      rwa [this]
    have hu324 : 0 < upsX (y3 * y3) (y2 * y2) (y4 * y4) := by
      have : upsX (y3 * y3) (y2 * y2) (y4 * y4) = upsX (y2 * y2) (y3 * y3) (y4 * y4) := by unfold upsX; ring
      rwa [this]
    have hu315 : 0 < upsX (y3 * y3) (y1 * y1) (t * t) := by
      have : upsX (y3 * y3) (y1 * y1) (t * t) = upsX (y1 * y1) (y3 * y3) (t * t) := by unfold upsX; ring
      rwa [this]
    have hd_1 := dihY_1_hasDerivAt_y5 hy1 hΔt hu126 hu135
    have hd_2 := dihY_2_hasDerivAt_y5 hy2 hΔt hu234 hu216
    have hd_3 := dihY_3_hasDerivAt_y5 hy3 hΔt hu324 hu315
    have htaum_d : HasDerivAt (fun s => taum y1 y2 y3 y4 s y6)
        (2 * t * (y1 ^ 2 * y2 * y3 ^ 2 / 64) *
          num1 (rhoV y2) (rhoV y3) (rhoV y1) (xrr5 y1 y3 t) (xrr5 y1 y2 y6) (xrr5 y2 y3 y4) /
          (upsX (y1 * y1) (y3 * y3) (t * t) * Real.sqrt (deltaY y1 y2 y3 y4 t y6))) t := by
      have htaum_eq : (fun s => taum y1 y2 y3 y4 s y6) =
          fun s => rhoV y1 * dihY y1 y2 y3 y4 s y6 + rhoV y2 * dihY y2 y3 y1 s y6 y4 +
            rhoV y3 * dihY y3 y1 y2 y6 y4 s - (Real.pi + sol0V) := by
        ext s; exact taum_eq_rhoV_sum y1 y2 y3 y4 s y6
      rw [htaum_eq]
      have hall := ((hd_1.const_mul (rhoV y1)).add (hd_2.const_mul (rhoV y2))).add
        (hd_3.const_mul (rhoV y3)) |>.sub_const (Real.pi + sol0V)
      refine hall.congr_deriv ?_
      have hsΔ : 0 < Real.sqrt (deltaY y1 y2 y3 y4 t y6) := Real.sqrt_pos.mpr hΔt
      set U := upsX (y1 * y1) (y3 * y3) (t * t)
      set S := Real.sqrt (deltaY y1 y2 y3 y4 t y6)
      have hU : U ≠ 0 := hu135.ne'
      have hS : S ≠ 0 := hsΔ.ne'
      have hnum_eq : rhoV y1 * -(2 * t * y1 * deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (t * t)) +
          rhoV y2 * (2 * t * y2) * U +
          rhoV y3 * -(2 * t * y3 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (t * t) (y6 * y6)) =
          2 * t * (y1 ^ 2 * y2 * y3 ^ 2 / 64) *
            num1 (rhoV y2) (rhoV y3) (rhoV y1) (xrr5 y1 y3 t) (xrr5 y1 y2 y6) (xrr5 y2 y3 y4) := by
        dsimp only [U]; unfold num1 xrr5 deltaX4 upsX
        field_simp [hy1.ne', hy2.ne', hy3.ne']
        ring
      have hlhs : rhoV y1 * (-(2 * t * y1 * deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (t * t)) / (U * S)) +
            rhoV y2 * (2 * t * y2 / S) +
            rhoV y3 * (-(2 * t * y3 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (t * t) (y6 * y6)) / (U * S)) =
          (rhoV y1 * -(2 * t * y1 * deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) (y4 * y4) (t * t)) +
            rhoV y2 * (2 * t * y2) * U +
            rhoV y3 * -(2 * t * y3 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (t * t) (y6 * y6))) / (U * S) := by
        field_simp [hU, hS]
      rw [hlhs, hnum_eq]
    rw [htaum_d.deriv]
    have hnum_pos := num1_pos_pro hy1_lo hy1_hi hy2_lo hy2_hi hy3_lo hy3_hi hy4_lo ht_lo ht_hi hy6_lo
    have hsΔ : 0 < Real.sqrt (deltaY y1 y2 y3 y4 t y6) := Real.sqrt_pos.mpr hΔt
    positivity
  exact hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

end Kepler.Text.Local.PentHexDirect
