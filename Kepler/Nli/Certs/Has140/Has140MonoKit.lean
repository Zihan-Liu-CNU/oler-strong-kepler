/-
Kepler.Nli.Has140.Has140MonoKit — lane `t11-has140-w0-w1` (2026-12-10).

Universal monotonicity, ear-flattening, slot-routing, and stabilizer-symmetry
kit for ALL 19 `T11-nonhas1` debts (`7550003505_i_j_k`, `i, j, k ∈ {0, 2, 3, 4}`).

Key components:
1. Exact quadratic identity `deltaX_sub_eq_avg_deltaX4` giving calculus-free
   strict anti-monotonicity of ear determinants `deltaX s1 a^2 b^2 t^2 4 4` in `t`.
2. Universal `targetP3d_pos_of_deltaEar_nonneg`: on ALL active points of `{0,2,3,4}`
   (`de(4) ≥ 0`), `targetP3d > 0` unconditionally (zero `y ≤ 3.70` or `M2/M3/M4` splits).
3. `deltaSupply782` (instantiated directly from landed `Has1Family.mainEstimate_7823243247S3`)
   and one-shot `flatten_ear_y4 / y5 / y6` + `flatten_all3_ears`.
4. 10-line quadratic lemma `edge2FlatDX1_ge_of_delta_nonneg` giving
   `flatTerm_t11 s0 ≤ flatTermX_t11 (edge2FlatDX1_t11 0 a^2 b^2 y^2 4 4)`.
5. Reusable slot routers for ALL FOUR non-1 slots (`Slot4`, `Slot3` m1/m2, `Slot2` m1/m2/m3,
   `Slot0` m1/m2/m3) ready for W0–W3 with zero duplication.
6. Exact `S_3` / `Z_2` stabilizer transport lemmas (`taum_swap12/13/23`, `eulerAX_swap12/13/23`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Has140.Has140BernPrereqs
public import Kepler.Nli.Certs.Has140.Has1MonoBase
public import Kepler.Nli.Certs.Slim.T11_7823243247S3

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

namespace Kepler.Nli.Has140

open Kepler.Text
open Kepler.Nli.Slim.T11_7823243247S3 (mainEstimate_7823243247S3)

/-! ## 2. Calculus-free strict anti-monotonicity of ear `deltaX` in `t` -/

/-- Exact midpoint-derivative identity for the quadratic `x4 ↦ deltaX x1 x2 x3 x4 x5 x6`. -/
theorem deltaX_sub_eq_avg_deltaX4 (x1 x2 x3 u v x5 x6 : ℝ) :
    deltaX x1 x2 x3 v x5 x6 - deltaX x1 x2 x3 u x5 x6 =
      (v - u) * ((deltaX4 x1 x2 x3 u x5 x6 + deltaX4 x1 x2 x3 v x5 x6) / 2) := by
  unfold deltaX deltaX4; ring

theorem deltaX_ear_lt_of_lt {s1 a b u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v)
    (hdu : 0 < -deltaX4 s1 (a * a) (b * b) (u * u) 4 4)
    (hdv : 0 < -deltaX4 s1 (a * a) (b * b) (v * v) 4 4) :
    deltaX s1 (a * a) (b * b) (v * v) 4 4 < deltaX s1 (a * a) (b * b) (u * u) 4 4 := by
  have hdiff := deltaX_sub_eq_avg_deltaX4 s1 (a * a) (b * b) (u * u) (v * v) 4 4
  have hsq : 0 < v * v - u * u := by nlinarith
  have havg : (deltaX4 s1 (a * a) (b * b) (u * u) 4 4 +
      deltaX4 s1 (a * a) (b * b) (v * v) 4 4) / 2 < 0 := by linarith
  nlinarith

theorem deltaX_ear_le_of_le {s1 a b u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v)
    (hdu : 0 < -deltaX4 s1 (a * a) (b * b) (u * u) 4 4)
    (hdv : 0 < -deltaX4 s1 (a * a) (b * b) (v * v) 4 4) :
    deltaX s1 (a * a) (b * b) (v * v) 4 4 ≤ deltaX s1 (a * a) (b * b) (u * u) 4 4 := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (deltaX_ear_lt_of_lt hu hlt hdu hdv)

theorem ear_ge_of_delta_le {s1 a b y L c : ℝ}
    (hneg : ∀ t, 3.01 ≤ t → t ≤ 3.915 → 0 < -deltaX4 s1 (a * a) (b * b) (t * t) 4 4)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hL1 : 3.01 ≤ L) (hL2 : L ≤ 3.915)
    (hdy : deltaX s1 (a * a) (b * b) (y * y) 4 4 ≤ c)
    (hdL : c < deltaX s1 (a * a) (b * b) (L * L) 4 4) :
    L ≤ y := by
  by_contra hlt
  push Not at hlt
  have h := deltaX_ear_lt_of_lt (by linarith) hlt (hneg y hy1 hy2) (hneg L hL1 hL2)
  linarith

theorem ear_le_of_delta_ge {s1 a b y U c : ℝ}
    (hneg : ∀ t, 3.01 ≤ t → t ≤ 3.915 → 0 < -deltaX4 s1 (a * a) (b * b) (t * t) 4 4)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hU1 : 3.01 ≤ U) (hU2 : U ≤ 3.915)
    (hdy : c ≤ deltaX s1 (a * a) (b * b) (y * y) 4 4)
    (hdU : deltaX s1 (a * a) (b * b) (U * U) 4 4 < c) :
    y ≤ U := by
  by_contra hlt
  push Not at hlt
  have h := deltaX_ear_lt_of_lt (by linarith) hlt (hneg U hU1 hU2) (hneg y hy1 hy2)
  linarith

theorem affU_ge {a b : ℝ} (ha1 : 2 ≤ a) (hb1 : 2 ≤ b) :
    3.01 ≤ affU a b := by
  unfold affU; linarith

theorem y_le_affU_of_deltaEar_nonneg {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde : 0 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4) :
    y ≤ affU a b := by
  by_cases hU : affU a b ≤ 3.915
  · exact ear_le_of_delta_ge (fun t ht1 ht2 => neg_deltaX4_ear_pos_4 ha1 ha2 hb1 hb2 ht1 ht2)
      hy1 hy2 (affU_ge ha1 hb1) hU hde (deltaEar4_neg_at_U ha1 ha2 hb1 hb2)
  · linarith

/-! ## 3. Universal `targetP3d > 0` on ALL of `{de(4) ≥ 0}` -/

private theorem targetP3d_eq_p3dParam (x4 x5 x6 y1 y2 y3 : ℝ) :
    targetP3d x4 x5 x6 ![y1, y2, y3] = p3dParam (const1 * (25 / 13 : ℝ)) x4 x5 x6 y1 y2 y3 := by
  unfold targetP3d p3dParam upsX deltaX4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem p3dParam_sub_base (cLy x4 x5 x6 b y1 y2 y3 : ℝ) :
    p3dParam cLy x4 x5 x6 y1 y2 y3 - p3dParam cLy x4 b b y1 y2 y3 =
      (x5 - b) * (2 * (1 + cLy * (y3 - 2)) * y3 * (y2 * y2) +
                  (1 + cLy * (y2 - 2)) * y2 * (x4 - y2 * y2 - y3 * y3)) +
      (x6 - b) * (2 * (1 + cLy * (y2 - 2)) * y2 * (y3 * y3) +
                  (1 + cLy * (y3 - 2)) * y3 * (x4 - y2 * y2 - y3 * y3)) := by
  unfold p3dParam upsX deltaX4
  ring

/-- **Universal derivative positivity**: on EVERY active point of `{0, 2, 3, 4}` (`de(4) ≥ 0`),
`targetP3d (t*t) (y5*y5) (y6*y6) ![y1, y2, y3] > 0` for all `t ∈ [3.01, y4]`.
No `y ≤ 3.70` or `M2/M3/M4` splits needed anywhere! -/
theorem targetP3d_pos_of_deltaEar_nonneg {y1 y2 y3 y4 y5 y6 t : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h6 : 3.01 ≤ y6)
    (hde : 0 ≤ deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4)
    (ht1 : 3.01 ≤ t) (ht2 : t ≤ y4) :
    0 < targetP3d (t * t) (y5 * y5) (y6 * y6) ![y1, y2, y3] := by
  have hy4U : y4 ≤ affU y2 y3 := y_le_affU_of_deltaEar_nonneg h2 h2h h3 h3h h4 h4h hde
  have htU : t ≤ affU y2 y3 := le_trans ht2 hy4U
  have hUgt : (3.01 : ℝ) < affU y2 y3 := by unfold affU; linarith
  have hsq_lt : (3.01 : ℝ) * 3.01 < affU y2 y3 * affU y2 y3 := by nlinarith
  have hxt_lo : (3.01 : ℝ) * 3.01 ≤ t * t := by nlinarith
  have hxt_hi : t * t ≤ affU y2 y3 * affU y2 y3 := by nlinarith
  have hx5_lo : (3.01 : ℝ) * 3.01 ≤ y5 * y5 := by nlinarith
  have hx6_lo : (3.01 : ℝ) * 3.01 ≤ y6 * y6 := by nlinarith
  obtain ⟨hc1, hc2⟩ := cLy_bounds
  set cLy := const1 * (25 / 13 : ℝ)
  -- Step 1: monotonicity in x5, x6 down to 3.01^2
  have hbase_pos : 0 < targetP3d (t * t) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] := by
    have hlo : 0 < targetP3d ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] := by
      rw [targetP3d_eq_p3dParam]; exact p3dParam_lo_pos hc1 hc2 h1 h1h h2 h2h h3 h3h
    have hhi : 0 < targetP3d (affU y2 y3 * affU y2 y3) ((3.01 : ℝ) * 3.01) ((3.01 : ℝ) * 3.01) ![y1, y2, y3] := by
      rw [targetP3d_eq_p3dParam]; exact p3dParam_hi_pos hc1 hc2 h1 h1h h2 h2h h3 h3h
    have hc2_nn : 0 ≤ (1 + cLy * (y1 - 2)) * y1 := by
      have hr : 0 ≤ 1 + cLy * (y1 - 2) := by nlinarith
      nlinarith
    exact concave_quad_pos' (a := (3.01 : ℝ) * 3.01) (b := affU y2 y3 * affU y2 y3)
      hsq_lt ⟨hxt_lo, hxt_hi⟩ hlo hhi hc2_nn
      (targetP3d_concave_x4' _ _ _ _ _ ![y1, y2, y3])
  -- Step 2: x5, x6 ≥ 3.01^2 increases targetP3d
  rw [targetP3d_eq_p3dParam] at hbase_pos ⊢
  have hsub := p3dParam_sub_base cLy (t * t) (y5 * y5) (y6 * y6) ((3.01 : ℝ) * 3.01) y1 y2 y3
  have hd5 := p3dParam_dPdx5_pos hc1 hc2 h2 h2h h3 h3h
  have hd6 := p3dParam_dPdx5_pos hc1 hc2 h3 h3h h2 h2h
  have hr2y2 : 0 ≤ (1 + cLy * (y2 - 2)) * y2 := by nlinarith
  have hr3y3 : 0 ≤ (1 + cLy * (y3 - 2)) * y3 := by nlinarith
  have hcoeff5 : 0 < 2 * (1 + cLy * (y3 - 2)) * y3 * (y2 * y2) +
      (1 + cLy * (y2 - 2)) * y2 * (t * t - y2 * y2 - y3 * y3) := by nlinarith
  have hcoeff6 : 0 < 2 * (1 + cLy * (y2 - 2)) * y2 * (y3 * y3) +
      (1 + cLy * (y3 - 2)) * y3 * (t * t - y2 * y2 - y3 * y3) := by nlinarith
  have hterm5 : 0 ≤ (y5 * y5 - (3.01 : ℝ) * 3.01) *
      (2 * (1 + cLy * (y3 - 2)) * y3 * (y2 * y2) +
       (1 + cLy * (y2 - 2)) * y2 * (t * t - y2 * y2 - y3 * y3)) :=
    mul_nonneg (by linarith) hcoeff5.le
  have hterm6 : 0 ≤ (y6 * y6 - (3.01 : ℝ) * 3.01) *
      (2 * (1 + cLy * (y2 - 2)) * y2 * (y3 * y3) +
       (1 + cLy * (y3 - 2)) * y3 * (t * t - y2 * y2 - y3 * y3)) :=
    mul_nonneg (by linarith) hcoeff6.le
  linarith

/-! ## 4. Direct `DeltaSupply` from landed `7823243247S3` and one-shot ear flattening -/

/-- Landed `7823243247S3` instantiated as a `DeltaSupply` (zero `sorry`, Standard Three). -/
theorem deltaSupply782 :
    ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      (4 : ℝ) ≤ x1 → x1 ≤ (6.3504 : ℝ) → (4 : ℝ) ≤ x2 → x2 ≤ (6.3504 : ℝ) →
      (4 : ℝ) ≤ x3 → x3 ≤ (6.3504 : ℝ) → (9 : ℝ) ≤ x4 → x4 ≤ (15.328 : ℝ) →
      (9 : ℝ) ≤ x5 → x5 ≤ (15.328 : ℝ) → (9 : ℝ) ≤ x6 → x6 ≤ (15.328 : ℝ) →
      (0 : ℝ) ≤ eulerAX_t11 x1 x2 x3 x4 x5 x6 → (0 : ℝ) < deltaX x1 x2 x3 x4 x5 x6 := by
  intro x1 x2 x3 x4 x5 x6 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 he
  have hdisj := mainEstimate_7823243247S3 x1 x2 x3 x4 x5 x6
    h1 h2 h3 h4 h5 h6
    (by norm_num; linarith) h8
    (by norm_num; linarith) h10
    (by norm_num; linarith) h12
  rcases hdisj with hD | hE
  · exact hD
  · linarith

private theorem sq_bounds_short {y : ℝ} (h1 : 2 ≤ y) (h2 : y ≤ 2.52) :
    (4 : ℝ) ≤ y * y ∧ y * y ≤ (6.3504 : ℝ) :=
  ⟨by nlinarith, by nlinarith⟩

private theorem sq_bounds_long {y : ℝ} (h1 : 3.01 ≤ y) (h2 : y ≤ 3.915) :
    (9 : ℝ) ≤ y * y ∧ y * y ≤ (15.328 : ℝ) :=
  ⟨by nlinarith, by nlinarith⟩

theorem flatten_ear_y4 {y1 y2 y3 y4 y5 y6 L4 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915)
    (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (hL4 : 3.01 ≤ L4) (hL4y : L4 ≤ y4)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hde4 : 0 ≤ deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4) :
    taum y1 y2 y3 L4 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (L4 * L4) (y5 * y5) (y6 * y6) := by
  have hx1 := sq_bounds_short h1 h1h
  have hx2 := sq_bounds_short h2 h2h
  have hx3 := sq_bounds_short h3 h3h
  have hx5 := sq_bounds_long h5 h5h
  have hx6 := sq_bounds_long h6 h6h
  have hE : ∀ t, L4 ≤ t → t ≤ y4 →
      0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (t * t) (y5 * y5) (y6 * y6) := by
    intro t ht1 ht2
    have e := eulerAX_anti_y4 (y1 * y1) (y2 * y2) (y3 * y3) (y5 * y5) (y6 * y6)
      (by nlinarith) (u := t * t) (v := y4 * y4) (by nlinarith)
    linarith
  refine ⟨?_, hE L4 le_rfl hL4y⟩
  apply flatten_y4 (y4 := y4) (a := L4) (b := y4)
    h1 h1h h2 h2h h3 h3h h5 h5h h6 h6h hL4 hL4y h4h
  · intro t ht1 ht2
    have hxt := sq_bounds_long (le_trans hL4 ht1) (le_trans ht2 h4h)
    exact deltaSupply782 _ _ _ _ _ _ hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2
      hxt.1 hxt.2 hx5.1 hx5.2 hx6.1 hx6.2 (hE t ht1 ht2)
  · intro t ht1 ht2
    exact targetP3d_pos_of_deltaEar_nonneg h1 h1h h2 h2h h3 h3h h4 h4h h5 h6 hde4
      (le_trans hL4 ht1) ht2

theorem flatten_ear_y5 {y1 y2 y3 y4 y5 y6 L5 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915)
    (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (hL5 : 3.01 ≤ L5) (hL5y : L5 ≤ y5)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hde5 : 0 ≤ deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4) :
    taum y1 y2 y3 y4 L5 y6 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (L5 * L5) (y6 * y6) := by
  have hx1 := sq_bounds_short h1 h1h
  have hx2 := sq_bounds_short h2 h2h
  have hx3 := sq_bounds_short h3 h3h
  have hx4 := sq_bounds_long h4 h4h
  have hx6 := sq_bounds_long h6 h6h
  have hE : ∀ t, L5 ≤ t → t ≤ y5 →
      0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (t * t) (y6 * y6) := by
    intro t ht1 ht2
    have e := eulerAX_anti_y5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y6 * y6)
      (by nlinarith) (u := t * t) (v := y5 * y5) (by nlinarith)
    linarith
  have hde5' : 0 ≤ deltaX 4 (y3 * y3) (y1 * y1) (y5 * y5) 4 4 := by
    have heq : deltaX 4 (y3 * y3) (y1 * y1) (y5 * y5) 4 4 =
        deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4 := by unfold deltaX; ring
    rwa [heq]
  refine ⟨?_, hE L5 le_rfl hL5y⟩
  apply flatten_y5 (y5 := y5) (a := L5) (b := y5)
    h1 h1h h2 h2h h3 h3h h4 h4h h6 h6h hL5 hL5y h5h
  · intro t ht1 ht2
    have hxt := sq_bounds_long (le_trans hL5 ht1) (le_trans ht2 h5h)
    have hD := deltaSupply782 _ _ _ _ _ _ hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2
      hx4.1 hx4.2 hxt.1 hxt.2 hx6.1 hx6.2 (hE t ht1 ht2)
    rwa [deltaX_sigma]
  · intro t ht1 ht2
    exact targetP3d_pos_of_deltaEar_nonneg h2 h2h h3 h3h h1 h1h h5 h5h h6 h4 hde5'
      (le_trans hL5 ht1) ht2

theorem flatten_ear_y6 {y1 y2 y3 y4 y5 y6 L6 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915)
    (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (hL6 : 3.01 ≤ L6) (hL6y : L6 ≤ y6)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hde6 : 0 ≤ deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4) :
    taum y1 y2 y3 y4 y5 L6 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (L6 * L6) := by
  have hx1 := sq_bounds_short h1 h1h
  have hx2 := sq_bounds_short h2 h2h
  have hx3 := sq_bounds_short h3 h3h
  have hx4 := sq_bounds_long h4 h4h
  have hx5 := sq_bounds_long h5 h5h
  have hE : ∀ t, L6 ≤ t → t ≤ y6 →
      0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (t * t) := by
    intro t ht1 ht2
    have e := eulerAX_anti_y6 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
      (by nlinarith) (u := t * t) (v := y6 * y6) (by nlinarith)
    linarith
  refine ⟨?_, hE L6 le_rfl hL6y⟩
  apply flatten_y6 (y6 := y6) (a := L6) (b := y6)
    h1 h1h h2 h2h h3 h3h h4 h4h h5 h5h hL6 hL6y h6h
  · intro t ht1 ht2
    have hxt := sq_bounds_long (le_trans hL6 ht1) (le_trans ht2 h6h)
    have hD := deltaSupply782 _ _ _ _ _ _ hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2
      hx4.1 hx4.2 hx5.1 hx5.2 hxt.1 hxt.2 (hE t ht1 ht2)
    rwa [deltaX_sigma2]
  · intro t ht1 ht2
    exact targetP3d_pos_of_deltaEar_nonneg h3 h3h h1 h1h h2 h2h h6 h6h h4 h5 hde6
      (le_trans hL6 ht1) ht2

/-- One-shot 3-ear flattening: simultaneously lowers `(y4, y5, y6) → (L4, L5, L6)`
and supplies `taum(flat) ≤ taum(orig)`, `0 ≤ eulerAX(flat)`, and `0 < deltaX(flat)`. -/
theorem flatten_all3_ears {y1 y2 y3 y4 y5 y6 L4 L5 L6 : ℝ}
    (h1 : 2 ≤ y1) (h1h : y1 ≤ 2.52) (h2 : 2 ≤ y2) (h2h : y2 ≤ 2.52)
    (h3 : 2 ≤ y3) (h3h : y3 ≤ 2.52)
    (h4 : 3.01 ≤ y4) (h4h : y4 ≤ 3.915)
    (h5 : 3.01 ≤ y5) (h5h : y5 ≤ 3.915)
    (h6 : 3.01 ≤ y6) (h6h : y6 ≤ 3.915)
    (hL4 : 3.01 ≤ L4) (hL4y : L4 ≤ y4)
    (hL5 : 3.01 ≤ L5) (hL5y : L5 ≤ y5)
    (hL6 : 3.01 ≤ L6) (hL6y : L6 ≤ y6)
    (he : 0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6))
    (hde4 : 0 ≤ deltaX 4 (y2 * y2) (y3 * y3) (y4 * y4) 4 4)
    (hde5 : 0 ≤ deltaX 4 (y1 * y1) (y3 * y3) (y5 * y5) 4 4)
    (hde6 : 0 ≤ deltaX 4 (y1 * y1) (y2 * y2) (y6 * y6) 4 4) :
    taum y1 y2 y3 L4 L5 L6 ≤ taum y1 y2 y3 y4 y5 y6 ∧
    0 ≤ eulerAX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (L4 * L4) (L5 * L5) (L6 * L6) ∧
    0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (L4 * L4) (L5 * L5) (L6 * L6) := by
  have s1 := flatten_ear_y4 h1 h1h h2 h2h h3 h3h h4 h4h h5 h5h h6 h6h hL4 hL4y he hde4
  have hL4h : L4 ≤ 3.915 := le_trans hL4y h4h
  have s2 := flatten_ear_y5 h1 h1h h2 h2h h3 h3h hL4 hL4h h5 h5h h6 h6h hL5 hL5y s1.2 hde5
  have hL5h : L5 ≤ 3.915 := le_trans hL5y h5h
  have s3 := flatten_ear_y6 h1 h1h h2 h2h h3 h3h hL4 hL4h hL5 hL5h h6 h6h hL6 hL6y s2.2 hde6
  have hL6h : L6 ≤ 3.915 := le_trans hL6y h6h
  have hx1 := sq_bounds_short h1 h1h
  have hx2 := sq_bounds_short h2 h2h
  have hx3 := sq_bounds_short h3 h3h
  have hx4 := sq_bounds_long hL4 hL4h
  have hx5 := sq_bounds_long hL5 hL5h
  have hx6 := sq_bounds_long hL6 hL6h
  have hD := deltaSupply782 _ _ _ _ _ _ hx1.1 hx1.2 hx2.1 hx2.2 hx3.1 hx3.2
    hx4.1 hx4.2 hx5.1 hx5.2 hx6.1 hx6.2 s3.2
  exact ⟨le_trans s3.1 (le_trans s2.1 s1.1), s3.2, hD⟩

/-! ## 5. Slot-0 quadratic lemma (`edge2FlatDX1_ge_of_delta_nonneg`) -/

/-- For any quadratic `a*x^2 + b*x + c` with `a > 0`, `a*s^2 + b*s + c ≤ 0` implies
`s ≤ quadraticRootPlus a b c`. -/
theorem le_quadraticRootPlus_of_nonpos {a b c s : ℝ} (ha : 0 < a)
    (hle : a * s ^ 2 + b * s + c ≤ 0) :
    s ≤ quadraticRootPlus a b c := by
  have hsq : (2 * a * s + b) ^ 2 ≤ b ^ 2 - 4 * a * c := by nlinarith
  have hdisc : 0 ≤ b ^ 2 - 4 * a * c := le_trans (sq_nonneg _) hsq
  have hrt : 2 * a * s + b ≤ Real.sqrt (b ^ 2 - 4 * a * c) := by
    by_cases hneg : 2 * a * s + b ≤ 0
    · exact le_trans hneg (Real.sqrt_nonneg _)
    · push Not at hneg
      rw [Real.le_sqrt hneg.le hdisc]
      exact hsq
  unfold quadraticRootPlus
  rw [le_div_iff₀ (by linarith : 0 < 2 * a)]
  linarith

/-- Key Slot-0 lemma: `deltaX s x2 x3 x4 x5 x6 ≥ 0` with `x4 > 0` implies
`s ≤ edge2FlatDX1_t11 0 x2 x3 x4 x5 x6` (zero unfolding of Heron square roots!). -/
theorem edge2FlatDX1_ge_of_delta_nonneg {s x2 x3 x4 x5 x6 : ℝ}
    (hx4 : 0 < x4) (hd : 0 ≤ deltaX s x2 x3 x4 x5 x6) :
    s ≤ edge2FlatDX1_t11 0 x2 x3 x4 x5 x6 := by
  unfold edge2FlatDX1_t11 abcOfQuadratic_t11
  dsimp only
  set c := 0 - deltaX 0 x2 x3 x4 x5 x6
  set p := 0 - deltaX 1 x2 x3 x4 x5 x6
  set n := 0 - deltaX (-1) x2 x3 x4 x5 x6
  have ha_eq : (p + n) / 2 - c = x4 := by
    simp only [c, p, n]; unfold deltaX; ring
  have hpoly : ((p + n) / 2 - c) * s ^ 2 + ((p - n) / 2) * s + c =
      -deltaX s x2 x3 x4 x5 x6 := by
    simp only [c, p, n]; unfold deltaX; ring
  exact le_quadraticRootPlus_of_nonpos (by rw [ha_eq]; exact hx4) (by rw [hpoly]; linarith)

/-- `flatTerm_t11 s0 ≤ flatTermX_t11 (edge2FlatDX1_t11 0 x2 x3 x4 x5 x6)` whenever
`deltaX (s0^2) x2 x3 x4 x5 x6 ≥ 0`. -/
theorem flatTermX_edge2_ge {s0 x2 x3 x4 x5 x6 : ℝ}
    (hs0 : 0 ≤ s0) (hx4 : 0 < x4)
    (hd : 0 ≤ deltaX (s0 ^ 2) x2 x3 x4 x5 x6) :
    flatTerm_t11 s0 ≤ flatTermX_t11 (edge2FlatDX1_t11 0 x2 x3 x4 x5 x6) := by
  have he := edge2FlatDX1_ge_of_delta_nonneg hx4 hd
  have hrt : s0 ≤ Real.sqrt (edge2FlatDX1_t11 0 x2 x3 x4 x5 x6) := by
    rw [Real.le_sqrt hs0 (le_trans (sq_nonneg s0) he)]
    exact he
  unfold flatTermX_t11 flatTerm_t11 h0
  have hsol := sol0_pos_140
  have hden : (0 : ℝ) < 2 * (1.26 : ℝ) - 2 := by norm_num
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hsol.le) hden.le

/-! ## 6. Reusable Slot Routers for ALL FOUR non-1 slots (`{4, 3, 2, 0}`) -/

theorem muY_t11_pos {a b : ℝ} (ha2 : a ≤ 2.52) (hb2 : b ≤ 2.52) :
    0 < muY_t11 2 a b := by
  unfold muY_t11; linarith

theorem muY_t11_eq (a b : ℝ) :
    muY_t11 2 a b = (247 / 2500 : ℝ) - (1 / 100 : ℝ) * (a + b) := by
  unfold muY_t11; linarith

private theorem flatTerm_t11_eval (s k : ℝ)
    (hk : (s - 2 * (1.26 : ℝ)) / (2 * (1.26 : ℝ) - 2) = k) :
    flatTerm_t11 s = k * sol0 := by
  unfold flatTerm_t11 h0
  rw [mul_div_assoc, hk, mul_comm]

/-- Reusable Slot-4 router (1 strip): `de(4) ∈ [0, 16]` ⇒ `L4_16(a,b) ≤ y`, `D = -sol0`. -/
theorem route_slot4 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (_hde_lo : 0 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hde_hi : deltaX 4 (a * a) (b * b) (y * y) 4 4 ≤ 16) :
    let L := (161 / 100 : ℝ) + (45 / 100) * (a + b)
    3.01 ≤ L ∧ L ≤ y := by
  dsimp only
  have hL1 : (3.01 : ℝ) ≤ (161 / 100 : ℝ) + (45 / 100) * (a + b) := by linarith
  have hL2 : (161 / 100 : ℝ) + (45 / 100) * (a + b) ≤ (3.915 : ℝ) := by linarith
  refine ⟨hL1, ear_ge_of_delta_le (fun t ht1 ht2 => neg_deltaX4_ear_pos_4 ha1 ha2 hb1 hb2 ht1 ht2)
    hy1 hy2 hL1 hL2 hde_hi (deltaEar_gt_at_L4_16 ha1 ha2 hb1 hb2)⟩

/-- Reusable Slot-3 router (mode 1, 1 strip): `de(4) ∈ [16, 100]` ⇒ `L3_100 ≤ y`, `D3 ≥ 4*muY - sol0`. -/
theorem route_slot3_m1 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde_lo : 16 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hde_hi : deltaX 4 (a * a) (b * b) (y * y) 4 4 ≤ 100) :
    let L := (69 / 100 : ℝ) + (59 / 100) * (a + b)
    3.01 ≤ L ∧ L ≤ y ∧
    (-1 : ℝ) * sol0 + muY_t11 2 a b * 4 ≤
      muY_t11 2 a b * ((1 / (4 + 10 : ℝ)) * (deltaX 4 (a * a) (b * b) (y * y) 4 4 - 4 * 4) + 4) - sol0 := by
  dsimp only
  have hL1 : (3.01 : ℝ) ≤ (69 / 100 : ℝ) + (59 / 100) * (a + b) := by linarith
  have hL2 : (69 / 100 : ℝ) + (59 / 100) * (a + b) ≤ (3.915 : ℝ) := by linarith
  have hmu := muY_t11_pos ha2 hb2
  refine ⟨hL1,
    ear_ge_of_delta_le (fun t ht1 ht2 => neg_deltaX4_ear_pos_4 ha1 ha2 hb1 hb2 ht1 ht2)
      hy1 hy2 hL1 hL2 hde_hi (deltaEar_gt_at_L3_100 ha1 ha2 hb1 hb2), ?_⟩
  nlinarith

/-- Reusable Slot-3 router (mode 2, 2 strips split at `de(4) = 58`). -/
theorem route_slot3_m2 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde_lo : 16 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hde_hi : deltaX 4 (a * a) (b * b) (y * y) 4 4 ≤ 100) :
    let D3 := muY_t11 2 a b * ((1 / (4 + 10 : ℝ)) * (deltaX 4 (a * a) (b * b) (y * y) 4 4 - 4 * 4) + 4) - sol0
    (let La := (126 / 100 : ℝ) + (50 / 100) * (a + b)
     3.01 ≤ La ∧ La ≤ y ∧ (-1 : ℝ) * sol0 + muY_t11 2 a b * 4 ≤ D3) ∨
    (let Lb := (69 / 100 : ℝ) + (59 / 100) * (a + b)
     3.01 ≤ Lb ∧ Lb ≤ y ∧ (-1 : ℝ) * sol0 + muY_t11 2 a b * 7 ≤ D3) := by
  have hmu := muY_t11_pos ha2 hb2
  rcases le_total (deltaX 4 (a * a) (b * b) (y * y) 4 4) 58 with hle | hge
  · left
    have hL1 : (3.01 : ℝ) ≤ (126 / 100 : ℝ) + (50 / 100) * (a + b) := by linarith
    have hL2 : (126 / 100 : ℝ) + (50 / 100) * (a + b) ≤ (3.915 : ℝ) := by linarith
    refine ⟨hL1,
      ear_ge_of_delta_le (fun t ht1 ht2 => neg_deltaX4_ear_pos_4 ha1 ha2 hb1 hb2 ht1 ht2)
        hy1 hy2 hL1 hL2 hle (deltaEar_gt_at_L3_58 ha1 ha2 hb1 hb2), ?_⟩
    nlinarith
  · right
    have hL1 : (3.01 : ℝ) ≤ (69 / 100 : ℝ) + (59 / 100) * (a + b) := by linarith
    have hL2 : (69 / 100 : ℝ) + (59 / 100) * (a + b) ≤ (3.915 : ℝ) := by linarith
    refine ⟨hL1,
      ear_ge_of_delta_le (fun t ht1 ht2 => neg_deltaX4_ear_pos_4 ha1 ha2 hb1 hb2 ht1 ht2)
        hy1 hy2 hL1 hL2 hde_hi (deltaEar_gt_at_L3_100 ha1 ha2 hb1 hb2), ?_⟩
    nlinarith

/-- Reusable Slot-2 router (mode 1, 1 strip): `de(4) ≥ 100` ⇒ `3.01 ≤ y`, `D2 ≥ 10*muY - sol0`. -/
theorem route_slot2_m1 {a b y : ℝ}
    (ha2 : a ≤ 2.52) (hb2 : b ≤ 2.52) (_hy1 : 3.01 ≤ y)
    (hde_lo : 100 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4) :
    (-1 : ℝ) * sol0 + muY_t11 2 a b * 10 ≤
      muY_t11 2 a b * Real.sqrt (deltaX 4 (a * a) (b * b) (y * y) 4 4) - sol0 := by
  have hmu := muY_t11_pos ha2 hb2
  have hsq : (10 : ℝ) ≤ Real.sqrt (deltaX 4 (a * a) (b * b) (y * y) 4 4) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  nlinarith

/-- Reusable Slot-2 router (mode 2, 2 strips split at `L2m = 1.65 + 0.34*(a+b)`). -/
theorem route_slot2_m2 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde_lo : 100 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4) :
    let D2 := muY_t11 2 a b * Real.sqrt (deltaX 4 (a * a) (b * b) (y * y) 4 4) - sol0
    (let Lhi := (165 / 100 : ℝ) + (34 / 100) * (a + b)
     3.01 ≤ Lhi ∧ Lhi ≤ y ∧ (-1 : ℝ) * sol0 + muY_t11 2 a b * 10 ≤ D2) ∨
    (let Slo := (-180 / 100 : ℝ) + (300 / 100) * (a + b)
     3.01 ≤ y ∧ (-1 : ℝ) * sol0 + muY_t11 2 a b * Slo ≤ D2) := by
  have hmu := muY_t11_pos ha2 hb2
  set Lhi := (165 / 100 : ℝ) + (34 / 100) * (a + b)
  have hL1 : (3.01 : ℝ) ≤ Lhi := by simp only [Lhi]; linarith
  have hL2 : Lhi ≤ (3.915 : ℝ) := by simp only [Lhi]; linarith
  rcases le_total Lhi y with hge | hle
  · left
    refine ⟨hL1, hge, route_slot2_m1 ha2 hb2 hy1 hde_lo⟩
  · right
    refine ⟨hy1, ?_⟩
    set Slo := (-180 / 100 : ℝ) + (300 / 100) * (a + b)
    have hS0 : (0 : ℝ) ≤ Slo := by simp only [Slo]; linarith
    have hgt := slot2_2m_sq_lt ha1 ha2 hb1 hb2
    have hmono := deltaX_ear_le_of_le (by linarith) hle
      (neg_deltaX4_ear_pos_4 ha1 ha2 hb1 hb2 hy1 hy2)
      (neg_deltaX4_ear_pos_4 ha1 ha2 hb1 hb2 hL1 hL2)
    have hrt : Slo ≤ Real.sqrt (deltaX 4 (a * a) (b * b) (y * y) 4 4) := by
      rw [Real.le_sqrt hS0 (by linarith)]
      have hsq : Slo ^ 2 = Slo * Slo := by ring
      change Slo * Slo < deltaX 4 (a * a) (b * b) (Lhi * Lhi) 4 4 at hgt
      rw [hsq]; linarith
    nlinarith

/-- Reusable Slot-2 router (mode 3, 3 strips split at `L2a` and `L2b`). -/
theorem route_slot2_m3 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde_lo : 100 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4) :
    let D2 := muY_t11 2 a b * Real.sqrt (deltaX 4 (a * a) (b * b) (y * y) 4 4) - sol0
    (let Lhi := (125 / 100 : ℝ) + (44 / 100) * (a + b)
     3.01 ≤ Lhi ∧ Lhi ≤ y ∧ (-1 : ℝ) * sol0 + muY_t11 2 a b * 10 ≤ D2) ∨
    (let Lmid := (205 / 100 : ℝ) + (24 / 100) * (a + b)
     let Smid := (155 / 100 : ℝ) + (218 / 100) * (a + b)
     3.01 ≤ Lmid ∧ Lmid ≤ y ∧ (-1 : ℝ) * sol0 + muY_t11 2 a b * Smid ≤ D2) ∨
    (let Slo := (-440 / 100 : ℝ) + (366 / 100) * (a + b)
     3.01 ≤ y ∧ (-1 : ℝ) * sol0 + muY_t11 2 a b * Slo ≤ D2) := by
  have hmu := muY_t11_pos ha2 hb2
  set Lhi := (125 / 100 : ℝ) + (44 / 100) * (a + b)
  set Lmid := (205 / 100 : ℝ) + (24 / 100) * (a + b)
  have hLa1 : (3.01 : ℝ) ≤ Lhi := by simp only [Lhi]; linarith
  have hLa2 : Lhi ≤ (3.915 : ℝ) := by simp only [Lhi]; linarith
  have hLb1 : (3.01 : ℝ) ≤ Lmid := by simp only [Lmid]; linarith
  have hLb2 : Lmid ≤ (3.915 : ℝ) := by simp only [Lmid]; linarith
  rcases le_total Lhi y with h1 | h1
  · exact Or.inl ⟨hLa1, h1, route_slot2_m1 ha2 hb2 hy1 hde_lo⟩
  · rcases le_total Lmid y with h2 | h2
    · right; left
      refine ⟨hLb1, h2, ?_⟩
      set Smid := (155 / 100 : ℝ) + (218 / 100) * (a + b)
      have hS0 : (0 : ℝ) ≤ Smid := by simp only [Smid]; linarith
      have hgt := slot2_2a_sq_lt ha1 ha2 hb1 hb2
      have hmono := deltaX_ear_le_of_le (by linarith) h1
        (neg_deltaX4_ear_pos_4 ha1 ha2 hb1 hb2 hy1 hy2)
        (neg_deltaX4_ear_pos_4 ha1 ha2 hb1 hb2 hLa1 hLa2)
      have hrt : Smid ≤ Real.sqrt (deltaX 4 (a * a) (b * b) (y * y) 4 4) := by
        rw [Real.le_sqrt hS0 (by linarith)]
        have hsq : Smid ^ 2 = Smid * Smid := by ring
        change Smid * Smid < deltaX 4 (a * a) (b * b) (Lhi * Lhi) 4 4 at hgt
        rw [hsq]; linarith
      nlinarith
    · right; right
      refine ⟨hy1, ?_⟩
      set Slo := (-440 / 100 : ℝ) + (366 / 100) * (a + b)
      have hS0 : (0 : ℝ) ≤ Slo := by simp only [Slo]; linarith
      have hgt := slot2_2b_sq_lt ha1 ha2 hb1 hb2
      have hmono := deltaX_ear_le_of_le (by linarith) h2
        (neg_deltaX4_ear_pos_4 ha1 ha2 hb1 hb2 hy1 hy2)
        (neg_deltaX4_ear_pos_4 ha1 ha2 hb1 hb2 hLb1 hLb2)
      have hrt : Slo ≤ Real.sqrt (deltaX 4 (a * a) (b * b) (y * y) 4 4) := by
        rw [Real.le_sqrt hS0 (by linarith)]
        have hsq : Slo ^ 2 = Slo * Slo := by ring
        change Slo * Slo < deltaX 4 (a * a) (b * b) (Lmid * Lmid) 4 4 at hgt
        rw [hsq]; linarith
      nlinarith

/-- Reusable Slot-0 router (mode 1, 1 strip): `de(4) ≥ 0 ∧ de(2.52^2) ≤ 0`. -/
theorem route_slot0_m1 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde4 : 0 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hde6 : deltaX ((2.52 : ℝ) ^ 2) (a * a) (b * b) (y * y) 4 4 ≤ 0) :
    let L := (94 / 100 : ℝ) + (54 / 100) * (a + b)
    3.01 ≤ L ∧ L ≤ y ∧
    (-1 : ℝ) * sol0 ≤ flatTermX_t11 (edge2FlatDX1_t11 0 (a * a) (b * b) (y * y) 4 4) := by
  dsimp only
  have hL1 : (3.01 : ℝ) ≤ (94 / 100 : ℝ) + (54 / 100) * (a + b) := by linarith
  have hL2 : (94 / 100 : ℝ) + (54 / 100) * (a + b) ≤ (3.915 : ℝ) := by linarith
  refine ⟨hL1,
    ear_ge_of_delta_le (fun t ht1 ht2 => neg_deltaX4_ear_pos_252 ha1 ha2 hb1 hb2 ht1 ht2)
      hy1 hy2 hL1 hL2 hde6 (deltaEar_pos_at_L0_252 ha1 ha2 hb1 hb2), ?_⟩
  have hft := flatTermX_edge2_ge (s0 := 2) (x4 := y * y) (by norm_num) (by nlinarith)
    (by norm_num; exact hde4)
  have hval : flatTerm_t11 2 = (-1 : ℝ) * sol0 := flatTerm_t11_eval 2 (-1) (by norm_num)
  linarith

/-- Reusable Slot-0 router (mode 2, 2 strips split at `s = 2.26`). -/
theorem route_slot0_m2 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde4 : 0 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hde6 : deltaX ((2.52 : ℝ) ^ 2) (a * a) (b * b) (y * y) 4 4 ≤ 0) :
    let D0 := flatTermX_t11 (edge2FlatDX1_t11 0 (a * a) (b * b) (y * y) 4 4)
    (let Llo := (133 / 100 : ℝ) + (49 / 100) * (a + b)
     3.01 ≤ Llo ∧ Llo ≤ y ∧ (-1 : ℝ) * sol0 ≤ D0) ∨
    (let Lhi := (94 / 100 : ℝ) + (54 / 100) * (a + b)
     3.01 ≤ Lhi ∧ Lhi ≤ y ∧ (-1 / 2 : ℝ) * sol0 ≤ D0) := by
  rcases le_total (deltaX ((2.26 : ℝ) ^ 2) (a * a) (b * b) (y * y) 4 4) 0 with hle | hge
  · left
    have hL1 : (3.01 : ℝ) ≤ (133 / 100 : ℝ) + (49 / 100) * (a + b) := by linarith
    have hL2 : (133 / 100 : ℝ) + (49 / 100) * (a + b) ≤ (3.915 : ℝ) := by linarith
    refine ⟨hL1,
      ear_ge_of_delta_le (fun t ht1 ht2 => neg_deltaX4_ear_pos_226 ha1 ha2 hb1 hb2 ht1 ht2)
        hy1 hy2 hL1 hL2 hle (deltaEar_pos_at_L0_226 ha1 ha2 hb1 hb2), ?_⟩
    have hft := flatTermX_edge2_ge (s0 := 2) (x4 := y * y) (by norm_num) (by nlinarith)
      (by norm_num; exact hde4)
    have hval : flatTerm_t11 2 = (-1 : ℝ) * sol0 := by unfold flatTerm_t11 h0; ring
    linarith
  · right
    have hL1 : (3.01 : ℝ) ≤ (94 / 100 : ℝ) + (54 / 100) * (a + b) := by linarith
    have hL2 : (94 / 100 : ℝ) + (54 / 100) * (a + b) ≤ (3.915 : ℝ) := by linarith
    refine ⟨hL1,
      ear_ge_of_delta_le (fun t ht1 ht2 => neg_deltaX4_ear_pos_252 ha1 ha2 hb1 hb2 ht1 ht2)
        hy1 hy2 hL1 hL2 hde6 (deltaEar_pos_at_L0_252 ha1 ha2 hb1 hb2), ?_⟩
    have hft := flatTermX_edge2_ge (s0 := 2.26) (by norm_num) (by nlinarith) hge
    have hval : flatTerm_t11 2.26 = (-1 / 2 : ℝ) * sol0 := flatTerm_t11_eval 2.26 (-1 / 2) (by norm_num)
    linarith

/-- Reusable Slot-0 router (mode 3, 3 strips split at `s = 2.17` and `s = 2.35`). -/
theorem route_slot0_m3 {a b y : ℝ}
    (ha1 : 2 ≤ a) (ha2 : a ≤ 2.52) (hb1 : 2 ≤ b) (hb2 : b ≤ 2.52)
    (hy1 : 3.01 ≤ y) (hy2 : y ≤ 3.915)
    (hde4 : 0 ≤ deltaX 4 (a * a) (b * b) (y * y) 4 4)
    (hde6 : deltaX ((2.52 : ℝ) ^ 2) (a * a) (b * b) (y * y) 4 4 ≤ 0) :
    let D0 := flatTermX_t11 (edge2FlatDX1_t11 0 (a * a) (b * b) (y * y) 4 4)
    (let La := (147 / 100 : ℝ) + (47 / 100) * (a + b)
     3.01 ≤ La ∧ La ≤ y ∧ (-1 : ℝ) * sol0 ≤ D0) ∨
    (let Lb := (119 / 100 : ℝ) + (51 / 100) * (a + b)
     3.01 ≤ Lb ∧ Lb ≤ y ∧ (-35 / 52 : ℝ) * sol0 ≤ D0) ∨
    (let Lc := (94 / 100 : ℝ) + (54 / 100) * (a + b)
     3.01 ≤ Lc ∧ Lc ≤ y ∧ (-17 / 52 : ℝ) * sol0 ≤ D0) := by
  rcases le_total (deltaX ((2.17 : ℝ) ^ 2) (a * a) (b * b) (y * y) 4 4) 0 with h1 | h1
  · left
    have hL1 : (3.01 : ℝ) ≤ (147 / 100 : ℝ) + (47 / 100) * (a + b) := by linarith
    have hL2 : (147 / 100 : ℝ) + (47 / 100) * (a + b) ≤ (3.915 : ℝ) := by linarith
    refine ⟨hL1,
      ear_ge_of_delta_le (fun t ht1 ht2 => neg_deltaX4_ear_pos_217 ha1 ha2 hb1 hb2 ht1 ht2)
        hy1 hy2 hL1 hL2 h1 (deltaEar_pos_at_L0_217 ha1 ha2 hb1 hb2), ?_⟩
    have hft := flatTermX_edge2_ge (s0 := 2) (x4 := y * y) (by norm_num) (by nlinarith)
      (by norm_num; exact hde4)
    have hval : flatTerm_t11 2 = (-1 : ℝ) * sol0 := by unfold flatTerm_t11 h0; ring
    linarith
  · rcases le_total (deltaX ((2.35 : ℝ) ^ 2) (a * a) (b * b) (y * y) 4 4) 0 with h2 | h2
    · right; left
      have hL1 : (3.01 : ℝ) ≤ (119 / 100 : ℝ) + (51 / 100) * (a + b) := by linarith
      have hL2 : (119 / 100 : ℝ) + (51 / 100) * (a + b) ≤ (3.915 : ℝ) := by linarith
      refine ⟨hL1,
        ear_ge_of_delta_le (fun t ht1 ht2 => neg_deltaX4_ear_pos_235 ha1 ha2 hb1 hb2 ht1 ht2)
          hy1 hy2 hL1 hL2 h2 (deltaEar_pos_at_L0_235 ha1 ha2 hb1 hb2), ?_⟩
      have hft := flatTermX_edge2_ge (s0 := 2.17) (by norm_num) (by nlinarith) h1
      have hval : flatTerm_t11 2.17 = (-35 / 52 : ℝ) * sol0 := flatTerm_t11_eval 2.17 (-35 / 52) (by norm_num)
      linarith
    · right; right
      have hL1 : (3.01 : ℝ) ≤ (94 / 100 : ℝ) + (54 / 100) * (a + b) := by linarith
      have hL2 : (94 / 100 : ℝ) + (54 / 100) * (a + b) ≤ (3.915 : ℝ) := by linarith
      refine ⟨hL1,
        ear_ge_of_delta_le (fun t ht1 ht2 => neg_deltaX4_ear_pos_252 ha1 ha2 hb1 hb2 ht1 ht2)
          hy1 hy2 hL1 hL2 hde6 (deltaEar_pos_at_L0_252 ha1 ha2 hb1 hb2), ?_⟩
      have hft := flatTermX_edge2_ge (s0 := 2.35) (by norm_num) (by nlinarith) h2
      have hval : flatTerm_t11 2.35 = (-17 / 52 : ℝ) * sol0 := flatTerm_t11_eval 2.35 (-17 / 52) (by norm_num)
      linarith

/-! ## 7. `S_3` / `Z_2` stabilizer transport helpers -/

theorem dihY_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    dihY y1 y3 y2 y4 y6 y5 = dihY y1 y2 y3 y4 y5 y6 := by
  unfold dihY dihXf
  have h1 : deltaX (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
      deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold deltaX; ring
  have h2 : deltaX4 (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by
    unfold deltaX4; ring
  rw [h1, h2]

theorem taum_swap23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y3 y2 y4 y6 y5 = taum y1 y2 y3 y4 y5 y6 := by
  unfold taum solY lnazim ly
  rw [dihY_sym23 y1 y2 y3 y4 y5 y6,
      dihY_sym23 y3 y1 y2 y6 y4 y5,
      dihY_sym23 y2 y3 y1 y5 y6 y4]
  ring

theorem taum_swap13 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y3 y2 y1 y6 y5 y4 = taum y1 y2 y3 y4 y5 y6 := by
  calc taum y3 y2 y1 y6 y5 y4
      = taum y1 y3 y2 y4 y6 y5 := taum_sigma y1 y3 y2 y4 y6 y5
    _ = taum y1 y2 y3 y4 y5 y6 := taum_swap23 y1 y2 y3 y4 y5 y6

theorem taum_swap12 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y2 y1 y3 y5 y4 y6 = taum y1 y2 y3 y4 y5 y6 := by
  calc taum y2 y1 y3 y5 y4 y6
      = taum y3 y2 y1 y6 y5 y4 := taum_sigma y3 y2 y1 y6 y5 y4
    _ = taum y1 y2 y3 y4 y5 y6 := taum_swap13 y1 y2 y3 y4 y5 y6

theorem eulerAX_swap23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    eulerAX_t11 x1 x3 x2 x4 x6 x5 = eulerAX_t11 x1 x2 x3 x4 x5 x6 := by
  unfold eulerAX_t11; ring

theorem eulerAX_swap12 (x1 x2 x3 x4 x5 x6 : ℝ) :
    eulerAX_t11 x2 x1 x3 x5 x4 x6 = eulerAX_t11 x1 x2 x3 x4 x5 x6 := by
  unfold eulerAX_t11; ring

theorem eulerAX_swap13 (x1 x2 x3 x4 x5 x6 : ℝ) :
    eulerAX_t11 x3 x2 x1 x6 x5 x4 = eulerAX_t11 x1 x2 x3 x4 x5 x6 := by
  unfold eulerAX_t11; ring

theorem deltaX_swap23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x3 x2 x4 x6 x5 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

theorem deltaX_swap12 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x2 x1 x3 x5 x4 x6 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

theorem deltaX_swap13 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x3 x2 x1 x6 x5 x4 = deltaX x1 x2 x3 x4 x5 x6 := by
  unfold deltaX; ring

end Kepler.Nli.Has140
