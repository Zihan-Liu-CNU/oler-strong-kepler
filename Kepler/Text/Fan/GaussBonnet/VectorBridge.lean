/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
3D vector algebra, `azim` <-> `crossV` orientation bridge, `xfan`/`yfan` geometry,
local half-disk obstruction, and great-circle arc exclusion.
-/
module

public import Kepler.Text.Fan.Fan
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Classical
open scoped Topology BigOperators

/-! ## Section 1: 3D Vector Algebra & `azim` ↔ `crossV` Orientation Bridge -/

noncomputable def dotV (a b : V3) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

noncomputable def crossV (a b : V3) : V3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem dotV_eq_dotProduct (a b : V3) : (a : Fin 3 → ℝ) ⬝ᵥ (b : Fin 3 → ℝ) = dotV a b := by
  simp only [dotProduct, Fin.sum_univ_three, dotV, Fin.isValue]

theorem inner_eq_dotV (a b : V3) : inner ℝ a b = dotV a b := by
  rw [inner_eq_dot, dotV_eq_dotProduct]

theorem crossV_eq_crossProduct (a b : V3) :
    ((crossV a b : V3) : Fin 3 → ℝ) = crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) := by
  ext i; fin_cases i <;>
    simp [crossV, crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]

theorem crossV_apply0 (a b : V3) : crossV a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
theorem crossV_apply1 (a b : V3) : crossV a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
theorem crossV_apply2 (a b : V3) : crossV a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

theorem dotV_comm (a b : V3) : dotV a b = dotV b a := by simp only [dotV]; ring
theorem dotV_add_left (a b c : V3) : dotV (a + b) c = dotV a c + dotV b c := by
  simp only [dotV, PiLp.add_apply]; ring
theorem dotV_add_right (a b c : V3) : dotV a (b + c) = dotV a b + dotV a c := by
  simp only [dotV, PiLp.add_apply]; ring
theorem dotV_sub_left (a b c : V3) : dotV (a - b) c = dotV a c - dotV b c := by
  simp only [dotV, PiLp.sub_apply]; ring
theorem dotV_sub_right (a b c : V3) : dotV a (b - c) = dotV a b - dotV a c := by
  simp only [dotV, PiLp.sub_apply]; ring
theorem dotV_smul_left (t : ℝ) (a b : V3) : dotV (t • a) b = t * dotV a b := by
  simp only [dotV, PiLp.smul_apply, smul_eq_mul]; ring
theorem dotV_smul_right (a : V3) (t : ℝ) (b : V3) : dotV a (t • b) = t * dotV a b := by
  simp only [dotV, PiLp.smul_apply, smul_eq_mul]; ring
theorem dotV_neg_left (a b : V3) : dotV (-a) b = -dotV a b := by
  simp only [dotV, PiLp.neg_apply]; ring
theorem dotV_neg_right (a b : V3) : dotV a (-b) = -dotV a b := by
  simp only [dotV, PiLp.neg_apply]; ring
theorem dotV_zero_left (a : V3) : dotV 0 a = 0 := by
  simp only [dotV, PiLp.zero_apply]; ring
theorem dotV_zero_right (a : V3) : dotV a 0 = 0 := by
  simp only [dotV, PiLp.zero_apply]; ring

theorem dotV_self_eq_norm_sq (a : V3) : dotV a a = ‖a‖ ^ 2 := by
  rw [norm_sq_eq_dot, dotV_eq_dotProduct]

theorem dotV_self_pos {a : V3} (ha : a ≠ 0) : 0 < dotV a a := by
  rw [dotV_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr ha) 2

theorem dotV_self_nonneg (a : V3) : 0 ≤ dotV a a := by
  rw [dotV_self_eq_norm_sq]; positivity

theorem dotV_continuous_right (a : V3) : Continuous (fun x : V3 => dotV a x) := by
  have h : (fun x : V3 => dotV a x) = fun x => inner ℝ a x := by
    ext x; exact (inner_eq_dotV a x).symm
  rw [h]
  exact continuous_const.inner continuous_id

theorem crossV_anticomm (a b : V3) : crossV a b = -crossV b a := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

theorem crossV_self (a : V3) : crossV a a = 0 := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

theorem crossV_smul_left (t : ℝ) (a b : V3) : crossV (t • a) b = t • crossV a b := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

theorem crossV_smul_right (a : V3) (t : ℝ) (b : V3) : crossV a (t • b) = t • crossV a b := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

theorem crossV_add_left (a b c : V3) : crossV (a + b) c = crossV a c + crossV b c := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

theorem crossV_add_right (a b c : V3) : crossV a (b + c) = crossV a b + crossV a c := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

theorem crossV_dot_self_left (a b : V3) : dotV (crossV a b) a = 0 := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring

theorem crossV_dot_self_right (a b : V3) : dotV (crossV a b) b = 0 := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring

theorem crossV_dot_cycle (a b c : V3) : dotV (crossV a b) c = dotV (crossV b c) a := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring

theorem crossV_dot_lagrange (a b c d : V3) :
    dotV (crossV a b) (crossV c d) = dotV a c * dotV b d - dotV a d * dotV b c := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring

theorem crossV_crossV_left (a b c : V3) :
    crossV (crossV a b) c = dotV a c • b - dotV b c • a := by
  ext i; fin_cases i <;> simp [dotV, crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

/-- Cramer's rule in `ℝ³` via triple products. -/
theorem cramer_3d (a b c x : V3) :
    dotV (crossV a b) c • x =
      dotV (crossV b c) x • a + dotV (crossV c a) x • b + dotV (crossV a b) x • c := by
  ext i; fin_cases i <;> simp [dotV, crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

/-- Planar expansion in `span {a, b}` when `dotV (crossV a b) x = 0`. -/
theorem expand_in_plane {a b x : V3} (hab : crossV a b ≠ 0) (hx : dotV (crossV a b) x = 0) :
    x = (dotV (crossV x b) (crossV a b) / dotV (crossV a b) (crossV a b)) • a +
        (dotV (crossV a x) (crossV a b) / dotV (crossV a b) (crossV a b)) • b := by
  have hpos : 0 < dotV (crossV a b) (crossV a b) := dotV_self_pos hab
  have hc : dotV (crossV a b) (crossV a b) • x =
      dotV (crossV a b) x • crossV a b +
      dotV (crossV x b) (crossV a b) • a +
      dotV (crossV a x) (crossV a b) • b := by
    ext i; fin_cases i <;> simp [dotV, crossV_apply0, crossV_apply1, crossV_apply2] <;> ring
  rw [hx, zero_smul, zero_add] at hc
  have hinv := congrArg ((dotV (crossV a b) (crossV a b))⁻¹ • ·) hc
  simp only [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hinv
  exact hinv.trans (by simp only [div_eq_inv_mul])

theorem crossV_ne_zero_iff_not_collinear3 {v w : V3} :
    crossV v w ≠ 0 ↔ ¬ Collinear3 0 v w := by
  constructor
  · intro hne hcol
    by_cases hv : v = 0
    · subst hv; exact hne (by ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2])
    · obtain ⟨c, hc⟩ := (collinear3_iff_smul hv).mp hcol
      simp only [sub_zero] at hc
      rw [hc, crossV_smul_right, crossV_self, smul_zero] at hne
      exact hne rfl
  · intro hnc h0
    apply hnc
    have hv : v ≠ 0 := by
      intro hv; subst hv; exact hnc (collinear3_of_eq rfl)
    rw [collinear3_iff_smul hv]
    have hcc := crossV_crossV_left v w v
    rw [h0] at hcc
    have hzero : crossV 0 v = 0 := by
      ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
    rw [hzero] at hcc
    have heq : dotV v v • w = dotV w v • v := sub_eq_zero.mp hcc.symm
    have hpos : 0 < dotV v v := dotV_self_pos hv
    refine ⟨dotV w v / dotV v v, ?_⟩
    simp only [sub_zero]
    have hinv := congrArg ((dotV v v)⁻¹ • ·) heq
    simp only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hinv
    exact hinv.trans (by rw [div_eq_inv_mul])

/-- `Orthonormal3` cross products: `e1 × e2 = e3`, `e3 × e1 = e2`, `e2 × e3 = e1`. -/
theorem on3_crossV {e1 e2 e3 : V3} (hon : Orthonormal3 e1 e2 e3) :
    crossV e1 e2 = e3 ∧ crossV e3 e1 = e2 ∧ crossV e2 e3 = e1 := by
  have h12 : crossV e1 e2 = e3 := by
    apply WithLp.ofLp_injective 2
    exact (crossV_eq_crossProduct e1 e2).trans (on3_cross hon)
  obtain ⟨d11, d22, _, d12, _, _, _⟩ := hon
  rw [dotV_eq_dotProduct] at d11 d22 d12
  have d21 : dotV e2 e1 = 0 := by rw [dotV_comm]; exact d12
  have h31 : crossV e3 e1 = e2 := by
    rw [← h12, crossV_crossV_left, d11, d21, one_smul, zero_smul, sub_zero]
  have h23 : crossV e2 e3 = e1 := by
    rw [← h12, crossV_anticomm e2 (crossV e1 e2), crossV_crossV_left, d12, d22,
      zero_smul, one_smul, zero_sub, neg_neg]
  exact ⟨h12, h31, h23⟩

/-- Triple product formula in terms of `azim 0 v w u`:
`dotV (crossV v w) u = ‖v‖ * r1 * r2 * sin (azim 0 v w u)` with `‖v‖, r1, r2 > 0`. -/
theorem crossV_dot_eq_mul_sin_azim {v w u : V3}
    (hw : ¬ Collinear3 0 v w) (hu : ¬ Collinear3 0 v u) :
    ∃ c : ℝ, 0 < c ∧ dotV (crossV v w) u = c * Real.sin (azim 0 v w u) := by
  have hv : v ≠ 0 := fun h => hw (h ▸ collinear3_of_eq rfl)
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (v - 0) (by simpa using hv)
  have hax : (v - 0 : V3) = dist v 0 • e3 := by rw [dist_eq_norm]; exact halign
  have hspec : AzimSpec 0 v w u (azim 0 v w u) := by
    have h := azimSpec_exists hw hu
    have heq : azim 0 v w u = Classical.epsilon (AzimSpec 0 v w u) := by
      unfold azim; simp [hw, hu]
    rw [heq]
    exact Classical.epsilon_spec h
  obtain ⟨_, _, h1, h2, hframe⟩ := hspec
  obtain ⟨ψ, r1, r2, hw_eq, hu_eq, hr1, hr2⟩ := hframe e1 e2 e3 hon hax hv
  simp only [sub_zero] at hw_eq hu_eq hax
  have hv_eq : v = ‖v‖ • e3 := by simpa [dist_zero_right] using hax
  obtain ⟨h12, h31, h23⟩ := on3_crossV hon
  obtain ⟨d11, d22, d33, d12, d13, d23, _⟩ := hon
  rw [dotV_eq_dotProduct] at d11 d22 d33 d12 d13 d23
  have h32 : crossV e3 e2 = -e1 := by rw [crossV_anticomm, h23]
  set nv := ‖v‖
  have hv_eq' : v = nv • e3 := hv_eq
  have hvw : crossV v w = (nv * r1 * Real.cos ψ) • e2 - (nv * r1 * Real.sin ψ) • e1 := by
    calc crossV v w
        = crossV (nv • e3) ((r1 * Real.cos ψ) • e1 + (r1 * Real.sin ψ) • e2 + h1 • (nv • e3)) := by
            conv_lhs => rw [hw_eq, hv_eq']
      _ = (nv * r1 * Real.cos ψ) • crossV e3 e1 + (nv * r1 * Real.sin ψ) • crossV e3 e2 +
            (nv * (h1 * nv)) • crossV e3 e3 := by
            simp only [crossV_add_right, crossV_smul_left, crossV_smul_right, smul_smul]
            congr 1; congr 1
            · congr 1; ring
            · congr 1; ring
            · congr 1; ring
      _ = (nv * r1 * Real.cos ψ) • e2 - (nv * r1 * Real.sin ψ) • e1 := by
            rw [h31, h32, crossV_self, smul_zero, add_zero, smul_neg, ← sub_eq_add_neg]
  have hdot : dotV (crossV v w) u = nv * r1 * r2 * Real.sin (azim 0 v w u) := by
    set θ := azim 0 v w u
    have hsin : Real.sin (ψ + θ) * Real.cos ψ - Real.cos (ψ + θ) * Real.sin ψ = Real.sin θ := by
      rw [← Real.sin_sub]; ring_nf
    calc dotV (crossV v w) u
        = dotV ((nv * r1 * Real.cos ψ) • e2 - (nv * r1 * Real.sin ψ) • e1)
            ((r2 * Real.cos (ψ + θ)) • e1 + (r2 * Real.sin (ψ + θ)) • e2 + h2 • (nv • e3)) := by
            conv_lhs => rw [hvw, hu_eq, hv_eq']
      _ = nv * r1 * r2 * (Real.sin (ψ + θ) * Real.cos ψ - Real.cos (ψ + θ) * Real.sin ψ) := by
            simp only [dotV_sub_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
              dotV_comm e2 e1, d11, d22, d12, d13, d23]
            ring
      _ = nv * r1 * r2 * Real.sin θ := by rw [hsin]
  exact ⟨nv * r1 * r2, mul_pos (mul_pos (norm_pos_iff.mpr hv) hr1) hr2, hdot⟩

/-- Core orientation bridge: `(v × w) · u > 0 ↔ 0 < azim 0 v w u < π` (when non-collinear). -/
theorem crossV_dot_pos_iff_azim {v w u : V3}
    (hw : ¬ Collinear3 0 v w) (hu : ¬ Collinear3 0 v u) :
    0 < dotV (crossV v w) u ↔ 0 < azim 0 v w u ∧ azim 0 v w u < Real.pi := by
  obtain ⟨c, hc, hdot⟩ := crossV_dot_eq_mul_sin_azim hw hu
  rw [hdot, mul_pos_iff_of_pos_left hc]
  have h0 : 0 ≤ azim 0 v w u := azim_nonneg 0 v w u
  have h2 : azim 0 v w u < 2 * Real.pi := azim_lt_two_pi 0 v w u
  constructor
  · intro hsin
    refine ⟨?_, ?_⟩
    · by_contra hle
      have heq : azim 0 v w u = 0 := le_antisymm (not_lt.mp hle) h0
      rw [heq, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin
    · by_contra hge
      have hge' : Real.pi ≤ azim 0 v w u := not_lt.mp hge
      have hsin_le : Real.sin (azim 0 v w u) ≤ 0 := by
        have h := Real.sin_nonneg_of_nonneg_of_le_pi
          (x := azim 0 v w u - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at h; linarith
      linarith
  · rintro ⟨hpos, hlt⟩
    exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

/-- If `(v × w) · u > 0`, then `¬ Collinear3 0 v u` automatically! -/
theorem not_collinear3_of_crossV_dot_ne_zero {v w u : V3} (h : dotV (crossV v w) u ≠ 0) :
    ¬ Collinear3 0 v u := by
  intro hcol
  by_cases hv : v = 0
  · subst hv
    apply h
    have : crossV 0 w = 0 := by
      ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
    rw [this, dotV_zero_left]
  · obtain ⟨c, hc⟩ := (collinear3_iff_smul hv).mp hcol
    simp only [sub_zero] at hc
    rw [hc, dotV_smul_right, crossV_dot_self_left, mul_zero] at h
    exact h rfl

/-- Angle addition inside a convex wedge: if `0 < azim 0 v w p < azim 0 v w u` (or `≤`),
then `azim 0 v w u = azim 0 v w p + azim 0 v p u`. -/
theorem azim_add_of_le {v w p u : V3}
    (hw : ¬ Collinear3 0 v w) (hp : ¬ Collinear3 0 v p) (hu : ¬ Collinear3 0 v u)
    (hle : azim 0 v w p ≤ azim 0 v w u) :
    azim 0 v w u = azim 0 v w p + azim 0 v p u := by
  have hv : v ≠ 0 := fun h => hw (h ▸ collinear3_of_eq rfl)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v - 0) (by simpa using hv)
  have hax : (v - 0 : V3) = dist v 0 • f3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨ψ, rw1, rp1, hrw1, hrp1, hzw, hzp⟩ := azim_frame_spec hw hp hon hax hv
  obtain ⟨ψ2, rw2, ru2, hrw2, hru2, hzw2, hzu2⟩ := azim_frame_spec hw hu hon hax hv
  obtain ⟨ψ', rp', ru', hrp', hru', hzp', hzu'⟩ := azim_frame_spec hp hu hon hax hv
  have hψw : Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((ψ2 : ℝ) : ℂ) * Complex.I) :=
    exp_pos_mul_eq hrw1 hrw2 (hzw.symm.trans hzw2)
  have hE2 : Complex.exp ((((ψ + azim 0 v w p : ℝ) : ℂ)) * Complex.I) =
      Complex.exp (((ψ' : ℝ) : ℂ) * Complex.I) :=
    exp_pos_mul_eq hrp1 hrp' (hzp.symm.trans hzp')
  have hE1' : Complex.exp ((((ψ2 + azim 0 v w u : ℝ) : ℂ)) * Complex.I) =
      Complex.exp ((((ψ' + azim 0 v p u : ℝ) : ℂ)) * Complex.I) :=
    exp_pos_mul_eq hru2 hru' (hzu2.symm.trans hzu')
  rw [exp_add_I, exp_add_I] at hE1'
  rw [exp_add_I] at hE2
  rw [hψw.symm, ← hE2] at hE1'
  have hE3 : Complex.exp (((azim 0 v w u : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((azim 0 v w p + azim 0 v p u : ℝ) : ℂ)) * Complex.I) := by
    have hkey : Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((azim 0 v w u : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((((azim 0 v w p + azim 0 v p u : ℝ) : ℂ)) * Complex.I) := by
      rw [hE1', mul_assoc, ← exp_add_I]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hkey
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE3
  have hc2 : ((azim 0 v w u : ℝ) : ℂ) * Complex.I =
      ((((azim 0 v w p + azim 0 v p u : ℝ) + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
    rw [hn]; push_cast; ring
  have hc3 : azim 0 v w u = azim 0 v w p + azim 0 v p u + (n : ℝ) * (2 * Real.pi) := by
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc2
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hp0 := azim_nonneg 0 v w p
  have hpu0 := azim_nonneg 0 v p u
  have hu2 := azim_lt_two_pi 0 v w u
  have hpu2 := azim_lt_two_pi 0 v p u
  rcases Int.lt_trichotomy n 0 with hneg | hzero | hpos
  · exfalso
    have hle2 : ((n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : (n : ℤ) ≤ -1)
    have hmul : (n : ℝ) * (2 * Real.pi) ≤ (-1 : ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hle2 h2pi.le
    linarith
  · rw [hzero] at hc3; simpa using hc3
  · exfalso
    have hge : ((n : ℤ) : ℝ) ≥ 1 := by exact_mod_cast (by omega : (n : ℤ) ≥ 1)
    have hmul : (n : ℝ) * (2 * Real.pi) ≥ (1 : ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hge h2pi.le
    linarith

/-- Convex wedge equals intersection of two open half-spaces when `0 < azim 0 v w z < π`. -/
theorem wedge_eq_inter_halfSpaces {v w z : V3}
    (hw : ¬ Collinear3 0 v w) (hz : ¬ Collinear3 0 v z)
    (hpos : 0 < azim 0 v w z) (hlt : azim 0 v w z < Real.pi) :
    wedge 0 v w z = {p : V3 | 0 < dotV (crossV v w) p ∧ 0 < dotV (crossV z v) p} := by
  ext p
  simp only [wedge, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hp, hp0, hplt⟩
    have h1 : 0 < dotV (crossV v w) p :=
      (crossV_dot_pos_iff_azim hw hp).mpr ⟨hp0, lt_trans hplt hlt⟩
    have hadd := azim_add_of_le hw hp hz hplt.le
    have hpu0 : 0 < azim 0 v p z := by linarith
    have hpult : azim 0 v p z < Real.pi := by linarith
    have h2 : 0 < dotV (crossV v p) z :=
      (crossV_dot_pos_iff_azim hp hz).mpr ⟨hpu0, hpult⟩
    have hcyc : dotV (crossV z v) p = dotV (crossV v p) z := crossV_dot_cycle z v p
    exact ⟨h1, hcyc.symm ▸ h2⟩
  · rintro ⟨h1, h2⟩
    have hp : ¬ Collinear3 0 v p := not_collinear3_of_crossV_dot_ne_zero h1.ne'
    have ⟨hp0, hppi⟩ := (crossV_dot_pos_iff_azim hw hp).mp h1
    have hcyc : dotV (crossV v p) z = dotV (crossV z v) p := (crossV_dot_cycle z v p).symm
    have ⟨hpu0, hpupi⟩ := (crossV_dot_pos_iff_azim hp hz).mp (hcyc.symm ▸ h2)
    refine ⟨hp, hp0, ?_⟩
    by_contra hge
    have hle : azim 0 v w z ≤ azim 0 v w p := not_lt.mp hge
    have hadd := azim_add_of_le hw hz hp hle
    have hzp0 : 0 ≤ azim 0 v z p := azim_nonneg 0 v z p
    have hzplt : azim 0 v z p < Real.pi := by linarith
    have hcompl := azim_compl hz hp
    rcases eq_or_lt_of_le hzp0 with hzero | hzp_pos
    · have := (azim_eq_zero_symm hz hp).mp hzero.symm
      linarith
    · rw [if_neg hzp_pos.ne'] at hcompl
      linarith

/-! ## Section 2: `xfan`/`yfan` Geometry, Local Half-Disk Obstruction & Arc Exclusion -/

/-- Explicit cone characterization of `affGe {0} {v, w}` when `¬ Collinear3 0 v w`. -/
theorem mem_affGe_zero_pair_iff {v w y : V3} (hnc : ¬ Collinear3 0 v w) :
    y ∈ affGe ({0} : Set V3) {v, w} ↔ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ y = a • v + b • w := by
  have h0v : (0 : V3) ≠ v := fun h => hnc (h ▸ collinear3_of_eq rfl)
  have h0w : (0 : V3) ≠ w := fun h => hnc (by rw [← h]; exact collinear3_pair_left rfl)
  have hvw : v ≠ w := fun h => hnc (by rw [h]; exact collinear3_pair_right rfl)
  constructor
  · rintro ⟨f, hfin, hsum, hnn, _⟩
    rw [sum_insert_pair_v hfin h0v h0w hvw, smul_zero, zero_add] at hsum
    exact ⟨f v, f w, hnn v (by simp), hnn w (by simp), hsum⟩
  · rintro ⟨a, b, ha, hb, hy⟩
    exact Affsign.of_triple a b ha hb (by simp [hy]) h0v h0w hvw

/-- Explicit cone characterization of `affGt {0} {v, w}` when `¬ Collinear3 0 v w`. -/
theorem mem_affGt_zero_pair_iff {v w y : V3} (hnc : ¬ Collinear3 0 v w) :
    y ∈ affGt ({0} : Set V3) {v, w} ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ y = a • v + b • w := by
  have h0v : (0 : V3) ≠ v := fun h => hnc (h ▸ collinear3_of_eq rfl)
  have h0w : (0 : V3) ≠ w := fun h => hnc (by rw [← h]; exact collinear3_pair_left rfl)
  have hvw : v ≠ w := fun h => hnc (by rw [h]; exact collinear3_pair_right rfl)
  constructor
  · rintro ⟨f, hfin, hsum, hpos, _⟩
    rw [sum_insert_pair_v hfin h0v h0w hvw, smul_zero, zero_add] at hsum
    exact ⟨f v, f w, hpos v (by simp), hpos w (by simp), hsum⟩
  · rintro ⟨a, b, ha, hb, hy⟩
    exact Affsign.of_triple a b ha hb (by simp [hy]) h0v h0w hvw

/-- Linear-functional characterization of `affGe {0} {v, w}` (closedness in 3 lines!). -/
theorem mem_affGe_zero_pair_dot_iff {v w y : V3} (hnc : ¬ Collinear3 0 v w) :
    y ∈ affGe ({0} : Set V3) {v, w} ↔
      dotV (crossV v w) y = 0 ∧
      0 ≤ dotV (crossV w (crossV v w)) y ∧
      0 ≤ dotV (crossV (crossV v w) v) y := by
  have hne : crossV v w ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc
  have hpos : 0 < dotV (crossV v w) (crossV v w) := dotV_self_pos hne
  rw [mem_affGe_zero_pair_iff hnc]
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [dotV_add_right, dotV_smul_right, dotV_smul_right,
        crossV_dot_self_left, crossV_dot_self_right]; ring
    · have h1 : dotV (crossV w (crossV v w)) (a • v + b • w) =
          a * dotV (crossV v w) (crossV v w) := by
        rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_cycle w (crossV v w) v, crossV_dot_cycle (crossV v w) v w]
        ring
      rw [h1]; exact mul_nonneg ha hpos.le
    · have h2 : dotV (crossV (crossV v w) v) (a • v + b • w) =
          b * dotV (crossV v w) (crossV v w) := by
        rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_right,
          crossV_dot_cycle (crossV v w) v w]
        ring
      rw [h2]; exact mul_nonneg hb hpos.le
  · rintro ⟨h0, h1, h2⟩
    refine ⟨dotV (crossV y w) (crossV v w) / dotV (crossV v w) (crossV v w),
            dotV (crossV v y) (crossV v w) / dotV (crossV v w) (crossV v w), ?_, ?_,
            expand_in_plane hne h0⟩
    · rw [crossV_dot_cycle y w (crossV v w)]
      exact div_nonneg h1 hpos.le
    · rw [crossV_dot_cycle v y (crossV v w), crossV_dot_cycle y (crossV v w) v]
      exact div_nonneg h2 hpos.le

theorem isClosed_affGe_zero_pair {v w : V3} (hnc : ¬ Collinear3 0 v w) :
    IsClosed (affGe ({0} : Set V3) {v, w}) := by
  have heq : affGe ({0} : Set V3) {v, w} =
      {y | dotV (crossV v w) y = 0} ∩
      {y | 0 ≤ dotV (crossV w (crossV v w)) y} ∩
      {y | 0 ≤ dotV (crossV (crossV v w) v) y} := by
    ext y; rw [mem_affGe_zero_pair_dot_iff hnc]; simp [and_assoc]
  rw [heq]
  exact ((isClosed_eq (dotV_continuous_right _) continuous_const).inter
    (isClosed_le continuous_const (dotV_continuous_right _))).inter
    (isClosed_le continuous_const (dotV_continuous_right _))

theorem edge_eq_pair {E : Set (Set V3)} (hgraph : Graph E) {e : Set V3} (he : e ∈ E) :
    ∃ v w : V3, v ≠ w ∧ e = {v, w} := by
  obtain ⟨hfin, hcard⟩ := hgraph e he
  obtain ⟨v, w, hne, hfs⟩ := Finset.card_eq_two.mp hcard
  refine ⟨v, w, hne, ?_⟩
  ext z
  rw [← hfin.mem_toFinset, hfs]
  simp

theorem isClosed_xfan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    IsClosed (xfan 0 V E) := by
  have heq : xfan 0 V E = ⋃ e ∈ E, affGe ({0} : Set V3) e := by
    ext y; simp [xfan]
  rw [heq]
  refine Set.Finite.isClosed_biUnion (setEdgesFiniteFan hfan) fun e he => ?_
  obtain ⟨v, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he
  exact isClosed_affGe_zero_pair (hfan.2.2.2.2.1 {v, w} he)

theorem isOpen_yfan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    IsOpen (yfan 0 V E) := by
  have heq : yfan 0 V E = (xfan 0 V E)ᶜ := by ext y; simp [yfan]
  rw [heq]
  exact (isClosed_xfan hfan).isOpen_compl

theorem smul_mem_xfan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {y : V3} (hy : y ∈ xfan 0 V E) {c : ℝ} (hc : 0 ≤ c) :
    c • y ∈ xfan 0 V E := by
  obtain ⟨e, he, hye⟩ := hy
  obtain ⟨v, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he
  have hnc := hfan.2.2.2.2.1 {v, w} he
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_affGe_zero_pair_iff hnc).mp hye
  refine ⟨{v, w}, he, (mem_affGe_zero_pair_iff hnc).mpr ⟨c * a, c * b,
    mul_nonneg hc ha, mul_nonneg hc hb, ?_⟩⟩
  rw [smul_add, smul_smul, smul_smul]

theorem smul_mem_yfan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {y : V3} (hy : y ∈ yfan 0 V E) {c : ℝ} (hc : 0 < c) :
    c • y ∈ yfan 0 V E := by
  refine ⟨Set.mem_univ _, fun hmem => hy.2 ?_⟩
  have h := smul_mem_xfan hfan hmem (inv_pos.mpr hc).le
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h

theorem isOpen_component_yfan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E) : IsOpen U := by
  obtain ⟨b, hb, rfl⟩ := hU
  exact (isOpen_yfan hfan).connectedComponentIn

theorem smul_mem_component_yfan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {y : V3} (hy : y ∈ U) {c : ℝ} (hc : 0 < c) : c • y ∈ U := by
  obtain ⟨b, hb, rfl⟩ := hU
  have hray_sub : (fun t : ℝ => t • y) '' Set.Ioi (0 : ℝ) ⊆ yfan 0 V E := by
    rintro _ ⟨t, ht, rfl⟩
    exact smul_mem_yfan hfan (connectedComponentIn_subset (yfan 0 V E) b hy) ht
  have hconn : IsPreconnected ((fun t : ℝ => t • y) '' Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).isPreconnected.image _ (continuous_id.smul continuous_const).continuousOn
  have h1 : y ∈ (fun t : ℝ => t • y) '' Set.Ioi (0 : ℝ) :=
    ⟨1, Set.mem_Ioi.mpr zero_lt_one, one_smul ℝ y⟩
  have hsub := hconn.subset_connectedComponentIn h1 hray_sub
  have hEq : connectedComponentIn (yfan 0 V E) y = connectedComponentIn (yfan 0 V E) b :=
    (connectedComponentIn_eq hy).symm
  rw [← hEq]
  exact hsub ⟨c, hc, rfl⟩

/-- `fullySurrounded` implies every vertex has degree `> 1` and `fan80 0 V E`. -/
theorem fullySurrounded_iff_card_fan80 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    fullySurrounded V E ↔ (∀ v ∈ V, 1 < (setOfEdge v V E).ncard) ∧ fan80 0 V E := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · intro hfs
    have hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard := by
      intro v hv
      have hne_empty : setOfEdge v V E ≠ ∅ := by
        intro hemp
        have hd : (v, v) ∈ dartOfFan V E := Or.inl ⟨rfl, hv, hemp⟩
        have hlt := hfs (v, v) hd
        simp [azimDart] at hlt
        linarith
      have hfin : (setOfEdge v V E).Finite := remark_finite_fan1 v V E hfan.2.2.1.1
      obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
      have hne_one : (setOfEdge v V E).ncard ≠ 1 := by
        intro hone
        have he : {v, w} ∈ E := (properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw
        have hvw : v ≠ w := edge_ne_of_fan hfan he
        have hd : (v, w) ∈ dartOfFan V E := Or.inr he
        have hlt := hfs (v, w) hd
        simp [azimDart, azimFan, hvw, hone] at hlt
        linarith
      have hpos : 0 < (setOfEdge v V E).ncard :=
        Set.ncard_pos hfin |>.mpr ⟨w, hw⟩
      omega
    refine ⟨hcard, fun v w he => ?_⟩
    have hv : v ∈ V := (fan_mem_of_edge hfan he).1
    have hvw : v ≠ w := edge_ne_of_fan hfan he
    have hd : (v, w) ∈ dartOfFan V E := Or.inr he
    have hlt := hfs (v, w) hd
    have hc1 := hcard v hv
    simp only [azimDart, if_neg hvw, azimFan, if_pos hc1] at hlt
    have hw_mem : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp he
    have hne_sing : setOfEdge v V E ≠ {w} := by
      intro hs; rw [hs, Set.ncard_singleton] at hc1; omega
    obtain ⟨hσmem, hσne, _⟩ := SIGMA_FAN hne_sing hfan hw_mem
    have hσe : {v, sigmaFan 0 V E v w} ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hσmem
    have hpos : 0 < azim 0 v w (sigmaFan 0 V E v w) := by
      rcases eq_or_lt_of_le (azim_nonneg 0 v w (sigmaFan 0 V E v w)) with h0 | hpos
      · exfalso; exact hσne (unique_azim0_point_fan hfan he hσe h0.symm).symm
      · exact hpos
    exact ⟨hpos, hlt⟩
  · rintro ⟨hcard, h80⟩ d hd
    rcases hd with ⟨hd12, hv, hemp⟩ | he
    · exfalso
      have := hcard d.1 hv
      rw [hemp, Set.ncard_empty] at this
      omega
    · have hv : d.1 ∈ V := (fan_mem_of_edge hfan he).1
      have hne : d.1 ≠ d.2 := edge_ne_of_fan hfan he
      have hc1 := hcard d.1 hv
      simp only [azimDart, if_neg hne, azimFan, if_pos hc1]
      exact (h80 d.1 d.2 he).2

theorem zero_mem_xfan_of_card {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) :
    (0 : V3) ∈ xfan 0 V E := by
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hfan.2.2.1.2
  have hfin : (setOfEdge v V E).Finite := remark_finite_fan1 v V E hfan.2.2.1.1
  have hpos : 0 < (setOfEdge v V E).ncard := by have := hcard v hv; omega
  obtain ⟨w, hw⟩ := (Set.ncard_pos hfin).mp hpos
  have he : {v, w} ∈ E := (properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw
  refine ⟨{v, w}, he, (mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 {v, w} he)).mpr
    ⟨0, 0, le_rfl, le_rfl, by simp⟩⟩

theorem ne_zero_of_mem_yfan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard)
    {y : V3} (hy : y ∈ yfan 0 V E) : y ≠ 0 :=
  fun h => hy.2 (h ▸ zero_mem_xfan_of_card hfan hcard)

/-- Key local surroundedness lemma: at any vertex `v ∈ V` and any `n ≠ 0` orthogonal to `v`,
some edge `{v, w} ∈ E` enters the open half-space `dotV n w > 0`. -/
theorem exists_edge_dot_pos {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {v n : V3} (hv : v ∈ V) (hn : n ≠ 0) (hnv : dotV n v = 0) :
    ∃ w ∈ setOfEdge v V E, 0 < dotV n w := by
  by_contra hall
  push Not at hall
  have hv0 : v ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv)
  -- Build right-handed orthonormal frame `(e1, e2, e3)` with `e3 = v / ‖v‖`, `e1 = n / ‖n‖`.
  set e3 : V3 := (‖v‖)⁻¹ • v
  set e1 : V3 := (‖n‖)⁻¹ • n
  set e2 : V3 := crossV e3 e1
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hn_norm : 0 < ‖n‖ := norm_pos_iff.mpr hn
  have de3 : dotV e3 e3 = 1 := by
    rw [show e3 = (‖v‖)⁻¹ • v from rfl, dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]
    field_simp
  have de1 : dotV e1 e1 = 1 := by
    rw [show e1 = (‖n‖)⁻¹ • n from rfl, dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]
    field_simp
  have de13 : dotV e1 e3 = 0 := by
    simp only [e1, e3, dotV_smul_left, dotV_smul_right, hnv]; ring
  have de31 : dotV e3 e1 = 0 := by rw [dotV_comm]; exact de13
  have de2 : dotV e2 e2 = 1 := by
    simp only [e2, crossV_dot_lagrange, de3, de1, de31, de13]; ring
  have de12 : dotV e1 e2 = 0 := by
    simp only [e2, dotV_comm e1 (crossV e3 e1), crossV_dot_self_right]
  have de23 : dotV e2 e3 = 0 := by
    simp only [e2, crossV_dot_self_left]
  have hcross12 : crossV e1 e2 = e3 := by
    simp only [e2, crossV_anticomm e3 e1]
    rw [crossV_anticomm e1 (-crossV e1 e3)]
    have : crossV (-crossV e1 e3) e1 = -crossV (crossV e1 e3) e1 := by
      rw [show -crossV e1 e3 = (-1 : ℝ) • crossV e1 e3 by simp, crossV_smul_left]; simp
    rw [this, crossV_crossV_left, de1, de31, zero_smul, one_smul]; simp
  have hon : Orthonormal3 e1 e2 e3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dotV_eq_dotProduct]; exact de1
    · rw [dotV_eq_dotProduct]; exact de2
    · rw [dotV_eq_dotProduct]; exact de3
    · rw [dotV_eq_dotProduct]; exact de12
    · rw [dotV_eq_dotProduct]; exact de13
    · rw [dotV_eq_dotProduct]; exact de23
    · rw [← crossV_eq_crossProduct, dotV_eq_dotProduct, hcross12, de3]; norm_num
  have hax : (v - 0 : V3) = dist v 0 • e3 := by
    simp only [sub_zero, dist_zero_right, e3, smul_smul, mul_inv_cancel₀ hv_norm.ne', one_smul]
  have hnc_e1 : ¬ Collinear3 0 v e1 := by
    intro hcol
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hv0).mp hcol
    simp only [sub_zero] at hc
    have hdot := congrArg (dotV e1) hc
    rw [de1, dotV_smul_right, show dotV e1 v = 0 from by
      simp only [e1, dotV_smul_left, hnv, mul_zero], mul_zero] at hdot
    norm_num at hdot
  -- Every neighbor `w` has `π/2 ≤ azim 0 v e1 w ≤ 3π/2`.
  have haz_bounds : ∀ w ∈ setOfEdge v V E,
      Real.pi / 2 ≤ azim 0 v e1 w ∧ azim 0 v e1 w ≤ 3 * Real.pi / 2 := by
    intro w hw
    have he : {v, w} ∈ E := (properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw
    have hncw : ¬ Collinear3 0 v w := hfan.2.2.2.2.1 {v, w} he
    obtain ⟨ψ, r1, r2, hr1, hr2, hz1, hz2⟩ := azim_frame_spec hnc_e1 hncw hon hax hv0
    have hz1_val : zOf e1 e2 (e1 - 0) = (1 : ℂ) := by
      simp only [sub_zero, zOf, dotV_eq_dotProduct, de1, de12]
      norm_num
    rw [hz1_val] at hz1
    have hψ : Complex.exp ((ψ : ℂ) * Complex.I) = 1 := by
      have h := exp_pos_mul_eq hr1 zero_lt_one (a := r1) (b := 1) (α := ψ) (β := 0)
        (by simpa using hz1.symm)
      simpa using h
    rw [exp_add_I, hψ, one_mul] at hz2
    have hre := congrArg Complex.re hz2
    simp only [zOf, sub_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_re] at hre
    have hdot_le : dotV e1 w ≤ 0 := by
      simp only [e1, dotV_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hn_norm).le (hall w hw)
    rw [dotV_eq_dotProduct, dotV_comm] at hre
    have hcos_le : Real.cos (azim 0 v e1 w) ≤ 0 := by
      nlinarith [hre, hdot_le, hr2]
    have h0 := azim_nonneg 0 v e1 w
    have h2 := azim_lt_two_pi 0 v e1 w
    constructor
    · by_contra hlt
      push Not at hlt
      have hpos := Real.cos_pos_of_mem_Ioo
        (Set.mem_Ioo.mpr ⟨by linarith [Real.pi_pos], hlt⟩)
      linarith
    · by_contra hgt
      push Not at hgt
      have hpos : 0 < Real.cos (azim 0 v e1 w) := by
        rw [← Real.cos_sub_two_pi]
        exact Real.cos_pos_of_mem_Ioo (Set.mem_Ioo.mpr ⟨by linarith, by linarith [Real.pi_pos]⟩)
      linarith
  -- Pick `wmax ∈ setOfEdge v V E` maximizing `azim 0 v e1 w`.
  have hfin : (setOfEdge v V E).Finite := remark_finite_fan1 v V E hfan.2.2.1.1
  have hne : hfin.toFinset.Nonempty := by
    have hpos : 0 < (setOfEdge v V E).ncard := by have := hcard v hv; omega
    obtain ⟨w, hw⟩ := (Set.ncard_pos hfin).mp hpos
    exact ⟨w, hfin.mem_toFinset.mpr hw⟩
  obtain ⟨wmax, hwmax_fs, hwmax_ge⟩ :=
    Finset.exists_max_image hfin.toFinset (fun w => azim 0 v e1 w) hne
  have hwmax : wmax ∈ setOfEdge v V E := hfin.mem_toFinset.mp hwmax_fs
  have hne_sing : setOfEdge v V E ≠ {wmax} := by
    intro hs; have := hcard v hv; rw [hs, Set.ncard_singleton] at this; omega
  obtain ⟨hσmem, hσne, _⟩ := SIGMA_FAN hne_sing hfan hwmax
  set w' := sigmaFan 0 V E v wmax
  have he_max : {v, wmax} ∈ E := (properties_of_setOfEdge_fan 0 V E v wmax hfan).mpr hwmax
  have he_w' : {v, w'} ∈ E := (properties_of_setOfEdge_fan 0 V E v w' hfan).mpr hσmem
  have hnc_max : ¬ Collinear3 0 v wmax := hfan.2.2.2.2.1 _ he_max
  have hnc_w' : ¬ Collinear3 0 v w' := hfan.2.2.2.2.1 _ he_w'
  have hle_max : azim 0 v e1 w' ≤ azim 0 v e1 wmax := hwmax_ge w' (hfin.mem_toFinset.mpr hσmem)
  have hadd := azim_add_of_le hnc_e1 hnc_w' hnc_max hle_max
  have hne_zero : azim 0 v w' wmax ≠ 0 := by
    intro h0
    exact hσne (unique_azim0_point_fan hfan he_w' he_max h0)
  have hcompl := azim_compl hnc_w' hnc_max
  rw [if_neg hne_zero] at hcompl
  have ⟨_, hmax_ub⟩ := haz_bounds wmax hwmax
  have ⟨hw'_lb, _⟩ := haz_bounds w' hσmem
  have hlt_pi : azim 0 v wmax w' < Real.pi := (h80 v wmax he_max).2
  linarith

/-- Core local obstruction (Part 1): a vertex ray cannot have an empty open half-disk in `yfan`. -/
theorem no_empty_half_disk_at_vertex {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {v n : V3} (hv : v ∈ V) (hn : n ≠ 0) (hnv : dotV n v = 0)
    {c : ℝ} (hc : 0 < c) {W : Set V3} (hW : IsOpen W) (hcv : c • v ∈ W)
    (hempty : ∀ y ∈ W, 0 < dotV n y → y ∈ yfan 0 V E) : False := by
  obtain ⟨w, hw, hnw⟩ := exists_edge_dot_pos hfan hcard h80 hv hn hnv
  have he : {v, w} ∈ E := (properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw
  have hnc : ¬ Collinear3 0 v w := hfan.2.2.2.2.1 {v, w} he
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW (c • v) hcv
  have hw0 : w ≠ 0 := fun h => hnw.ne' (by rw [h, dotV_zero_right])
  set t : ℝ := ε / (2 * ‖w‖)
  have ht : 0 < t := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hw0))
  set y : V3 := c • v + t • w
  have hyW : y ∈ W := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, show y - c • v = t • w by simp [y],
      norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have : t * ‖w‖ = ε / 2 := by simp only [t]; field_simp
    linarith
  have hny : 0 < dotV n y := by
    simp only [y, dotV_add_right, dotV_smul_right, hnv, mul_zero, zero_add]
    exact mul_pos ht hnw
  have hy_yfan : y ∈ yfan 0 V E := hempty y hyW hny
  have hy_xfan : y ∈ xfan 0 V E :=
    ⟨{v, w}, he, (mem_affGe_zero_pair_iff hnc).mpr ⟨c, t, hc.le, ht.le, rfl⟩⟩
  exact hy_yfan.2 hy_xfan

/-- Core local obstruction (Part 2): an edge interior point with an empty open half-disk forces
the entire edge `{v, w}` into `n^⊥`. -/
theorem edge_in_plane_of_empty_half_disk {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w n z : V3} (he : {v, w} ∈ E)
    (hz : z ∈ affGt ({0} : Set V3) {v, w}) (hnz : dotV n z = 0)
    {W : Set V3} (hW : IsOpen W) (hzW : z ∈ W)
    (hempty : ∀ y ∈ W, 0 < dotV n y → y ∈ yfan 0 V E) :
    dotV n v = 0 ∧ dotV n w = 0 := by
  have hnc : ¬ Collinear3 0 v w := hfan.2.2.2.2.1 {v, w} he
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_affGt_zero_pair_iff hnc).mp hz
  have hlin : a * dotV n v + b * dotV n w = 0 := by
    simpa [dotV_add_right, dotV_smul_right] using hnz
  have hnv_le : dotV n v ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW (a • v + b • w) hzW
    have hv0 : v ≠ 0 := fun h => hpos.ne' (by rw [h, dotV_zero_right])
    set t : ℝ := ε / (2 * ‖v‖)
    have ht : 0 < t := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hv0))
    set y : V3 := (a + t) • v + b • w
    have hyW : y ∈ W := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, show y - (a • v + b • w) = t • v by simp [y, add_smul],
        norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have : t * ‖v‖ = ε / 2 := by simp only [t]; field_simp
      linarith
    have hny : 0 < dotV n y := by
      have : dotV n y = (a * dotV n v + b * dotV n w) + t * dotV n v := by
        simp only [y, dotV_add_right, dotV_smul_right]; ring
      rw [this, hlin, zero_add]
      exact mul_pos ht hpos
    have hy_xfan : y ∈ xfan 0 V E :=
      ⟨{v, w}, he, (mem_affGe_zero_pair_iff hnc).mpr ⟨a + t, b, by linarith, hb.le, rfl⟩⟩
    exact (hempty y hyW hny).2 hy_xfan
  have hnw_le : dotV n w ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW (a • v + b • w) hzW
    have hw0 : w ≠ 0 := fun h => hpos.ne' (by rw [h, dotV_zero_right])
    set t : ℝ := ε / (2 * ‖w‖)
    have ht : 0 < t := div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hw0))
    set y : V3 := a • v + (b + t) • w
    have hyW : y ∈ W := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, show y - (a • v + b • w) = t • w by simp [y, add_smul],
        norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have : t * ‖w‖ = ε / 2 := by simp only [t]; field_simp
      linarith
    have hny : 0 < dotV n y := by
      have : dotV n y = (a * dotV n v + b * dotV n w) + t * dotV n w := by
        simp only [y, dotV_add_right, dotV_smul_right]; ring
      rw [this, hlin, zero_add]
      exact mul_pos ht hpos
    have hy_xfan : y ∈ xfan 0 V E :=
      ⟨{v, w}, he, (mem_affGe_zero_pair_iff hnc).mpr ⟨a, b + t, ha.le, by linarith, rfl⟩⟩
    exact (hempty y hyW hny).2 hy_xfan
  constructor <;> nlinarith

/-- Universal Arc Exclusion Lemma (handles both triangle sweeps and semicircle sweeps via 1D IVT!). -/
theorem no_xfan_on_arc_with_empty_side {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {n : V3} (hn : n ≠ 0) {γ : ℝ → V3}
    (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hplane : ∀ t ∈ Set.Icc (0 : ℝ) 1, dotV n (γ t) = 0)
    (hne0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0)
    (h0 : γ 0 ∈ yfan 0 V E) (h1 : γ 1 ∈ yfan 0 V E)
    (hempty : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∃ W : Set V3, IsOpen W ∧ γ t ∈ W ∧ ∀ y ∈ W, 0 < dotV n y → y ∈ yfan 0 V E) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ yfan 0 V E := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t0, ht0_icc, ht0_not⟩ := hnot
  have ht0_ioo : t0 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ht0_icc.1 with rfl | h
      · exact absurd h0 ht0_not
      · exact h
    · rcases eq_or_lt_of_le ht0_icc.2 with rfl | h
      · exact absurd h1 ht0_not
      · exact h
  have ht0_xfan : γ t0 ∈ xfan 0 V E := by
    by_contra h
    exact ht0_not ⟨Set.mem_univ _, h⟩
  obtain ⟨e, he, hmem_e⟩ := ht0_xfan
  obtain ⟨v, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he
  have hnc : ¬ Collinear3 0 v w := hfan.2.2.2.2.1 {v, w} he
  have hvV : v ∈ V := (fan_mem_of_edge hfan he).1
  have hwV : w ∈ V := (fan_mem_of_edge hfan he).2
  obtain ⟨a0, b0, ha0, hb0, hγt0⟩ := (mem_affGe_zero_pair_iff hnc).mp hmem_e
  obtain ⟨W0, hW0, hγW0, hE0⟩ := hempty t0 ht0_ioo
  rcases eq_or_lt_of_le ha0 with rfl | ha0_pos
  · have hb0_pos : 0 < b0 := by
      rcases eq_or_lt_of_le hb0 with rfl | h
      · exfalso; exact hne0 t0 ht0_icc (by simp [hγt0])
      · exact h
    have hnw : dotV n w = 0 := by
      have := hplane t0 ht0_icc
      rw [hγt0, zero_smul, zero_add, dotV_smul_right] at this
      exact (mul_eq_zero.mp this).resolve_left hb0_pos.ne'
    exact no_empty_half_disk_at_vertex hfan hcard h80 hwV hn hnw hb0_pos hW0
      (by simpa [hγt0] using hγW0) hE0
  rcases eq_or_lt_of_le hb0 with rfl | hb0_pos
  · have hnv : dotV n v = 0 := by
      have := hplane t0 ht0_icc
      rw [hγt0, zero_smul, add_zero, dotV_smul_right] at this
      exact (mul_eq_zero.mp this).resolve_left ha0_pos.ne'
    exact no_empty_half_disk_at_vertex hfan hcard h80 hvV hn hnv ha0_pos hW0
      (by simpa [hγt0] using hγW0) hE0
  -- Both `a0 > 0` and `b0 > 0`: entire edge `{v, w}` lies in `n^⊥`.
  have ⟨hnv, hnw⟩ := edge_in_plane_of_empty_half_disk hfan he
    ((mem_affGt_zero_pair_iff hnc).mpr ⟨a0, b0, ha0_pos, hb0_pos, hγt0⟩)
    (hplane t0 ht0_icc) hW0 hγW0 hE0
  -- Since `v, w ∈ n^⊥` are linearly independent, `crossV v w` is parallel to `n`!
  have hvw_ne : crossV v w ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc
  have hcross_par : ∀ t ∈ Set.Icc (0 : ℝ) 1, dotV (crossV v w) (γ t) = 0 := by
    intro t ht
    -- `n` is orthogonal to both `v` and `w`, so `n` is parallel to `crossV v w`.
    have hc : dotV (crossV v w) (crossV v w) • n =
        dotV (crossV v w) n • crossV v w := by
      have h3 := cramer_3d v w (crossV v w) n
      have h1 : dotV (crossV w (crossV v w)) n = 0 := by
        rw [crossV_anticomm w (crossV v w), dotV_neg_left, crossV_crossV_left,
          dotV_sub_left, dotV_smul_left, dotV_smul_left, dotV_comm w n, dotV_comm v n, hnv, hnw]
        ring
      have h2 : dotV (crossV (crossV v w) v) n = 0 := by
        rw [crossV_crossV_left, dotV_sub_left, dotV_smul_left, dotV_smul_left,
          dotV_comm w n, dotV_comm v n, hnv, hnw]
        ring
      rw [h1, h2, zero_smul, zero_smul, zero_add, zero_add] at h3
      exact h3
    have hndot : dotV (crossV v w) n ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hc
      have hpos := dotV_self_pos hvw_ne
      exact hn ((smul_eq_zero.mp hc).resolve_left hpos.ne')
    have hdot_eq := congrArg (fun u => dotV u (γ t)) hc
    simp only [dotV_smul_left, hplane t ht, mul_zero] at hdot_eq
    exact (mul_eq_zero.mp hdot_eq.symm).resolve_left hndot
  -- Define continuous coordinates `α(t), β(t)` on `[0, 1]` such that `γ t = α t • v + β t • w`.
  set D := dotV (crossV v w) (crossV v w)
  have hDpos : 0 < D := dotV_self_pos hvw_ne
  set α : ℝ → ℝ := fun t => dotV (crossV w (crossV v w)) (γ t) / D
  set β : ℝ → ℝ := fun t => dotV (crossV (crossV v w) v) (γ t) / D
  have hγ_rep : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = α t • v + β t • w := by
    intro t ht
    have h := expand_in_plane hvw_ne (hcross_par t ht)
    have h1 : dotV (crossV (γ t) w) (crossV v w) = dotV (crossV w (crossV v w)) (γ t) :=
      crossV_dot_cycle (γ t) w (crossV v w)
    have h2 : dotV (crossV v (γ t)) (crossV v w) = dotV (crossV (crossV v w) v) (γ t) := by
      rw [crossV_dot_cycle v (γ t) (crossV v w), crossV_dot_cycle (γ t) (crossV v w) v]
    simpa only [α, β, D, h1, h2] using h
  have hα_cont : ContinuousOn α (Set.Icc 0 1) :=
    ((dotV_continuous_right _).comp_continuousOn hcont).div_const D
  have hβ_cont : ContinuousOn β (Set.Icc 0 1) :=
    ((dotV_continuous_right _).comp_continuousOn hcont).div_const D
  have hα_t0 : α t0 = a0 := by
    have hthis := hγ_rep t0 ht0_icc
    have hsub : (α t0 - a0) • v + (β t0 - b0) • w = 0 := by
      rw [hγt0] at hthis
      have h0 : (α t0 • v + β t0 • w) - (a0 • v + b0 • w) = 0 := sub_eq_zero.mpr hthis.symm
      rw [← h0]; module
    have hcw := congrArg (crossV · w) hsub
    simp only [crossV_add_left, crossV_smul_left, crossV_self, smul_zero, add_zero] at hcw
    have h0 : crossV 0 w = 0 := by
      ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
    rw [h0] at hcw
    linarith [(smul_eq_zero.mp hcw).resolve_right hvw_ne]
  have hβ_t0 : β t0 = b0 := by
    have hthis := hγ_rep t0 ht0_icc
    have hsub : (α t0 - a0) • v + (β t0 - b0) • w = 0 := by
      rw [hγt0] at hthis
      have h0 : (α t0 • v + β t0 • w) - (a0 • v + b0 • w) = 0 := sub_eq_zero.mpr hthis.symm
      rw [← h0]; module
    have hcv := congrArg (crossV v ·) hsub
    simp only [crossV_add_right, crossV_smul_right, crossV_self, smul_zero, zero_add] at hcv
    have h0 : crossV v 0 = 0 := by
      ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
    rw [h0] at hcv
    linarith [(smul_eq_zero.mp hcv).resolve_right hvw_ne]
  -- At `t = 0`, `γ 0 ∉ xfan`, so `α 0 < 0 ∨ β 0 < 0`.
  have h0_neg : α 0 < 0 ∨ β 0 < 0 := by
    by_contra hnn
    push Not at hnn
    have hmem : γ 0 ∈ xfan 0 V E :=
      ⟨{v, w}, he, (mem_affGe_zero_pair_iff hnc).mpr
        ⟨α 0, β 0, hnn.1, hnn.2, hγ_rep 0 ⟨le_rfl, zero_le_one⟩⟩⟩
    exact h0.2 hmem
  -- Take `t1 = sSup {t ∈ [0, t0] | α t ≤ 0 ∨ β t ≤ 0}`: then `0 < t1 < t0`,
  -- `α t1 ≥ 0`, `β t1 ≥ 0`, and one of `α t1, β t1` is `0`!
  set S : Set ℝ := {t ∈ Set.Icc 0 t0 | α t ≤ 0 ∨ β t ≤ 0}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht0_ioo.1.le⟩, h0_neg.imp le_of_lt le_of_lt⟩
  have hS_bdd : BddAbove S := ⟨t0, fun _ ht => ht.1.2⟩
  set t1 := sSup S
  have ht1_le : t1 ≤ t0 := csSup_le hS_ne fun _ ht => ht.1.2
  have ht1_ge : 0 ≤ t1 := le_csSup hS_bdd ⟨⟨le_rfl, ht0_ioo.1.le⟩, h0_neg.imp le_of_lt le_of_lt⟩
  have ht1_icc : t1 ∈ Set.Icc (0 : ℝ) 1 := ⟨ht1_ge, ht1_le.trans ht0_icc.2⟩
  -- `S` is closed in `[0, t0]`, hence closed in `ℝ`, so `t1 ∈ S`.
  have hS_closed : IsClosed S := by
    have hsub : Set.Icc (0 : ℝ) t0 ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right ht0_icc.2
    have hαc : ContinuousOn α (Set.Icc 0 t0) := hα_cont.mono hsub
    have hβc : ContinuousOn β (Set.Icc 0 t0) := hβ_cont.mono hsub
    have h1 : IsClosed {t ∈ Set.Icc (0 : ℝ) t0 | α t ≤ 0} :=
      hαc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have h2 : IsClosed {t ∈ Set.Icc (0 : ℝ) t0 | β t ≤ 0} :=
      hβc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hU : S = {t ∈ Set.Icc (0 : ℝ) t0 | α t ≤ 0} ∪ {t ∈ Set.Icc (0 : ℝ) t0 | β t ≤ 0} := by
      ext t; simp [S]
    rw [hU]; exact h1.union h2
  have ht1_mem : t1 ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  -- `t1 < t0` because `α t0 > 0` and `β t0 > 0`.
  have ht1_lt : t1 < t0 := by
    rcases eq_or_lt_of_le ht1_le with heq | hlt
    · exfalso
      rcases ht1_mem.2 with hα | hβ
      · rw [heq, hα_t0] at hα; linarith
      · rw [heq, hβ_t0] at hβ; linarith
    · exact hlt
  -- `0 < t1` because `α 0 < 0 ∨ β 0 < 0` persists on a small right-neighborhood `[0, δ]`.
  have ht1_pos : 0 < t1 := by
    by_contra hle0
    have ht1_eq : t1 = 0 := le_antisymm (not_lt.mp hle0) ht1_ge
    have hgt : ∀ t ∈ Set.Ioo (0 : ℝ) t0, 0 < α t ∧ 0 < β t := by
      intro t ht
      by_contra hnot_pos
      have htS : t ∈ S := ⟨⟨ht.1.le, ht.2.le⟩, by
        by_contra h; push Not at h; exact hnot_pos h⟩
      have : t ≤ t1 := le_csSup hS_bdd htS
      linarith [ht.1]
    -- Continuity at 0 from the right implies `α 0 ≥ 0` and `β 0 ≥ 0`, contradicting `h0_neg`.
    have hα0_nn : 0 ≤ α 0 := by
      by_contra hlt
      push Not at hlt
      have hnhds := hα_cont.continuousWithinAt (Set.left_mem_Icc.mpr zero_le_one)
      have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 (α 0) := Iio_mem_nhds hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hnhds hmem)
      set t' := min (δ / 2) (t0 / 2)
      have ht'_pos : 0 < t' := lt_min (half_pos hδ) (half_pos ht0_ioo.1)
      have ht'_lt : t' < t0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self ht0_ioo.1)
      have ht'_ball : t' ∈ Metric.ball (0 : ℝ) δ ∩ Set.Icc 0 1 := by
        refine ⟨?_, ht'_pos.le, ht'_lt.le.trans ht0_icc.2⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht'_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have hneg' : α t' < 0 := hball ht'_ball
      linarith [(hgt t' ⟨ht'_pos, ht'_lt⟩).1]
    have hβ0_nn : 0 ≤ β 0 := by
      by_contra hlt
      push Not at hlt
      have hnhds := hβ_cont.continuousWithinAt (Set.left_mem_Icc.mpr zero_le_one)
      have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 (β 0) := Iio_mem_nhds hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hnhds hmem)
      set t' := min (δ / 2) (t0 / 2)
      have ht'_pos : 0 < t' := lt_min (half_pos hδ) (half_pos ht0_ioo.1)
      have ht'_lt : t' < t0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self ht0_ioo.1)
      have ht'_ball : t' ∈ Metric.ball (0 : ℝ) δ ∩ Set.Icc 0 1 := by
        refine ⟨?_, ht'_pos.le, ht'_lt.le.trans ht0_icc.2⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht'_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
      have hneg' : β t' < 0 := hball ht'_ball
      linarith [(hgt t' ⟨ht'_pos, ht'_lt⟩).2]
    rcases h0_neg with h | h <;> linarith
  -- Similarly, on `(t1, t0]` both `α > 0` and `β > 0`, so by continuity `α t1 ≥ 0` and `β t1 ≥ 0`.
  have hgt_t1 : ∀ t ∈ Set.Ioo t1 t0, 0 < α t ∧ 0 < β t := by
    intro t ht
    by_contra hnot_pos
    have htS : t ∈ S := ⟨⟨ht1_ge.trans ht.1.le, ht.2.le⟩, by
      by_contra h; push Not at h; exact hnot_pos h⟩
    have : t ≤ t1 := le_csSup hS_bdd htS
    linarith [ht.1]
  have hα1_nn : 0 ≤ α t1 := by
    by_contra hlt
    push Not at hlt
    have hnhds := hα_cont.continuousWithinAt ht1_icc
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hnhds (Iio_mem_nhds hlt))
    set t' := t1 + min (δ / 2) ((t0 - t1) / 2)
    have hstep_pos : 0 < min (δ / 2) ((t0 - t1) / 2) :=
      lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht1_lt))
    have ht'_lt : t' < t0 := by
      have : min (δ / 2) ((t0 - t1) / 2) ≤ (t0 - t1) / 2 := min_le_right _ _
      linarith
    have ht'_ball : t' ∈ Metric.ball t1 δ ∩ Set.Icc 0 1 := by
      refine ⟨?_, by linarith, ht'_lt.le.trans ht0_icc.2⟩
      rw [Metric.mem_ball, Real.dist_eq, show t' - t1 = min (δ / 2) ((t0 - t1) / 2) by ring,
        abs_of_pos hstep_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hneg' : α t' < 0 := hball ht'_ball
    linarith [(hgt_t1 t' ⟨by linarith, ht'_lt⟩).1]
  have hβ1_nn : 0 ≤ β t1 := by
    by_contra hlt
    push Not at hlt
    have hnhds := hβ_cont.continuousWithinAt ht1_icc
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hnhds (Iio_mem_nhds hlt))
    set t' := t1 + min (δ / 2) ((t0 - t1) / 2)
    have hstep_pos : 0 < min (δ / 2) ((t0 - t1) / 2) :=
      lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht1_lt))
    have ht'_lt : t' < t0 := by
      have : min (δ / 2) ((t0 - t1) / 2) ≤ (t0 - t1) / 2 := min_le_right _ _
      linarith
    have ht'_ball : t' ∈ Metric.ball t1 δ ∩ Set.Icc 0 1 := by
      refine ⟨?_, by linarith, ht'_lt.le.trans ht0_icc.2⟩
      rw [Metric.mem_ball, Real.dist_eq, show t' - t1 = min (δ / 2) ((t0 - t1) / 2) by ring,
        abs_of_pos hstep_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hneg' : β t' < 0 := hball ht'_ball
    linarith [(hgt_t1 t' ⟨by linarith, ht'_lt⟩).2]
  -- Now `t1 ∈ (0, 1)`, and `γ t1` is a positive multiple of `v` or `w`!
  obtain ⟨W1, hW1, hγW1, hE1⟩ := hempty t1 ⟨ht1_pos, ht1_lt.trans ht0_ioo.2⟩
  rcases ht1_mem.2 with hα_le | hβ_le
  · have hα_eq : α t1 = 0 := le_antisymm hα_le hα1_nn
    have hβ_pos : 0 < β t1 := by
      rcases eq_or_lt_of_le hβ1_nn with h0 | hpos
      · exfalso; exact hne0 t1 ht1_icc (by rw [hγ_rep t1 ht1_icc, hα_eq, ← h0]; simp)
      · exact hpos
    have hγ1 : γ t1 = β t1 • w := by rw [hγ_rep t1 ht1_icc, hα_eq, zero_smul, zero_add]
    exact no_empty_half_disk_at_vertex hfan hcard h80 hwV hn hnw hβ_pos hW1
      (hγ1 ▸ hγW1) hE1
  · have hβ_eq : β t1 = 0 := le_antisymm hβ_le hβ1_nn
    have hα_pos : 0 < α t1 := by
      rcases eq_or_lt_of_le hα1_nn with h0 | hpos
      · exfalso; exact hne0 t1 ht1_icc (by rw [hγ_rep t1 ht1_icc, hβ_eq, ← h0]; simp)
      · exact hpos
    have hγ1 : γ t1 = α t1 • v := by rw [hγ_rep t1 ht1_icc, hβ_eq, zero_smul, add_zero]
    exact no_empty_half_disk_at_vertex hfan hcard h80 hvV hn hnv hα_pos hW1
      (hγ1 ▸ hγW1) hE1

end Kepler.Text.Fan.GaussBonnet
