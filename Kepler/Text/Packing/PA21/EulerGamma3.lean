/-
Cohesive submodule `Kepler.Text.Packing.PA21.EulerGamma3` (split from `PackingAuto21`).
-/
module

public import Kepler.Text.Packing.PA21.GrkCell3
public import Kepler.Text.Trig.EulerAssembly
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Data.SetLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Matrix

section P21Euler4Kit

private theorem mi_p21e_atn2 (a b : ℝ) (ha : 0 < a) : atn2 a b = Real.arctan (b / a) := by
  rw [atn2]
  split_ifs with h1 h2 h3
  · rfl
  · have hba : 0 < b / a := div_pos h2 ha
    rw [show a / b = (b / a)⁻¹ from by field_simp, Real.arctan_inv_of_pos hba]
    ring
  · have hz : 0 < -(b / a) := by
      rw [neg_pos]
      exact div_neg_of_neg_of_pos h3 ha
    have h1' : a / b = -(-(b / a))⁻¹ := by field_simp
    have h2' : b / a = -(-(b / a)) := by ring
    rw [h1', Real.arctan_neg, Real.arctan_inv_of_pos hz, h2', Real.arctan_neg]
    ring
  · have hb0 : b = 0 := by linarith
    rw [hb0] at h1
    simp at h1
    linarith

private theorem mi_p21e_matan (z : ℝ) (hz : 0 < z) :
    matan z = Real.arctan (Real.sqrt z) / Real.sqrt z := by
  rw [matan, if_neg (ne_of_gt hz), if_pos hz]

private theorem mi_p21e_dihsym (a b c : ℝ) : dihXf a b 2 2 2 c = dihXf a 2 c 2 b 2 := by
  have hd : deltaX a b 2 2 2 c = deltaX a 2 c 2 b 2 := by simp only [deltaX]; ring
  have hd4 : deltaX4 a b 2 2 2 c = deltaX4 a 2 c 2 b 2 := by simp only [deltaX4]; ring
  unfold dihXf
  rw [hd, hd4]

theorem mi_p21e_dih_atn (x1 x2 x3 x4 x5 x6 : ℝ) (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6
      = Real.pi / 2 - Real.arctan (deltaX4 x1 x2 x3 x4 x5 x6
          / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
  have hA : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr (by positivity)
  unfold dihXf
  rw [mi_p21e_atn2 _ _ hA]
  rw [show (-deltaX4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      = -(deltaX4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) from
    by ring, Real.arctan_neg]
  ring

/-! ### the sol/dih bridges at the `(2,2,2)` pattern -/

/-- Positivity of the `(2,2,2)`-pinned Cayley determinant on the cell-3
domain (from the eta bound: `y_j < sqrt 8` forces `deltaX 2 2 2 > 0`). -/
private theorem mi_p21e_delta222_pos (y1 y2 y3 : ℝ) (h1 : 2 ≤ y1) (h1' : y1 ≤ Real.sqrt 8)
    (h2 : 2 ≤ y2) (h2' : y2 ≤ Real.sqrt 8) (h3 : 2 ≤ y3) (h3' : y3 ≤ Real.sqrt 8)
    (het : eta_y y1 y2 y3 < Real.sqrt 2) :
    0 < deltaX 2 2 2 (y1 * y1) (y2 * y2) (y3 * y3) := by
  exact mi_ETA_Y_BOUNDS y1 y2 y3 h1 h1' h2 h2' h3 h3' het |>.2

/-- The base-triangle inequality `y4^2 < y5^2 + y6^2` on the cell domain. -/
private theorem mi_p21e_tri (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8) (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) : y4 * y4 < y5 * y5 + y6 * y6 := by
  obtain ⟨hlt4, hlt5, hlt6⟩ := mi_ETA_Y_LE_IMP_LT_ALL y4 y5 y6 h4 h4' h5 h5' h6 h6' het
  have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have h4sq : y4 * y4 < 8 := by rw [← h8]; nlinarith
  have h5sq : (4:ℝ) ≤ y5 * y5 := by nlinarith
  have h6sq : (4:ℝ) ≤ y6 * y6 := by nlinarith
  linarith

/-- The `matan`/`arctan` half of the dihedral bridge: `dih_x` written as
`pi/2 - arctan(d4/sqrt(4ad))` equals `sqrt(D)` times the posbranch formula
(valid on the `d4 > 0` branch). -/
theorem mi_p21e_dihalg (a d d4 D : ℝ) (ha : 0 < a) (hd : 0 < d) (hd4 : 0 < d4)
    (hD : D = d) :
    Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d))
      = Real.sqrt D * (Real.sqrt (4 * a) / d4 * matan (4 * a * d / d4 ^ 2)) := by
  set z : ℝ := Real.sqrt (4 * a * d) / d4 with hzdef
  have harg : 0 < 4 * a * d / d4 ^ 2 := by positivity
  have hsqd : Real.sqrt (4 * a * d / d4 ^ 2) = z := by
    rw [hzdef, show 4 * a * d / d4 ^ 2 = (Real.sqrt (4 * a * d) / d4) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by positivity)]]
    exact Real.sqrt_sq (le_of_lt (by positivity : 0 < Real.sqrt (4 * a * d) / d4))
  have hmat : matan (4 * a * d / d4 ^ 2) = Real.arctan z / z := by
    rw [mi_p21e_matan _ harg, hsqd]
  have hcomp : Real.arctan z = Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d)) := by
    have h : Real.arctan ((d4 / Real.sqrt (4 * a * d))⁻¹)
        = Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d)) :=
      Real.arctan_inv_of_pos (div_pos hd4 (Real.sqrt_pos.mpr (by positivity)))
    have hinv : (d4 / Real.sqrt (4 * a * d))⁻¹ = z := by
      rw [hzdef]; field_simp
    rw [← h, hinv]
  rw [← hcomp, hmat, hD, hzdef]
  have hsq : Real.sqrt d * Real.sqrt (4 * a) = Real.sqrt (4 * a * d) := by
    rw [mul_comm]
    exact (Real.sqrt_mul (by positivity : (0:ℝ) ≤ 4 * a) d).symm
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hd), ne_of_gt hd4]
  exact hsq.symm

/-- **The sol bridge** (EULER_TRIANGLE at the `(2,2,2)` pattern): the
spherical-excess form equals `sqrt(delta_x) * sol_euler_x_div_sqrtdelta`.
Proved directly from `EulerAssembly.ea4_euler_anchor6` (replacing the legacy
degree-16 `ring` expansion that blew up `.olean` size to 152 MiB / 16.5 GiB RSS). -/
private theorem mi_p21e_sol_bridge (y1 y2 y3 : ℝ) (hy1 : 2 ≤ y1) (hy1' : y1 ≤ Real.sqrt 8)
    (hy2 : 2 ≤ y2) (hy2' : y2 ≤ Real.sqrt 8) (hy3 : 2 ≤ y3) (hy3' : y3 ≤ Real.sqrt 8)
    (het : eta_y y1 y2 y3 < Real.sqrt 2) :
    solY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y3
      = Real.sqrt (deltaX 2 2 2 (y1 * y1) (y2 * y2) (y3 * y3))
        * solEulerXDivSqrtdelta (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by
  have hy1pos : 0 < y1 := by linarith
  have hy2pos : 0 < y2 := by linarith
  have hy3pos : 0 < y3 := by linarith
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨hlt1, hlt2, _⟩ :=
    mi_ETA_Y_LE_IMP_LT_ALL y1 y2 y3 hy1 hy1' hy2 hy2' hy3 hy3' het
  have hu8 : y1 * y1 < 8 := by rw [← h8]; nlinarith
  have hv8 : y2 * y2 < 8 := by rw [← h8]; nlinarith
  have hdelta_eq : deltaX 2 2 2 (y1 * y1) (y2 * y2) (y3 * y3)
      = deltaX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by
    simp only [deltaX]; ring
  have hdelta_pos : 0 < deltaX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by
    rw [← hdelta_eq]
    exact mi_p21e_delta222_pos y1 y2 y3 hy1 hy1' hy2 hy2' hy3 hy3' het
  have hups1 : 0 < upsX (y1 * y1) (y2 * y2) (y3 * y3) :=
    (mi_ETA_Y_BOUNDS y1 y2 y3 hy1 hy1' hy2 hy2' hy3 hy3' het).1
  have hups2 : 0 < upsX (y2 * y2) 2 2 := by
    have h : upsX (y2 * y2) 2 2 = (y2 * y2) * (8 - y2 * y2) := by simp only [upsX]; ring
    rw [h]; exact mul_pos (by positivity) (by linarith)
  have hups3 : 0 < upsX (y1 * y1) 2 2 := by
    have h : upsX (y1 * y1) 2 2 = (y1 * y1) * (8 - y1 * y1) := by simp only [upsX]; ring
    rw [h]; exact mul_pos (by positivity) (by linarith)
  have heta312 : eta_y y3 y1 y2 < Real.sqrt 2 := by
    have he : eta_y y1 y2 y3 = eta_y y3 y1 y2 := by
      rw [(mi_eta_y_sym y1 y2 y3).2, (mi_eta_y_sym y1 y3 y2).1]
    rwa [← he]
  have htri3 : y3 * y3 < y1 * y1 + y2 * y2 :=
    mi_p21e_tri y3 y1 y2 hy3 hy3' hy1 hy1' hy2 hy2' heta312
  have heuler_pos : 0 < ea1_eulerAX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by
    unfold ea1_eulerAX
    rw [Real.sqrt_mul_self hy1pos.le, Real.sqrt_mul_self hy2pos.le]
    have h1 : 0 < y1 * y2 * Real.sqrt 2 := by positivity
    have h2 : 0 < y1 * (y2 * y2 + 2 - 2) / 2 :=
      div_pos (mul_pos hy1pos (by nlinarith)) (by norm_num)
    have h3 : 0 < y2 * (y1 * y1 + 2 - 2) / 2 :=
      div_pos (mul_pos hy2pos (by nlinarith)) (by norm_num)
    have h4 : 0 < Real.sqrt 2 * (y1 * y1 + y2 * y2 - y3 * y3) / 2 :=
      div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)) (by norm_num)
    linarith
  have hsol_eq : solY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y3
      = solX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3) := by
    simp only [solY, dihY, solX, hs2]
  rw [hsol_eq, hdelta_eq]
  exact ea4_euler_anchor6 (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3)
    (by positivity) hups1 hups2 hups3 heuler_pos hdelta_pos

/-- **The dihedral bridge** at the `(2,2,2)` pattern: `dih_y` equals
`sqrt(delta_x) * dih_x_div_sqrtdelta_posbranch` at the slot-normalized
pattern. -/
private theorem mi_p21e_dih_bridge (y4 y5 y6 : ℝ) (hy4 : 2 ≤ y4) (hy4' : y4 ≤ Real.sqrt 8)
    (hy5 : 2 ≤ y5) (hy5' : y5 ≤ Real.sqrt 8) (hy6 : 2 ≤ y6) (hy6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * dihXDivSqrtdeltaPosbranch (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
  set a : ℝ := y4 * y4 with hA
  set b : ℝ := y5 * y5 with hB
  set c : ℝ := y6 * y6 with hC
  set s : ℝ := Real.sqrt 2 with hs
  have hy4pos : 0 < y4 := by linarith
  have hy5pos : 0 < y5 := by linarith
  have hy6pos : 0 < y6 := by linarith
  have hapos : 0 < a := by rw [hA]; positivity
  have hbpos : 0 < b := by rw [hB]; positivity
  have hcpos : 0 < c := by rw [hC]; positivity
  have hDpos : 0 < deltaX 2 2 2 a b c := by
    have h := mi_p21e_delta222_pos y4 y5 y6 hy4 hy4' hy5 hy5' hy6 hy6' het
    rwa [← hA, ← hB, ← hC] at h
  have htrib : a < b + c := by
    have h := mi_p21e_tri y4 y5 y6 hy4 hy4' hy5 hy5' hy6 hy6' het
    rwa [← hA, ← hB, ← hC] at h
  have hd : deltaX a 2 c 2 b 2 = deltaX 2 2 2 a b c := by
    simp only [deltaX]; ring
  have hdpos : 0 < deltaX a 2 c 2 b 2 := by rw [hd]; exact hDpos
  have hd4pos : 0 < deltaX4 a 2 c 2 b 2 := by
    rw [show deltaX4 a 2 c 2 b 2 = a * (b + c - a) by simp only [deltaX4]; ring]
    exact mul_pos hapos (by linarith)
  have hs2 : s * s = 2 := by rw [hs]; exact Real.mul_self_sqrt (by norm_num)
  have hL : dihY y4 y5 s s s y6 = dihXf a 2 c 2 b 2 := by
    rw [dihY, hs2, ← hA, ← hB, ← hC]
    exact mi_p21e_dihsym a b c
  have hT : dihXf a 2 c 2 b 2
      = Real.pi / 2 - Real.arctan
          (deltaX4 a 2 c 2 b 2 / Real.sqrt (4 * a * deltaX a 2 c 2 b 2)) :=
    mi_p21e_dih_atn a 2 c 2 b 2 hapos hdpos
  rw [hL, hT]
  unfold dihXDivSqrtdeltaPosbranch
  dsimp only
  exact mi_p21e_dihalg a (deltaX a 2 c 2 b 2) (deltaX4 a 2 c 2 b 2)
    (deltaX 2 2 2 a b c) hapos hdpos hd4pos hd.symm


/-- Pattern-swap for `sol_euler_x_div_sqrtdelta` at the two `(2,2,2)`
encodings of the same tetrahedron (`(y1²,y2²,2,2,2,y3²)` vs
`(y2²,2,y1²,2,y3²,2)`): both `delta_x` and the let-bound `a` coincide. -/
private theorem mi_solE_swap (y1 y2 y3 : ℝ) (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) :
    solEulerXDivSqrtdelta (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3)
      = solEulerXDivSqrtdelta (y2 * y2) 2 (y1 * y1) 2 (y3 * y3) 2 := by
  have hs1 : Real.sqrt (y1 * y1) = y1 := by
    rw [show y1 * y1 = y1 ^ 2 by ring, Real.sqrt_sq h1]
  have hs2 : Real.sqrt (y2 * y2) = y2 := by
    rw [show y2 * y2 = y2 ^ 2 by ring, Real.sqrt_sq h2]
  have hs12 : Real.sqrt ((y1 * y1) * (y2 * y2) * 2) = y1 * y2 * Real.sqrt 2 := by
    rw [show (y1 * y1) * (y2 * y2) * 2 = (y1 * y2) ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg (y1 * y2)) 2, Real.sqrt_sq (mul_nonneg h1 h2)]
  have h21 : Real.sqrt ((y2 * y2) * 2 * (y1 * y1)) = y1 * y2 * Real.sqrt 2 := by
    rw [show (y2 * y2) * 2 * (y1 * y1) = (y1 * y2) ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg (y1 * y2)) 2, Real.sqrt_sq (mul_nonneg h1 h2)]
  have hD : deltaX (y1 * y1) (y2 * y2) 2 2 2 (y3 * y3)
      = deltaX (y2 * y2) 2 (y1 * y1) 2 (y3 * y3) 2 := by
    simp only [deltaX]; ring
  have hA : y1 * y2 * Real.sqrt 2 + y1 * (y2 * y2 + 2 - 2) / 2
        + y2 * (y1 * y1 + 2 - 2) / 2 + Real.sqrt 2 * (y1 * y1 + y2 * y2 - y3 * y3) / 2
      = y1 * y2 * Real.sqrt 2 + y2 * (2 + y1 * y1 - 2) / 2
        + Real.sqrt 2 * (y2 * y2 + y1 * y1 - y3 * y3) / 2 + y1 * (y2 * y2 + 2 - 2) / 2 := by
    ring
  unfold solEulerXDivSqrtdelta
  dsimp only
  rw [hs1, hs2, hs12, h21]
  rw [hD, hA]

/-- Explicit unfolding of `gamma3fXDivSqrtdelta` at an arbitrary point
(the `mk456`/`rotate*`/`uni`/`scalar6` glue of nonlin_def.hl:349-363). -/
theorem mi_gamma3fXDivSqrtdelta_unfold (m4 m5 m6 x1 x2 x3 x4 x5 x6 : ℝ) :
    gamma3fXDivSqrtdelta m4 m5 m6 x1 x2 x3 x4 x5 x6
      = 1 / 12
        - (2 * mm1 / Real.pi) * (solEulerXDivSqrtdelta x5 2 x4 2 x6 2
            + solEulerXDivSqrtdelta x6 2 x5 2 x4 2
            + solEulerXDivSqrtdelta x4 2 x6 2 x5 2)
        + (8 * mm2 / Real.pi) * (lfun (Real.sqrt x4 * 0.5) * m4
              * dihXDivSqrtdeltaPosbranch x4 2 x6 2 x5 2
            + lfun (Real.sqrt x5 * 0.5) * m5
              * dihXDivSqrtdeltaPosbranch x5 2 x4 2 x6 2
            + lfun (Real.sqrt x6 * 0.5) * m6
              * dihXDivSqrtdeltaPosbranch x6 2 x5 2 x4 2) := by
  simp only [gamma3fXDivSqrtdelta, scalar6, uni, mk456, compose6, projX4, projX5, projX6,
    projY4, projY5, projY6, constant6, two6, rotate4, rotate5, rotate6,
    Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  ring

/-- Local copy of the `(2 3)(5 6)`-type `dihXf` slot symmetry (identical
statement to the file's later `mi_dihXf_sym2`; kept local to this section so
the item-9 assembly does not depend on declaration order). -/
private theorem mi_euler4_dihXf_sym2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    dihXf x1 x2 x3 x4 x5 x6 = dihXf x1 x5 x6 x4 x2 x3 := by
  have hd : deltaX x1 x5 x6 x4 x2 x3 = deltaX x1 x2 x3 x4 x5 x6 := by
    simp only [deltaX]; ring
  have hd4 : deltaX4 x1 x5 x6 x4 x2 x3 = deltaX4 x1 x2 x3 x4 x5 x6 := by
    simp only [deltaX4]; ring
  simp only [dihXf, hd, hd4]

/-- Local copy of the `solX` 3-cycle (identical statement to the file's later
`mi_solX_cycle`; the three `dihXf` summands just permute). -/
private theorem mi_euler4_solX_cycle (x1 x2 x3 x4 x5 x6 : ℝ) :
    solX x1 x2 x3 x4 x5 x6 = solX x2 x3 x1 x5 x6 x4 := by
  simp only [solX]
  ring

/-- HOL `gamma3f_gamma3f_x_div_sqrtdelta` (merge_ineq.hl:3292-3310).
Statement frozen for the wave 2b track-7 consumer.  PROVED (EULER lane 4)
by direct assembly instead of the absent `..._WEAK2`/`..._WEAK` route:
`gamma3f` unfolds over `vol3r`/`vol3f`; the three `solY` summands become
`solX` at the `mk456`-rotated `(y5²,2,y4²,2,y6²,2)`-type patterns
(`mi_euler4_solX_cycle`) and the three `dihY` summands become `dihXf`
(`mi_euler4_dihXf_sym2`).  The private bridge kit `mi_p21e_sol_bridge`/
`mi_p21e_dih_bridge` (copied verbatim from the green `P21EulerScratch`
lane, `mi_`-renamed per the §0' bridge-copy convention — the scratch module
imports this file, so no import edge is possible) supplies
`sol_x = sqrt(delta_x) * sol_euler_x_div_sqrtdelta` and
`dih_x = sqrt(delta_x) * dih_x_div_sqrtdelta_posbranch` at the `(2,2,2)`
pattern; the residual `solEulerXDivSqrtdelta` pattern mismatch is closed by
the pure-algebra `mi_solE_swap`, `lmfun` by `mi_lmfun_h0cut`, and the whole
by `mi_gamma3fXDivSqrtdelta_unfold` + `ring`. -/
theorem mi_gamma3f_gamma3f_x_div_sqrtdelta (a b c y4 y5 y6 : ℝ)
    (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6) (h4' : y4 ≤ 2 * Real.sqrt 2)
    (h5' : y5 ≤ 2 * Real.sqrt 2) (h6' : y6 ≤ 2 * Real.sqrt 2)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    gamma3f y4 y5 y6 (Real.sqrt 2) lmfun
      = gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) (h0cut y6) a b c
          (y4 * y4) (y5 * y5) (y6 * y6)
        * Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)) := by
  have hs2 : (Real.sqrt 2 * Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have h8a : y4 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h4'
  have h8b : y5 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h5'
  have h8c : y6 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h6'
  have heta234 : eta_y y5 y6 y4 < Real.sqrt 2 := by
    have he : eta_y y4 y5 y6 = eta_y y5 y6 y4 := by
      rw [(mi_eta_y_sym y4 y5 y6).1, (mi_eta_y_sym y5 y4 y6).2]
    rwa [← he]
  have heta342 : eta_y y6 y4 y5 < Real.sqrt 2 := by
    have he : eta_y y4 y5 y6 = eta_y y6 y4 y5 := by
      rw [(mi_eta_y_sym y4 y5 y6).2, (mi_eta_y_sym y4 y6 y5).1]
    rwa [← he]
  have hS1 := mi_p21e_sol_bridge y4 y5 y6 h4 h8a h5 h8b h6 h8c het
  have hS2 := mi_p21e_sol_bridge y5 y6 y4 h5 h8b h6 h8c h4 h8a heta234
  have hS3 := mi_p21e_sol_bridge y6 y4 y5 h6 h8c h4 h8a h5 h8b heta342
  have hT1 := mi_p21e_dih_bridge y4 y5 y6 h4 h8a h5 h8b h6 h8c het
  have hT2 := mi_p21e_dih_bridge y5 y6 y4 h5 h8b h6 h8c h4 h8a heta234
  have hT3 := mi_p21e_dih_bridge y6 y4 y5 h6 h8c h4 h8a h5 h8b heta342
  have hp1 := mi_solE_swap y4 y5 y6 (by linarith) (by linarith)
  have hp2 := mi_solE_swap y5 y6 y4 (by linarith) (by linarith)
  have hp3 := mi_solE_swap y6 y4 y5 (by linarith) (by linarith)
  have hDc2 : deltaX 2 2 2 (y5 * y5) (y6 * y6) (y4 * y4)
      = deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
    simp only [deltaX]; ring
  have hDc3 : deltaX 2 2 2 (y6 * y6) (y4 * y4) (y5 * y5)
      = deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
    simp only [deltaX]; ring
  have hs4 : Real.sqrt (y4 * y4) = y4 := by
    rw [show y4 * y4 = y4 ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hs5 : Real.sqrt (y5 * y5) = y5 := by
    rw [show y5 * y5 = y5 ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hs6 : Real.sqrt (y6 * y6) = y6 := by
    rw [show y6 * y6 = y6 ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have e1 : solY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
      = solX (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2 := by
    have h0 : solY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
        = solX (y4 * y4) (y5 * y5) (Real.sqrt 2 * Real.sqrt 2)
            (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y6 * y6) := rfl
    rw [h0, hs2]
    exact mi_euler4_solX_cycle (y4 * y4) (y5 * y5) 2 2 2 (y6 * y6)
  have e2 : solY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4
      = solX (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2 := by
    have h0 : solY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4
        = solX (y5 * y5) (y6 * y6) (Real.sqrt 2 * Real.sqrt 2)
            (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y4 * y4) := rfl
    rw [h0, hs2]
    exact mi_euler4_solX_cycle (y5 * y5) (y6 * y6) 2 2 2 (y4 * y4)
  have e3 : solY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5
      = solX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    have h0 : solY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5
        = solX (y6 * y6) (y4 * y4) (Real.sqrt 2 * Real.sqrt 2)
            (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y5 * y5) := rfl
    rw [h0, hs2]
    exact mi_euler4_solX_cycle (y6 * y6) (y4 * y4) 2 2 2 (y5 * y5)
  have e4 : dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
      = dihXf (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    show dihXf (y4 * y4) (y5 * y5) (Real.sqrt 2 * Real.sqrt 2)
      (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y6 * y6) = _
    rw [hs2]
    exact mi_euler4_dihXf_sym2 (y4 * y4) (y5 * y5) 2 2 2 (y6 * y6)
  have e5 : dihY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4
      = dihXf (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2 := by
    show dihXf (y5 * y5) (y6 * y6) (Real.sqrt 2 * Real.sqrt 2)
      (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y4 * y4) = _
    rw [hs2]
    exact mi_euler4_dihXf_sym2 (y5 * y5) (y6 * y6) 2 2 2 (y4 * y4)
  have e6 : dihY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5
      = dihXf (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2 := by
    show dihXf (y6 * y6) (y4 * y4) (Real.sqrt 2 * Real.sqrt 2)
      (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y5 * y5) = _
    rw [hs2]
    exact mi_euler4_dihXf_sym2 (y6 * y6) (y4 * y4) 2 2 2 (y5 * y5)
  have hQ2 : solX (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * solEulerXDivSqrtdelta (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2 := by
    rw [← e1, hS1, hp1]
  have hQ3 : solX (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * solEulerXDivSqrtdelta (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2 := by
    rw [← e2, hS2, hDc2, hp2]
  have hQ1 : solX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * solEulerXDivSqrtdelta (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    rw [← e3, hS3, hDc3, hp3]
  have hR1 : dihXf (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * dihXDivSqrtdeltaPosbranch (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    rw [← e4, hT1]
  have hR2 : dihXf (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * dihXDivSqrtdeltaPosbranch (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2 := by
    rw [← e5, hT2, hDc2]
  have hR3 : dihXf (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * dihXDivSqrtdeltaPosbranch (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2 := by
    rw [← e6, hT3, hDc3]
  have hvol : vol3r y4 y5 y6 (Real.sqrt 2)
      = volXf 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
    show volY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 = _
    unfold volY
    rw [hs2]
  have hmain : gamma3f y4 y5 y6 (Real.sqrt 2) lmfun
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * (1 / 12
          - (2 * mm1 / Real.pi) * (solEulerXDivSqrtdelta (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2
              + solEulerXDivSqrtdelta (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2
              + solEulerXDivSqrtdelta (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2)
          + (8 * mm2 / Real.pi) * (lfun (y4 / 2) * h0cut y4
                * dihXDivSqrtdeltaPosbranch (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2
              + lfun (y5 / 2) * h0cut y5
                * dihXDivSqrtdeltaPosbranch (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2
              + lfun (y6 / 2) * h0cut y6
                * dihXDivSqrtdeltaPosbranch (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2)) := by
    unfold gamma3f vol3f
    rw [e1, e2, e3, e4, e5, e6]
    rw [hvol]
    unfold volXf
    rw [mi_lmfun_h0cut y4, mi_lmfun_h0cut y5, mi_lmfun_h0cut y6]
    rw [hQ2, hQ3, hQ1, hR1, hR2, hR3]
    ring
  calc gamma3f y4 y5 y6 (Real.sqrt 2) lmfun
      = _ := hmain
    _ = gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) (h0cut y6) a b c
          (y4 * y4) (y5 * y5) (y6 * y6)
        * Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)) := by
        rw [mi_gamma3fXDivSqrtdelta_unfold]
        rw [hs4, hs5, hs6]
        ring

end P21Euler4Kit

/-! ### Item 10: gamma3f_sym -/

/-- Klein-group symmetry of `dihXf` under `(2 3)(5 6)` (HOL `dih_x_sym`,
nonlinear_lemma.hl:481; polynomial identity level). -/
private theorem mi_dihXf_g1 (x1 x2 x3 x4 x5 x6 : ℝ) :
    dihXf x1 x2 x3 x4 x5 x6 = dihXf x1 x3 x2 x4 x6 x5 := by
  have hd : deltaX x1 x3 x2 x4 x6 x5 = deltaX x1 x2 x3 x4 x5 x6 := by
    simp only [deltaX]; ring
  have hd4 : deltaX4 x1 x3 x2 x4 x6 x5 = deltaX4 x1 x2 x3 x4 x5 x6 := by
    simp only [deltaX4]; ring
  simp only [dihXf, hd, hd4]

/-- Klein-group symmetry of `dihXf` under `(2 6)(3 5)` (the composite
`g1∘g2` of the HOL `dih_x_sym`/`dih_x_sym2` maps, nonlinear_lemma.hl:481/
:493; polynomial identity level). -/
private theorem mi_dihXf_2635 (x1 x2 x3 x4 x5 x6 : ℝ) :
    dihXf x1 x2 x3 x4 x5 x6 = dihXf x1 x6 x5 x4 x3 x2 := by
  have hd : deltaX x1 x6 x5 x4 x3 x2 = deltaX x1 x2 x3 x4 x5 x6 := by
    simp only [deltaX]; ring
  have hd4 : deltaX4 x1 x6 x5 x4 x3 x2 = deltaX4 x1 x2 x3 x4 x5 x6 := by
    simp only [deltaX4]; ring
  simp only [dihXf, hd, hd4]

/-- The `(1 2)(4 5)`-slot symmetry of `solX` (HOL `sol_x_sym`/`sol_x_sym2`
composition, merge_ineq.hl:1111/:1122): each of the three `dihXf` terms of
the swapped sum is a `mi_dihXf_g1` image of an original term. -/
private theorem mi_solX_sym12 (x1 x2 x3 x4 x5 x6 : ℝ) :
    solX x1 x2 x3 x4 x5 x6 = solX x2 x1 x3 x5 x4 x6 := by
  have h1 : dihXf x2 x1 x3 x5 x4 x6 = dihXf x2 x3 x1 x5 x6 x4 :=
    mi_dihXf_g1 x2 x1 x3 x5 x4 x6
  have h2 : dihXf x1 x3 x2 x4 x6 x5 = dihXf x1 x2 x3 x4 x5 x6 :=
    mi_dihXf_g1 x1 x3 x2 x4 x6 x5
  have h3 : dihXf x3 x2 x1 x6 x5 x4 = dihXf x3 x1 x2 x6 x4 x5 :=
    mi_dihXf_g1 x3 x2 x1 x6 x5 x4
  show dihXf x1 x2 x3 x4 x5 x6 + dihXf x2 x3 x1 x5 x6 x4 + dihXf x3 x1 x2 x6 x4 x5 - Real.pi
      = dihXf x2 x1 x3 x5 x4 x6 + dihXf x1 x3 x2 x4 x6 x5 + dihXf x3 x2 x1 x6 x5 x4 - Real.pi
  rw [h1, h2, h3]
  ring

/-- HOL `gamma3f_sym` (merge_ineq.hl:3354-3388): `gamma3f` at the fixed
`sqrt 2` radius is symmetric under swapping its last two length arguments
and under the 3-cycle.  The vol/sol/dihedral summands match term-wise via
the polynomial slot symmetries (`mi_dihXf_g1`, `mi_dihXf_2635`,
`mi_solX_sym12`) plus commutativity. -/
theorem mi_gamma3f_sym (y4 y5 y6 : ℝ) :
    gamma3f y4 y5 y6 (Real.sqrt 2) lmfun = gamma3f y4 y6 y5 (Real.sqrt 2) lmfun ∧
      gamma3f y4 y5 y6 (Real.sqrt 2) lmfun = gamma3f y5 y6 y4 (Real.sqrt 2) lmfun := by
  have hV : vol3r y4 y5 y6 (Real.sqrt 2) = vol3r y4 y6 y5 (Real.sqrt 2) := by
    unfold vol3r volY volXf
    congr 1
    simp only [deltaX]; ring
  have hV2 : vol3r y4 y5 y6 (Real.sqrt 2) = vol3r y5 y6 y4 (Real.sqrt 2) := by
    unfold vol3r volY volXf
    congr 1
    simp only [deltaX]; ring
  have hS : ∀ a b c : ℝ,
      solY a b (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) c
        + solY b c (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) a
        + solY c a (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) b
      = solY a c (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) b
        + solY c b (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) a
        + solY b a (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) c := by
    intro a b c
    have e1 : ∀ u v w : ℝ, solY u v (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) w
        = solY v u (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) w := fun u v w =>
      mi_solX_sym12 (u * u) (v * v) (Real.sqrt 2 * Real.sqrt 2)
        (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (w * w)
    rw [e1 a c b, e1 c b a, e1 b a c]
    ring
  have hD : ∀ a b c : ℝ,
      lmfun (a / 2) * dihY a b (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) c
        + lmfun (b / 2) * dihY b c (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) a
        + lmfun (c / 2) * dihY c a (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) b
      = lmfun (a / 2) * dihY a c (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) b
        + lmfun (c / 2) * dihY c b (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) a
        + lmfun (b / 2) * dihY b a (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) c := by
    intro a b c
    have e1 : ∀ u v w : ℝ, dihY u v (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) w
        = dihY u w (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) v := fun u v w =>
      mi_dihXf_2635 (u * u) (v * v) (Real.sqrt 2 * Real.sqrt 2)
        (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (w * w)
    rw [e1 a b c, e1 c b a, e1 b a c]
    ring
  constructor
  · show vol3r y4 y5 y6 (Real.sqrt 2) - vol3f y4 y5 y6 (Real.sqrt 2) lmfun
        = vol3r y4 y6 y5 (Real.sqrt 2) - vol3f y4 y6 y5 (Real.sqrt 2) lmfun
    unfold vol3f
    rw [hV, hS y4 y5 y6, hD y4 y5 y6]
  · show vol3r y4 y5 y6 (Real.sqrt 2) - vol3f y4 y5 y6 (Real.sqrt 2) lmfun
        = vol3r y5 y6 y4 (Real.sqrt 2) - vol3f y5 y6 y4 (Real.sqrt 2) lmfun
    unfold vol3f
    rw [hV2]
    ring

/-! ### Item 11: REAL_WLOG_SIMPLEX_3d -/

/-- HOL `REAL_WLOG_SIMPLEX_3d` (merge_ineq.hl:3412-3425): the symmetry
reduction for 3-argument predicates.  The HOL boolean-equality hypotheses
are rendered as `Iff` (standard HOL→Lean encoding); the six linear orders
are discharged by hand (charter §6.8; no wlog plumbing needed at this
size). -/
theorem mi_REAL_WLOG_SIMPLEX_3d {P : ℝ → ℝ → ℝ → Prop}
    (h1 : ∀ y4 y5 y6 : ℝ, P y4 y5 y6 ↔ P y4 y6 y5)
    (h2 : ∀ y4 y5 y6 : ℝ, P y4 y5 y6 ↔ P y5 y6 y4)
    (h3 : ∀ y4 y5 y6 : ℝ, y6 ≤ y5 → y5 ≤ y4 → P y4 y5 y6)
    (y4 y5 y6 : ℝ) : P y4 y5 y6 := by
  rcases le_total y5 y4 with h54 | h45
  · rcases le_total y6 y5 with h65 | h56
    · exact h3 y4 y5 y6 h65 h54
    · rcases le_total y6 y4 with h64 | h46
      · rw [h1]; exact h3 y4 y6 y5 h56 h64
      · rw [h2, h2]; exact h3 y6 y4 y5 h54 h46
  · rcases le_total y6 y5 with h65 | h56
    · rcases le_total y6 y4 with h64 | h46
      · rw [h2, h1]; exact h3 y5 y4 y6 h64 h45
      · rw [h2]; exact h3 y5 y6 y4 h46 h65
    · rw [h2, h2, h1]; exact h3 y6 y5 y4 h45 h56

/-! ## MERGE-INEQ wave 2c: the lindihpi / gamma3_x channel

The merge_ineq.hl items consumed by PackingAuto25's
`IXPOTPA_MERGED`/`TXQTPVC_MERGED`/`TEWNSCJ_MERGED` (OXLZLEZ3.hl:8484/8572/8623):
`lindihpi_lt` (:2709-2734) / `lindihpi_gt` (:2735-2760) x-space cores,
`dih_gt_pi2` (:2761-2782), the y-space variants `lindihpi_lt_y` (:2783-2824) /
`lindihpi_gt_y` (:2825-2866) stated in the `bank_IXPOTPA` `yOfX` spelling, and
`gamma3_x_gamma3f` (:4101-4126).  The atn2 quadrant analysis follows
`Trigonometry1.ATN2_BREAKDOWN` (trig1.hl:341-353); the tan/arctan monotone
bridge is Mathlib `strictMonoOn_tan` + `tan_arctan`.  The same-root
`lp_details` variants on the LocalAuto11 lane (`lindihpi_lt_small_p11`, the
`delta_x4 > 0` quadrant) stay on that lane's own debt registry. -/

/-- HOL `Trigonometry1.ATN2_BREAKDOWN` first clause (trig1.hl:341-353): on
the positive-argument half-plane `atn2` is the plain arctangent of the
slope. -/
private theorem mi_atn2_pos_x {x y : ℝ} (hx : 0 < x) :
    atn2 x y = Real.arctan (y / x) := by
  rw [atn2]
  by_cases h1 : |y| < x
  · rw [if_pos h1]
  · rw [if_neg h1]
    rcases lt_trichotomy y 0 with hy | hy | hy
    · rw [if_neg (show ¬(0 : ℝ) < y from by linarith), if_pos hy]
      have hxy : x / y < 0 := by
        have h2 : x / y = -(x / (-y)) := by field_simp
        rw [h2, neg_lt_zero]
        exact div_pos hx (neg_pos.mpr hy)
      have hinv := Real.arctan_inv_of_neg hxy
      rw [inv_div] at hinv
      exact hinv.symm
    · exact absurd (show |y| < x by rw [hy]; simpa using hx) h1
    · rw [if_pos hy]
      have hinv := Real.arctan_inv_of_pos (div_pos hy hx)
      rw [inv_div] at hinv
      linarith

/-- HOL `Trigonometry1.ATN2_BREAKDOWN` second clause (trig1.hl:341-353). -/
private theorem mi_atn2_pos_y {x y : ℝ} (hy : 0 < y) :
    atn2 x y = Real.pi / 2 - Real.arctan (x / y) := by
  rw [atn2]
  by_cases h1 : |y| < x
  · rw [if_pos h1]
    have hx : 0 < x := by linarith [le_abs_self y]
    have hinv := Real.arctan_inv_of_pos (div_pos hy hx)
    rw [inv_div] at hinv
    linarith
  · rw [if_neg h1, if_pos hy]

/-- HOL `dih_gt_pi2` (merge_ineq.hl:2761-2782). -/
theorem mi_dih_gt_pi2 {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (hdih : Real.pi / 2 < dihXf x1 x2 x3 x4 x5 x6) :
    deltaX4 x1 x2 x3 x4 x5 x6 < 0 := by
  have hsqrt : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr (by positivity)
  have h0 : 0 < atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6)) := by
    have hdih' : Real.pi / 2 < Real.pi / 2 + atn2
        (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
        (-(deltaX4 x1 x2 x3 x4 x5 x6)) := hdih
    linarith
  rw [mi_atn2_pos_x hsqrt] at h0
  rcases div_pos_iff.mp (Real.arctan_pos.mp h0) with ⟨hpos, -⟩ | ⟨-, hneg⟩
  · linarith
  · linarith [hsqrt]

/-- The slot symmetry of `dihXf` used by the `lindihpi` line (HOL
`Nonlinear_lemma.dih_x_sym2`, nonlinear_lemma.hl:493-505; polynomial
identity level). -/
private theorem mi_dihXf_sym2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    dihXf x1 x2 x3 x4 x5 x6 = dihXf x1 x5 x6 x4 x2 x3 := by
  have hd : deltaX x1 x5 x6 x4 x2 x3 = deltaX x1 x2 x3 x4 x5 x6 := by
    simp only [deltaX]; ring
  have hd4 : deltaX4 x1 x5 x6 x4 x2 x3 = deltaX4 x1 x2 x3 x4 x5 x6 := by
    simp only [deltaX4]; ring
  simp only [dihXf, hd, hd4]

/-- The 3-cycle slot symmetry of `solX` (HOL `sol_x_sym2`,
merge_ineq.hl:1122-1131; the three `dihXf` summands permute, so this is
plain commutativity). -/
private theorem mi_solX_cycle (x1 x2 x3 x4 x5 x6 : ℝ) :
    solX x1 x2 x3 x4 x5 x6 = solX x2 x3 x1 x5 x6 x4 := by
  simp only [solX]
  ring

/-- HOL `lindihpi_lt` (merge_ineq.hl:2709-2734). -/
theorem mi_lindihpi_lt {u x1 x2 x3 x4 x5 x6 : ℝ} (hu : |u| < Real.pi / 2)
    (h1 : 0 < x1) (hd4 : deltaX4 x1 x2 x3 x4 x5 x6 < 0) :
    (dihXf x1 x2 x3 x4 x5 x6 < Real.pi - u ↔
      -(Real.tan u) * deltaX4 x1 x2 x3 x4 x5 x6
        < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
  have htpos : 0 < -(deltaX4 x1 x2 x3 x4 x5 x6) := by linarith
  have hbreak : dihXf x1 x2 x3 x4 x5 x6
      = Real.pi - Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6)) := by
    show Real.pi / 2 + atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6))
      = Real.pi - Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6))
    rw [mi_atn2_pos_y htpos]
    ring
  have hu_mem : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_lt.mp hu], by linarith [abs_lt.mp hu]⟩
  have hmono : Real.tan u
      < Real.tan (Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6))) ↔
      u < Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6)) :=
    Real.strictMonoOn_tan.lt_iff_lt hu_mem (Real.arctan_mem_Ioo _)
  rw [Real.tan_arctan] at hmono
  have hbridge : Real.tan u * -(deltaX4 x1 x2 x3 x4 x5 x6)
      = -(Real.tan u) * deltaX4 x1 x2 x3 x4 x5 x6 := by ring
  constructor
  · intro hlt
    rw [hbreak] at hlt
    have h2 := hmono.mpr (by linarith)
    have h3 := (lt_div_iff₀ htpos).mp h2
    rw [← hbridge]
    exact h3
  · intro hR
    have h3 : Real.tan u * -(deltaX4 x1 x2 x3 x4 x5 x6)
        < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
      rw [hbridge]
      exact hR
    have h2 := (lt_div_iff₀ htpos).mpr h3
    rw [hbreak]
    linarith [hmono.mp h2]

/-- HOL `lindihpi_gt` (merge_ineq.hl:2735-2760). -/
theorem mi_lindihpi_gt {u x1 x2 x3 x4 x5 x6 : ℝ} (hu : |u| < Real.pi / 2)
    (h1 : 0 < x1) (hd4 : deltaX4 x1 x2 x3 x4 x5 x6 < 0) :
    (Real.pi - u < dihXf x1 x2 x3 x4 x5 x6 ↔
      Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        < -(Real.tan u) * deltaX4 x1 x2 x3 x4 x5 x6) := by
  have htpos : 0 < -(deltaX4 x1 x2 x3 x4 x5 x6) := by linarith
  have hbreak : dihXf x1 x2 x3 x4 x5 x6
      = Real.pi - Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6)) := by
    show Real.pi / 2 + atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6))
      = Real.pi - Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6))
    rw [mi_atn2_pos_y htpos]
    ring
  have hu_mem : u ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_lt.mp hu], by linarith [abs_lt.mp hu]⟩
  have hmono : Real.tan u
      < Real.tan (Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6))) ↔
      u < Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6)) :=
    Real.strictMonoOn_tan.lt_iff_lt hu_mem (Real.arctan_mem_Ioo _)
  rw [Real.tan_arctan] at hmono
  have hmono2 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        / -(deltaX4 x1 x2 x3 x4 x5 x6) < Real.tan u ↔
      Real.arctan (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6)) < u := by
    have h := Real.strictMonoOn_tan.lt_iff_lt
      (Real.arctan_mem_Ioo (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
          / -(deltaX4 x1 x2 x3 x4 x5 x6))) hu_mem
    rw [Real.tan_arctan] at h
    exact h
  have hbridge : Real.tan u * -(deltaX4 x1 x2 x3 x4 x5 x6)
      = -(Real.tan u) * deltaX4 x1 x2 x3 x4 x5 x6 := by ring
  constructor
  · intro hlt
    rw [hbreak] at hlt
    have h2 := hmono2.mpr (by linarith)
    have h3 := (div_lt_iff₀ htpos).mp h2
    rw [← hbridge]
    exact h3
  · intro hR
    have h3 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        < Real.tan u * -(deltaX4 x1 x2 x3 x4 x5 x6) := by
      rw [hbridge]
      exact hR
    have h2 := (div_lt_iff₀ htpos).mpr h3
    rw [hbreak]
    linarith [hmono2.mp h2]

/-- The squared-form bridge of the `lindihpi_y` line: `-(a)·delta4_y <
sqrt(4·y1²·delta_y)` (both sides nonnegative) iff `a²·delta4_y² <
4·y1²·delta_y` — the squaring step of HOL `lindihpi_lt_y`
(merge_ineq.hl:2783-2824, via `SQRT_POW_2` + `LT_POW2_EQ_LT`). -/
private theorem mi_lindihpi_y_bridge {a y1 y2 y3 y4 y5 y6 : ℝ} (ha : 0 < a)
    (hy1 : 0 < y1) (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hd4 : delta4Y y1 y2 y3 y4 y5 y6 < 0) :
    (-(a) * delta4Y y1 y2 y3 y4 y5 y6
        < Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6)) ↔
    a ^ 2 * delta4Y y1 y2 y3 y4 y5 y6 ^ 2
      < 4 * (y1 * y1 * deltaY y1 y2 y3 y4 y5 y6) := by
  have hprod : (-(a) * delta4Y y1 y2 y3 y4 y5 y6) ^ 2
      = a ^ 2 * delta4Y y1 y2 y3 y4 y5 y6 ^ 2 := by ring
  have hA : 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6
      = 4 * (y1 * y1 * deltaY y1 y2 y3 y4 y5 y6) := by ring
  have hA0 : 0 ≤ 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 := by
    nlinarith [hd]
  have hpos : 0 < -(a) * delta4Y y1 y2 y3 y4 y5 y6 := by nlinarith
  constructor
  · intro h0
    have hsq : (-(a) * delta4Y y1 y2 y3 y4 y5 y6) ^ 2
        < Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ^ 2 :=
      sq_lt_sq'
        (by linarith [Real.sqrt_nonneg (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6)])
        h0
    rw [Real.sq_sqrt hA0, hA, hprod] at hsq
    exact hsq
  · intro h
    have h2 : (-(a) * delta4Y y1 y2 y3 y4 y5 y6) ^ 2
        < Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ^ 2 := by
      rw [hprod, Real.sq_sqrt hA0, hA]
      exact h
    exact (abs_lt_of_sq_lt_sq' h2 (Real.sqrt_nonneg _)).2

/-- HOL `lindihpi_lt_y` (merge_ineq.hl:2783-2824), stated in the
`bank_IXPOTPA` `yOfX` spelling. -/
theorem mi_lindihpi_lt_y {a y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1) (ha : 0 < a)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hd4 : delta4Y y1 y2 y3 y4 y5 y6 < 0) :
    (dihY y1 y2 y3 y4 y5 y6 < Real.pi - Real.arctan a ↔
      a ^ 2 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6
        < 4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6) := by
  have hx1 : 0 < y1 * y1 := by positivity
  have hcore := mi_lindihpi_lt (u := Real.arctan a)
    (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a⟩)
    hx1 hd4
  rw [Real.tan_arctan] at hcore
  have hcore' : (dihY y1 y2 y3 y4 y5 y6 < Real.pi - Real.arctan a ↔
      -(a) * delta4Y y1 y2 y3 y4 y5 y6
        < Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6)) := hcore
  constructor
  · intro h
    exact (mi_lindihpi_y_bridge ha hy1 hd hd4).mp (hcore'.mp h)
  · intro h
    exact hcore'.mpr ((mi_lindihpi_y_bridge ha hy1 hd hd4).mpr h)

/-- The mirrored squared-form bridge for the `lindihpi_gt_y` line. -/
private theorem mi_lindihpi_y_bridge_gt {a y1 y2 y3 y4 y5 y6 : ℝ} (ha : 0 < a)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hd4 : delta4Y y1 y2 y3 y4 y5 y6 < 0) :
    (Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6)
        < -(a) * delta4Y y1 y2 y3 y4 y5 y6) ↔
    4 * (y1 * y1 * deltaY y1 y2 y3 y4 y5 y6)
      < a ^ 2 * delta4Y y1 y2 y3 y4 y5 y6 ^ 2 := by
  have hprod : (-(a) * delta4Y y1 y2 y3 y4 y5 y6) ^ 2
      = a ^ 2 * delta4Y y1 y2 y3 y4 y5 y6 ^ 2 := by ring
  have hA : 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6
      = 4 * (y1 * y1 * deltaY y1 y2 y3 y4 y5 y6) := by ring
  have hA0 : 0 ≤ 4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6 := by
    nlinarith [hd]
  have hpos : 0 < -(a) * delta4Y y1 y2 y3 y4 y5 y6 := by nlinarith
  constructor
  · intro h0
    have hsq : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ^ 2
        < (-(a) * delta4Y y1 y2 y3 y4 y5 y6) ^ 2 :=
      sq_lt_sq'
        (by linarith [Real.sqrt_nonneg (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6)])
        h0
    rw [Real.sq_sqrt hA0, hprod, hA] at hsq
    exact hsq
  · intro h
    have h2 : Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6) ^ 2
        < (-(a) * delta4Y y1 y2 y3 y4 y5 y6) ^ 2 := by
      rw [Real.sq_sqrt hA0, hprod, hA]
      exact h
    exact (abs_lt_of_sq_lt_sq' h2 hpos.le).2

/-- HOL `lindihpi_gt_y` (merge_ineq.hl:2825-2866), stated in the
`bank_IXPOTPA` `yOfX` spelling. -/
theorem mi_lindihpi_gt_y {a y1 y2 y3 y4 y5 y6 : ℝ} (hy1 : 0 < y1) (ha : 0 < a)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) (hd4 : delta4Y y1 y2 y3 y4 y5 y6 < 0) :
    (Real.pi - Real.arctan a < dihY y1 y2 y3 y4 y5 y6 ↔
      4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6
        < a ^ 2 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6) := by
  have hx1 : 0 < y1 * y1 := by positivity
  have hcore := mi_lindihpi_gt (u := Real.arctan a)
    (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan a, Real.arctan_lt_pi_div_two a⟩)
    hx1 hd4
  rw [Real.tan_arctan] at hcore
  have hcore' : (Real.pi - Real.arctan a < dihY y1 y2 y3 y4 y5 y6 ↔
      Real.sqrt (4 * (y1 * y1) * deltaY y1 y2 y3 y4 y5 y6)
        < -(a) * delta4Y y1 y2 y3 y4 y5 y6) := hcore
  constructor
  · intro h
    exact (mi_lindihpi_y_bridge_gt ha hd hd4).mp (hcore'.mp h)
  · intro h
    exact hcore'.mpr ((mi_lindihpi_y_bridge_gt ha hd hd4).mpr h)

/-- Named projection of rest entry 7 `bank_IXPOTPA`
(PackingAuto25 `IXPOTPA_MERGED` consumer). -/
theorem proj_bank_IXPOTPA (h : pack_nonlinear_non_ox3q1h) : bank_IXPOTPA :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 8 `bank_TXQTPVC`
(PackingAuto25 `TXQTPVC_MERGED` consumer). -/
theorem proj_bank_TXQTPVC (h : pack_nonlinear_non_ox3q1h) : bank_TXQTPVC :=
  h.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 12 `bank_TEWNSCJ`
(PackingAuto25 `TEWNSCJ_MERGED` consumer). -/
theorem proj_bank_TEWNSCJ (h : pack_nonlinear_non_ox3q1h) : bank_TEWNSCJ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 1 `bank_6096597438b`
(HOL ineq entry `6096597438 b` (ineq.hl:1661)). -/
theorem proj_bank_6096597438b (h : pack_nonlinear_non_ox3q1h) : bank_6096597438b :=
  h.2.2.2.1

/-- Named projection of rest entry 2 `bank_6096597438a`
(HOL ineq entry `6096597438 a` (ineq.hl:1650)). -/
theorem proj_bank_6096597438a (h : pack_nonlinear_non_ox3q1h) : bank_6096597438a :=
  h.2.2.2.2.1

/-- Named projection of rest entry 3 `bank_1965189142a`
(HOL ineq entry `1965189142 a` (ineq.hl:1598)). -/
theorem proj_bank_1965189142a (h : pack_nonlinear_non_ox3q1h) : bank_1965189142a :=
  h.2.2.2.2.2.1

/-- Named projection of rest entry 4 `bank_1965189142x34`
(HOL ineq entry `1965189142 34` (ineq.hl:1587)). -/
theorem proj_bank_1965189142x34 (h : pack_nonlinear_non_ox3q1h) : bank_1965189142x34 :=
  h.2.2.2.2.2.2.1

/-- Named projection of rest entry 5 `bank_JSPEVYT`
(HOL ineq entry `JSPEVYT` (ineq.hl:1495)). -/
theorem proj_bank_JSPEVYT (h : pack_nonlinear_non_ox3q1h) : bank_JSPEVYT :=
  h.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 6 `bank_QITNPEA4003532128a`
(HOL ineq entry `QITNPEA 4003532128 a` (ineq.hl:1290)). -/
theorem proj_bank_QITNPEA4003532128a (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA4003532128a :=
  h.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 9 `bank_QITNPEA3725403817`
(HOL ineq entry `QITNPEA 3725403817` (ineq.hl:1221)). -/
theorem proj_bank_QITNPEA3725403817 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA3725403817 :=
  h.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 10 `bank_QITNPEAv24003532128`
(HOL ineq entry `QITNPEAv2 4003532128` (ineq.hl:1193)). -/
theorem proj_bank_QITNPEAv24003532128 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEAv24003532128 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 11 `bank_PEMKWU`
(HOL ineq entry `PEMKWKU` (ineq.hl:1169)). -/
theorem proj_bank_PEMKWU (h : pack_nonlinear_non_ox3q1h) : bank_PEMKWU :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 13 `bank_QITNPEA5400790175b`
(HOL ineq entry `QITNPEA 5400790175 b` (ineq.hl:1121)). -/
theorem proj_bank_QITNPEA5400790175b (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA5400790175b :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 14 `bank_QITNPEA5400790175a`
(HOL ineq entry `QITNPEA 5400790175 a` (ineq.hl:1103)). -/
theorem proj_bank_QITNPEA5400790175a (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA5400790175a :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 15 `bank_QITNPEA3848804089`
(HOL ineq entry `QITNPEA 3848804089` (ineq.hl:1059)). -/
theorem proj_bank_QITNPEA3848804089 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA3848804089 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 16 `bank_QITNPEA5814748276`
(HOL ineq entry `QITNPEA 5814748276` (ineq.hl:1041)). -/
theorem proj_bank_QITNPEA5814748276 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA5814748276 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 17 `bank_QITNPEA6206775865`
(HOL ineq entry `QITNPEA 6206775865` (ineq.hl:1023)). -/
theorem proj_bank_QITNPEA6206775865 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA6206775865 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 18 `bank_QITNPEA5653753305`
(HOL ineq entry `QITNPEA 5653753305` (ineq.hl:1004)). -/
theorem proj_bank_QITNPEA5653753305 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA5653753305 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 19 `bank_BIXPCGW9455898160`
(HOL ineq entry `BIXPCGW 9455898160` (ineq.hl:985)). -/
theorem proj_bank_BIXPCGW9455898160 (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW9455898160 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 20 `bank_FWGKMBZ`
(HOL ineq entry `FWGKMBZ` (ineq.hl:967)). -/
theorem proj_bank_FWGKMBZ (h : pack_nonlinear_non_ox3q1h) : bank_FWGKMBZ :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 21 `bank_FHBVYXZb`
(HOL ineq entry `FHBVYXZ b` (ineq.hl:942)). -/
theorem proj_bank_FHBVYXZb (h : pack_nonlinear_non_ox3q1h) : bank_FHBVYXZb :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 22 `bank_FHBVYXZa`
(HOL ineq entry `FHBVYXZ a` (ineq.hl:914)). -/
theorem proj_bank_FHBVYXZa (h : pack_nonlinear_non_ox3q1h) : bank_FHBVYXZa :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 23 `bank_FHBVYXZv2a`
(HOL ineq entry `FHBVYXZv2 a` (ineq.hl:888)). -/
theorem proj_bank_FHBVYXZv2a (h : pack_nonlinear_non_ox3q1h) : bank_FHBVYXZv2a :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 24 `bank_QITNPEA2134082733`
(HOL ineq entry `QITNPEA 2134082733` (ineq.hl:864)). -/
theorem proj_bank_QITNPEA2134082733 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA2134082733 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 25 `bank_QITNPEA1_2_2`
(HOL idv `QITNPEA1 2 2 9063653052 A` (ineq.hl:845-862 loop)). -/
theorem proj_bank_QITNPEA1_2_2 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_2_2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 26 `bank_QITNPEA1_2_1`
(HOL idv `QITNPEA1 2 1 9063653052 A` (ineq.hl:845-862 loop)). -/
theorem proj_bank_QITNPEA1_2_1 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_2_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 27 `bank_QITNPEA1_2_0`
(HOL idv `QITNPEA1 2 0 9063653052 A` (ineq.hl:845-862 loop)). -/
theorem proj_bank_QITNPEA1_2_0 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_2_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 28 `bank_QITNPEA1_1_2`
(HOL idv `QITNPEA1 1 2 9063653052 A` (ineq.hl:845-862 loop)). -/
theorem proj_bank_QITNPEA1_1_2 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_1_2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 29 `bank_QITNPEA1_1_1`
(HOL idv `QITNPEA1 1 1 9063653052 A` (ineq.hl:845-862 loop)). -/
theorem proj_bank_QITNPEA1_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_1_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 30 `bank_QITNPEA1_1_0`
(HOL idv `QITNPEA1 1 0 9063653052 A` (ineq.hl:845-862 loop)). -/
theorem proj_bank_QITNPEA1_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA1_1_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 31 `bank_QITNPEA9939613598`
(HOL ineq entry `QITNPEA 9939613598` (ineq.hl:798)). -/
theorem proj_bank_QITNPEA9939613598 (h : pack_nonlinear_non_ox3q1h) : bank_QITNPEA9939613598 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 32 `bank_BIXPCGW7274157868a`
(HOL ineq entry `BIXPCGW 7274157868 a` (ineq.hl:776)). -/
theorem proj_bank_BIXPCGW7274157868a (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW7274157868a :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 33 `bank_BIXPCGWb`
(HOL ineq entry `BIXPCGW b` (ineq.hl:758)). -/
theorem proj_bank_BIXPCGWb (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGWb :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 34 `bank_BIXPCGW1738910218a2`
(HOL ineq entry `BIXPCGW 1738910218 a2` (ineq.hl:739)). -/
theorem proj_bank_BIXPCGW1738910218a2 (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW1738910218a2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 35 `bank_BIXPCGW7080972881a2`
(HOL ineq entry `BIXPCGW 7080972881 a2` (ineq.hl:721)). -/
theorem proj_bank_BIXPCGW7080972881a2 (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW7080972881a2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 36 `bank_BIXPCGW6652007036a2`
(HOL ineq entry `BIXPCGW 6652007036 a2` (ineq.hl:701)). -/
theorem proj_bank_BIXPCGW6652007036a2 (h : pack_nonlinear_non_ox3q1h) : bank_BIXPCGW6652007036a2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 37 `bank_GLFVCVK4y4subcrit`
(HOL ineq entry `GLFVCVK4 2477216213 y4subcrit` (ineq.hl:675)). -/
theorem proj_bank_GLFVCVK4y4subcrit (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4y4subcrit :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 38 `bank_GLFVCVK4y4supercrit`
(HOL ineq entry `GLFVCVK4 2477216213 y4supercrit` (ineq.hl:649)). -/
theorem proj_bank_GLFVCVK4y4supercrit (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4y4supercrit :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 39 `bank_GLFVCVK4y4crit`
(HOL ineq entry `GLFVCVK4 2477216213 y4crit` (ineq.hl:623)). -/
theorem proj_bank_GLFVCVK4y4crit (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4y4crit :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 40 `bank_GLFVCVK4a8328676778`
(HOL ineq entry `GLFVCVK4a 8328676778` (ineq.hl:586)). -/
theorem proj_bank_GLFVCVK4a8328676778 (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4a8328676778 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 41 `bank_GLFVCVK4`
(HOL ineq entry `GLFVCVK4 2477216213` (ineq.hl:559)). -/
theorem proj_bank_GLFVCVK4 (h : pack_nonlinear_non_ox3q1h) : bank_GLFVCVK4 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 42 `bank_MKFKQWUhalfwt`
(HOL ineq entry `MKFKQWU halfwt` (ineq.hl:523)). -/
theorem proj_bank_MKFKQWUhalfwt (h : pack_nonlinear_non_ox3q1h) : bank_MKFKQWUhalfwt :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 43 `bank_MKFKQWU`
(HOL ineq entry `MKFKQWU` (ineq.hl:502)). -/
theorem proj_bank_MKFKQWU (h : pack_nonlinear_non_ox3q1h) : bank_MKFKQWU :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 44 `bank_ZTGIJCF4_1_1_1_1`
(HOL idv `ZTGIJCF4 1 1 1 1 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_1_1_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_1_1_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 45 `bank_ZTGIJCF4_1_1_1_0`
(HOL idv `ZTGIJCF4 1 1 1 0 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_1_1_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_1_1_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 46 `bank_ZTGIJCF4_1_1_0_1`
(HOL idv `ZTGIJCF4 1 1 0 1 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_1_1_0_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_1_0_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 47 `bank_ZTGIJCF4_1_1_0_0`
(HOL idv `ZTGIJCF4 1 1 0 0 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_1_1_0_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_1_0_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 48 `bank_ZTGIJCF4_1_0_1_1`
(HOL idv `ZTGIJCF4 1 0 1 1 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_1_0_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_0_1_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 49 `bank_ZTGIJCF4_1_0_1_0`
(HOL idv `ZTGIJCF4 1 0 1 0 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_1_0_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_0_1_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 50 `bank_ZTGIJCF4_1_0_0_1`
(HOL idv `ZTGIJCF4 1 0 0 1 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_1_0_0_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_0_0_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 51 `bank_ZTGIJCF4_1_0_0_0`
(HOL idv `ZTGIJCF4 1 0 0 0 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_1_0_0_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_1_0_0_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 52 `bank_ZTGIJCF4_0_1_1_1`
(HOL idv `ZTGIJCF4 0 1 1 1 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_0_1_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_1_1_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 53 `bank_ZTGIJCF4_0_1_1_0`
(HOL idv `ZTGIJCF4 0 1 1 0 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_0_1_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_1_1_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 54 `bank_ZTGIJCF4_0_1_0_1`
(HOL idv `ZTGIJCF4 0 1 0 1 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_0_1_0_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_1_0_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 55 `bank_ZTGIJCF4_0_1_0_0`
(HOL idv `ZTGIJCF4 0 1 0 0 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_0_1_0_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_1_0_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 56 `bank_ZTGIJCF4_0_0_1_1`
(HOL idv `ZTGIJCF4 0 0 1 1 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_0_0_1_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_0_1_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 57 `bank_ZTGIJCF4_0_0_1_0`
(HOL idv `ZTGIJCF4 0 0 1 0 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_0_0_1_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_0_1_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 58 `bank_ZTGIJCF4_0_0_0_1`
(HOL idv `ZTGIJCF4 0 0 0 1 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_0_0_0_1 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_0_0_1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 59 `bank_ZTGIJCF4_0_0_0_0`
(HOL idv `ZTGIJCF4 0 0 0 0 1821661595` (ineq.hl:486-499 loop)). -/
theorem proj_bank_ZTGIJCF4_0_0_0_0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF4_0_0_0_0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 60 `bank_ZTGIJCF0`
(HOL ineq entry `ZTGIJCF0` (ineq.hl:446)). -/
theorem proj_bank_ZTGIJCF0 (h : pack_nonlinear_non_ox3q1h) : bank_ZTGIJCF0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 61 `bank_GCKBQEA`
(HOL ineq entry `GCKBQEA` (ineq.hl:1352)). -/
theorem proj_bank_GCKBQEA (h : pack_nonlinear_non_ox3q1h) : bank_GCKBQEA :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Named projection of rest entry 62 `bank_RQWUDDU`
(HOL ineq entry `RQWUDDU` (ineq.hl:1332)). -/
theorem proj_bank_RQWUDDU (h : pack_nonlinear_non_ox3q1h) : bank_RQWUDDU :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Explicit form of `vol3f456` (operator unfolding; matches the body of
HOL `Functional_equation.nonf_gamma3_x`, functional_equation.hl:1327-1340). -/
private theorem mi_vol3f456_eq (m x1 x2 x3 x4 x5 x6 : ℝ) :
    vol3f456 m x1 x2 x3 x4 x5 x6
      = (2 * mm1 / Real.pi) * (solX x5 2 x4 2 x6 2 + solX x6 2 x5 2 x4 2
            + solX x4 2 x6 2 x5 2)
        - (8 * mm2 / Real.pi) * (lfun (Real.sqrt x4 * 0.5) * m
              * dihXf x4 2 x6 2 x5 2
            + lfun (Real.sqrt x5 * 0.5) * dihXf x5 2 x4 2 x6 2
            + lfun (Real.sqrt x6 * 0.5) * dihXf x6 2 x5 2 x4 2) := by
  simp only [vol3f456, scalar6, uni, mk456, compose6, projX4, projX5, projX6,
    projY4, projY5, projY6, constant6, two6, rotate4, rotate5, rotate6,
    Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  ring

/-- HOL `gamma3_x_gamma3f` (merge_ineq.hl:4101-4126). -/
theorem mi_gamma3_x_gamma3f (a b c y4 y5 y6 : ℝ)
    (h4 : 2 * hminus ≤ y4) (h5 : 2 ≤ y5) (h5' : y5 ≤ 2 * hminus)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ 2 * hminus) :
    gamma3f y4 y5 y6 (Real.sqrt 2) lmfun
      = gamma3X (h0cut y4) a b c (y4 * y4) (y5 * y5) (y6 * y6) := by
  have hsq2 : (Real.sqrt 2 * Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have h2le4 : (2 : ℝ) ≤ y4 := le_trans mi_two_le_two_hminus h4
  have hs4 : Real.sqrt (y4 * y4) = y4 := by
    rw [show y4 * y4 = y4 ^ 2 from by ring]
    exact Real.sqrt_sq (by linarith)
  have hs5 : Real.sqrt (y5 * y5) = y5 := by
    rw [show y5 * y5 = y5 ^ 2 from by ring]
    exact Real.sqrt_sq (by linarith)
  have hs6 : Real.sqrt (y6 * y6) = y6 := by
    rw [show y6 * y6 = y6 ^ 2 from by ring]
    exact Real.sqrt_sq (by linarith)
  have h05 : ∀ z : ℝ, z * 0.5 = z / 2 := by
    intro z
    rw [div_eq_mul_inv]
    norm_num
  have hc5 : h0cut y5 = 1 := p21_h0cutA y5 (le_trans h5' mi_two_hminus_le_two_h0)
  have hc6 : h0cut y6 = 1 := p21_h0cutA y6 (le_trans h6' mi_two_hminus_le_two_h0)
  have hb4 : lfun (Real.sqrt (y4 * y4) * 0.5) * h0cut y4 = lmfun (y4 / 2) := by
    rw [hs4, h05]
    exact (mi_lmfun_h0cut y4).symm
  have hb5 : lfun (Real.sqrt (y5 * y5) * 0.5) = lmfun (y5 / 2) := by
    rw [hs5, h05, mi_lmfun_h0cut y5, hc5, mul_one]
  have hb6 : lfun (Real.sqrt (y6 * y6) * 0.5) = lmfun (y6 / 2) := by
    rw [hs6, h05, mi_lmfun_h0cut y6, hc6, mul_one]
  have hvol : vol3r y4 y5 y6 (Real.sqrt 2)
      = volXf 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
    show volY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 = _
    unfold volY
    rw [hsq2]
  have e1 : solY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
      = solX (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2 := by
    have h0 : solY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
        = solX (y4 * y4) (y5 * y5) (Real.sqrt 2 * Real.sqrt 2)
            (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y6 * y6) := rfl
    rw [h0, hsq2]
    exact mi_solX_cycle (y4 * y4) (y5 * y5) 2 2 2 (y6 * y6)
  have e2 : solY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4
      = solX (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2 := by
    have h0 : solY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4
        = solX (y5 * y5) (y6 * y6) (Real.sqrt 2 * Real.sqrt 2)
            (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y4 * y4) := rfl
    rw [h0, hsq2]
    exact mi_solX_cycle (y5 * y5) (y6 * y6) 2 2 2 (y4 * y4)
  have e3 : solY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5
      = solX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    have h0 : solY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5
        = solX (y6 * y6) (y4 * y4) (Real.sqrt 2 * Real.sqrt 2)
            (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y5 * y5) := rfl
    rw [h0, hsq2]
    exact mi_solX_cycle (y6 * y6) (y4 * y4) 2 2 2 (y5 * y5)
  have e4 : dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
      = dihXf (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    show dihXf (y4 * y4) (y5 * y5) (Real.sqrt 2 * Real.sqrt 2)
      (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y6 * y6) = _
    rw [hsq2]
    exact mi_dihXf_sym2 (y4 * y4) (y5 * y5) 2 2 2 (y6 * y6)
  have e5 : dihY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4
      = dihXf (y5 * y5) 2 (y4 * y4) 2 (y6 * y6) 2 := by
    show dihXf (y5 * y5) (y6 * y6) (Real.sqrt 2 * Real.sqrt 2)
      (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y4 * y4) = _
    rw [hsq2]
    exact mi_dihXf_sym2 (y5 * y5) (y6 * y6) 2 2 2 (y4 * y4)
  have e6 : dihY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5
      = dihXf (y6 * y6) 2 (y5 * y5) 2 (y4 * y4) 2 := by
    show dihXf (y6 * y6) (y4 * y4) (Real.sqrt 2 * Real.sqrt 2)
      (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y5 * y5) = _
    rw [hsq2]
    exact mi_dihXf_sym2 (y6 * y6) (y4 * y4) 2 2 2 (y5 * y5)
  show vol3r y4 y5 y6 (Real.sqrt 2) - vol3f y4 y5 y6 (Real.sqrt 2) lmfun
      = gamma3X (h0cut y4) a b c (y4 * y4) (y5 * y5) (y6 * y6)
  rw [show gamma3X (h0cut y4) a b c (y4 * y4) (y5 * y5) (y6 * y6)
      = volXf 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)
        - vol3f456 (h0cut y4) a b c (y4 * y4) (y5 * y5) (y6 * y6) from rfl,
    hvol, mi_vol3f456_eq]
  unfold vol3f
  rw [e1, e2, e3, e4, e5, e6, ← hb4, ← hb5, ← hb6]


/-- Track 1/7 bridge: the `y_of_x` packaging of the bank entries projects
onto the `(1,1,1)`-pinned `x`-form (`yOfX` squares its arguments;
`mi_gamma3fXDivSqrtdelta_arg3`: the operator body ignores its first three
slots, so the pinned values `1`/`sqrt 2` of the boxes are irrelevant). -/
private theorem p21_bank_proj (m4 m5 m6 v1 v2 v3 y4 y5 y6 : ℝ) :
    yOfX (gamma3fXDivSqrtdelta m4 m5 m6) v1 v2 v3 y4 y5 y6
      = gamma3fXDivSqrtdelta m4 m5 m6 1 1 1 (y4 * y4) (y5 * y5) (y6 * y6) := by
  unfold yOfX
  exact mi_gamma3fXDivSqrtdelta_arg3 m4 m5 m6 _ _ _ _ _ _

/-- Track 7: from the `h0cut`-weighted `gamma3f_x_div_sqrtdelta` bound to
the goal.  The `sqrt(delta_x 2 2 2 …)` factor is nonnegative, so
`mul_nonneg` closes. -/
private theorem p21_track7 (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6)
    (h4' : y4 ≤ 2 * Real.sqrt 2) (h5' : y5 ≤ 2 * Real.sqrt 2) (h6' : y6 ≤ 2 * Real.sqrt 2)
    (het : eta_y y4 y5 y6 < Real.sqrt 2)
    (hX : 0 ≤ gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) (h0cut y6) 1 1 1
      (y4 * y4) (y5 * y5) (y6 * y6)) :
    0 ≤ gamma3f y4 y5 y6 (Real.sqrt 2) lmfun := by
  rw [mi_gamma3f_gamma3f_x_div_sqrtdelta 1 1 1 y4 y5 y6 h4 h5 h6 h4' h5' h6' het]
  exact mul_nonneg hX (Real.sqrt_nonneg _)

/-- Tracks 1-5 and 9: the sorted-order core.  Under `y6 <= y5 <= y4` and the
`Q` box, the seven cell3 entries cover every region of `[2, 2*sqrt2]^3` on
which `Q` is satisfiable: CIHTIUM/CJFZZDW empty the `> 2*hminus` corner
(their boxes force `eta_y^2 > 2`), and the five `QZECFIC` entries (ranked
`2.01 / 2*hminus / 2*hplus / sqrt8`) cover the rest, each firing exactly on
its own box. -/
private theorem p21_cell3_core (h_wt0 : bank_QZECFICwt0)
    (h_corner : bank_QZECFICwt0corner) (h_sqrt8 : bank_QZECFICwt0sqrt8)
    (h_wt1 : bank_QZECFICwt1) (h_wt2 : bank_QZECFICwt2A)
    (h_ciht : bank_CIHTIUM) (h_cjfzz : bank_CJFZZDW)
    (y4 y5 y6 : ℝ) (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6)
    (h4' : y4 ≤ 2 * Real.sqrt 2) (h5' : y5 ≤ 2 * Real.sqrt 2) (h6' : y6 ≤ 2 * Real.sqrt 2)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) (h65 : y6 ≤ y5) (h54 : y5 ≤ y4) :
    0 ≤ gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) (h0cut y6) 1 1 1
      (y4 * y4) (y5 * y5) (y6 * y6) := by
  have h8eq : Real.sqrt 8 = 2 * Real.sqrt 2 := mi_sqrt8_eq
  have b4 : y4 ≤ Real.sqrt 8 := by rw [h8eq]; exact h4'
  have b5 : y5 ≤ Real.sqrt 8 := by rw [h8eq]; exact h5'
  have b6 : y6 ≤ Real.sqrt 8 := by rw [h8eq]; exact h6'
  obtain ⟨hups, _hdelta⟩ := mi_ETA_Y_BOUNDS y4 y5 y6 h4 b4 h5 b5 h6 b6 het
  -- track 3: `Q` kills every `eta_y^2 > 2` disjunct (`eta_y` is a `sqrt`,
  -- so its square is the quotient inside)
  have hq0 : 0 ≤ (y4 * y4) * (y5 * y5) * (y6 * y6) /
      upsX (y4 * y4) (y5 * y5) (y6 * y6) :=
    div_nonneg (by positivity) (le_of_lt hups)
  have het2 : eta_y y4 y5 y6 ^ 2 < 2 := by
    have hsq : eta_y y4 y5 y6 ^ 2
        = (y4 * y4) * (y5 * y5) * (y6 * y6) / upsX (y4 * y4) (y5 * y5) (y6 * y6) :=
      Real.sq_sqrt hq0
    have hlt := (mi_sqrt_lt_sqrt2 hq0).1
      (show Real.sqrt ((y4 * y4) * (y5 * y5) * (y6 * y6) /
          upsX (y4 * y4) (y5 * y5) (y6 * y6)) < Real.sqrt 2 from het)
    rw [hsq]; exact hlt
  -- track 9: the eta_y-killed CIHTIUM / CJFZZDW entries are empty-box
  -- contrapositives under `Q`
  have hciht : ¬(2 * hminus ≤ y4 ∧ 2 * hminus ≤ y5 ∧ 2 * hminus ≤ y6) := by
    rintro ⟨k4, k5, k6⟩
    have hbig := h_ciht 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      k4 b4 k5 b5 k6 b6
    exact absurd hbig (not_lt.mpr (le_of_lt het2))
  have hcjfzz : ¬(2 * hplus ≤ y4 ∧ 2 * hplus ≤ y5) := by
    rintro ⟨k4, k5⟩
    have hbig := h_cjfzz 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      k4 b4 k5 b5 h6 b6
    exact absurd hbig (not_lt.mpr (le_of_lt het2))
  -- track 4: the dihedral term is nonnegative under `Q`
  have hdih := mi_dih_y_div_sqrtdelta_pos y4 y5 y6 h4 h5 h6 h4' h5' h6' het
  rcases le_or_gt y4 (2 * hminus) with hk4 | hk4
  · -- track 8, first chop: `y4 <= 2*hminus` (then all three are, by
    -- sorting); the wt0/corner pair covers `[2, 2*hminus]` split at `2.01`
    have h5k : y5 ≤ 2 * hminus := by linarith
    have h6k : y6 ≤ 2 * hminus := by linarith
    have hc4 : h0cut y4 = 1 := p21_h0cutA y4 (by linarith [mi_two_hminus_le_two_h0, hk4])
    have hc5 : h0cut y5 = 1 := p21_h0cutA y5 (by linarith [mi_two_hminus_le_two_h0, h5k])
    have hc6 : h0cut y6 = 1 := p21_h0cutA y6 (by linarith [mi_two_hminus_le_two_h0, h6k])
    rcases le_or_gt (2.01 : ℝ) y4 with h201 | h201
    · -- `QZECFIC wt0` fires on [2.01, 2hminus] × [2, 2hminus]²
      have hcon := h_wt0 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
        h201 hk4 h5 h5k h6 h6k
      rw [hc4, hc5, hc6, ← p21_bank_proj 1 1 1 1 1 1 y4 y5 y6]
      exact le_of_lt hcon
    · -- `QZECFIC wt0 corner` fires on [2, 2.01]³ (all three, by sorting)
      have hcon := h_corner 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
        h4 (le_of_lt h201) h5 (show y5 ≤ (2.01 : ℝ) from by linarith)
          h6 (show y6 ≤ (2.01 : ℝ) from by linarith)
      rw [hc4, hc5, hc6, ← p21_bank_proj 1 1 1 1 1 1 y4 y5 y6]
      exact hcon
  · -- track 9, main run: `2*hminus <= y4`; CIHTIUM forces `y6 < 2*hminus`
    have h6k : y6 < 2 * hminus := by
      rcases le_or_gt (2 * hminus) y6 with hh | hh
      · exact absurd ⟨le_of_lt hk4, le_trans hh h65, hh⟩ hciht
      · exact hh
    have hc6 : h0cut y6 = 1 := p21_h0cutA y6 (by linarith [mi_two_hminus_le_two_h0, h6k])
    rcases le_or_gt (2 * hminus) y5 with h5k | h5k
    · -- track 9, third disjunct: `QZECFIC wt2 A` fires (its `/2` handled by
      -- plain arithmetic against `hdih`)
      obtain hcon | hcon := h_wt2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6
        le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (le_of_lt hk4) b4 h5k b5 h6
          (le_of_lt h6k)
      · have h008 : (0 : ℝ) ≤ 0.008 * yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2)
            (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := mul_nonneg (by norm_num) hdih
        have hX1 : 0 < yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
            (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := by linarith
        rw [hc6, ← p21_bank_proj (h0cut y4) (h0cut y5) 1 (Real.sqrt 2) (Real.sqrt 2)
          (Real.sqrt 2) y4 y5 y6]
        exact le_of_lt hX1
      · exact absurd hcon (not_lt.mpr (le_of_lt het2))
    · -- `y5 < 2*hminus`; split `y4` at `2*hplus`
      have hc5 : h0cut y5 = 1 := p21_h0cutA y5 (by linarith [mi_two_hminus_le_two_h0, h5k])
      rcases le_or_gt (2 * hplus) y4 with h4p | h4p
      · -- track 9, fourth disjunct: `QZECFIC wt0 sqrt8` fires
        obtain hcon | hcon := h_sqrt8 1 1 1 y4 y5 y6 le_rfl le_rfl le_rfl le_rfl
          le_rfl le_rfl h4p b4 h5 (le_of_lt h5k) h6 (le_of_lt h6k)
        · have hc4 : h0cut y4 = 0 :=
            p21_h0cutB y4 (by linarith [p21_h0_lt_hplus, h4p])
          rw [hc4, hc5, hc6, ← p21_bank_proj 0 1 1 1 1 1 y4 y5 y6]
          exact le_of_lt hcon
        · exact absurd hcon (not_lt.mpr (le_of_lt het2))
      · -- track 9, final branch: `QZECFIC wt1` fires
        obtain hcon | hcon := h_wt1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6
          le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (le_of_lt hk4) (le_of_lt h4p) h5
            (le_of_lt h5k) h6 (le_of_lt h6k)
        · have h008 : (0 : ℝ) ≤ 0.008 * yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2)
              (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := mul_nonneg (by norm_num) hdih
          have hX1 : 0 < yOfX (gamma3fXDivSqrtdelta (h0cut y4) 1 1) (Real.sqrt 2)
              (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := by linarith
          rw [hc5, hc6, ← p21_bank_proj (h0cut y4) 1 1 (Real.sqrt 2) (Real.sqrt 2)
            (Real.sqrt 2) y4 y5 y6]
          exact le_of_lt hX1
        · exact absurd hcon (not_lt.mpr (le_of_lt het2))

/-- HOL `cell3_from_ineq_thm` (merge_ineq.hl:3507, statement
`mk_imp(cell3_hyp, cell3_from_ineq)`; refinement proof to :3745 over the
nine COMMENT tracks of charter §1.3).  MERGE-INEQ wave 2b closure (2026-09-29):
tracks 1-5/7/8/9 all discharged; the sole inherited debt is track 7's
`mi_gamma3f_gamma3f_x_div_sqrtdelta` (wave-2a NEEDS, sol_x_sol_euler_x chain). -/
theorem cell3_from_ineq_thm : cell3_bank → cell3_from_ineq := by
  -- tracks 1-5/7/9 are packaged as `p21_cell3_core` + `p21_track7`; track 8
  -- is the `mi_REAL_WLOG_SIMPLEX_3d` reduction below (hol :3690-3710).
  intro hb
  obtain ⟨h_wt0, h_corner, h_sqrt8, h_wt1, h_wt2, h_ciht, h_cjfzz⟩ := hb
  intro y4 y5 y6 h4 h5 h6 h4' h5' h6' het
  have hsorted : ∀ a b c : ℝ, c ≤ b → b ≤ a → 2 ≤ a → 2 ≤ b → 2 ≤ c →
      a ≤ 2 * Real.sqrt 2 → b ≤ 2 * Real.sqrt 2 → c ≤ 2 * Real.sqrt 2 →
      eta_y a b c < Real.sqrt 2 → 0 ≤ gamma3f a b c (Real.sqrt 2) lmfun := by
    intro a b c hcb hba ha hb hc ha' hb' hc' heta
    exact p21_track7 a b c ha hb hc ha' hb' hc' heta
      (p21_cell3_core h_wt0 h_corner h_sqrt8 h_wt1 h_wt2 h_ciht h_cjfzz a b c ha hb hc
        ha' hb' hc' heta hcb hba)
  -- the swap symmetry `P a b c <-> P a c b` (gamma3f_sym + eta_y sym)
  have hs1 : ∀ a b c : ℝ,
      (2 ≤ a → 2 ≤ b → 2 ≤ c → a ≤ 2 * Real.sqrt 2 → b ≤ 2 * Real.sqrt 2 →
        c ≤ 2 * Real.sqrt 2 → eta_y a b c < Real.sqrt 2 →
        0 ≤ gamma3f a b c (Real.sqrt 2) lmfun) ↔
      (2 ≤ a → 2 ≤ c → 2 ≤ b → a ≤ 2 * Real.sqrt 2 → c ≤ 2 * Real.sqrt 2 →
        b ≤ 2 * Real.sqrt 2 → eta_y a c b < Real.sqrt 2 →
        0 ≤ gamma3f a c b (Real.sqrt 2) lmfun) := by
    intro a b c
    constructor
    · intro h ha hc hb ha' hc' hb' heta
      have het' : eta_y a b c < Real.sqrt 2 := by
        rw [← (mi_eta_y_sym a b c).2] at heta
        exact heta
      rw [← (mi_gamma3f_sym a b c).1]
      exact h ha hb hc ha' hb' hc' het'
    · intro h ha hb hc ha' hb' hc' heta
      have het' : eta_y a c b < Real.sqrt 2 := by
        rw [(mi_eta_y_sym a b c).2] at heta
        exact heta
      rw [← (mi_gamma3f_sym a c b).1]
      exact h ha hc hb ha' hc' hb' het'
  -- the 3-cycle symmetry `P a b c <-> P b c a`
  have hs2 : ∀ a b c : ℝ,
      (2 ≤ a → 2 ≤ b → 2 ≤ c → a ≤ 2 * Real.sqrt 2 → b ≤ 2 * Real.sqrt 2 →
        c ≤ 2 * Real.sqrt 2 → eta_y a b c < Real.sqrt 2 →
        0 ≤ gamma3f a b c (Real.sqrt 2) lmfun) ↔
      (2 ≤ b → 2 ≤ c → 2 ≤ a → b ≤ 2 * Real.sqrt 2 → c ≤ 2 * Real.sqrt 2 →
        a ≤ 2 * Real.sqrt 2 → eta_y b c a < Real.sqrt 2 →
        0 ≤ gamma3f b c a (Real.sqrt 2) lmfun) := by
    intro a b c
    constructor
    · intro h hb hc ha hb' hc' ha' heta
      have het' : eta_y a b c < Real.sqrt 2 := by
        rw [(mi_eta_y_sym b c a).2, (mi_eta_y_sym b a c).1] at heta
        exact heta
      rw [← (mi_gamma3f_sym a b c).2]
      exact h ha hb hc ha' hb' hc' het'
    · intro h ha hb hc ha' hb' hc' heta
      have het' : eta_y b c a < Real.sqrt 2 := by
        rw [← (mi_eta_y_sym b a c).1, ← (mi_eta_y_sym b c a).2] at heta
        exact heta
      rw [(mi_gamma3f_sym a b c).2]
      exact h hb hc ha hb' hc' ha' het'
  exact mi_REAL_WLOG_SIMPLEX_3d
    (P := fun a b c : ℝ => 2 ≤ a → 2 ≤ b → 2 ≤ c → a ≤ 2 * Real.sqrt 2 →
      b ≤ 2 * Real.sqrt 2 → c ≤ 2 * Real.sqrt 2 → eta_y a b c < Real.sqrt 2 →
      0 ≤ gamma3f a b c (Real.sqrt 2) lmfun)
    hs1 hs2 hsorted y4 y5 y6 h4 h5 h6 h4' h5' h6' het

/-- HOL `TSKAJXY_statement_special_case` (TSKAJXY2.hl:80-88, a
`new_definition`). -/
def TSKAJXY_statement_special_case : Prop :=
  ∀ (V X : Set V3), saturated V → Packing V → X ∈ mcellSet V →
    ¬(∃ i ul, barV V 3 ul ∧ (i = 1 ∨ i = 2) ∧ X = mcell i V ul) →
    criticalEdgeX V X = ∅ → gammaX V X lmfun ≥ 0

/- `TSKAJXY_034` is assembled at the foot of this file (Euler W5 wiring,
after the TSKAJXY034W4/W5 blocks; single-file declaration order forbids the
forward reference at this site). -/

end Kepler.Text
