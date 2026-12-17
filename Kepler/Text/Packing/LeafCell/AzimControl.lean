module

public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary
public import Kepler.Text.Packing.MarchalCells.SmallestAngle
public import Kepler.Text.Packing.MarchalCells.CellRigidity
public import Kepler.Text.Packing.MarchalCells.ConicCapPositivity
public import Kepler.Text.Packing.MarchalCells.DihedralSymmetry
public import Kepler.Text.Packing.MarchalCells.GammaXBounds
public import Kepler.Text.Packing.MarchalCells.BetaBump
public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.TopologyFan
public import Kepler.Text.Fan.PolytopeEdges
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Kepler.Text.Packing.LeafCell.Defs
public import Kepler.Text.Packing.LeafCell.ArclengthMono
public import Kepler.Text.Packing.LeafCell.ChiMsbCell
public import Kepler.Text.Packing.LeafCell.CellConvexity
public import Kepler.Text.Packing.LeafCell.Compatibility
public import Kepler.Text.Packing.LeafCell.WedgeSplit

@[expose] public section

/-!
# Leaf Cells: Local Azimuth Control (`BDXKHTW`) and Wedge Complement (`EWYBJUA`)

Flyspeck source: `packing/leaf_cell.hl` (lines 3951–4500).

Proves the local azimuth-control kernel and cell-wedge separation theorem (`BDXKHTW`),
wedge complement identities (`AZIM_POS_IMP_SUM_2PI_ALT`, `WEDGE_GE_COMPLEMENT`,
`WEDGE_COMPLEMENT`, `EWYBJUA`), and supporting collinearity, affine-span, and null-set
micro-lemmas.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

/-! ### PA18 pool-B W4 kernel (azim local control) — lane AN, wave W4 -/

/-- re/im of the horizontal coordinate. -/
private theorem pa18w4_zOf_re (f1 f2 w u0 : V3) :
    (zOf f1 f2 (w - u0)).re = (w - u0) ⬝ᵥ f1 := by
  rw [zOf, Complex.add_re]
  simp

private theorem pa18w4_zOf_im (f1 f2 w u0 : V3) :
    (zOf f1 f2 (w - u0)).im = (w - u0) ⬝ᵥ f2 := by
  rw [zOf, Complex.add_im]
  simp

/-- The azimuth is locally under uniform control off the axis: around any
point `z` off the stem line with azimuth in `(0, 2π)`, all nearby points stay
off-axis and keep their azimuth in the prescribed window `(A, B)`. -/
private theorem pa18w4_azim_loc (u0 u1 v z : V3) (h1 : ¬Collinear3 u0 u1 v)
    (hz : ¬Collinear3 u0 u1 z) (hθ0 : 0 < azim u0 u1 v z)
    (hθ1 : azim u0 u1 v z < 2 * Real.pi) (A B : ℝ)
    (hA : A < azim u0 u1 v z) (hB : azim u0 u1 v z < B) (hB2 : B ≤ 2 * Real.pi) :
    ∃ ε > 0, ∀ w, dist w z < ε → ¬Collinear3 u0 u1 w ∧
      A < azim u0 u1 v w ∧ azim u0 u1 v w < B := by
  set θ₀ := azim u0 u1 v z with hθ₀def
  have hwv : u1 ≠ u0 := fun he => h1 (collinear3_of_eq he)
  -- a right-handed orthonormal frame along the axis
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (u1 - u0) (sub_ne_zero.mpr hwv)
  have hax : (u1 - u0 : V3) = dist u1 u0 • f3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨hon1, hon2, hon3, hon12, hon13, hon23, -⟩ := id hon
  -- the global phase ψ, fixed by the reference pair (v, z)
  obtain ⟨ψ, ρ₁, ρz, hρ₁, hρz, hspec, hzz⟩ := azim_frame_spec h1 hz hon hax hwv
  -- every off-axis point shares the phase ψ, up to the phase period
  have key : ∀ w : V3, ¬Collinear3 u0 u1 w →
      zOf f1 f2 (w - u0)
        = (‖zOf f1 f2 (w - u0)‖ : ℝ) * Complex.exp (((ψ + azim u0 u1 v w : ℝ) : ℂ) * Complex.I) := by
    intro w hnc
    obtain ⟨ψ', t₁, tw, ht₁, htw, hw1, hww⟩ := azim_frame_spec h1 hnc hon hax hwv
    have hphase : Complex.exp (((ψ' : ℝ) : ℂ) * Complex.I)
        = Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) :=
      exp_pos_mul_eq ht₁ hρ₁ (hw1.symm.trans hspec)
    have htwn : ‖zOf f1 f2 (w - u0)‖ = tw := by
      rw [hww, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htw,
        exp_unit_norm, mul_one]
    calc zOf f1 f2 (w - u0)
        = ((tw : ℝ) : ℂ) * (Complex.exp (((ψ' : ℝ) : ℂ) * Complex.I)
          * Complex.exp (((azim u0 u1 v w : ℝ) : ℂ) * Complex.I)) := by
          rw [hww, exp_add_I]
      _ = ((tw : ℝ) : ℂ) * Complex.exp (((ψ + azim u0 u1 v w : ℝ) : ℂ) * Complex.I) := by
          rw [hphase, exp_add_I]
      _ = (‖zOf f1 f2 (w - u0)‖ : ℝ) * Complex.exp (((ψ + azim u0 u1 v w : ℝ) : ℂ) * Complex.I) := by
          rw [htwn]
  -- the two rotated real coordinates (the frame constants are folded in)
  set cR : ℝ := (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I)).re with hcRdef
  set cI : ℝ := (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I)).im with hcIdef
  have hcunit : cR * cR + cI * cI = 1 := by
    have h2 : Complex.normSq (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I))
        = ‖Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      rw [Complex.norm_def]
      exact (Real.sq_sqrt (Complex.normSq_nonneg _)).symm
    have h3 : (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I)).re
        * (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I)).re
        + (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I)).im
          * (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I)).im = 1 := by
      rw [← Complex.normSq_apply, h2, exp_unit_norm, one_pow]
    rw [hcRdef, hcIdef]
    exact h3
  set P : V3 → ℝ := fun w => (w - u0) ⬝ᵥ f1 * cR + (w - u0) ⬝ᵥ f2 * cI with hPdef
  set Q : V3 → ℝ := fun w => (w - u0) ⬝ᵥ f2 * cR - (w - u0) ⬝ᵥ f1 * cI with hQdef
  -- the rotated coordinate equality
  have hrot : ∀ w : V3, (P w : ℂ) + (Q w : ℂ) * Complex.I
      = zOf f1 f2 (w - u0)
        * conj (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I)) := by
    intro w
    have hre : ((P w : ℂ) + (Q w : ℂ) * Complex.I).re
        = (zOf f1 f2 (w - u0)
          * conj (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I))).re := by
      simp only [hPdef, hQdef, zOf, Complex.add_re, Complex.mul_re, Complex.add_im,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : ((P w : ℂ) + (Q w : ℂ) * Complex.I).im
        = (zOf f1 f2 (w - u0)
          * conj (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I))).im := by
      simp only [hPdef, hQdef, zOf, Complex.add_re, Complex.mul_re, Complex.add_im,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    exact Complex.ext hre him
  -- continuity of P, Q
  have hac : Continuous fun w : V3 => (w - u0) ⬝ᵥ f1 := by
    have h : Continuous fun w : V3 => inner ℝ (w - u0) f1 :=
      (continuous_id.sub continuous_const).inner continuous_const
    simpa only [inner_eq_dot] using h
  have hbc : Continuous fun w : V3 => (w - u0) ⬝ᵥ f2 := by
    have h : Continuous fun w : V3 => inner ℝ (w - u0) f2 :=
      (continuous_id.sub continuous_const).inner continuous_const
    simpa only [inner_eq_dot] using h
  have hPcont : Continuous P := by
    simp only [hPdef]
    exact (hac.mul continuous_const).add (hbc.mul continuous_const)
  have hQcont : Continuous Q := by
    simp only [hQdef]
    exact (hbc.mul continuous_const).sub (hac.mul continuous_const)
  -- at z the rotated coordinate is the positive real number ρz
  have hzzre : (zOf f1 f2 (z - u0)).re = (ρz : ℝ) * cR ∧
      (zOf f1 f2 (z - u0)).im = (ρz : ℝ) * cI := by
    rw [hzz, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      ← hcRdef, ← hcIdef]
    exact ⟨by ring, by ring⟩
  have hPz : P z = ρz := by
    simp only [hPdef]
    rw [(pa18w4_zOf_re f1 f2 z u0).symm, (pa18w4_zOf_im f1 f2 z u0).symm, hzzre.1, hzzre.2]
    linear_combination (ρz : ℝ) * hcunit
  have hQz : Q z = 0 := by
    simp only [hQdef]
    rw [(pa18w4_zOf_re f1 f2 z u0).symm, (pa18w4_zOf_im f1 f2 z u0).symm, hzzre.1, hzzre.2]
    ring
  -- the margin and the good neighbourhood
  set μ : ℝ :=
    min (θ₀ - A) (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1))) / 2 with hμdef
  have hμpos : 0 < μ := by
    rw [hμdef]
    refine div_pos (lt_min (by linarith) (lt_min (by linarith) (lt_min hθ0
      (lt_min (by linarith) (by norm_num))))) zero_lt_two
  have hμhalf : μ < Real.pi / 2 := by
    have h1 : μ ≤ 1 := by
      rw [hμdef, div_le_iff₀ (show (0:ℝ) < 2 from by norm_num)]
      have hminle : min (θ₀ - A) (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1)))
          ≤ 1 := by
        refine le_trans (min_le_right _ _) ?_
        refine le_trans (min_le_right _ _) ?_
        refine le_trans (min_le_right _ _) ?_
        exact min_le_right _ _
      linarith
    have h2 : (2 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_three
    linarith
  have hminA : min (θ₀ - A) (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1)))
      ≤ θ₀ - A := min_le_left _ _
  have hminB : min (θ₀ - A) (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1)))
      ≤ B - θ₀ := by
    refine le_trans (min_le_right (θ₀ - A)
      (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1)))) ?_
    exact min_le_left (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1))
  have hminC : min (θ₀ - A) (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1)))
      ≤ θ₀ := by
    refine le_trans (min_le_right (θ₀ - A)
      (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1)))) ?_
    refine le_trans (min_le_right (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1))) ?_
    refine le_trans (min_le_left θ₀ (min (2 * Real.pi - θ₀) 1)) ?_
    exact le_refl θ₀
  have hminD : min (θ₀ - A) (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1)))
      ≤ 2 * Real.pi - θ₀ := by
    refine le_trans (min_le_right (θ₀ - A)
      (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1)))) ?_
    refine le_trans (min_le_right (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1))) ?_
    refine le_trans (min_le_right θ₀ (min (2 * Real.pi - θ₀) 1)) ?_
    exact min_le_left (2 * Real.pi - θ₀) 1
  have hminE : min (θ₀ - A) (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1)))
      ≤ 1 := by
    refine le_trans (min_le_right (θ₀ - A)
      (min (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1)))) ?_
    refine le_trans (min_le_right (B - θ₀) (min θ₀ (min (2 * Real.pi - θ₀) 1))) ?_
    refine le_trans (min_le_right θ₀ (min (2 * Real.pi - θ₀) 1)) ?_
    exact min_le_right (2 * Real.pi - θ₀) 1
  have htanpos : 0 < Real.tan μ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) hμhalf
  have hmemN : P ⁻¹' (Set.Ioi (ρz / 2))
      ∩ (Q ⁻¹' (Set.Iio ((ρz / 2) * Real.tan μ))
        ∩ Q ⁻¹' (Set.Ioi (-(ρz / 2) * Real.tan μ))) ∈ (nhds z) := by
    have h1 : P ⁻¹' (Set.Ioi (ρz / 2)) ∈ (nhds z) := by
      refine hPcont.continuousAt.preimage_mem_nhds ?_
      rw [mem_nhds_iff]
      exact ⟨Set.Ioi (ρz / 2), subset_rfl, isOpen_Ioi, by
        rw [Set.mem_Ioi, hPz]; linarith⟩
    have h2 : Q ⁻¹' (Set.Iio ((ρz / 2) * Real.tan μ)) ∈ (nhds z) := by
      refine hQcont.continuousAt.preimage_mem_nhds ?_
      rw [mem_nhds_iff]
      exact ⟨Set.Iio ((ρz / 2) * Real.tan μ), subset_rfl, isOpen_Iio, by
        rw [Set.mem_Iio, hQz]; exact mul_pos (div_pos hρz (show (0:ℝ) < 2 from by norm_num)) htanpos⟩
    have h3 : Q ⁻¹' (Set.Ioi (-(ρz / 2) * Real.tan μ)) ∈ (nhds z) := by
      refine hQcont.continuousAt.preimage_mem_nhds ?_
      rw [mem_nhds_iff]
      exact ⟨Set.Ioi (-(ρz / 2) * Real.tan μ), subset_rfl, isOpen_Ioi, by
        rw [Set.mem_Ioi, hQz, neg_mul]
        exact neg_lt_zero.2 (mul_pos (div_pos hρz (show (0:ℝ) < 2 from by norm_num)) htanpos)⟩
    exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
  obtain ⟨ε, hε, hball⟩ := (Metric.eventually_nhds_iff_ball).mp hmemN
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨hPw, hQw1, hQw2⟩ : w ∈ (P ⁻¹' (Set.Ioi (ρz / 2))
      ∩ (Q ⁻¹' (Set.Iio ((ρz / 2) * Real.tan μ))
        ∩ Q ⁻¹' (Set.Ioi (-(ρz / 2) * Real.tan μ)))) :=
    hball w (Metric.mem_ball.mpr hw)
  rw [Set.mem_preimage, Set.mem_Ioi] at hPw
  rw [neg_mul] at hQw2
  rw [Set.mem_preimage, Set.mem_Iio] at hQw1
  rw [Set.mem_preimage, Set.mem_Ioi] at hQw2
  -- w is off the axis
  have hncw : ¬Collinear3 u0 u1 w := by
    intro hcol
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hwv).1 hcol
    have ha0 : (w - u0) ⬝ᵥ f1 = 0 := by
      have hstep1 : ((c : ℝ) • (u1 - u0) : V3) ⬝ᵥ f1 = c * ((u1 - u0 : V3) ⬝ᵥ f1) := by
        rw [← inner_eq_dot, ← inner_eq_dot, real_inner_smul_left]
      have hstep2 : ((dist u1 u0 : ℝ) • f3 : V3) ⬝ᵥ f1 = dist u1 u0 * (f3 ⬝ᵥ f1) := by
        rw [← inner_eq_dot, ← inner_eq_dot, real_inner_smul_left, inner_eq_dot]
      rw [hc, hstep1, hax, hstep2, dotProduct_comm, hon13]
      ring
    have hb0 : (w - u0) ⬝ᵥ f2 = 0 := by
      have hstep1 : ((c : ℝ) • (u1 - u0) : V3) ⬝ᵥ f2 = c * ((u1 - u0 : V3) ⬝ᵥ f2) := by
        rw [← inner_eq_dot, ← inner_eq_dot, real_inner_smul_left]
      have hstep2 : ((dist u1 u0 : ℝ) • f3 : V3) ⬝ᵥ f2 = dist u1 u0 * (f3 ⬝ᵥ f2) := by
        rw [← inner_eq_dot, ← inner_eq_dot, real_inner_smul_left, inner_eq_dot]
      rw [hc, hstep1, hax, hstep2, dotProduct_comm, hon23]
      ring
    simp only [hPdef] at hPw
    rw [ha0, hb0] at hPw
    linarith
  -- the recovered angle Θ
  have hPne : (0 : ℝ) < P w := lt_of_le_of_lt (by linarith [hρz]) hPw
  set Θ := Real.arctan (Q w / P w) with hΘdef
  have hΘbound : |Θ| < μ := by
    have hquot : |Q w / P w| < Real.tan μ := by
      rw [abs_div, abs_of_pos hPne]
      have h1q : |Q w| < (ρz / 2) * Real.tan μ := abs_lt.mpr ⟨hQw2, hQw1⟩
      have h3 : (ρz / 2) ≤ P w := le_of_lt (by linarith)
      calc |Q w| / P w < (ρz / 2) * Real.tan μ / P w :=
            div_lt_div_of_pos_right h1q hPne
        _ ≤ Real.tan μ := by
            rw [div_le_iff₀ hPne, mul_comm]
            exact mul_le_mul_of_nonneg_left h3 (le_of_lt htanpos)
    have hm : μ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, hμhalf⟩
    rw [hΘdef, abs_lt]
    constructor
    · rw [show (-μ : ℝ) = Real.arctan (-(Real.tan μ)) from by
        rw [Real.arctan_neg, Real.arctan_tan hm.1 hm.2]]
      exact Real.arctan_lt_arctan_iff.2 (by
        linarith [abs_lt.mp hquot |>.1, le_abs_self (Q w / P w)])
    · rw [show (μ : ℝ) = Real.arctan (Real.tan μ) from by
        rw [Real.arctan_tan hm.1 hm.2]]
      exact Real.arctan_lt_arctan_iff.2 (by
        linarith [abs_lt.mp hquot |>.2, le_abs_self (Q w / P w)])
  have hΘbounds : 0 < θ₀ + Θ ∧ θ₀ + Θ < 2 * Real.pi := by
    rw [hμdef] at hΘbound
    have h1 : μ ≤ (θ₀ - A) / 2 := by
      rw [hμdef, div_le_iff₀ (show (0:ℝ) < 2 from by norm_num)]
      linarith [show 2 * ((θ₀ - A) / 2) = (θ₀ - A) from by ring]
    have h2 : μ ≤ (B - θ₀) / 2 := by
      rw [hμdef, div_le_iff₀ (show (0:ℝ) < 2 from by norm_num)]
      linarith [show 2 * ((B - θ₀) / 2) = (B - θ₀) from by ring]
    have h3 : μ ≤ θ₀ / 2 := by
      rw [hμdef, div_le_iff₀ (show (0:ℝ) < 2 from by norm_num)]
      linarith [show 2 * (θ₀ / 2) = θ₀ from by ring]
    have h4 : μ ≤ (2 * Real.pi - θ₀) / 2 := by
      rw [hμdef, div_le_iff₀ (show (0:ℝ) < 2 from by norm_num)]
      linarith [show 2 * ((2 * Real.pi - θ₀) / 2) = 2 * Real.pi - θ₀ from by ring]
    rw [abs_lt] at hΘbound
    exact ⟨by linarith, by linarith⟩
  -- the unit-rotation identity for Θ
  have hden : (0 : ℝ) < 1 + (Q w / P w) ^ 2 := by positivity
  have hABne : Real.sqrt (1 + (Q w / P w) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hden).ne'
  have hroot : P w * Real.sqrt (1 + (Q w / P w) ^ 2)
      = Real.sqrt (P w ^ 2 + Q w ^ 2) := by
    rw [show Real.sqrt (P w ^ 2 + Q w ^ 2)
        = Real.sqrt ((1 + (Q w / P w) ^ 2) * P w ^ 2) from by
      rw [Real.sqrt_mul (le_of_lt hden)]
      congr 1
      field_simp
      rw [Real.sqrt_div (show (0:ℝ) ≤ P w ^ 2 + Q w ^ 2 from by positivity),
        Real.sqrt_sq (show (0:ℝ) ≤ P w from by positivity)]
      exact (div_mul_cancel₀ (a := Real.sqrt (P w ^ 2 + Q w ^ 2)) hPne.ne').symm,
      Real.sqrt_mul (le_of_lt hden),
      Real.sqrt_sq (show (0:ℝ) ≤ P w from by positivity),
      mul_comm]
  have hApos : (0:ℝ) < P w ^ 2 + Q w ^ 2 := by
    have h1 : (0:ℝ) < P w ^ 2 := by
      rw [pow_two]
      exact mul_pos hPne hPne
    linarith [sq_nonneg (Q w)]
  have hcostheta : (Real.sqrt (P w ^ 2 + Q w ^ 2) : ℝ) * Real.cos Θ = P w := by
    rw [hΘdef, Real.cos_arctan,
      ← mul_div_assoc (Real.sqrt (P w ^ 2 + Q w ^ 2)), mul_one,
      div_eq_iff hABne]
    first | exact hroot | exact hroot.symm
  have hsinform : Real.sin Θ = Real.tan Θ * Real.cos Θ := by
    have hcosne : Real.cos Θ ≠ 0 := by
      intro hcon
      exact absurd (Real.cos_arctan_pos (Q w / P w)) (by rw [hcon]; exact fun h => lt_irrefl 0 h)
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ (Real.sin Θ) hcosne]
  have hsintheta : (Real.sqrt (P w ^ 2 + Q w ^ 2) : ℝ) * Real.sin Θ = Q w := by
    rw [hsinform, hΘdef, Real.tan_arctan, Real.cos_arctan,
      show (Q w / P w) * (1 / Real.sqrt (1 + (Q w / P w) ^ 2))
        = Q w / (P w * Real.sqrt (1 + (Q w / P w) ^ 2)) from by field_simp,
      ← mul_div_assoc, hroot]
    field_simp [(Real.sqrt_pos.mpr hApos).ne']
  have hΘexp : (Real.sqrt (P w ^ 2 + Q w ^ 2) : ℝ) * Complex.exp ((Θ : ℝ) * Complex.I)
      = ((P w : ℂ) + (Q w : ℂ) * Complex.I) := by
    have hAne : Real.sqrt (P w ^ 2 + Q w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
    have h1 : Real.cos Θ = P w / Real.sqrt (P w ^ 2 + Q w ^ 2) := by
      rw [eq_div_iff (Real.sqrt_pos.mpr hApos).ne', mul_comm]
      exact hcostheta
    have h2 : Real.sin Θ = Q w / Real.sqrt (P w ^ 2 + Q w ^ 2) := by
      rw [eq_div_iff (Real.sqrt_pos.mpr hApos).ne', mul_comm]
      exact hsintheta
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h1, h2]
    push_cast [hAne]
    field_simp [hAne]

  -- combine everything: exp(i azim w) = exp(i (θ₀ + Θ))
  set N := Real.sqrt (P w ^ 2 + Q w ^ 2) with hNdef
  have hNpos : 0 < N := Real.sqrt_pos.mpr (by positivity)
  have hzOfne : zOf f1 f2 (w - u0) ≠ 0 := (zOf_ne_zero_iff hon hax hwv w).mpr hncw
  have hNzOf : (N : ℝ) = ‖zOf f1 f2 (w - u0)‖ := by
    have hid : P w ^ 2 + Q w ^ 2 = ((w - u0) ⬝ᵥ f1) ^ 2 + ((w - u0) ⬝ᵥ f2) ^ 2 := by
      simp only [hPdef, hQdef]
      linear_combination (norm := ring_nf)
        (((w - u0) ⬝ᵥ f1) ^ 2 + ((w - u0) ⬝ᵥ f2) ^ 2) * hcunit
    rw [hNdef, hid, Complex.norm_def, Complex.normSq_apply, pa18w4_zOf_re, pa18w4_zOf_im]
    congr 1
    ring
  have hNcn : ((N : ℝ) : ℂ) ≠ 0 := fun h => hNpos.ne' (Complex.ofReal_inj.mp h)
  have hcomb : Complex.exp (((ψ + azim u0 u1 v w : ℝ) : ℂ) * Complex.I)
      * conj (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I))
      = Complex.exp (((Θ : ℝ) : ℂ) * Complex.I) := by
    have h1 : ((P w : ℂ) + (Q w : ℂ) * Complex.I)
        = ((N : ℝ) : ℂ) * (Complex.exp (((ψ + azim u0 u1 v w : ℝ) : ℂ) * Complex.I)
          * conj (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I))) := by
      rw [hrot w, key w hncw, ← hNzOf, mul_assoc]
    exact mul_left_cancel₀ hNcn (h1.symm.trans hΘexp.symm)
  have hcore : Complex.exp (((azim u0 u1 v w : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((θ₀ + Θ : ℝ) : ℂ) * Complex.I) := by
    have hconjexp : conj (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I))
        = Complex.exp ((-((ψ + θ₀ : ℝ)) : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]
      congr 1
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, Complex.conj_I]
      ring
    have hstep1 : Complex.exp (((ψ + azim u0 u1 v w : ℝ) : ℂ) * Complex.I)
        * conj (Complex.exp (((ψ + θ₀ : ℝ) : ℂ) * Complex.I))
        = Complex.exp (((Θ : ℝ) : ℂ) * Complex.I) := hcomb
    rw [hconjexp, ← Complex.exp_add] at hstep1
    rw [show ((ψ + azim u0 u1 v w : ℝ) : ℂ) * Complex.I
        + ((-((ψ + θ₀ : ℝ)) : ℂ) * Complex.I)
        = (((azim u0 u1 v w - θ₀ : ℝ)) : ℂ) * Complex.I from by
      push_cast [mul_sub]
      ring] at hstep1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hstep1
    have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
    have hc2 : (((azim u0 u1 v w - θ₀ : ℝ)) : ℂ) * Complex.I
        = (((Θ + (n:ℝ) * (2 * Real.pi) : ℝ)) : ℂ) * Complex.I := by
      rw [hn]
      push_cast
      ring
    have hc3 : (azim u0 u1 v w - θ₀ : ℝ) = Θ + (n:ℝ) * (2 * Real.pi) := by
      rw [mul_comm (↑((azim u0 u1 v w - θ₀ : ℝ)) : ℂ) Complex.I,
        mul_comm (↑(((Θ + (n:ℝ) * (2 * Real.pi) : ℝ)) : ℂ)) Complex.I] at hc2
      have h3 := mul_left_cancel₀ (a := (Complex.I : ℂ)) (show (Complex.I : ℂ) ≠ 0 from Complex.I_ne_zero) hc2
      exact_mod_cast h3
    have haeq : azim u0 u1 v w = θ₀ + Θ := by
      rcases Int.lt_trichotomy n 0 with hnn | hnn | hnn
      · exfalso
        have h1k : (n:ℝ) * (2 * Real.pi) ≤ -2 * Real.pi := by
          have h1z : (n:ℝ) ≤ ↑((-1 : ℤ)) := by exact_mod_cast (Int.le_sub_one_of_lt hnn)
          have h2 : (n:ℝ) * (2 * Real.pi) ≤ ↑((-1 : ℤ)) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right h1z h2pi.le
          have h3c : (↑((-1 : ℤ)) : ℝ) * (2 * Real.pi) = -2 * Real.pi := by norm_num
          rwa [h3c] at h2
        linarith [hc3, h1k, hΘbounds.2, azim_nonneg u0 u1 v w]
      · -- n = 0
        have hn0 : (n:ℤ) = 0 := hnn
        rw [hn0] at hc3
        norm_num at hc3
        linarith
      · exfalso
        have h1k : (2:ℝ) * Real.pi ≤ (n:ℝ) * (2 * Real.pi) := by
          have h1z : (1:ℝ) ≤ ↑n := by exact_mod_cast (by linarith [hnn] : (1 : ℤ) ≤ n)
          have h2 : (1:ℝ) * (2 * Real.pi) ≤ ↑n * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right h1z h2pi.le
          linarith
        linarith [hc3, h1k, hΘbounds.1, azim_lt_two_pi u0 u1 v w]
    rw [haeq]

  refine ⟨hncw, ?_, ?_⟩
  · have := angle_eq_of_exp_eq (azim_nonneg u0 u1 v w) (azim_lt_two_pi u0 u1 v w)
      hΘbounds.1.le hΘbounds.2 hcore
    rw [this]
    rw [hμdef] at hΘbound
    have h1 : μ ≤ (θ₀ - A) / 2 := by
      rw [div_le_iff₀ (show (0:ℝ) < 2 from by norm_num)]
      linarith [hminA, show 2 * ((θ₀ - A) / 2) = (θ₀ - A) from by ring]
    rw [abs_lt] at hΘbound
    linarith
  · have := angle_eq_of_exp_eq (azim_nonneg u0 u1 v w) (azim_lt_two_pi u0 u1 v w)
      hΘbounds.1.le hΘbounds.2 hcore
    rw [this]
    rw [hμdef] at hΘbound
    have h2 : μ ≤ (B - θ₀) / 2 := by
      rw [div_le_iff₀ (show (0:ℝ) < 2 from by norm_num)]
      linarith [hminB, show 2 * ((B - θ₀) / 2) = (B - θ₀) from by ring]
    have h4 : μ ≤ (2 * Real.pi - θ₀) / 2 := by
      rw [div_le_iff₀ (show (0:ℝ) < 2 from by norm_num)]
      linarith [hminD, show 2 * ((2 * Real.pi - θ₀) / 2) = 2 * Real.pi - θ₀ from by ring]
    rw [abs_lt] at hΘbound
    linarith

/-- The open wedge is open. -/
private theorem pa18w4_isOpen_wedge (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1)
    (h2 : ¬Collinear3 u0 u1 v2) : IsOpen (wedge u0 u1 v1 v2) := by
  refine Metric.isOpen_iff.2 fun w hw => ?_
  rw [wedge, Set.mem_setOf_eq] at hw
  obtain ⟨ε, hε, hball⟩ := pa18w4_azim_loc u0 u1 v1 w h1 hw.1 hw.2.1
    (azim_lt_two_pi u0 u1 v1 w) 0 (azim u0 u1 v1 v2) hw.2.1 hw.2.2
    (azim_lt_two_pi u0 u1 v1 v2).le
  refine ⟨ε, hε, fun m hm => ?_⟩
  rw [Metric.mem_ball] at hm
  exact hball m hm

/-- The complement of the closed wedge is open. -/
private theorem pa18w4_isOpen_compl_wedgeGe (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1)
    (h2 : ¬Collinear3 u0 u1 v2) : IsOpen ((Set.univ : Set V3) \ wedgeGe u0 u1 v1 v2) := by
  refine Metric.isOpen_iff.2 fun w hw => ?_
  rw [Set.mem_diff] at hw
  simp only [Set.mem_univ, true_and] at hw
  rw [wedgeGe, Set.mem_setOf_eq] at hw
  by_cases h : azim u0 u1 v1 w ≤ azim u0 u1 v1 v2
  · exact absurd ⟨azim_nonneg u0 u1 v1 w, h⟩ hw
  push_neg at h
  have hgt : azim u0 u1 v1 v2 < azim u0 u1 v1 w := h
  have hnc : ¬Collinear3 u0 u1 w := by
    intro hcol
    rw [show azim u0 u1 v1 w = 0 from by rw [azim, if_pos (Or.inr hcol)]] at hgt
    exact absurd hgt (not_lt.mpr (azim_nonneg u0 u1 v1 v2))
  obtain ⟨ε, hε, hball⟩ := pa18w4_azim_loc u0 u1 v1 w h1 hnc
    (by linarith [azim_nonneg u0 u1 v1 v2, hgt]) (azim_lt_two_pi u0 u1 v1 w)
    (azim u0 u1 v1 v2) (2 * Real.pi) hgt (azim_lt_two_pi u0 u1 v1 w) le_rfl
  refine ⟨ε, hε, fun m hm => ?_⟩
  rw [Metric.mem_ball] at hm
  obtain ⟨hcol, hgtm, hlt⟩ := hball m hm
  rw [Set.mem_diff]
  simp only [Set.mem_univ, true_and]
  rw [wedgeGe, Set.mem_setOf_eq]
  exact fun hcon => absurd hgtm (not_lt.mpr hcon.2)

private theorem pa18w4_affsign_mem_affSpan {s t : Set V3} {sgn : ℝ → Prop} {v : V3}
    (hv : Affsign sgn s t v) : v ∈ (affineSpan ℝ (s ∪ t) : Set V3) := by
  obtain ⟨f, hfin, hvec, -, hone⟩ := hv
  by_cases hF : hfin.toFinset = ∅
  · rw [hF, Finset.sum_empty] at hone
    norm_num at hone
  · obtain ⟨w₀, hw₀F⟩ := Finset.nonempty_iff_ne_empty.2 hF
    have hw₀S : w₀ ∈ (s ∪ t : Set V3) := (Set.Finite.mem_toFinset hfin).1 hw₀F
    -- rewrite the combination as an affine telescoping sum around `w₀`
    have key : v - w₀ = ∑ w ∈ hfin.toFinset, f w • (w - w₀) := by
      have h1 : (∑ w ∈ hfin.toFinset, f w • (w - w₀) : V3)
          = (∑ w ∈ hfin.toFinset, f w • w) - (∑ w ∈ hfin.toFinset, f w) • w₀ := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by rw [smul_sub]
      rw [h1, hvec, hone, one_smul]
    have hd : (v - w₀ : V3) ∈ vectorSpan ℝ (s ∪ t : Set V3) := by
      rw [vectorSpan_def, key]
      refine Submodule.sum_mem _ fun w hw => ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_vsub.2
        ⟨w, (Set.Finite.mem_toFinset hfin).1 hw, w₀, hw₀S, rfl⟩))
    have hvv : v = (v -ᵥ w₀) +ᵥ w₀ := by rw [vsub_vadd]
    rw [SetLike.mem_coe, hvv,
      AffineSubspace.vadd_mem_iff_mem_direction (v -ᵥ w₀)
        (subset_affineSpan ℝ (s ∪ t : Set V3) hw₀S),
      direction_affineSpan]
    exact hd

/-- HOL `AFF_GT_SUBSET_AFFINE_HULL` (Collect_geom). -/
private theorem pa18w4_AFF_GT_SUBSET_AFFINE_HULL (s t : Set V3) :
    affGt s t ⊆ (affineSpan ℝ (s ∪ t) : Set V3) := by
  intro v hv
  have hv' : Affsign (fun w => 0 < w) s t v := Set.mem_setOf_eq.mp hv
  exact pa18w4_affsign_mem_affSpan hv'

/-- A collinear third point sits on the two-point affine span (W4-local copy
of the W1 micro kit's `pa18_collinear3_affSpan2`, which sits below the
`BDXKHTW` consumption point). -/
private theorem pa18w4_collinear3_affSpan2 {u0 u1 x : V3} (h01 : u0 ≠ u1)
    (hcol : Collinear3 u0 u1 x) : x ∈ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) := by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm h01)).1 hcol
  refine (mem_affineSpan_pair_iff_exists_lineMap_eq (p := x) (p₁ := u0)
    (p₂ := u1)).2 ⟨c, ?_⟩
  show AffineMap.lineMap u0 u1 c = x
  rw [AffineMap.lineMap_apply]
  simp only [vsub_eq_sub]
  rw [← hc, vadd_eq_add]
  abel

/-- The upgrade from the closed to the strict half-plane off the axis line
(the `IN_AFF_GE_INTERPRET_TO_AFF_GT_AND_AFF` content). -/
private theorem pa18w4_affGe_affGt {u0 u1 v x : V3} (hv : ¬Collinear3 u0 u1 v)
    (hx : x ∈ affGe ({u0, u1} : Set V3) ({v} : Set V3))
    (hline : x ∉ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3)) :
    x ∈ affGt ({u0, u1} : Set V3) ({v} : Set V3) := by
  obtain ⟨f, hfin, hvec, hsgn, hone⟩ := hx
  have h01 : u0 ≠ u1 := ne₁₂_of_not_collinear hv
  have h0v : u0 ≠ v := ne₁₃_of_not_collinear hv
  have h1v : u1 ≠ v := ne₂₃_of_not_collinear hv
  by_cases hfv : f v = 0
  · exfalso
    apply hline
    have hF := pa18_toFinset3 h01 h0v h1v hfin
    have hsum' := hone
    rw [hF, Finset.sum_insert (by
      intro hcon
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcon
      rcases hcon with h | h
      · exact h01 h
      · exact h0v h), Finset.sum_insert (by
        intro hcon
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcon
        exact h1v hcon), Finset.sum_singleton] at hsum' hvec
    rw [hfv, zero_smul, add_zero] at hvec
    have h1 : f u0 + f u1 = 1 := by linarith [hsum', hfv]
    have h1a : f u0 = 1 - f u1 := by linarith [h1]
    have h1' : f u0 • u0 = u0 - f u1 • u0 := by
      rw [h1a, sub_smul, one_smul]
    have hx2 : x = u0 + f u1 • (u1 - u0) := by
      rw [hvec, h1', smul_sub]
      module
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨f u1, ?_⟩
    rw [AffineMap.lineMap_apply_module, hx2]
    module
  · refine ⟨f, hfin, hvec, fun z hz => ?_, hone⟩
    rw [Set.mem_singleton_iff.1 hz]
    exact lt_of_le_of_ne (hsgn v (Set.mem_singleton v)) (Ne.symm hfv)

/-- The CFFONNL dichotomy step: a non-cc-cell `X` touching the strict
half-plane equals the cc-cell over the swapped stem orientation. -/
private theorem pa18w4_swap_via_CFFONNL {V : Set V3} {X : Set V3} {u0 u1 v : V3}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V [u0, u1, v])
    (hX : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (x : V3) (hxX : x ∈ X) (hxaffGt : x ∈ affGt ({u0, u1} : Set V3) ({v} : Set V3))
    (hne : X ≠ ccCell V [u0, u1, v]) :
    X = ccCell V [u1, u0, v] := by
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, v]) hp hs hl'
  have hA : X ∩ ccA0 [u0, u1, v] ≠ ∅ := by
    rw [← Set.nonempty_iff_ne_empty]
    refine ⟨x, hxX, ?_⟩
    show x ∈ ccA0 [u0, u1, v]
    simp only [ccA0, List.getElem!_cons_zero, List.getElem!_cons_succ]
    exact hxaffGt
  have hE : {(ccUh V [u0, u1, v]).getD 0 0, (ccUh V [u0, u1, v]).getD 1 0} ∈ edgeX V X := by
    rw [e0, e1, pa18_getD3_0, pa18_getD3_1]
    exact he
  have hcc := CFFONNL (V := V) (ul := [u0, u1, v]) hp hs hl' hX hE hA hne
  rw [e1, e0, e2, pa18_getD3_1, pa18_getD3_0, pa18_getD3_2] at hcc
  exact hcc

/-- HOL `BDXKHTW` (leaf_cell.hl:3984-4166). -/
theorem BDXKHTW {V : Set V3} {X : Set V3} {u0 u1 v1 v2 : V3}
    (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2])
    (hX : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (haz : azim u0 u1 v1 v2 ≠ 0)
    (hy : ∃ y, y ∈ X ∩ wedge u0 u1 v1 v2) :
    X ⊆ wedgeGe u0 u1 v1 v2 := by
  intro x₀ hx₀
  by_contra hx₀out
  -- PREP quadruple
  obtain ⟨hconv, h01, hn1, hn2, p, q, hpw, hqX, hcopq, hpC, hqC⟩ :=
    BDXKHTW_PREP_LEMMA hs hp hl1 hl2 hX he haz hy ⟨x₀, hx₀, hx₀out⟩
  -- open sets and disjointness for the segment-crossing
  have hopenW : IsOpen (wedge u0 u1 v1 v2) := pa18w4_isOpen_wedge u0 u1 v1 v2 hn1 hn2
  have hopenO : IsOpen ((Set.univ : Set V3) \ wedgeGe u0 u1 v1 v2) :=
    pa18w4_isOpen_compl_wedgeGe u0 u1 v1 v2 hn1 hn2
  have hdisj : (wedge u0 u1 v1 v2) ∩ ((Set.univ : Set V3) \ wedgeGe u0 u1 v1 v2) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    rw [Set.mem_inter_iff, Set.mem_diff] at ht
    obtain ⟨ht1, -, ht2⟩ := ht
    exact absurd (WEDGE_SUBSET_WEDGE_GE u0 u1 v1 v2 ht1) ht2
  -- the crossing point on the stem-azimuth boundary
  obtain ⟨x, hxseg, hxW, hxO⟩ := CONNECTED_SEGMENT_NOT_COVERED hopenW hopenO hpw.2
    ⟨Set.mem_univ q, hqX.2⟩ hdisj
  have hxWG : x ∈ wedgeGe u0 u1 v1 v2 := by
    by_contra hcon
    refine hxO ⟨Set.mem_univ x, hcon⟩
  -- one of the two bounding half-planes
  obtain ⟨v, hncv, hleafv, hxC, hpC', hqC'⟩ :
      ∃ v : V3, ¬Collinear3 u0 u1 v ∧ leaf V [u0, u1, v] ∧
        x ∈ affGe ({u0, u1} : Set V3) ({v} : Set V3) ∧
        p ∉ affGe ({u0, u1} : Set V3) ({v} : Set V3) ∧
        q ∉ affGe ({u0, u1} : Set V3) ({v} : Set V3) := by
    have hww : wedgeGe u0 u1 v1 v2 ⊆ wedge u0 u1 v1 v2
        ∪ affGe ({u0, u1} : Set V3) ({v1} : Set V3)
        ∪ affGe ({u0, u1} : Set V3) ({v2} : Set V3) :=
      WEDGE_WEDGE_GE u0 u1 v1 v2 hn1 hn2
    have hmemw : x ∈ wedge u0 u1 v1 v2
        ∪ affGe ({u0, u1} : Set V3) ({v1} : Set V3)
        ∪ affGe ({u0, u1} : Set V3) ({v2} : Set V3) :=
      (WEDGE_WEDGE_GE u0 u1 v1 v2 hn1 hn2) hxWG
    rw [Set.mem_union] at hmemw
    rcases hmemw with h | h
    · rw [Set.mem_union] at h
      rcases h with h | h
      · exact absurd h hxW
      · exact ⟨v1, hn1, hl1, h, fun hp => hpC (Set.mem_union_left _ hp),
          fun hq => hqC (Set.mem_union_left _ hq)⟩
    · exact ⟨v2, hn2, hl2, h, fun hp => hpC (Set.mem_union_right _ hp),
        fun hq => hqC (Set.mem_union_right _ hq)⟩
  -- x is a genuine interior segment point
  have hxX : x ∈ X := hconv.segment_subset hpw.1 hqX.1 hxseg
  have hxp : x ≠ p := fun heq => hpC' (heq ▸ hxC)
  have hxq : x ≠ q := fun heq => hqC' (heq ▸ hxC)
  obtain ⟨c, d, hc0, hd0, hcd, hxdef⟩ := hxseg
  have hcp : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hxdef
    have hd1 : d = 1 := by linarith
    rw [hd1, one_smul] at hxdef
    exact hxq hxdef.symm
  have hdp : d ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hxdef
    have hc1 : c = 1 := by linarith
    rw [hc1, one_smul] at hxdef
    exact hxp hxdef.symm
  have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcp)
  have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdp)
  -- x sits off the stem line, hence in the strict half-plane
  have hxspanpq : x ∈ (affineSpan ℝ ({p, q} : Set V3) : Set V3) :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨d, by
      rw [AffineMap.lineMap_apply_module, show (1 - d : ℝ) = c from by linarith]
      rw [← hxdef]⟩
  have hxnotline : x ∉ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) := by
    intro hcon
    exact hcopq (AFF_INTER_IMP_COPLANAR p q u0 u1
      (Set.nonempty_iff_ne_empty.mp
        (Set.nonempty_of_mem (Set.mem_inter hxspanpq hcon))))
  have hxaffGt : x ∈ affGt ({u0, u1} : Set V3) ({v} : Set V3) :=
    pa18w4_affGe_affGt hncv hxC hxnotline
  -- the CFFONNL dichotomy over the two orientations
  -- the CFFONNL dichotomy over the two stem orientations; each branch runs the
  -- signed-volume (chi) argument on its cc-list
  have hsetu01v : ({u0, u1, v} : Set V3) = ({u1, u0, v} : Set V3) := by
    ext t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hmemu0 : u0 ∈ (affineSpan ℝ ({u1, u0, v} : Set V3) : Set V3) :=
    mem_affineSpan ℝ (Set.mem_insert_of_mem u1 (Set.mem_insert u0 (Set.singleton v)))
  have hmemu1 : u1 ∈ (affineSpan ℝ ({u1, u0, v} : Set V3) : Set V3) :=
    mem_affineSpan ℝ (Set.mem_insert u1 (Set.insert u0 (Set.singleton v)))
  have hmemv : v ∈ (affineSpan ℝ ({u1, u0, v} : Set V3) : Set V3) :=
    mem_affineSpan ℝ (by simp)
  have ha0 : u0 ∈ (affineSpan ℝ ({u0, u1, v} : Set V3) : Set V3) :=
    mem_affineSpan ℝ (by simp)
  have ha1 : u1 ∈ (affineSpan ℝ ({u0, u1, v} : Set V3) : Set V3) :=
    mem_affineSpan ℝ (by simp)
  by_cases hXYc : X = ccCell V [u0, u1, v]
  · -- orientation [u0, u1, v]
    have hχp : 0 ≤ chiMsb [u0, u1, v] p := CELL_NN hp hs hleafv (by rw [← hXYc]; exact hpw.1)
    have hχq : 0 ≤ chiMsb [u0, u1, v] q := CELL_NN hp hs hleafv (by rw [← hXYc]; exact hqX.1)
    have hχx : chiMsb [u0, u1, v] (c • p + d • q) = 0 := by
      refine AFFINE_IMP_CHI_MSB_0 [u0, u1, v] (c • p + d • q) (by simp) ?_
      have hsub := pa18w4_AFF_GT_SUBSET_AFFINE_HULL ({u0, u1} : Set V3) ({v} : Set V3)
      have hseteq : ({u0, u1} ∪ {v} : Set V3) = ({u0, u1, v} : Set V3) := by
        ext t
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hseteq] at hsub
      rw [pa18_set3, hxdef]
      exact hsub hxaffGt
    rw [CHI_MSB_ADDITIVE [u0, u1, v] p q c d hcd] at hχx
    obtain ⟨hχp0, hχq0⟩ := ADD_NN_ZERO c d _ _ hcpos hdpos hχp hχq hχx
    have hdimv : affDim ({u0, u1, v} : Set V3) = 2 := NOT_COLLINEAR_AFF_DIM2 u0 u1 v hncv
    have hpspan : p ∈ (affineSpan ℝ ({u0, u1, v} : Set V3) : Set V3) := by
      have hc := (CHI_MSB_COPLANAR u0 u1 v p).2 hχp0
      have heq : ({u0, u1, v, p} : Set V3) = insert p ({u0, u1, v} : Set V3) := by
        ext t; simp only [Set.mem_insert_iff]; tauto
      rw [heq] at hc
      exact COPLANAR_INSERT p hdimv hc
    have hqspan : q ∈ (affineSpan ℝ ({u0, u1, v} : Set V3) : Set V3) := by
      have hc := (CHI_MSB_COPLANAR u0 u1 v q).2 hχq0
      have heq : ({u0, u1, v, q} : Set V3) = insert q ({u0, u1, v} : Set V3) := by
        ext t; simp only [Set.mem_insert_iff]; tauto
      rw [heq] at hc
      exact COPLANAR_INSERT q hdimv hc
    exact hcopq ⟨u0, u1, v, by
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with heq | heq | heq | heq
      · rw [heq]
        exact hpspan
      · rw [heq]
        exact hqspan
      · rw [heq]
        exact ha0
      · rw [heq]
        exact ha1⟩
  · -- orientation [u1, u0, v]: CFFONNL at the original order produces the swap
    have hsw := pa18w4_swap_via_CFFONNL hp hs hleafv hX he x hxX hxaffGt hXYc
    have hleafsw : leaf V [u1, u0, v] := (ZASUVOR hp hs hleafv).1
    have hncsw : ¬Collinear3 u1 u0 v := by
      intro hcol
      apply hncv
      show Collinear ℝ ({u0, u1, v} : Set V3)
      rw [hsetu01v]
      exact hcol
    have hχp : 0 ≤ chiMsb [u1, u0, v] p := CELL_NN hp hs hleafsw (by rw [← hsw]; exact hpw.1)
    have hχq : 0 ≤ chiMsb [u1, u0, v] q := CELL_NN hp hs hleafsw (by rw [← hsw]; exact hqX.1)
    have hχx : chiMsb [u1, u0, v] (c • p + d • q) = 0 := by
      refine AFFINE_IMP_CHI_MSB_0 [u1, u0, v] (c • p + d • q) (by simp) ?_
      have hsub := pa18w4_AFF_GT_SUBSET_AFFINE_HULL ({u0, u1} : Set V3) ({v} : Set V3)
      have hseteq : ({u0, u1} ∪ {v} : Set V3) = ({u1, u0, v} : Set V3) := by
        ext t
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hseteq] at hsub
      rw [pa18_set3, hxdef]
      exact hsub hxaffGt
    rw [CHI_MSB_ADDITIVE [u1, u0, v] p q c d hcd] at hχx
    obtain ⟨hχp0, hχq0⟩ := ADD_NN_ZERO c d _ _ hcpos hdpos hχp hχq hχx
    have hdimsw : affDim ({u1, u0, v} : Set V3) = 2 := NOT_COLLINEAR_AFF_DIM2 u1 u0 v hncsw
    have hpspan : p ∈ (affineSpan ℝ ({u1, u0, v} : Set V3) : Set V3) := by
      have hc := (CHI_MSB_COPLANAR u1 u0 v p).2 hχp0
      have heq : ({u1, u0, v, p} : Set V3) = insert p ({u1, u0, v} : Set V3) := by
        ext t; simp only [Set.mem_insert_iff]; tauto
      rw [heq] at hc
      exact COPLANAR_INSERT p hdimsw hc
    have hqspan : q ∈ (affineSpan ℝ ({u1, u0, v} : Set V3) : Set V3) := by
      have hc := (CHI_MSB_COPLANAR u1 u0 v q).2 hχq0
      have heq : ({u1, u0, v, q} : Set V3) = insert q ({u1, u0, v} : Set V3) := by
        ext t; simp only [Set.mem_insert_iff]; tauto
      rw [heq] at hc
      exact COPLANAR_INSERT q hdimsw hc
    exact hcopq ⟨u1, u0, v, fun t ht => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with heq | heq | heq | heq
      · rw [heq]
        exact hpspan
      · rw [heq]
        exact hqspan
      · rw [heq]
        exact hmemu0
      · rw [heq]
        exact hmemu1⟩

/-- HOL `AZIM_POS_IMP_SUM_2PI_ALT` (leaf_cell.hl:4167-?), from the Geom
complement formula `azim_compl` (`azim z w w2 w1 = 2π - azim z w w1 w2` off
the degenerate zero). -/
theorem AZIM_POS_IMP_SUM_2PI_ALT (a b c d : V3) (h : 0 < azim a b c d) :
    azim a b c d + azim a b d c = 2 * Real.pi := by
  have hnc : ¬(Collinear3 a b c ∨ Collinear3 a b d) := by
    intro hc
    rw [azim, if_pos hc] at h
    norm_num at h
  have hnc1 : ¬ Collinear3 a b c := fun hc => hnc (Or.inl hc)
  have hnc2 : ¬ Collinear3 a b d := fun hc => hnc (Or.inr hc)
  rw [azim_compl hnc1 hnc2, if_neg (ne_of_gt h)]
  ring

/-- HOL `WEDGE_GE_COMPLEMENT` (leaf_cell.hl:4167-4201). -/
theorem WEDGE_GE_COMPLEMENT (u0 u1 v1 v2 : V3) (h : azim u0 u1 v1 v2 ≠ 0) :
    (Set.univ : Set V3) \ wedgeGe u0 u1 v1 v2 = wedge u0 u1 v2 v1 := by
  -- AZIM_DEGENERATE contrapositive + stem nondegeneracy
  have hncpair : ¬Collinear3 u0 u1 v1 ∧ ¬Collinear3 u0 u1 v2 := by
    by_cases hc : Collinear3 u0 u1 v1 ∨ Collinear3 u0 u1 v2
    · exfalso
      rw [azim, if_pos hc] at h
      exact h rfl
    · exact ⟨fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr h2)⟩
  have hnc1 := hncpair.1
  have hnc2 := hncpair.2
  have hu01 : u1 ≠ u0 := fun hcon => hncpair.1 (by
    show Collinear ℝ ({u0, u1, v1} : Set V3)
    have hset : ({u0, u1, v1} : Set V3) = ({u0, v1} : Set V3) := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← hcon]
      tauto
    rw [hset]
    exact collinear_pair ℝ u0 v1)
  have hpos : 0 < azim u0 u1 v1 v2 :=
    lt_of_le_of_ne (azim_nonneg u0 u1 v1 v2) (Ne.symm h)
  have hsum := AZIM_POS_IMP_SUM_2PI_ALT u0 u1 v1 v2 hpos
  ext x
  simp only [Set.mem_diff, Set.mem_univ, true_and, wedgeGe, Set.mem_setOf_eq,
    wedge, Set.mem_setOf_eq]
  by_cases hcolx : Collinear3 u0 u1 x
  · -- degenerate point: inside the closed wedge, outside the open one
    have hx0 : azim u0 u1 v1 x = 0 := by
      rw [azim, if_pos (Or.inr hcolx : Collinear3 u0 u1 v1 ∨ Collinear3 u0 u1 x)]
    have hmem : x ∈ wedgeGe u0 u1 v1 v2 := by
      rw [wedgeGe, Set.mem_setOf_eq]
      exact ⟨by rw [hx0], by rw [hx0]; exact azim_nonneg u0 u1 v1 v2⟩
    exact ⟨fun hcon => absurd hmem hcon, fun hcon _ => absurd hcolx hcon.1⟩
  · -- genuine point: the two azimuths split the 2π range around `az u1 v2`
    have hncx : ¬Collinear3 u0 u1 x := hcolx
    constructor
    · -- out of the closed wedge ⟹ az u1 v2 < az u1 v1 x ⟹ open wedge v2 v1
      intro hcon
      have hnb : ¬(azim u0 u1 v1 x ≤ azim u0 u1 v1 v2) := fun hb =>
        hcon ⟨azim_nonneg u0 u1 v1 x, hb⟩
      have hgt : azim u0 u1 v1 v2 < azim u0 u1 v1 x :=
        (le_or_gt (azim u0 u1 v1 x) (azim u0 u1 v1 v2)).resolve_left hnb
      have hlt : azim u0 u1 v1 x < 2 * Real.pi := azim_lt_two_pi u0 u1 v1 x
      have hsplit := sum4_azim_fan hu01 hnc1 hnc2 hncx (le_of_lt hgt)
      refine ⟨hncx, ?_, ?_⟩
      · linarith
      · linarith
    · -- open wedge v2 v1 ⟹ az u1 v1 x = az u1 v2 + az u1 v2 x ≥ az u1 v2
      intro hcon
      obtain ⟨-, h3, h4⟩ := hcon
      have hv2v1pos : 0 < azim u0 u1 v2 v1 := by linarith
      have hsum2 := AZIM_POS_IMP_SUM_2PI_ALT u0 u1 v2 v1 hv2v1pos
      have hsplit := sum4_azim_fan hu01 hnc2 hncx hnc1 (le_of_lt h4)
      have hxv1 : 0 < azim u0 u1 x v1 := by linarith
      have hsum3 := AZIM_POS_IMP_SUM_2PI_ALT u0 u1 x v1 hxv1
      refine fun hmemb => absurd hmemb.2 (by linarith)

/-- HOL `WEDGE_COMPLEMENT` (leaf_cell.hl:4202-4215). -/
theorem WEDGE_COMPLEMENT (u0 u1 v1 v2 : V3) (h : azim u0 u1 v1 v2 ≠ 0) :
    (Set.univ : Set V3) \ wedge u0 u1 v1 v2 = wedgeGe u0 u1 v2 v1 := by
  -- AZIM_EQ_0_SYM2: the swapped azimuth is nonzero as well
  have hncpair : ¬Collinear3 u0 u1 v1 ∧ ¬Collinear3 u0 u1 v2 := by
    by_cases hc : Collinear3 u0 u1 v1 ∨ Collinear3 u0 u1 v2
    · exfalso
      rw [azim, if_pos hc] at h
      exact h rfl
    · exact ⟨fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr h2)⟩
  obtain ⟨hnc1, hnc2⟩ := hncpair
  have h' : azim u0 u1 v2 v1 ≠ 0 := by
    intro h0
    have hsum := azim_compl hnc2 hnc1
    rw [if_pos h0] at hsum
    exact h (by linarith)
  have hWGC := WEDGE_GE_COMPLEMENT u0 u1 v2 v1 h'
  ext x
  have key : x ∈ wedgeGe u0 u1 v2 v1 ↔ x ∉ wedge u0 u1 v1 v2 := by
    constructor
    · intro hx hw
      rw [hWGC.symm] at hw
      exact hw.2 hx
    · intro hx
      by_contra hcon
      have hx' : x ∈ (Set.univ : Set V3) \ wedgeGe u0 u1 v2 v1 :=
        ⟨Set.mem_univ x, hcon⟩
      rw [hWGC] at hx'
      exact hx hx'
  constructor
  · intro hx
    exact key.mpr hx.2
  · intro hx
    exact ⟨Set.mem_univ x, fun hw => key.mp hx hw⟩

/-- HOL `EWYBJUA` (leaf_cell.hl:4216-4306): two cells sharing a leaf stem lie
on azimuthal sides of the stem. -/
theorem EWYBJUA {V : Set V3} {X : Set V3} {u0 u1 v1 v2 : V3}
    (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2])
    (hX : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (haz : azim u0 u1 v1 v2 ≠ 0) :
    X ⊆ wedgeGe u0 u1 v1 v2 ∨ X ⊆ wedgeGe u0 u1 v2 v1 := by
  by_cases hsub : X ⊆ wedgeGe u0 u1 v2 v1
  · exact Or.inr hsub
  · rw [Set.not_subset] at hsub
    obtain ⟨z, hzX, hz⟩ := hsub
    have hncpair : ¬Collinear3 u0 u1 v1 ∧ ¬Collinear3 u0 u1 v2 := by
      by_cases hc : Collinear3 u0 u1 v1 ∨ Collinear3 u0 u1 v2
      · exfalso
        rw [azim, if_pos hc] at haz
        exact haz rfl
      · exact ⟨fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr h2)⟩
    have h' : azim u0 u1 v2 v1 ≠ 0 := by
      intro h0
      have hsum := azim_compl hncpair.2 hncpair.1
      rw [if_pos h0] at hsum
      exact haz hsum
    have hzw : z ∈ wedge u0 u1 v1 v2 := by
      have hz' : z ∈ (Set.univ : Set V3) \ wedgeGe u0 u1 v2 v1 :=
        ⟨Set.mem_univ z, hz⟩
      rw [WEDGE_GE_COMPLEMENT u0 u1 v2 v1 h'] at hz'
      exact hz'
    exact Or.inl (BDXKHTW hs hp hl1 hl2 hX he haz ⟨z, Set.mem_inter hzX hzw⟩)


/-! ## Pool B W1 micro kit (leaf_cell.hl support lemmas for BDXKHTW / PREP)

The named micro pieces of WAVES.md §W1: `NOT_COLLINEAR_IMP_2_UNEQUAL`,
`Fan.th3a` content, `COLLINEAR_3_IN_AFFINE_HULL` (both directions),
`AFF_GT_SUBSET_AFFINE_HULL`, `AFFINE_HULL_SUBSET_AFF_GE` (stem-pair form),
`Collect_geom.IN_AFF_GE_INTERPRET_TO_AFF_GT_AND_AFF` ingredients,
`Conforming.NEGLIGIBLE_AFF_GE_2_1` (local, hypothesis-free since Lean's
`Coplanar` is the three-witness form) and the `NULLSET_RULES` union /
`NEGLIGIBLE_SUBSET` measure glue. -/

/-- The direction of a two-point affine span sits in the span of the one
difference vector. -/
private theorem pa18_vectorSpan_pair_le (p q : V3) :
    vectorSpan ℝ ({p, q} : Set V3) ≤ Submodule.span ℝ ({q - p} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert p ({q} : Set V3)),
    Submodule.span_le]
  rintro z ⟨u, hu, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with hu | hu
  · rw [hu]
    show (p -ᵥ p : V3) ∈ Submodule.span ℝ ({q - p} : Set V3)
    rw [vsub_self]
    exact Submodule.zero_mem _
  · rw [hu]
    show (q -ᵥ p : V3) ∈ Submodule.span ℝ ({q - p} : Set V3)
    rw [vsub_eq_sub]
    exact Submodule.subset_span (Set.mem_singleton _)

/-- HOL `Collect_geom.NOT_COLLINEAR_IMP_2_UNEQUAL`: non-collinearity yields
all three pairwise inequalities. -/
theorem pa18_notCollinear3_ne {a b c : V3} (h : ¬Collinear3 a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨fun h0 => h ?_, fun h0 => h ?_, fun h0 => h ?_⟩
  · show Collinear ℝ ({a, b, c} : Set V3)
    have hset : ({a, b, c} : Set V3) = ({a, c} : Set V3) := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← h0]
      tauto
    rw [hset]
    exact collinear_pair ℝ a c
  · show Collinear ℝ ({a, b, c} : Set V3)
    have hset : ({a, b, c} : Set V3) = ({a, b} : Set V3) := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← h0]
      tauto
    rw [hset]
    exact collinear_pair ℝ a b
  · show Collinear ℝ ({a, b, c} : Set V3)
    have hset : ({a, b, c} : Set V3) = ({a, b} : Set V3) := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [h0]
      tauto
    rw [hset]
    exact collinear_pair ℝ a b

/-- HOL `Fan.th3a` content: non-collinearity separates the stem pair from the
tip point. -/
theorem pa18_ncol3_disjoint {u0 u1 v : V3} (h : ¬Collinear3 u0 u1 v) :
    Disjoint ({u0, u1} : Set V3) ({v} : Set V3) := by
  rw [Set.disjoint_singleton_right]
  obtain ⟨h01, h02, h12⟩ := pa18_notCollinear3_ne h
  intro hcon
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcon
  rcases hcon with hcon | hcon
  · exact h02 hcon.symm
  · exact h12 hcon.symm

/-- A point of the two-point affine span is collinear with the pair
(unconditional: the degenerate pair spans a singleton). -/
theorem pa18_affSpan2_collinear {u0 u1 x : V3}
    (hx : x ∈ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3)) : Collinear3 u0 u1 x := by
  by_cases h01 : u0 = u1
  · show Collinear ℝ ({u0, u1, x} : Set V3)
    have hset : ({u0, u1, x} : Set V3) = ({u0, x} : Set V3) := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← h01]
      tauto
    rw [hset]
    exact collinear_pair ℝ u0 x
  · show Collinear ℝ ({u0, u1, x} : Set V3)
    have hxS : x ∈ affineSpan ℝ ({u0, u1} : Set V3) := SetLike.mem_coe.mp hx
    have hvs : x -ᵥ u0 ∈ vectorSpan ℝ ({u0, u1} : Set V3) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hxS
        (mem_affineSpan ℝ (Set.mem_insert u0 ({u1} : Set V3)))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      ((pa18_vectorSpan_pair_le u0 u1) hvs)
    exact (collinear3_iff_smul (Ne.symm h01)).2 ⟨c, by
      show (x : V3) - u0 = c • ((u1 : V3) - u0)
      rw [hc]
      exact (vsub_eq_sub x u0).symm⟩

/-- HOL `COLLINEAR_3_IN_AFFINE_HULL` (Collect_geom, stem pair kept as the
span generators): a collinear third point sits on the two-point affine span. -/
theorem pa18_collinear3_affSpan2 {u0 u1 x : V3} (h01 : u0 ≠ u1)
    (hcol : Collinear3 u0 u1 x) : x ∈ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) := by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm h01)).1 hcol
  refine (mem_affineSpan_pair_iff_exists_lineMap_eq (p := x) (p₁ := u0) (p₂ := u1)).2
    ⟨c, ?_⟩
  show AffineMap.lineMap u0 u1 c = x
  rw [AffineMap.lineMap_apply]
  simp only [vsub_eq_sub]
  rw [← hc, vadd_eq_add]
  abel

/-- Any `Affsign` point (hence any point of `affGt`/`affGe`/`affLt`/`affLe`)
lies in the affine span of the sign-set union. Bridge for
`AFF_GT_SUBSET_AFFINE_HULL` and the local `NEGLIGIBLE_AFF_GE_2_1`. -/
private theorem pa18_affsign_mem_affSpan {s t : Set V3} {sgn : ℝ → Prop} {v : V3}
    (hv : Affsign sgn s t v) : v ∈ (affineSpan ℝ (s ∪ t) : Set V3) := by
  obtain ⟨f, hfin, hvec, -, hone⟩ := hv
  by_cases hF : hfin.toFinset = ∅
  · rw [hF, Finset.sum_empty] at hone
    norm_num at hone
  · obtain ⟨w₀, hw₀F⟩ := Finset.nonempty_iff_ne_empty.2 hF
    have hw₀S : w₀ ∈ (s ∪ t : Set V3) := (Set.Finite.mem_toFinset hfin).1 hw₀F
    -- rewrite the combination as an affine telescoping sum around `w₀`
    have key : v - w₀ = ∑ w ∈ hfin.toFinset, f w • (w - w₀) := by
      have h1 : (∑ w ∈ hfin.toFinset, f w • (w - w₀) : V3)
          = (∑ w ∈ hfin.toFinset, f w • w) - (∑ w ∈ hfin.toFinset, f w) • w₀ := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => by rw [smul_sub]
      rw [h1, hvec, hone, one_smul]
    have hd : (v - w₀ : V3) ∈ vectorSpan ℝ (s ∪ t : Set V3) := by
      rw [vectorSpan_def, key]
      refine Submodule.sum_mem _ fun w hw => ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_vsub.2
        ⟨w, (Set.Finite.mem_toFinset hfin).1 hw, w₀, hw₀S, rfl⟩))
    have hvv : v = (v -ᵥ w₀) +ᵥ w₀ := by rw [vsub_vadd]
    rw [SetLike.mem_coe, hvv,
      AffineSubspace.vadd_mem_iff_mem_direction (v -ᵥ w₀)
        (subset_affineSpan ℝ (s ∪ t : Set V3) hw₀S),
      direction_affineSpan]
    exact hd

/-- HOL `AFF_GT_SUBSET_AFFINE_HULL` (Collect_geom). -/
theorem AFF_GT_SUBSET_AFFINE_HULL (s t : Set V3) :
    affGt s t ⊆ (affineSpan ℝ (s ∪ t) : Set V3) := by
  intro v hv
  have hv' : Affsign (fun w => 0 < w) s t v := Set.mem_setOf_eq.mp hv
  exact pa18_affsign_mem_affSpan hv'

/-- HOL `AFFINE_HULL_SUBSET_AFF_GE` (Collect_geom), stem-pair form used by
BDXKHTW / BDXKHTW_PREP_LEMMA: with the tip off the stem pair, the whole stem
line sits in the closed half-space over the pair with the tip on the boundary. -/
theorem pa18_affSpan2_subset_affGe {u0 u1 v : V3} (h01 : u0 ≠ u1)
    (hv : v ∉ ({u0, u1} : Set V3)) :
    (affineSpan ℝ ({u0, u1} : Set V3) : Set V3)
      ⊆ affGe ({u0, u1} : Set V3) ({v} : Set V3) := by
  have h0v : u0 ≠ v := by
    intro hcon
    apply hv
    rw [← hcon]
    exact Set.mem_insert u0 ({u1} : Set V3)
  have h1v : u1 ≠ v := by
    intro hcon
    apply hv
    rw [← hcon]
    exact Set.mem_insert_of_mem u0 (Set.mem_singleton u1)
  intro p hp
  obtain ⟨r, hr⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq (p := p) (p₁ := u0)
    (p₂ := u1)).1 hp
  have hfin : ({u0, u1} ∪ {v} : Set V3).Finite :=
    Set.Finite.union (Set.Finite.insert u0 (Set.finite_singleton u1))
      (Set.finite_singleton v)
  rw [affGe, Set.mem_setOf_eq, Affsign]
  refine ⟨fun z => if z = u0 then 1 - r else if z = u1 then r else 0, hfin, ?_, ?_, ?_⟩
  · have hF := pa18_toFinset3 h01 h0v h1v hfin
    rw [hF,
      Finset.sum_insert (by
        intro hcon
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcon
        rcases hcon with h | h
        · exact h01 h
        · exact h0v h),
      Finset.sum_insert (by
        intro hcon
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcon
        exact h1v hcon),
      Finset.sum_singleton, ← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    simp only [if_pos rfl, if_neg (Ne.symm h01), if_neg (Ne.symm h0v),
      if_neg (Ne.symm h1v), reduceIte]
    module
  · intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    simp only [if_neg (Ne.symm h0v), if_neg (Ne.symm h1v), reduceIte]
    norm_num
  · have hF := pa18_toFinset3 h01 h0v h1v hfin
    rw [hF,
      Finset.sum_insert (by
        intro hcon
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcon
        rcases hcon with h | h
        · exact h01 h
        · exact h0v h),
      Finset.sum_insert (by
        intro hcon
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcon
        exact h1v hcon),
      Finset.sum_singleton]
    simp only [if_pos rfl, if_neg (Ne.symm h01), if_neg (Ne.symm h0v),
      if_neg (Ne.symm h1v), reduceIte]
    norm_num

/-- HOL `Conforming.NEGLIGIBLE_AFF_GE_2_1`, local form: the closed half-space
over a stem pair with one tip is Lebesgue-null. (Hypothesis-free: Lean's
`Coplanar` is the three-witness form, so the degenerate stems need no case
split — every point of `affGe` is an affine combination of the three points.) -/
theorem pa18_nullSet_affGe2 (u0 u1 v : V3) :
    nullSet (affGe ({u0, u1} : Set V3) ({v} : Set V3)) := by
  show MeasureTheory.volume (affGe ({u0, u1} : Set V3) ({v} : Set V3)) = 0
  refine pa18_coplanar_measure_null ⟨u0, u1, v, fun x hx => ?_⟩ (subset_refl _)
  have hx' : Affsign (fun w => 0 ≤ w) ({u0, u1} : Set V3) ({v} : Set V3) x :=
    Set.mem_setOf_eq.mp hx
  have heq : (({u0, u1} : Set V3) ∪ {v}) = ({u0, u1, v} : Set V3) := by
    ext w
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← heq]
  exact pa18_affsign_mem_affSpan (s := ({u0, u1} : Set V3)) (t := ({v} : Set V3))
    (sgn := fun w => 0 ≤ w) hx'

/-- HOL `NULLSET_RULES` (union half): null sets are closed under union. -/
theorem pa18_nullSet_union {s t : Set V3} (hs : nullSet s) (ht : nullSet t) :
    nullSet (s ∪ t) := by
  show MeasureTheory.volume (s ∪ t) = 0
  have hs' : MeasureTheory.volume s = 0 := hs
  have ht' : MeasureTheory.volume t = 0 := ht
  have hle : MeasureTheory.volume (s ∪ t)
      ≤ MeasureTheory.volume s + MeasureTheory.volume t :=
    MeasureTheory.measure_union_le s t
  rw [hs', ht', zero_add] at hle
  exact le_antisymm hle zero_le

/-- HOL `NEGLIGIBLE_SUBSET` content: subsets of null sets are null. -/
theorem pa18_nullSet_subset {s t : Set V3} (hsub : t ⊆ s) (hs : nullSet s) :
    nullSet t := by
  show MeasureTheory.volume t = 0
  exact MeasureTheory.measure_mono_null hsub hs

/-- HOL `Local_lemmas.AZIM_DEGENERATE` contrapositive: a nonzero azimuth
forces both defining triples off the stem line. -/
theorem pa18_azim_ne0_ncol {u0 u1 v1 v2 : V3} (h : azim u0 u1 v1 v2 ≠ 0) :
    ¬Collinear3 u0 u1 v1 ∧ ¬Collinear3 u0 u1 v2 := by
  by_cases hc : Collinear3 u0 u1 v1 ∨ Collinear3 u0 u1 v2
  · exfalso
    rw [azim, if_pos hc] at h
    exact h rfl
  · exact ⟨fun h1 => hc (Or.inl h1), fun h2 => hc (Or.inr h2)⟩

/-- HOL `Local_lemmas.AZIM_EQ_0_SYM2`: nonvanishing of the azimuth is
invariant under swapping the last two arguments. -/
theorem pa18_azim_sym2_ne {u0 u1 v1 v2 : V3} (h : azim u0 u1 v1 v2 ≠ 0) :
    azim u0 u1 v2 v1 ≠ 0 := by
  obtain ⟨hnc1, hnc2⟩ := pa18_azim_ne0_ncol h
  intro h0
  have hsum := azim_compl hnc2 hnc1
  rw [if_pos h0] at hsum
  exact h (by linarith)

/-- HOL `Local_lemmas.AZIM_RANGE` (LocalAuto5:1549), local copy: the azimuth
lies in `[0, 2π)`.  Gift for the PA25 `MCELL_IN_WEDGE` lane (W5), which has
neither LocalAuto5 nor a direct Geom.Azim re-derivation in its usual kit. -/
theorem pa18_azim_range (u0 u1 v1 v2 : V3) :
    0 ≤ azim u0 u1 v1 v2 ∧ azim u0 u1 v1 v2 < 2 * Real.pi :=
  ⟨azim_nonneg u0 u1 v1 v2, azim_lt_two_pi u0 u1 v1 v2⟩


end

end Kepler.Text
