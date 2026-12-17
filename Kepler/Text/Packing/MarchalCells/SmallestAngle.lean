module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.Symmetry
public import Kepler.Text.Packing.MarchalCells.Measurability
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.QzksykgCover
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Fan.Polytope
public import Kepler.Geom.LuneVolume
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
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
public import Mathlib.Data.List.GetD
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary

@[expose] public section

/-!
# Marchal Cells: Voronoi Dimension, Continuity, and Smallest-Angle Lines

Flyspeck source: `packing/marchal3.hl` (lines 1050–1330 and 2170–2620).

Establishes two-point circumradius bounds and Voronoi dimension (`HL_2`,
`HL_LE_SQRT2_IMP_BARV_1`), boundedness and dihedral helpers (`RCONE_GT_SUBSET`,
`SUBSPACE_BOUNDED_EQ_TRIVIAL`, `DIHV_SYM_2`), finiteness of cell edge sets
(`AFFINE_HULL_3_INSERT`, `FINITE_EDGE_X2`), continuity of lifted real functionals,
the `smallestAngleLine` construction (`SMALLEST_ANGLE_LINE_EXISTS`,
`SMALLEST_ANGLE_IN_CONVEX_HULL`, `SMALLEST_ANGLE_LINE_PROPERTY`), and radius-8
cell containment (`MCELL_SUBSET_BALL8`, `FINITE_MCELL_SET_LEMMA_2`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-- marchal3.hl:1034 `HL_2` (HOL: `hl [u; v] = inv (&2) * dist (u, v)`). -/
theorem HL_2 (u v : V3) : hl [u, v] = dist u v / 2 := by
  have hset : setOfList [u, v] = ({u, v} : Set V3) := by
    ext x
    simp [setOfList]
  have hcc : circumcenter ({u, v} : Set V3) = midpoint ℝ u v := CIRCUMCENTER_2 u v
  have hexi : ∃ c : ℝ, ∀ w ∈ ({u, v} : Set V3),
      c = dist (circumcenter ({u, v} : Set V3)) w := by
    refine ⟨dist (midpoint ℝ u v) u, ?_⟩
    rw [hcc]
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw'
    · rfl
    · rcases Set.mem_singleton_iff.mp hw' with rfl
      simp
  have key : radV ({u, v} : Set V3) = dist (circumcenter ({u, v} : Set V3)) u :=
    (Classical.epsilon_spec (p := fun c : ℝ => ∀ w ∈ ({u, v} : Set V3),
      c = dist (circumcenter ({u, v} : Set V3)) w) hexi) u (Set.mem_insert u {v})
  have hhl : hl [u, v] = dist (circumcenter ({u, v} : Set V3)) u := by
    show radV (setOfList [u, v]) = _
    rw [hset, key]
  rw [hhl, hcc]
  simp
  ring

/-- Pythagoras on the inner product (PA12 idiom). -/
private theorem p15_pythI {u v : V3} (h : inner ℝ u v = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, h]
  ring

/-- Real-linearity of `inner ℝ` in the left argument. -/
private theorem p15_hsmL (t : ℝ) (u v : V3) : inner ℝ (t • u) v = t * inner ℝ u v :=
  (inner_smul_real_left u v t).trans (smul_eq_mul t (inner ℝ u v))

/-- Dot functional on `V3` (local copy of Polytope `dotRight`). -/
private def p15_dotR (a : V3) : V3 →ₗ[ℝ] ℝ where
  toFun x := a ⬝ᵥ x
  map_add' x y := by
    show a.ofLp ⬝ᵥ (x.ofLp + y.ofLp) = a.ofLp ⬝ᵥ x.ofLp + a.ofLp ⬝ᵥ y.ofLp
    rw [dotProduct_add]
  map_smul' r x := by
    show a.ofLp ⬝ᵥ (r • x.ofLp) = (RingHom.id ℝ) r • (a.ofLp ⬝ᵥ x.ofLp)
    rw [dotProduct_smul]
    simp

/-- The squared norm as the self dot product (PA14 bridge). -/
private theorem p15_norm_sq_dot (v : V3) : ‖v‖ ^ 2 = v ⬝ᵥ v := by
  have h := real_inner_self_eq_norm_sq v
  rw [← h, inner_eq_dot]

/-- For `a ≠ 0` the kernel of the dot functional has finrank `2`
 (by rank-nullity, since the range is a nonzero subspace of `ℝ`). -/
private theorem p15_finrank_ker_dot {a : V3} (ha : a ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (p15_dotR a)) = 2 := by
  have hDpos : (0:ℝ) < a ⬝ᵥ a := by
    rw [← p15_norm_sq_dot]
    exact pow_pos (norm_pos_iff.mpr ha) 2
  have hfa : p15_dotR a a = a ⬝ᵥ a := rfl
  have hrange_ne : LinearMap.range (p15_dotR a) ≠ ⊥ := by
    intro hbot
    have hx : p15_dotR a a ∈ LinearMap.range (p15_dotR a) := ⟨a, rfl⟩
    rw [hbot] at hx
    have h0 : p15_dotR a a = 0 := (Submodule.mem_bot (R := ℝ)).mp hx
    exact hDpos.ne' (by rw [← hfa, h0])
  have hnk := LinearMap.finrank_range_add_finrank_ker (p15_dotR a)
  have h3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
  rw [h3] at hnk
  have hfrle : Module.finrank ℝ (LinearMap.range (p15_dotR a)) ≤ 1 := by
    refine le_trans (Submodule.finrank_mono (le_top : LinearMap.range (p15_dotR a) ≤ _)) ?_
    simp
  have hfrne : Module.finrank ℝ (LinearMap.range (p15_dotR a)) ≠ 0 := by
    intro h
    apply hrange_ne
    exact (Submodule.finrank_eq_zero).mp h
  omega

/-- The bisector of a nondegenerate pair is a hyperplane, `affDim = 2`
 (via `BIS_EQ_HYPERPLANE` and `affDim_hyperplane`). -/
private theorem p15_affDim_bis_pair {u0 u1 : V3} (hne : u0 ≠ u1) :
    affDim (bis u0 u1) = 2 := by
  have hsub : u1 - u0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [BIS_EQ_HYPERPLANE]
  have heq : {x : V3 | 2 * ((u1 - u0) ⬝ᵥ x) = u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0} =
      {x : V3 | (u1 - u0) ⬝ᵥ x = (u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0) / 2} := by
    ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      linarith
    · intro h
      linarith
  rw [heq]
  exact affDim_hyperplane hsub _

/-- Segment (a) core: `affDim (voronoiList V [u0,u1]) = 2` under the
`hl < sqrt 2` margin (marchal3.hl:1054 `HL_LE_SQRT2_IMP_BARV_1`, case
`vl = [u0;u1]`).
Route: the pair cell is a convex subset of the bisector plane `bis u0 u1`
(affDim 2), and for `≥ 2`: with `p` the midpoint, `D` the 2-dim plane
direction and `R = (s - d/2)/8`, `s = sqrt(4 - (d/2)²) > d/2` (the
`hl < sqrt 2` margin, `d² < 8`), every other packing point `w` satisfies
`‖w - p‖ ≥ s` (sum-of-squares bound `‖w-p‖² = (‖w-u0‖²+‖w-u1‖²)/2 - (d/2)²`
via packing), while `p + v`, `v ∈ D`, `‖v‖ ≤ 2R`, is within
`d/2 + ‖v‖ ≤ d/2 + 2R ≤ s - 2R ≤ s - ‖v‖ ≤ ‖(p+v) - w‖` of both endpoints,
so the patch `p + v` lies in the pair cell; three patch points make two
independent directions `w1, w2 ∈ D` into differences of cell points, so the
cell's vectorSpan has finrank `≥ 2`. -/
private theorem p15_affDim_voronoiList2 (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2) :
    affDim (voronoiList V [u0, u1]) = 2 := by
  classical
  set S : Set V3 := voronoiList V [u0, u1] with hSdef
  set p : V3 := u0 + (2:ℝ)⁻¹ • (u1 - u0) with hpdef
  set d : ℝ := dist u0 u1 with hddef
  have hdpos : (0:ℝ) ≤ d := dist_nonneg
  have hdlt : d < 2 * Real.sqrt 2 := by rw [HL_2] at hhl; linarith
  have hmid0 : p - u0 = (2:ℝ)⁻¹ • (u1 - u0) := by rw [hpdef]; module
  have hmid1 : p - u1 = -((2:ℝ)⁻¹ • (u1 - u0)) := by rw [hpdef]; module
  have hpu0 : ‖p - u0‖ = d / 2 := by
    rw [hmid0, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num), ← dist_eq_norm, dist_comm u1 u0,
      hddef]
    ring
  have hpu1 : ‖p - u1‖ = d / 2 := by
    rw [hmid1, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show (0:ℝ) < (2:ℝ)⁻¹ by norm_num), ← dist_eq_norm, dist_comm u1 u0,
      hddef]
    ring
  -- direction space `D` of the bisector plane and its dimension
  set D : Submodule ℝ V3 := LinearMap.ker (p15_dotR (u1 - u0)) with hDdef
  have hD2 : Module.finrank ℝ D = 2 :=
    p15_finrank_ker_dot (a := u1 - u0) (sub_ne_zero.mpr (Ne.symm hne))
  have hDax : ∀ v ∈ D, (u1 - u0) ⬝ᵥ v = 0 := fun v hv => LinearMap.mem_ker.mp hv
  have hDmid0 : ∀ v ∈ D, inner ℝ (p - u0) v = 0 := by
    intro v hv
    rw [hmid0, p15_hsmL, inner_eq_dot, hDax v hv]
    ring
  have hDmid1 : ∀ v ∈ D, inner ℝ (p - u1) v = 0 := by
    intro v hv
    rw [hmid1, inner_neg_left, p15_hsmL, inner_eq_dot, hDax v hv]
    ring
  -- the margin scale `s` and patch radius `R`
  set d2 : ℝ := d / 2 with hd2def
  have hd2pos : (0:ℝ) ≤ d2 := by positivity
  have hsqd : d ^ 2 < 8 := by
    have h4 : (0:ℝ) ≤ 2 * Real.sqrt 2 := by positivity
    have hsq1 : d ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
      nlinarith [hdlt, hdpos, h4]
    have h82 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 from by norm_num)]
      norm_num
    rw [h82] at hsq1
    exact hsq1
  have hd2sq : d2 ^ 2 < 2 := by nlinarith
  set s : ℝ := Real.sqrt (4 - d2 ^ 2) with hsdef
  have hsnn : (0:ℝ) ≤ s := Real.sqrt_nonneg _
  have h4pos : (0:ℝ) ≤ 4 - d2 ^ 2 := by linarith
  have hsd2 : d2 < s := by
    have h1 : d2 ^ 2 < s ^ 2 := by
      rw [hsdef, Real.sq_sqrt h4pos]
      nlinarith
    by_contra hcon
    have h2 : s ^ 2 ≤ d2 ^ 2 := by nlinarith [hsnn, hd2pos, hcon]
    linarith
  set R : ℝ := (s - d2) / 8 with hRdef
  have hRpos : 0 < R := by rw [hRdef]; positivity
  have hRkey : d2 + 2 * R ≤ s - 2 * R := by
    have h1 : 4 * R ≤ s - d2 := by rw [hRdef]; field_simp; linarith
    linarith
  -- margin: every other packing point sits outside the radius-`s` ball at `p`
  have hmargin : ∀ w ∈ V, w ≠ u0 → w ≠ u1 → s ≤ ‖w - p‖ := by
    intro w hw hw0 hw1
    have hsep0 : (2:ℝ) ≤ ‖w - u0‖ := by
      have h := hp.dist_ge_two hw hu0 hw0
      rwa [dist_eq_norm] at h
    have hsep1 : (2:ℝ) ≤ ‖w - u1‖ := by
      have h := hp.dist_ge_two hw hu1 hw1
      rwa [dist_eq_norm] at h
    have hsplit0 : ‖w - u0‖ ^ 2 = ‖w - p‖ ^ 2 + 2 * inner ℝ (w - p) (p - u0)
        + ‖p - u0‖ ^ 2 := by
      rw [show (w - u0 : V3) = (w - p) + (p - u0) from by abel, norm_add_sq_real]
    have hsplit1 : ‖w - u1‖ ^ 2 = ‖w - p‖ ^ 2 + 2 * inner ℝ (w - p) (p - u1)
        + ‖p - u1‖ ^ 2 := by
      rw [show (w - u1 : V3) = (w - p) + (p - u1) from by abel, norm_add_sq_real]
    have hcross : inner ℝ (w - p) (p - u0) + inner ℝ (w - p) (p - u1) = 0 := by
      have hsum : (p - u0) + (p - u1) = 0 := by rw [hmid0, hmid1]; abel
      have hadd : inner ℝ (w - p) ((p - u0) + (p - u1))
          = inner ℝ (w - p) (p - u0) + inner ℝ (w - p) (p - u1) :=
        inner_add_right _ _ _
      rw [hsum] at hadd
      have hz : inner ℝ (w - p) (0:V3) = 0 := inner_zero_right _
      rw [hz] at hadd
      linarith
    rw [hpu0] at hsplit0
    rw [hpu1] at hsplit1
    have h4u0 : (4:ℝ) ≤ ‖w - u0‖ ^ 2 := by
      nlinarith [sq_nonneg (‖w - u0‖ - 2)]
    have h4u1 : (4:ℝ) ≤ ‖w - u1‖ ^ 2 := by
      nlinarith [sq_nonneg (‖w - u1‖ - 2)]
    have hpara : ‖w - u0‖ ^ 2 + ‖w - u1‖ ^ 2 = 2 * ‖w - p‖ ^ 2 + 2 * d2 ^ 2 := by
      rw [hsplit0, hsplit1]
      nlinarith
    have hsq : s ^ 2 ≤ ‖w - p‖ ^ 2 := by
      rw [hsdef, Real.sq_sqrt h4pos]
      nlinarith
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hsnn, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)] at h1
    exact h1
  -- the pair-cell set form
  have hpair : S = voronoiClosed V u1 ∩ voronoiClosed V u0 := by
    rw [hSdef]
    show voronoiSet V (setOfList [u0, u1]) = _
    rw [show (setOfList [u0, u1] : Set V3) = {u0, u1} from by
      ext x; simp [setOfList], VORONOI_SET_2]
  -- distances from patch points to the pair endpoints
  have hdu1 : ∀ v ∈ D, ‖(p + v) - u1‖ ≤ d2 + ‖v‖ := by
    intro v hv
    rw [show ((p + v) - u1 : V3) = (p - u1) + v from by abel]
    exact le_trans (norm_add_le _ _) (by rw [hpu1])
  have hdu0 : ∀ v ∈ D, ‖(p + v) - u0‖ ≤ d2 + ‖v‖ := by
    intro v hv
    rw [show ((p + v) - u0 : V3) = (p - u0) + v from by abel]
    exact le_trans (norm_add_le _ _) (by rw [hpu0])
  have hdeq : ∀ v ∈ D, ‖(p + v) - u0‖ = ‖(p + v) - u1‖ := by
    intro v hv
    have hq0 : ‖(p + v) - u0‖ ^ 2 = d2 ^ 2 + ‖v‖ ^ 2 := by
      rw [show ((p + v) - u0 : V3) = (p - u0) + v from by abel,
        p15_pythI (hDmid0 v hv), hpu0]
    have hq1 : ‖(p + v) - u1‖ ^ 2 = d2 ^ 2 + ‖v‖ ^ 2 := by
      rw [show ((p + v) - u1 : V3) = (p - u1) + v from by abel,
        p15_pythI (hDmid1 v hv), hpu1]
    have hsqeq : ‖(p + v) - u0‖ ^ 2 = ‖(p + v) - u1‖ ^ 2 := by rw [hq0, hq1]
    have h1 : Real.sqrt (‖(p + v) - u0‖ ^ 2) = Real.sqrt (‖(p + v) - u1‖ ^ 2) := by
      rw [hsqeq]
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)] at h1
  -- membership of the patch in the pair cell
  have hmem : ∀ v ∈ D, ‖v‖ ≤ 2 * R → p + v ∈ S := by
    intro v hv hvR
    rw [hpair]
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · -- the cell of `u1`
      show dist (p + v) u1 ≤ dist (p + v) w
      rcases eq_or_ne w u1 with rfl | hw1
      · exact le_refl _
      rcases eq_or_ne w u0 with rfl | hw0
      · have he := hdeq v hv
        rw [← dist_eq_norm, ← dist_eq_norm] at he
        rw [he]
      · have h1 := hdu1 v hv
        have h3 := dist_triangle w (p + v) p
        have h4 : dist (p + v) p = ‖v‖ := by
          rw [dist_eq_norm]; congr 1; abel
        have h5 : dist w p = ‖w - p‖ := dist_eq_norm w p
        rw [h4, h5] at h3
        have h6 := hmargin w hw hw0 hw1
        have h7 : dist w (p + v) = ‖(p + v) - w‖ := by
          rw [dist_comm, dist_eq_norm]
        rw [h7] at h3
        rw [dist_eq_norm, dist_eq_norm]
        linarith
    · -- the cell of `u0`
      show dist (p + v) u0 ≤ dist (p + v) w
      rcases eq_or_ne w u1 with rfl | hw1
      · have he := hdeq v hv
        rw [← dist_eq_norm, ← dist_eq_norm] at he
        rw [he]
      rcases eq_or_ne w u0 with rfl | hw0
      · exact le_refl _
      · have h1 := hdu0 v hv
        have h3 := dist_triangle w (p + v) p
        have h4 : dist (p + v) p = ‖v‖ := by
          rw [dist_eq_norm]; congr 1; abel
        have h5 : dist w p = ‖w - p‖ := dist_eq_norm w p
        rw [h4, h5] at h3
        have h6 := hmargin w hw hw0 hw1
        have h7 : dist w (p + v) = ‖(p + v) - w‖ := by
          rw [dist_comm, dist_eq_norm]
        rw [h7] at h3
        rw [dist_eq_norm, dist_eq_norm]
        linarith
  -- pick two independent directions, scaled into the patch
  have hDne : D ≠ ⊥ := by
    intro h
    rw [h] at hD2
    simp at hD2
  obtain ⟨v1, hv1D, hv1ne⟩ : ∃ v ∈ D, v ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ v ∈ D, v = 0 := fun v hv => by
      by_contra hh
      exact hcon ⟨v, hv, hh⟩
    refine hDne (Submodule.ext fun x => ?_)
    constructor
    · intro hx
      have hx0 : x = 0 := hcon' x hx
      rw [hx0]
      exact (Submodule.mem_bot (R := ℝ)).2 rfl
    · intro hx
      rw [Submodule.mem_bot] at hx
      exact hx.symm ▸ Submodule.zero_mem D
  have hv1pos : 0 < ‖v1‖ := norm_pos_iff.mpr hv1ne
  have hD1 : (Submodule.span ℝ {v1}) ≤ D := Submodule.span_le.2
    (Set.singleton_subset_iff.2 hv1D)
  have hfr1 : Module.finrank ℝ (Submodule.span ℝ {v1}) = 1 := finrank_span_singleton hv1ne
  have hDne1 : D ≠ (Submodule.span ℝ {v1}) := by
    intro h
    rw [h, hfr1] at hD2
    simp at hD2
  obtain ⟨v2, hv2D, hv2s⟩ : ∃ v2 ∈ D, v2 ∉ (Submodule.span ℝ {v1}) := by
    by_contra hcon
    have hcon' : ∀ v ∈ D, v ∈ (Submodule.span ℝ {v1}) := fun v hv => by
      by_contra hh
      exact hcon ⟨v, hv, hh⟩
    refine hDne1 (Submodule.ext fun x => ?_)
    exact ⟨fun hx => hcon' x hx, fun hx => hD1 hx⟩
  have hv2ne : v2 ≠ 0 := by
    intro h
    apply hv2s
    rw [h]
    exact Submodule.mem_span_singleton.2 ⟨0, by simp⟩
  have hv2pos : 0 < ‖v2‖ := norm_pos_iff.mpr hv2ne
  set c1 : ℝ := R / ‖v1‖ with hc1def
  set c2 : ℝ := R / ‖v2‖ with hc2def
  have hc1pos : 0 < c1 := by rw [hc1def]; positivity
  have hc2pos : 0 < c2 := by rw [hc2def]; positivity
  set w1 : V3 := c1 • v1 with hw1def
  set w2 : V3 := c2 • v2 with hw2def
  have hw1D : w1 ∈ D := Submodule.smul_mem _ _ hv1D
  have hw2D : w2 ∈ D := Submodule.smul_mem _ _ hv2D
  have hw1n : ‖w1‖ = R := by
    rw [hw1def, norm_smul, Real.norm_eq_abs, abs_of_pos hc1pos, hc1def]
    field_simp
  have hw2n : ‖w2‖ = R := by
    rw [hw2def, norm_smul, Real.norm_eq_abs, abs_of_pos hc2pos, hc2def]
    field_simp
  have hw1ne : w1 ≠ 0 := by
    intro h
    rw [hw1def] at h
    exact hv1ne (smul_right_injective V3 (ne_of_gt hc1pos)
      (show (c1:ℝ) • v1 = c1 • 0 from by rw [h]; simp))
  have hw2ne : w2 ≠ 0 := by
    intro h
    rw [hw2def] at h
    exact hv2ne (smul_right_injective V3 (ne_of_gt hc2pos)
      (show (c2:ℝ) • v2 = c2 • 0 from by rw [h]; simp))
  have hspanw1 : Submodule.span ℝ {w1} = Submodule.span ℝ {v1} := by
    rw [hw1def, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (ne_of_gt hc1pos))]
  have hw2n1 : w2 ∉ Submodule.span ℝ {w1} := by
    rw [hspanw1, hw2def]
    intro hcon
    rcases Submodule.mem_span_singleton.mp hcon with ⟨t, ht⟩
    refine hv2s (Submodule.mem_span_singleton.2 ⟨t / c2, ?_⟩)
    refine (smul_right_injective V3 (ne_of_gt hc2pos)) ?_
    show c2 • ((t / c2) • v1) = c2 • v2
    rw [smul_smul]
    have hrat : c2 * (t / c2) = t := by field_simp
    rw [hrat, ht]
  -- the three patch points
  set z1 : V3 := p + w1 with hz1def
  set z2 : V3 := p + w2 with hz2def
  set z3 : V3 := p + (w1 + w2) with hz3def
  have hz1S : z1 ∈ S := hmem w1 hw1D (by rw [hw1n]; linarith)
  have hz2S : z2 ∈ S := hmem w2 hw2D (by rw [hw2n]; linarith)
  have hz3S : z3 ∈ S := hmem (w1 + w2) (Submodule.add_mem _ hw1D hw2D)
    (by have := norm_add_le w1 w2; rw [hw1n, hw2n] at this; linarith)
  -- linear independence of the two scaled directions
  have hli : LinearIndependent ℝ ![w1, w2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    fin_cases i
    · by_contra hg0
      rcases eq_or_ne (g 1) 0 with hg1 | hg1
      · rw [hg1, zero_smul, add_zero] at hg
        exact hg0 ((smul_eq_zero.mp hg).resolve_right hw1ne)
      · apply hw2n1
        refine Submodule.mem_span_singleton.2 ⟨-g 0 / g 1, ?_⟩
        have hkey : g 1 • ((-g 0 / g 1) • w1) = g 1 • w2 := by
          rw [smul_smul]
          have hrat : g 1 * (-g 0 / g 1) = -g 0 := by field_simp
          rw [hrat, neg_smul, neg_eq_iff_add_eq_zero]
          exact hg
        exact smul_right_injective V3 hg1 hkey
    · by_contra hg1
      rcases eq_or_ne (g 0) 0 with hg0 | hg0
      · rw [hg0, zero_smul, zero_add] at hg
        exact hg1 ((smul_eq_zero.mp hg).resolve_right hw2ne)
      · apply hw2n1
        have hkey : g 0 • ((-g 1 / g 0) • w2) = g 0 • w1 := by
          rw [smul_smul]
          have hrat : g 0 * (-g 1 / g 0) = -g 1 := by field_simp
          rw [hrat, neg_smul, neg_eq_iff_add_eq_zero, add_comm]
          exact hg
        have hwt : w1 = (-g 1 / g 0) • w2 :=
          smul_right_injective V3 hg0 (by
            show g 0 • w1 = g 0 • ((-g 1 / g 0) • w2)
            rw [hkey])
        refine Submodule.mem_span_singleton.2 ⟨1 / (-g 1 / g 0), ?_⟩
        rw [hwt, smul_smul]
        have hng : (-g 1 / g 0) ≠ 0 :=
          div_ne_zero (neg_ne_zero.2 hg1) hg0
        have hrat : (1 / (-g 1 / g 0)) * (-g 1 / g 0) = 1 := by
          field_simp
          exact div_self hg1
        rw [hrat, one_smul]
  -- the span of the two directions sits inside the vectorSpan of the cell
  have hsuble : (Submodule.span ℝ {w1, w2}) ≤ vectorSpan ℝ S := by
    rw [vectorSpan_def, Submodule.span_le]
    intro t ht
    have hw1in : w1 ∈ (vectorSpan ℝ S : Set V3) :=
      Submodule.subset_span (Set.mem_vsub.2 ⟨z3, hz3S, z2, hz2S, by
        show z3 -ᵥ z2 = w1
        rw [vsub_eq_sub, hz3def, hz2def]
        abel⟩)
    have hw1w2 : w1 - w2 ∈ (vectorSpan ℝ S : Set V3) :=
      Submodule.subset_span (Set.mem_vsub.2 ⟨z1, hz1S, z2, hz2S, by
        show z1 -ᵥ z2 = w1 - w2
        rw [vsub_eq_sub, hz1def, hz2def]
        abel⟩)
    have hw2in : w2 ∈ (vectorSpan ℝ S : Set V3) := by
      have hsub := Submodule.sub_mem (vectorSpan ℝ S) hw1in hw1w2
      rwa [show (w1 - (w1 - w2) : V3) = w2 from by abel] at hsub
    rcases Set.mem_insert_iff.mp ht with rfl | rfl
    · exact hw1in
    · exact hw2in
  have hfrS : (2:ℕ) ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
    have h1 := Submodule.finrank_mono hsuble
    have hrange : Set.range ![w1, w2] = {w1, w2} := by
      ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    have h2 : Module.finrank ℝ (Submodule.span ℝ {w1, w2}) = 2 := by
      rw [show (Submodule.span ℝ {w1, w2}) = Submodule.span ℝ
        (Set.range ![w1, w2]) from by rw [hrange], finrank_span_eq_card hli]
      norm_num
    rw [h2] at h1
    exact h1
  -- conclusion
  have hneS : S.Nonempty := ⟨z1, hz1S⟩
  have hSsub : S ⊆ bis u0 u1 := by
    intro x hx
    rw [hpair] at hx
    rw [bis, Set.mem_setOf_eq]
    exact le_antisymm (hx.2 u1 hu1) (hx.1 u0 hu0)
  have hd_le : affDim S ≤ 2 := by
    refine le_trans (affDim_mono hSsub hneS) ?_
    exact le_of_eq (p15_affDim_bis_pair hne)
  have hd_ge : (2:ℤ) ≤ affDim S := by
    rw [affDim, if_neg (Set.nonempty_iff_ne_empty.mp hneS)]
    norm_cast
  exact le_antisymm hd_le hd_ge

/- PA15-private transcription of PackingAuto24's `p24_barV1` support chain
(`HL_LE_SQRT2_IMP_BARV_1`, marchal3.hl:1054; PA24 holds the first genuine
copy but cannot be imported here — `Kepler.Text.wedge` clash, PA24:263 note).
All helpers verbatim; `HL_2` (this file, public) plays the role of PA24's
`p24_hl_pair`. -/

/-- marchal3.hl:1054 `HL_LE_SQRT2_IMP_BARV_1`. -/
theorem HL_LE_SQRT2_IMP_BARV_1 (V : Set V3) (u0 u1 : V3) (hs : saturated V) (hp : Packing V)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1) (h : hl [u0, u1] < Real.sqrt 2) :
    barV V 1 [u0, u1] := by
  refine ⟨by norm_num, ?_⟩
  rintro vl ⟨⟨yl, hyl⟩, hpos⟩
  cases vl with
  | nil => exact absurd hpos (by simp)
  | cons a tl =>
    have hcon : u0 = a ∧ [u1] = tl ++ yl := List.cons.inj hyl
    have ha : a = u0 := hcon.1.symm
    cases tl with
    | nil =>
      have hy1 : yl = [u1] := by
        simpa using hcon.2.symm
      rw [ha]
      refine ⟨by norm_num, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hu0
        · exact absurd hx' (by simp)
      · have hsing : voronoiList V [u0] = voronoiClosed V u0 := by
          show voronoiSet V (setOfList [u0]) = _
          rw [show (setOfList [u0] : Set V3) = {u0} from by
            ext x; simp [setOfList], VORONOI_SET_SING]
        rw [hsing, AFF_DIM_VORONOI_CLOSED V u0 hp]
        norm_num
    | cons b tl2 =>
      have hcon2 : u1 = b ∧ [] = tl2 ++ yl := List.cons.inj hcon.2
      have hb : b = u1 := hcon2.1.symm
      have htl2 : tl2 = [] := by
        cases tl2 with
        | nil => rfl
        | cons c tl3 => exact absurd hcon2.2 (by simp)
      rw [ha, hb, htl2]
      refine ⟨by norm_num, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hu0
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact hu1
        · exact absurd hx' (by simp)
      · have h2 := p15_affDim_voronoiList2 V u0 u1 hp hu0 hu1 hne h
        rw [h2]
        norm_num

/-! ## marchal3.hl:1142-1330: cone/boundedness/division kit -/

/-- marchal3.hl:1142 `RCONE_GT_SUBSET`. -/
theorem RCONE_GT_SUBSET (u0 u1 : V3) (a b : ℝ) (h : a ≤ b) :
    rconeGt u0 u1 b ⊆ rconeGt u0 u1 a := by
  intro x hx
  simp only [rconeGt, Set.mem_setOf_eq] at hx ⊢
  have h1 : dist x u0 * dist u1 u0 * a ≤ dist x u0 * dist u1 u0 * b :=
    mul_le_mul_of_nonneg_left h (by positivity)
  exact lt_of_le_of_lt h1 hx

/-- marchal3.hl:1164 `BOUNDED_SING` (HOL is over `real^N`; V3 is all this
chapter needs). -/
theorem BOUNDED_SING (a : V3) : Bornology.IsBounded ({a} : Set V3) :=
  Bornology.isBounded_singleton


/-! ## marchal3.hl:1168-1300: subspace / dihedral / division kit -/

/-- marchal3.hl:1168 `SUBSPACE_BOUNDED_EQ_TRIVIAL` (HOL `real^N`). -/
theorem SUBSPACE_BOUNDED_EQ_TRIVIAL (s : Submodule ℝ V3) :
    Bornology.IsBounded (s : Set V3) ↔ (s : Set V3) = {0} := by
  constructor
  · intro hb
    by_contra hne
    have hx0 : ∃ x ∈ (s : Set V3), x ≠ 0 := by
      by_contra hall
      push_neg at hall
      refine hne ?_
      ext x
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hx => hall x hx, fun hx => ?_⟩
      rw [hx]
      exact Submodule.zero_mem s
    obtain ⟨x, hx, hxne⟩ := hx0
    obtain ⟨r, hrb⟩ := (Metric.isBounded_iff_subset_ball 0).mp hb
    have hrpos : (0:ℝ) < r := by
      have := Metric.mem_ball.mp (hrb hx)
      have : (0:ℝ) < dist x 0 := by
        rw [dist_eq_norm, sub_zero]
        exact norm_pos_iff.mpr hxne
      linarith
    have hxin : (((r + 1) / norm x) • x : V3) ∈ (s : Set V3) :=
      SetLike.mem_coe.mpr (Submodule.smul_mem s _ hx)
    have hlt : dist (((r + 1) / norm x) • x) (0:V3) < r :=
      Metric.mem_ball.mp (hrb hxin)
    have hnorm : dist (((r + 1) / norm x) • x) (0:V3) = r + 1 := by
      rw [dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by linarith) (norm_nonneg x)),
        div_mul_eq_mul_div]
      have hxne' : norm x ≠ 0 := ne_of_gt (norm_pos_iff.mpr hxne)
      field_simp
    rw [hnorm] at hlt
    linarith
  · intro h
    rw [h]
    exact Bornology.isBounded_singleton

/-- marchal3.hl:1220 `DIHV_SYM_2`. -/
theorem DIHV_SYM_2 (x y z t : V3) : dihV x y z t = dihV x y t z := by
  unfold dihV
  exact p15_arcV_sym 0 _ _

/-- marchal3.hl:1229 `REAL_DIV_LE_1_TACTICS`. -/
theorem REAL_DIV_LE_1_TACTICS (m n : ℝ) (hn : 0 < n) (h : m ≤ n) : m / n ≤ 1 :=
  (div_le_one hn).mpr h

/-- marchal3.hl:1244 `REAL_DIV_LT_1_TACTICS`. -/
theorem REAL_DIV_LT_1_TACTICS (m n : ℝ) (hn : 0 < n) (h : m < n) : m / n < 1 :=
  (div_lt_one hn).mpr h


/-- marchal3.hl:2172 `AFFINE_HULL_3_INSERT`. -/
theorem AFFINE_HULL_3_INSERT (a : V3) (S : Set V3) (h : a ∈ (affineSpan ℝ S : Set V3)) :
    (affineSpan ℝ (insert a S) : Set V3) = (affineSpan ℝ S : Set V3) :=
  congrArg (fun t : AffineSubspace ℝ V3 => (t : Set V3))
    (affineSpan_insert_eq_affineSpan ℝ (SetLike.mem_coe.mp h))

/-! ### GT-2 lane private kit: translated-packing finiteness + cell boundedness

These feed `FINITE_EDGE_X2` and `MCELL_SUBSET_BALL8_1` (both consumed by the
GRUTOTI chain, PackingAuto23). -/

/-- A translate of a packing is a packing (rigidity of `dist`). -/
private theorem p15_packing_translate (V : Set V3) (t : V3) (hp : Packing V) :
    Packing ((fun w => w - t) '' V) := by
  intro a ha b hb hdist
  obtain ⟨u, huV, rfl⟩ := ha
  obtain ⟨v, hvV, rfl⟩ := hb
  simp only [] at hdist ⊢
  have hd : dist (u - t) (v - t) = dist u v := by
    simp only [dist_eq_norm]
    congr 1
    abel
  rw [hd] at hdist
  have huv := hp u huV v hvV hdist
  rw [huv]

/-- Finiteness of the packing points in a ball centered at an arbitrary point
(`Packing.finite_inter_ball` is stated for balls centered at `0`). -/
private theorem p15_finite_inter_ball_at (V : Set V3) (c : V3) (r : ℝ) (hp : Packing V) :
    (V ∩ Metric.ball c r).Finite := by
  classical
  have hfin : ((fun w : V3 => w - c) '' V ∩ Metric.ball 0 r).Finite :=
    (p15_packing_translate V c hp).finite_inter_ball r
  have hsub : V ∩ Metric.ball c r ⊆
      (fun w : V3 => w + c) '' ((fun w : V3 => w - c) '' V ∩ Metric.ball 0 r) := by
    rintro x ⟨hxV, hxb⟩
    refine ⟨x - c, ⟨⟨x, hxV, rfl⟩, ?_⟩, by simp⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hxc : dist x c < r := Metric.mem_ball.mp hxb
    rw [dist_eq_norm] at hxc
    exact hxc
  exact (hfin.image (fun w : V3 => w + c)).subset hsub

/-- Every point of a `voronoiClosed` set is within `2` of its center
(saturation). -/
private theorem p15_voronoi_dist_lt2 {V : Set V3} {s x : V3} (hs : saturated V)
    (hx : x ∈ voronoiClosed V s) : dist x s < 2 := by
  obtain ⟨y, hyV, hyd⟩ := hs x
  have h1 : dist x s ≤ dist x y := by
    simpa only [voronoiClosed, Set.mem_setOf_eq] using hx y hyV
  linarith

/-- Mutual-cone cancellation for the `j = 2` edge cells: two points obeying the
mutual `rconeGe` inequalities at parameter `A` with `A·(2√2) = L`, `L > 0`, are
endpoint-distance-sum bounded by `2√2` (adding the two cone inequalities gives
`‖u1-u0‖² ≥ (d(x,u0)+d(x,u1))·‖u1-u0‖·A`, and `A = hl [u0;u1]/√2` by `HL_2`). -/
private theorem p15_cone_pair_bound {x u0 u1 : V3} {A : ℝ}
    (hLpos : 0 < dist u0 u1)
    (hself : inner ℝ (u1 - u0) (u1 - u0) = dist u0 u1 * dist u0 u1)
    (hA : A * (2 * Real.sqrt 2) = dist u0 u1)
    (hc1 : (x - u0) ⬝ᵥ (u1 - u0) ≥ dist x u0 * dist u1 u0 * A)
    (hc2 : (x - u1) ⬝ᵥ (u0 - u1) ≥ dist x u1 * dist u0 u1 * A) :
    dist x u0 + dist x u1 ≤ 2 * Real.sqrt 2 := by
  have hk : (0:ℝ) < 2 * Real.sqrt 2 := by positivity
  have hApos : (0:ℝ) < A := by
    rcases le_or_gt A 0 with h | h
    · exfalso
      have h1 : A * (2 * Real.sqrt 2) ≤ (0:ℝ) * (2 * Real.sqrt 2) :=
        mul_le_mul_of_nonneg_right h (le_of_lt hk)
      rw [zero_mul] at h1
      linarith
    · exact h
  have hc1' : inner ℝ (x - u0) (u1 - u0) ≥ dist x u0 * (dist u0 u1 * A) := by
    rw [inner_eq_dot]
    have h2 := hc1
    rw [dist_comm u1 u0, mul_assoc] at h2
    exact h2
  have hc2' : inner ℝ (x - u1) (u1 - u0) ≤ -(dist x u1 * (dist u0 u1 * A)) := by
    have h : inner ℝ (x - u1) (u0 - u1) ≥ dist x u1 * (dist u0 u1 * A) := by
      rw [inner_eq_dot]
      have h2 := hc2
      rw [mul_assoc] at h2
      exact h2
    have huv : (u0 - u1 : V3) = -(u1 - u0) := by abel
    rw [huv, inner_neg_right] at h
    linarith
  have hkey : inner ℝ (u1 - u0) (u1 - u0)
      ≥ dist x u0 * (dist u0 u1 * A) + dist x u1 * (dist u0 u1 * A) := by
    have hlin : inner ℝ (u1 - u0) (u1 - u0)
        = inner ℝ (x - u0) (u1 - u0) - inner ℝ (x - u1) (u1 - u0) := by
      have hsub := @inner_sub_left ℝ V3 _ _ _ (x - u0) (x - u1) (u1 - u0)
      have hab : (x - u0 : V3) - (x - u1) = u1 - u0 := by abel
      rwa [hab] at hsub
    rw [hlin]
    linarith
  have h1 : (dist x u0 + dist x u1) * (dist u0 u1 * A) ≤ dist u0 u1 * dist u0 u1 := by
    linarith [hkey, hself]
  -- `dist u0 u1 = A·(2√2)` turns the bound into `S·(L·A) ≤ k·(L·A)`
  have eL : dist u0 u1 * dist u0 u1 = (2 * Real.sqrt 2) * (dist u0 u1 * A) := by
    rw [hA.symm]
    ring
  rw [eL] at h1
  have hApos' : (0:ℝ) < A := by linarith [div_pos hLpos hk, hA]
  exact le_of_mul_le_mul_right h1 (mul_pos hLpos hApos')

/-- marchal3.hl:2184 `FINITE_EDGE_X2`. -/
theorem FINITE_EDGE_X2 (V : Set V3) (e : Set V3) (u0 u1 : V3) (hp : Packing V)
    (hs : saturated V) (he : e = {u0, u1}) :
    {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X}.Finite := by
  classical
  -- the finite index tuples: 4-point lists drawn from `V ∩ ball u0 4`
  have hVb : (V ∩ Metric.ball u0 4).Finite := p15_finite_inter_ball_at V u0 4 hp
  have hT : {ul : List V3 | ∃ a b c d : V3, a ∈ V ∩ Metric.ball u0 4 ∧
      b ∈ V ∩ Metric.ball u0 4 ∧ c ∈ V ∩ Metric.ball u0 4 ∧
      d ∈ V ∩ Metric.ball u0 4 ∧ ul = [a, b, c, d]}.Finite := by
    have hsub : {ul : List V3 | ∃ a b c d : V3, a ∈ V ∩ Metric.ball u0 4 ∧
        b ∈ V ∩ Metric.ball u0 4 ∧ c ∈ V ∩ Metric.ball u0 4 ∧
        d ∈ V ∩ Metric.ball u0 4 ∧ ul = [a, b, c, d]} ⊆
        (fun q : V3 × V3 × V3 × V3 => [q.1, q.2.1, q.2.2.1, q.2.2.2]) ''
        ((V ∩ Metric.ball u0 4) ×ˢ ((V ∩ Metric.ball u0 4) ×ˢ
          ((V ∩ Metric.ball u0 4) ×ˢ (V ∩ Metric.ball u0 4)))) := by
      intro l hl
      rw [Set.mem_setOf_eq] at hl
      obtain ⟨a, b, c, d, h0, h1', h2', h3', rfl⟩ := hl
      exact ⟨(a, b, c, d),
        Set.mem_prod.mpr ⟨h0, Set.mem_prod.mpr ⟨h1', Set.mem_prod.mpr ⟨h2', h3'⟩⟩⟩, rfl⟩
    exact Set.Finite.subset ((hVb.prod (hVb.prod (hVb.prod hVb))).image _) hsub
  have hsub : {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X} ⊆
      (fun t : ℕ × List V3 => mcell t.1 V t.2) ''
        ((Set.Iic (4 : ℕ)) ×ˢ
          {ul : List V3 | ∃ a b c d : V3, a ∈ V ∩ Metric.ball u0 4 ∧
            b ∈ V ∩ Metric.ball u0 4 ∧ c ∈ V ∩ Metric.ball u0 4 ∧
            d ∈ V ∩ Metric.ball u0 4 ∧ ul = [a, b, c, d]}) := by
    intro X hX
    obtain ⟨hm, hedge⟩ := hX
    simp only [mcellSet, Set.mem_setOf_eq] at hm
    obtain ⟨i, ul, hXmul, hbul⟩ := hm
    simp only [edgeX, Set.mem_setOf_eq] at hedge
    obtain ⟨w0, w1, he0, hw0, hw1, hwne⟩ := hedge
    have heq : {w0, w1} = {u0, u1} := he0.symm.trans he
    have hw0in : w0 ∈ ({u0, u1} : Set V3) := by rw [← heq]; exact Set.mem_insert w0 {w1}
    have hu0in : u0 ∈ ({w0, w1} : Set V3) := by rw [heq]; exact Set.mem_insert u0 {u1}
    have hu1in : u1 ∈ ({w0, w1} : Set V3) := by
      rw [heq]
      exact Set.mem_insert_of_mem u0 (Set.mem_singleton u1)
    have hu0vx : u0 ∈ VX V X := by
      rcases Set.mem_insert_iff.mp hu0in with h | h
      · rw [h]
        exact hw0
      · rcases Set.mem_singleton_iff.mp h with h
        rw [h]
        exact hw1
    by_cases hnull : nullSet X
    · exfalso
      have hvx0 : VX V X = ∅ := by rw [VX, if_pos hnull]
      rw [hvx0] at hu0vx
      simp at hu0vx
    -- extract the cell parameters chosen by `cellParams`
    have hwit : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 := by
      refine ⟨(if i ≤ 4 then i else 4, ul), ?_, hbul, ?_⟩
      · by_cases hle : i ≤ 4 <;> simp [hle]
      · by_cases hle : i ≤ 4
        · rw [if_pos hle, hXmul]
        · rw [if_neg hle]
          exact hXmul.trans ((MCELL_EXPLICIT i V ul).2.2.2.2 (by omega))
    have hspec := Classical.epsilon_spec
      (p := fun p : ℕ × List V3 => p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2) hwit
    obtain ⟨hk4, hbarp, hXp⟩ := hspec
    by_cases hk0 : (cellParams V X).1 = 0
    · exfalso
      have hvx0 : VX V X = ∅ := by rw [VX, if_neg hnull, if_pos hk0]
      rw [hvx0] at hu0vx
      simp at hu0vx
    · -- `u0` is a list point of the parameter list
      have hvx : VX V X =
          setOfList (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2) := by
        rw [VX, if_neg hnull, if_neg hk0]
      have hu0tr : u0 ∈ setOfList (truncateSimplex ((cellParams V X).1 - 1)
          (cellParams V X).2) := hvx ▸ hu0vx
      have hk4' : (cellParams V X).1 ≤ 4 := hk4
      have hk0' : (cellParams V X).1 ≠ 0 := hk0
      have hlen4 : (cellParams V X).2.length = 3 + 1 := hbarp.1
      have hinit := (TRUNCATE_SIMPLEX_INITIAL_SUBLIST ((cellParams V X).1 - 1)
        (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2)
          (cellParams V X).2).1
        ⟨rfl, by omega⟩
      obtain ⟨hsubl, -⟩ := hinit
      rcases hsubl with ⟨yl, hyl⟩
      have hu0list : u0 ∈ setOfList (cellParams V X).2 := by
        rw [hyl]
        exact List.mem_append_left _ hu0tr
      obtain ⟨a, b, c, d, hulp⟩ := BARV_3_EXPLICIT V (cellParams V X).2 hbarp
      have hball := p15_barV3ImpFinite2 hp hs hbarp hu0list
      have hpts : ∀ z ∈ setOfList (cellParams V X).2, z ∈ V ∩ Metric.ball u0 4 := by
        intro z hz
        exact ⟨BARV_SUBSET V 3 (cellParams V X).2 hbarp hz, hball hz⟩
      refine ⟨((cellParams V X).1, (cellParams V X).2),
        ⟨hk4, ⟨a, b, c, d, ?_, ?_, ?_, ?_, hulp⟩⟩, hXp.symm⟩
      · exact hpts a (by rw [hulp]; simp [setOfList])
      · exact hpts b (by rw [hulp]; simp [setOfList])
      · exact hpts c (by rw [hulp]; simp [setOfList])
      · exact hpts d (by rw [hulp]; simp [setOfList])
  exact Set.Finite.subset
    ((((Set.finite_Iic 4).prod hT).image (fun t : ℕ × List V3 => mcell t.1 V t.2))) hsub

/-! ## marchal3.hl:2304-2350: the LIFT_* continuity kit

HOL `lift : real -> real^1` is rendered as the constant `Fin 1`-vector
`fun _ : Fin 1 => f x`; domain specialized to arbitrary topological `X`
(this chapter only feeds `V3` through it). -/

/-- marchal3.hl:2304 `CONTINUOUS_ON_LIFT_DOT2`. -/
theorem CONTINUOUS_ON_LIFT_DOT2 {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → V3} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x : X => (fun _ : Fin 1 => f x ⬝ᵥ g x)) s := by
  show ContinuousOn (fun (x : X) (i : Fin 1) => f x ⬝ᵥ g x) s
  rw [continuousOn_pi]
  intro i
  exact p15_dot_contOn hf hg

/-- marchal3.hl:2316 `LIFT_MUL_CONTINUOUS_ON`. -/
theorem LIFT_MUL_CONTINUOUS_ON {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → ℝ} (hf : ContinuousOn (fun x : X => (fun _ : Fin 1 => f x)) s)
    (hg : ContinuousOn (fun x : X => (fun _ : Fin 1 => g x)) s) :
    ContinuousOn (fun x : X => (fun _ : Fin 1 => f x * g x)) s := by
  show ContinuousOn (fun (x : X) (i : Fin 1) => f x * g x) s
  rw [continuousOn_pi]
  intro i
  exact ((continuousOn_pi.mp hf) i).mul ((continuousOn_pi.mp hg) i)

/-- marchal3.hl:2324 `LIFT_DIV_CONTINUOUS_ON`. -/
theorem LIFT_DIV_CONTINUOUS_ON {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → ℝ} (hf : ContinuousOn (fun x : X => (fun _ : Fin 1 => f x)) s)
    (hg : ContinuousOn (fun x : X => (fun _ : Fin 1 => g x)) s)
    (h0 : ∀ x ∈ s, g x ≠ 0) :
    ContinuousOn (fun x : X => (fun _ : Fin 1 => f x / g x)) s := by
  show ContinuousOn (fun (x : X) (i : Fin 1) => f x / g x) s
  rw [continuousOn_pi]
  intro i
  exact ((continuousOn_pi.mp hf) i).div ((continuousOn_pi.mp hg) i) h0

/-- marchal3.hl:2335 `LIFT_DOT_CONTINUOUS_ON`. -/
theorem LIFT_DOT_CONTINUOUS_ON (a b : V3) (s : Set V3) :
    ContinuousOn (fun x : V3 => (fun _ : Fin 1 => (x - a) ⬝ᵥ b)) s := by
  show ContinuousOn (fun (x : V3) (i : Fin 1) => (x - a) ⬝ᵥ b) s
  rw [continuousOn_pi]
  intro i
  exact p15_dot_contOn (continuousOn_id.sub continuousOn_const) continuousOn_const

/-- marchal3.hl:2342 `LIFT_NORM_CONTINUOUS_ON`. -/
theorem LIFT_NORM_CONTINUOUS_ON (a : V3) (s : Set V3) :
    ContinuousOn (fun x : V3 => (fun _ : Fin 1 => norm (x - a))) s := by
  show ContinuousOn (fun (x : V3) (i : Fin 1) => norm (x - a)) s
  rw [continuousOn_pi]
  intro i
  exact (continuousOn_id.sub continuousOn_const).norm

/-! ## marchal3.hl:2352-2610: smallest-angle kit -/

/-- marchal3.hl:2352 `aff_ge_alt`. -/
def affGeAlt (s t : Set V3) (v : V3) : Prop :=
  ∃ f : V3 → ℝ, ∃ q : Set V3, q.Finite ∧ q ⊆ t ∧
    v = linCombo (s ∪ q) f ∧ (∀ w ∈ q, 0 ≤ f w) ∧ setSum (s ∪ q) f = 1

/-- marchal3.hl:2358 `smallest_angle_set`: the (choice of the) point of `s`
realizing the smallest angle at `u0` towards `u1`. -/
noncomputable def smallestAngleSet (s : Set V3) (u0 u1 : V3) : V3 :=
  Classical.epsilon fun x => x ∈ s ∧ ∀ y ∈ s,
    ((y - u0) ⬝ᵥ (u1 - u0)) / (norm (y - u0) * norm (u1 - u0)) ≤
      ((x - u0) ⬝ᵥ (u1 - u0)) / (norm (x - u0) * norm (u1 - u0))

/-- marchal3.hl:2367 `smallest_angle_line`. -/
noncomputable def smallestAngleLine (a b c d : V3) : V3 :=
  smallestAngleSet (convexHull ℝ {a, b}) c d


/-! ## marchal3.hl:2371-2620: smallest-angle theorems, ball8, finite mcell set 2 -/

/-- marchal3.hl:2371 `SMALLEST_ANGLE_LINE_EXISTS`. -/
theorem SMALLEST_ANGLE_LINE_EXISTS (a b u0 u1 : V3) (hu0 : u0 ≠ u1)
    (hu0K : u0 ∉ convexHull ℝ {a, b}) :
    ∃ x, x ∈ convexHull ℝ {a, b} ∧ ∀ y ∈ convexHull ℝ {a, b},
      ((y - u0) ⬝ᵥ (u1 - u0)) / (norm (y - u0) * norm (u1 - u0)) ≤
        ((x - u0) ⬝ᵥ (u1 - u0)) / (norm (x - u0) * norm (u1 - u0)) := by
  have hKfin : ({a, b} : Set V3).Finite := Set.Finite.insert a (Set.finite_singleton b)
  have hKcp : IsCompact (convexHull ℝ {a, b}) := Set.Finite.isCompact_convexHull ℝ hKfin
  have hKne : (convexHull ℝ {a, b}).Nonempty :=
    ⟨a, subset_convexHull ℝ _ (Set.mem_insert a _)⟩
  have hden : ∀ y ∈ convexHull ℝ {a, b}, norm (y - u0) * norm (u1 - u0) ≠ 0 := by
    intro y hy h0
    rcases mul_eq_zero.mp h0 with h | h
    · have hy2 : y = u0 := sub_eq_zero.mp (norm_eq_zero.mp h)
      rw [hy2] at hy
      exact hu0K hy
    · exact hu0 (sub_eq_zero.mp (norm_eq_zero.mp h)).symm
  have hcont : ContinuousOn (fun y : V3 =>
      ((y - u0) ⬝ᵥ (u1 - u0)) / (norm (y - u0) * norm (u1 - u0)))
      (convexHull ℝ {a, b}) :=
    (p15_dot_contOn (continuousOn_id.sub continuousOn_const) continuousOn_const).div
      (((continuousOn_id.sub continuousOn_const).norm).mul continuousOn_const)
      (fun y hy => hden y hy)
  obtain ⟨x, hxK, hmax⟩ := hKcp.exists_isMaxOn hKne hcont
  exact ⟨x, hxK, fun y hy => hmax hy⟩

/-- marchal3.hl:2419 `SMALLEST_ANGLE_IN_CONVEX_HULL`. -/
theorem SMALLEST_ANGLE_IN_CONVEX_HULL (m n p q x : V3) (hpq : p ≠ q)
    (hp : p ∉ convexHull ℝ {m, n}) (hx : x = smallestAngleLine m n p q) :
    x ∈ convexHull ℝ {m, n} := by
  have hex := SMALLEST_ANGLE_LINE_EXISTS m n p q hpq hp
  rw [hx, smallestAngleLine, smallestAngleSet]
  exact (Classical.epsilon_spec hex).1

/-- marchal3.hl:2438 `SMALLEST_ANGLE_LINE_PROPERTY`. -/
theorem SMALLEST_ANGLE_LINE_PROPERTY (m n u0 u1 x y : V3) (hu0 : u0 ≠ u1)
    (hu0K : u0 ∉ convexHull ℝ {m, n}) (hx : x = smallestAngleLine m n u0 u1)
    (hy : y ∈ convexHull ℝ {m, n}) :
    ((y - u0) ⬝ᵥ (u1 - u0)) / (norm (y - u0) * norm (u1 - u0)) ≤
      ((x - u0) ⬝ᵥ (u1 - u0)) / (norm (x - u0) * norm (u1 - u0)) := by
  have hex := SMALLEST_ANGLE_LINE_EXISTS m n u0 u1 hu0 hu0K
  rw [hx, smallestAngleLine, smallestAngleSet]
  exact (Classical.epsilon_spec hex).2 y hy

/-- marchal3.hl:2465 `MCELL_SUBSET_BALL8_1`. FILLED (GT-2 lane): the whole cell
lies in `ball (hdV ul) 4` — rogers cells via `ROGERS_SUBSET_VORONOI_CLOSED` +
saturation (`< 2`), the `j = 2` mutual-cone cell via `p15_cone_pair_bound`
(the cone parameter is `hl (trunc 1 ul)/√2 > 0`, `BARV_IMP_HL_1_POS_LT`), the
`j = 3` hull via `MXI_EXPLICIT` (mxi at distance `√2` from the head), and the
`j = 4` hull via `p15_barV3ImpFinite2` — then `dist v x < 4 + 4 = 8`. -/
private theorem p15_mcell_subset_ball4_hd (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) :
    ∀ j : ℕ, j ≤ 4 → mcell j V ul ⊆ Metric.ball (hdV ul) 4 := by
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hb
  have hhdmem : hdV ul ∈ setOfList ul :=
    HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega)
  have hlist : setOfList ul ⊆ Metric.ball (hdV ul) 4 :=
    p15_barV3ImpFinite2 hp hs hb hhdmem
  have homega : ∀ t : ℕ, t ≤ 3 → omegaListN V ul t ∈
      Metric.ball (hdV ul) 2 := by
    intro t ht
    refine Metric.mem_ball.mpr ?_
    rw [dist_comm]
    exact p15_omega_dist_hd V ul hp hs hb t ht
  have hrogers : rogers V ul ⊆ Metric.ball (hdV ul) 2 := by
    rw [ROGERS_EXPLICIT V ul hs hp hb]
    refine convexHull_min ?_ (convex_ball _ _)
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact homega 0 (by omega)
    · rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact homega 1 (by omega)
      · rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact homega 2 (by omega)
        · rcases Set.mem_singleton_iff.mp hz with rfl
          exact homega 3 (by omega)
  have htr1 : truncateSimplex 1 ul = [u0, u1] := by
    rw [hul]
    exact (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2
  have htr2 : truncateSimplex 2 ul = [u0, u1, u2] := by
    rw [hul]
    exact (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have e0 : hdV ul = u0 := by rw [hul]; rfl
  have e1 : hdV ul.tail = u1 := by rw [hul]; rfl
  have hhl1 : 0 < hl (truncateSimplex 1 ul) := BARV_IMP_HL_1_POS_LT V ul hs hp hb
  have hHL2 : hl (truncateSimplex 1 ul) = dist u0 u1 / 2 := by rw [htr1, HL_2]
  have hLpos : 0 < dist u0 u1 := by rw [hHL2] at hhl1; linarith
  have hAeq : ∀ A : ℝ, A = hl (truncateSimplex 1 ul) / Real.sqrt 2 →
      A * (2 * Real.sqrt 2) = dist u0 u1 := by
    intro A hA
    rw [hA, hHL2]
    field_simp
  have hq : Real.sqrt 2 < 2 := by
    have hq2 := Real.sqrt_lt_sqrt (x := 2) (y := 4) (by norm_num) (by norm_num)
    rwa [show Real.sqrt 4 = 2 from by norm_num] at hq2
  intro j hj
  rcases Nat.lt_or_ge j 1 with h0 | h0
  · have hj0 : j = 0 := by omega
    rw [hj0, (MCELL_EXPLICIT 0 V ul).1]
    intro x hx
    rw [mcell0, Set.mem_sdiff] at hx
    refine Metric.mem_ball.mpr ?_
    have h2 := p15_voronoi_dist_lt2 hs
      (ROGERS_SUBSET_VORONOI_CLOSED V ul hs hp hb hx.1)
    linarith
  rcases Nat.lt_or_ge j 2 with h1 | h1
  · have hj1 : j = 1 := by omega
    rw [hj1, (MCELL_EXPLICIT 1 V ul).2.1]
    intro x hx
    rw [mcell1] at hx
    split_ifs at hx
    · rw [Set.mem_sdiff] at hx
      refine Metric.mem_ball.mpr ?_
      have h2 := p15_voronoi_dist_lt2 hs
        (ROGERS_SUBSET_VORONOI_CLOSED V ul hs hp hb hx.1.1)
      linarith
    · simp at hx
  rcases Nat.lt_or_ge j 3 with h2c | h2c
  · -- j = 2: the mutual-cone cell; bounded by cone arithmetic
    have hj2 : j = 2 := by omega
    rw [hj2, (MCELL_EXPLICIT 2 V ul).2.2.1]
    intro x hx
    rw [mcell2] at hx
    split_ifs at hx with hcond
    · simp only [] at hx
      set A : ℝ := hl (truncateSimplex 1 ul) / Real.sqrt 2 with hAdef
      obtain ⟨⟨hc1, hc2⟩, -⟩ := hx
      simp only [rconeGe, Set.mem_setOf_eq] at hc1 hc2
      rw [e0, e1] at hc1 hc2
      have hself : inner ℝ (u1 - u0) (u1 - u0) = dist u0 u1 * dist u0 u1 := by
        rw [real_inner_self_eq_norm_sq, ← dist_eq_norm (u1) (u0), dist_comm u1 u0,
          pow_two]
      have hxS : dist x u0 + dist x u1 ≤ 2 * Real.sqrt 2 :=
        p15_cone_pair_bound hLpos hself (hAeq A hAdef) hc1 hc2
      rw [e0]
      refine Metric.mem_ball.mpr ?_
      have hdn : (0:ℝ) ≤ dist x u1 := dist_nonneg
      linarith
    · simp at hx
  rcases Nat.lt_or_ge j 4 with h3 | h3
  · -- j = 3: the hull of the first three list points and `mxi`
    have hj3 : j = 3 := by omega
    rw [hj3, (MCELL_EXPLICIT 3 V ul).2.2.2.1]
    intro x hx
    rw [mcell3] at hx
    split_ifs at hx with hcond
    · obtain ⟨w1, w2⟩ := hcond
      obtain ⟨s, -, hsdist, hsmxi⟩ :=
        MXI_EXPLICIT V ul u0 u1 u2 u3 hs hp hb hul w1 w2
      have hgen : setOfList (truncateSimplex 2 ul) ∪ {mxi V ul} ⊆
          Metric.ball (hdV ul) 4 := by
        intro z hz
        rw [Set.mem_union] at hz
        rcases hz with hz | hz
        · rw [htr2, setOfList] at hz
          rcases List.mem_cons.mp hz with h | h
          · exact hlist (by rw [h]; simp [setOfList, hul])
          · rcases List.mem_cons.mp h with h | h
            · exact hlist (by rw [h]; simp [setOfList, hul])
            · rcases List.mem_cons.mp h with h | h
              · exact hlist (by rw [h]; simp [setOfList, hul])
              · exact absurd h (by simp)
        · rcases Set.mem_singleton_iff.mp hz with rfl
          rw [hsmxi] at hsdist
          rw [Metric.mem_ball, dist_comm, hsdist]
          linarith
      exact convexHull_min hgen (convex_ball _ _) hx
    · simp at hx
  · -- j = 4: the tetrahedron hull
    have hj4 : j = 4 := by omega
    rw [hj4, (MCELL_EXPLICIT 4 V ul).2.2.2.2 (le_refl 4)]
    intro x hx
    rw [mcell4] at hx
    split_ifs at hx
    · exact convexHull_min (fun z hz => hlist hz) (convex_ball _ _) hx
    · simp at hx

/-- marchal3.hl:2465 `MCELL_SUBSET_BALL8_1`. -/
theorem MCELL_SUBSET_BALL8_1 (v : V3) (ul : List V3) (i : ℕ) (V : Set V3)
    (hi : i ≤ 4) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hv : v ∈ mcell i V ul) : mcell i V ul ⊆ Metric.ball v 8 := by
  have h4 := p15_mcell_subset_ball4_hd V ul hp hs hb i hi
  intro x hx
  have hv' : dist v (hdV ul) < 4 := Metric.mem_ball.mp (h4 hv)
  have hx' : dist x (hdV ul) < 4 := Metric.mem_ball.mp (h4 hx)
  refine Metric.mem_ball.mpr ?_
  have t := dist_triangle v (hdV ul) x
  rw [dist_comm (hdV ul) x] at t
  have t2 := dist_comm x v
  linarith

/-- marchal3.hl:2585 `MCELL_SUBSET_BALL8`. -/
theorem MCELL_SUBSET_BALL8 (v : V3) (ul : List V3) (i : ℕ) (V : Set V3)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hv : v ∈ mcell i V ul) : mcell i V ul ⊆ Metric.ball v 8 := by
  rcases Nat.lt_or_ge i 4 with h4 | h4
  · exact MCELL_SUBSET_BALL8_1 v ul i V (by omega) hp hs hb hv
  · have hEq : mcell i V ul = mcell 4 V ul := by
      unfold mcell
      simp [show i ≠ 0 from by omega, show i ≠ 1 from by omega,
        show i ≠ 2 from by omega, show i ≠ 3 from by omega]
    rw [hEq]
    exact MCELL_SUBSET_BALL8_1 v ul 4 V (le_refl 4) hp hs hb (by rw [hEq] at hv; exact hv)

/-- marchal3.hl:2602 `FINITE_MCELL_SET_LEMMA_2`. HOL route verbatim: rescale
the center to the origin (`FINITE_MCELL_SET_LEMMA` with radius `‖s‖ + r`) and
shrink via `‖x‖ ≤ ‖x - s‖ + ‖s‖`. -/
theorem FINITE_MCELL_SET_LEMMA_2 (V : Set V3) (r : ℝ) (s : V3) (hp : Packing V)
    (hs : saturated V) : {X : Set V3 | X ⊆ Metric.ball s r ∧ X ∈ mcellSet V}.Finite := by
  refine Set.Finite.subset (FINITE_MCELL_SET_LEMMA V (‖s‖ + r) hp hs) ?_
  intro X hX
  refine ⟨fun x hx => ?_, hX.2⟩
  have hball : ‖x - s‖ < r := hX.1 hx
  have htri : ‖x‖ ≤ ‖x - s‖ + ‖s‖ := by
    calc ‖x‖ = ‖(x - s) + s‖ := by congr 1; abel
      _ ≤ ‖x - s‖ + ‖s‖ := norm_add_le _ _
  have hlt : dist x 0 < ‖s‖ + r := by
    rw [dist_eq_norm]
    simp only [sub_zero]
    linarith
  exact Metric.mem_ball.2 hlt


end Kepler.Text
