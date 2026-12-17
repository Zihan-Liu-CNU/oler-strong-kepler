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
# Marchal Cells: Conic-Cap Positivity and Measurability

Flyspeck source: `packing/marchal3.hl` (lines 2623–3671).

Develops collinearity, coplanarity, linear-independence, and affine-box volume-transport
bridges to prove positivity of conic caps intersected with wedges, half-open affine hulls,
and 4-point convex hulls (`CONIC_CAP_WEDGE_EQ_0`, `CONIC_CAP_AFF_GT_EQ_0`,
`CONIC_CAP_INTER_CONVEX_HULL_4_GT_0`), along with `MEASURABLE_BALL_AFF_GE` and
finite list/product lemmas (`FINITE_LIST_KY_LEMMA_2`, `FINITE_SET_PRODUCT_KY_LEMMA`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Kit A: Collinearity and coplanarity bridges -/

/-- Explicit three-point affine combination belongs to the three-point affine span. -/
private theorem p15_span_triple {x p q y : V3} {c h : ℝ}
    (hy : y = x + c • (q - x) + h • (p - x)) :
    y ∈ (affineSpan ℝ ({x, p, q} : Set V3) : Set V3) := by
  have hxS : x ∈ affineSpan ℝ ({x, p, q} : Set V3) := mem_affineSpan ℝ (by simp)
  have hpS : p ∈ affineSpan ℝ ({x, p, q} : Set V3) := mem_affineSpan ℝ (by simp)
  have hqS : q ∈ affineSpan ℝ ({x, p, q} : Set V3) := mem_affineSpan ℝ (by simp)
  have hd3 : c • (q - x) ∈ (affineSpan ℝ ({x, p, q} : Set V3)).direction :=
    Submodule.smul_mem _ c (AffineSubspace.vsub_mem_direction hqS hxS)
  have hd4 : h • (p - x) ∈ (affineSpan ℝ ({x, p, q} : Set V3)).direction :=
    Submodule.smul_mem _ h (AffineSubspace.vsub_mem_direction hpS hxS)
  have hd5 : c • (q - x) + h • (p - x) ∈ (affineSpan ℝ ({x, p, q} : Set V3)).direction :=
    Submodule.add_mem _ hd3 hd4
  have hval : y = h • (p - x) +ᵥ (c • (q - x) +ᵥ x) := by
    rw [hy, vadd_eq_add, vadd_eq_add]
    abel
  rw [hval]
  exact AffineSubspace.vadd_mem_of_mem_direction hd4
    (AffineSubspace.vadd_mem_of_mem_direction hd3 hxS)

/-- For distinct points, `Collinear3` is equivalent to membership in the two-point affine span. -/
private theorem p15_coll3_iff_span {v0 v1 y : V3} (hv0v1 : v0 ≠ v1) :
    Collinear3 v0 v1 y ↔
      y ∈ (affineSpan ℝ ({v0, v1} : Set V3) : Set V3) := by
  constructor
  · intro hc
    by_cases hy0 : y = v0
    · rw [hy0]; exact left_mem_affineSpan_pair _ _ _
    by_cases hy1 : y = v1
    · rw [hy1]; exact right_mem_affineSpan_pair _ _ _
    obtain ⟨c, hsmul⟩ := (collinear3_iff_smul (w := v1) (v := v0) hv0v1.symm).mp hc
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨c, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    exact (sub_eq_iff_eq_add.mp hsmul).symm
  · intro hy
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
    by_cases hy1 : y = v1
    · rw [hy1]; exact collinear3_pair_right (v0 := v0) (v1 := v1) rfl
    have hsmul : y - v0 = r • (v1 - v0) := by
      rw [← hr]
      simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    exact (collinear3_iff_smul (w := v1) (v := v0) hv0v1.symm).mpr ⟨r, hsmul⟩

/-- Four points are coplanar when the first three are collinear. -/
private theorem p15_copl_of_collL {u0 u1 w1 w2 : V3} (hc : Collinear3 u0 u1 w1) :
    Coplanar ({u0, u1, w1, w2} : Set V3) := by
  by_cases h01 : u0 = u1
  · subst h01
    have hset : ({u0, u0, w1, w2} : Set V3) = {u0, w1, w2} := by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact coplanar_triple u0 w1 w2
  · refine ⟨u0, u1, w2, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · refine affineSpan_mono ℝ (fun q hq => ?_) ((p15_coll3_iff_span h01).mp hc)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      tauto
    · exact mem_affineSpan ℝ (by simp)

/-- Four points are coplanar when the first, second, and fourth are collinear. -/
private theorem p15_copl_of_collR {u0 u1 w1 w2 : V3} (hc : Collinear3 u0 u1 w2) :
    Coplanar ({u0, u1, w1, w2} : Set V3) := by
  by_cases h01 : u0 = u1
  · subst h01
    have hset : ({u0, u0, w1, w2} : Set V3) = {u0, w1, w2} := by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact coplanar_triple u0 w1 w2
  · refine ⟨u0, u1, w1, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · refine affineSpan_mono ℝ (fun q hq => ?_) ((p15_coll3_iff_span h01).mp hc)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢
      tauto

/-- `¬Coplanar {u0,u1,w1,w2} ⟹ ¬Collinear3 u0 u1 w1`。 -/
private theorem p15_nc1 {u0 u1 w1 w2 : V3}
    (hcop : ¬ Coplanar ({u0, u1, w1, w2} : Set V3)) : ¬ Collinear3 u0 u1 w1 :=
  fun hc => hcop (p15_copl_of_collL hc)

/-- `¬Coplanar {u0,u1,w1,w2} ⟹ ¬Collinear3 u0 u1 w2`。 -/
private theorem p15_nc2 {u0 u1 w1 w2 : V3}
    (hcop : ¬ Coplanar ({u0, u1, w1, w2} : Set V3)) : ¬ Collinear3 u0 u1 w2 :=
  fun hc => hcop (p15_copl_of_collR hc)

/-- `¬Coplanar ⟹ u0 ≠ u1`。 -/
private theorem p15_u0neu1 {u0 u1 w1 w2 : V3}
    (hcop : ¬ Coplanar ({u0, u1, w1, w2} : Set V3)) : u0 ≠ u1 := by
  intro he
  apply hcop
  subst he
  have hset : ({u0, u0, w1, w2} : Set V3) = {u0, w1, w2} := by
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hset]
  exact coplanar_triple u0 w1 w2

/-- `affGt {z, w} {w1}` is contained in `affineSpan ℝ {z, w, w1}`. -/
private theorem p15_affGtPair_subset_span {z w w1 : V3}
    (h1 : ¬ Collinear3 z w w1) :
    affGt ({z, w} : Set V3) {w1} ⊆ affineSpan ℝ ({z, w, w1} : Set V3) := by
  have hzw : z ≠ w := fun he => h1 (collinear3_of_eq he.symm)
  have hw1z : w1 ≠ z := fun he => h1 (collinear3_pair_left he)
  have hw1w : w1 ≠ w := fun he => h1 (collinear3_pair_right he)
  intro p hp
  obtain ⟨c, hc, h, hpeq⟩ :=
    (affGt_pair_iff (v0 := z) (v1 := w) (x := w1) (y := p) hzw hw1z hw1w).mp hp
  refine p15_span_triple (x := z) (p := w) (q := w1) (c := c) (h := h) ?_
  rw [show p = (p - z) + z by abel, hpeq]
  abel

/-- Four points are coplanar when `w2 ∈ affGt {v0, v1} {w1}`. -/
private theorem p15_copl_of_affGt {v0 v1 w1 w2 : V3}
    (h1 : ¬ Collinear3 v0 v1 w1) (hmem : w2 ∈ affGt ({v0, v1} : Set V3) {w1}) :
    Coplanar ({v0, v1, w1, w2} : Set V3) := by
  refine ⟨v0, v1, w1, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact mem_affineSpan ℝ (by simp)
  · exact mem_affineSpan ℝ (by simp)
  · exact mem_affineSpan ℝ (by simp)
  · exact p15_affGtPair_subset_span h1 hmem

/-- Four points are coplanar when `azim v0 v1 w1 w2 = 0`. -/
private theorem p15_copl_of_azim_zero {v0 v1 w1 w2 : V3}
    (hcop : ¬ Coplanar ({v0, v1, w1, w2} : Set V3)) : azim v0 v1 w1 w2 ≠ 0 := by
  intro h0
  have h1 := p15_nc1 hcop
  have h2 := p15_nc2 hcop
  have hmem : w2 ∈ affGt ({v0, v1} : Set V3) {w1} :=
    (azim_eq_zero_iff_alt h1 h2).mp h0
  exact hcop (p15_copl_of_affGt h1 hmem)

/-! ## Kit B: Non-coplanarity implies linear independence -/

/-- Nonzero scalar multiplication on `V3` is injective. -/
private theorem p15_smulR_inj {c : ℝ} (hc : c ≠ 0) :
    Function.Injective ((c • ·) : V3 → V3) := by
  intro x y hxy
  have h1 : (c:ℝ) • x = (c:ℝ) • y := hxy
  have h2 : c⁻¹ • ((c:ℝ) • x) = c⁻¹ • ((c:ℝ) • y) := by rw [h1]
  rw [inv_smul_smul₀ hc, inv_smul_smul₀ hc] at h2
  exact h2

/-- Non-coplanarity of `{u0, u1, w1, w2}` implies linear independence of the difference vectors. -/
private theorem p15_li_of_ncopl {u0 u1 w1 w2 : V3}
    (hcop : ¬ Coplanar ({u0, u1, w1, w2} : Set V3)) :
    LinearIndependent ℝ ![u1 - u0, w1 - u0, w2 - u0] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • (u1 - u0) + g 1 • (w1 - u0) + g 2 • (w2 - u0) = 0 := by
    simpa [Fin.sum_univ_three] using hg
  by_cases h0 : g 0 = 0
  · by_cases h1 : g 1 = 0
    · by_cases h2 : g 2 = 0
      · intro i; fin_cases i <;> assumption
      · -- w2 = u0 collapses to three points
        rw [h0, h1] at hsum
        simp only [zero_smul, zero_add] at hsum
        have hw2 : w2 = u0 := by
          rcases smul_eq_zero.mp hsum with h | h
          · exact absurd h h2
          · exact sub_eq_zero.mp h
        have hc1 : Coplanar ({u0, u1, w1, w2} : Set V3) := by
          have hset : ({u0, u1, w1, w2} : Set V3) = {u0, u1, w1} := by
            rw [hw2]
            ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [hset]
          exact coplanar_triple u0 u1 w1
        exact absurd hc1 hcop
    · -- w1 = u0 + (−g2/g1)•(w2−u0) ∈ affineSpan {u0, u1, w2}
      rw [h0, zero_smul, zero_add] at hsum
      have hmove : g 1 • (w1 - u0) = -(g 2 • (w2 - u0)) :=
        eq_neg_of_add_eq_zero_left hsum
      have hne1 : (g 1 : ℝ) ≠ 0 := h1
      have hrel : w1 - u0 = (-g 2 / g 1) • (w2 - u0) := by
        have hsc : (g 1:ℝ) * (-g 2 / g 1) = -g 2 := by field_simp
        have hstep : (g 1:ℝ) • (w1 - u0)
            = (g 1:ℝ) • ((-g 2 / g 1) • (w2 - u0)) := by
          rw [smul_smul, hsc, neg_smul]
          exact hmove
        exact p15_smulR_inj hne1 hstep
      have hc1 : Coplanar ({u0, u1, w1, w2} : Set V3) := by
        refine ⟨u0, u1, w2, fun p hp => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact mem_affineSpan ℝ (by simp)
        · exact mem_affineSpan ℝ (by simp)
        · refine p15_span_triple (x := u0) (p := u1) (q := w2) (c := -g 2 / g 1)
            (h := 0) ?_
          rw [zero_smul, add_zero, ← hrel]
          abel
        · exact mem_affineSpan ℝ (by simp)
      exact absurd hc1 hcop
  · -- u1 = u0 + (−g1/g0)•(w1−u0) + (−g2/g0)•(w2−u0) ∈ affineSpan {u0, w1, w2}
    have hmove : g 0 • (u1 - u0) = -(g 1 • (w1 - u0) + g 2 • (w2 - u0)) := by
      have h2 : g 0 • (u1 - u0) + (g 1 • (w1 - u0) + g 2 • (w2 - u0)) = 0 := by
        rw [← add_assoc]; exact hsum
      exact eq_neg_of_add_eq_zero_left h2
    have hne0 : (g 0 : ℝ) ≠ 0 := h0
    have hrel : u1 - u0 = (-g 1 / g 0) • (w1 - u0) + (-g 2 / g 0) • (w2 - u0) := by
      have hstep : (g 0:ℝ) • (u1 - u0)
          = (g 0:ℝ) • ((-g 1 / g 0) • (w1 - u0) + (-g 2 / g 0) • (w2 - u0)) := by
        have hsc1 : (g 0:ℝ) * (-g 1 / g 0) = -g 1 := by field_simp
        have hsc2 : (g 0:ℝ) * (-g 2 / g 0) = -g 2 := by field_simp
        rw [smul_add, smul_smul, smul_smul, hsc1, hsc2, neg_smul, neg_smul,
          ← neg_add]
        exact hmove
      exact p15_smulR_inj hne0 hstep
    have hc1 : Coplanar ({u0, u1, w1, w2} : Set V3) := by
      refine ⟨u0, w1, w2, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact mem_affineSpan ℝ (by simp)
      · refine p15_span_triple (x := u0) (p := w1) (q := w2) (c := -g 2 / g 0)
          (h := -g 1 / g 0) ?_
        rw [add_assoc,
          add_comm ((-g 2 / g 0) • (w2 - u0)) ((-g 1 / g 0) • (w1 - u0)), ← hrel]
        abel
      · exact mem_affineSpan ℝ (by simp)
      · exact mem_affineSpan ℝ (by simp)
    exact absurd hc1 hcop

/-! ## Kit C: Translation bridge and bisector point -/

private theorem p15_coll3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases h : a = x
  · rw [h]
    simp only [sub_self]
    constructor <;> intro _ <;> exact collinear3_of_eq rfl
  · have h' : a - x ≠ 0 := sub_ne_zero.mpr h
    rw [collinear3_iff_smul h, collinear3_iff_smul h']
    simp only [sub_zero]

private theorem p15_azimSubSpec {x a b c : V3} {θ : ℝ} :
    AzimSpec x a b c θ ↔ AzimSpec 0 (a - x) (b - x) (c - x) θ := by
  unfold AzimSpec
  simp only [sub_zero, sub_ne_zero]
  have hd : dist a x = dist (a - x) 0 := by rw [dist_eq_norm, dist_eq_norm, sub_zero]
  rw [hd]

private theorem p15_azim_sub_self (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  unfold azim
  rw [p15_coll3_zero_sub (x := x) (a := a) (b := b),
    p15_coll3_zero_sub (x := x) (a := a) (b := c)]
  have hpred : AzimSpec x a b c = AzimSpec 0 (a - x) (b - x) (c - x) :=
    funext fun _ => propext p15_azimSubSpec
  rw [hpred]

private theorem p15_azim_zero_of_collY (v0 v1 w y : V3) (h : Collinear3 v0 v1 y) :
    azim v0 v1 w y = 0 := by
  unfold azim
  exact if_pos (Or.inr h)

private theorem p15_smul_dot (t : ℝ) (a b : V3) : (t • a) ⬝ᵥ b = t * (a ⬝ᵥ b) := by
  rw [← inner_eq_dot, ← inner_eq_dot, real_inner_smul_left]

private theorem p15_add_dot (a b c : V3) : (a + b) ⬝ᵥ c = a ⬝ᵥ c + b ⬝ᵥ c := by
  rw [← inner_eq_dot, ← inner_eq_dot, ← inner_eq_dot, inner_add_left]

private theorem p15_dot_comm (a b : V3) : a ⬝ᵥ b = b ⬝ᵥ a := by
  rw [← inner_eq_dot, ← inner_eq_dot, real_inner_comm]

/-- Bisector point: for azimuth `θ ∈ (0, 2π)`, there exists `b` with `azim v0 v1 w1 b = θ / 2`,
`¬Collinear3 v0 v1 b`, and linearly independent difference vectors. -/
private theorem p15_bisector_exists {v0 v1 w1 w2 : V3}
    (h1 : ¬ Collinear3 v0 v1 w1) (h2 : ¬ Collinear3 v0 v1 w2)
    (h0 : 0 < azim v0 v1 w1 w2) :
    ∃ b : V3, azim v0 v1 w1 b = azim v0 v1 w1 w2 / 2 ∧
      ¬ Collinear3 v0 v1 b ∧
      LinearIndependent ℝ ![v1 - v0, w1 - v0, b - v0] := by
  have hv0v1 : v0 ≠ v1 := fun he => h1 (collinear3_of_eq he.symm)
  have hdne : v1 - v0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hv0v1)
  have hv1ne : (v1 : V3) ≠ v0 := Ne.symm hv0v1
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v1 - v0) hdne
  have hax : (v1 - v0 : V3) = dist v1 v0 • f3 := by
    rw [dist_eq_norm]
    exact halign
  have hax0 : (v1 - v0 : V3) = dist (v1 - v0) 0 • f3 := by
    rw [dist_eq_norm, sub_zero]
    exact halign
  obtain ⟨ψ, r1, r2, hr1, hr2, hz1, hz2⟩ := azim_frame_spec h1 h2 hon hax hv1ne
  set b : V3 := v0 + (Real.cos (ψ + azim v0 v1 w1 w2 / 2)) • f1
    + (Real.sin (ψ + azim v0 v1 w1 w2 / 2)) • f2 with hbdef
  have hbv : b - v0 = (Real.cos (ψ + azim v0 v1 w1 w2 / 2)) • f1
      + (Real.sin (ψ + azim v0 v1 w1 w2 / 2)) • f2 := by rw [hbdef]; abel
  have hf11 : (f1 : V3) ⬝ᵥ f1 = 1 := hon.1
  have hf22 : (f2 : V3) ⬝ᵥ f2 = 1 := hon.2.1
  have hf12 : (f1 : V3) ⬝ᵥ f2 = 0 := hon.2.2.2.1
  have hf21 : (f2 : V3) ⬝ᵥ f1 = 0 := by rw [p15_dot_comm]; exact hf12
  have hdot1 : ((Real.cos (ψ + azim v0 v1 w1 w2 / 2)) • f1
      + (Real.sin (ψ + azim v0 v1 w1 w2 / 2)) • f2 : V3) ⬝ᵥ f1
      = Real.cos (ψ + azim v0 v1 w1 w2 / 2) := by
    rw [p15_add_dot, p15_smul_dot, p15_smul_dot, hf11, hf21]
    ring
  have hdot2 : ((Real.cos (ψ + azim v0 v1 w1 w2 / 2)) • f1
      + (Real.sin (ψ + azim v0 v1 w1 w2 / 2)) • f2 : V3) ⬝ᵥ f2
      = Real.sin (ψ + azim v0 v1 w1 w2 / 2) := by
    rw [p15_add_dot, p15_smul_dot, p15_smul_dot, hf12, hf22]
    ring
  have hzb : zOf f1 f2 (b - v0) = Complex.exp ((ψ + azim v0 v1 w1 w2 / 2 : ℝ) * Complex.I) := by
    rw [hbv]
    show _ + _ * Complex.I = _
    rw [hdot1, hdot2, Complex.exp_mul_I]
    push_cast
    ring
  have hax0' : v1 - v0 - 0 = dist (v1 - v0) 0 • f3 := by rw [sub_zero]; exact hax0
  have hbnc : ¬ Collinear3 0 (v1 - v0) (b - v0) := by
    rw [← zOf_ne_zero_iff (e1 := f1) (e2 := f2) (e3 := f3) hon hax0' hdne,
      show (b - v0) - 0 = b - v0 from by rw [sub_zero], hzb]
    exact Complex.exp_ne_zero _
  have haz : azim v0 v1 w1 b = azim v0 v1 w1 w2 / 2 := by
    rw [p15_azim_sub_self v0 v1 w1 b, azim_eq_ang_of_frame f1 f2 f3 hon hax0 hdne
      (fun hc => h1 (p15_coll3_zero_sub.mpr hc)) hbnc]
    have hdiv : (zOf f1 f2 (w1 - v0))⁻¹
        * Complex.exp ((ψ + azim v0 v1 w1 w2 / 2 : ℝ) * Complex.I)
        = ((r1 : ℝ)⁻¹ : ℂ) * Complex.exp ((azim v0 v1 w1 w2 / 2 : ℝ) * Complex.I) := by
      rw [hz1, exp_add_I]
      have hr1c : ((r1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr1.ne'
      have hE : Complex.exp ((ψ : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      field_simp
    rw [hzb, hdiv, ← Complex.ofReal_inv, ang_ofReal_mul_of_pos (by positivity),
      ang_exp_mul_I (by linarith [azim_nonneg v0 v1 w1 w2])
        (by linarith [azim_lt_two_pi v0 v1 w1 w2])]
  refine ⟨b, haz, ?_, ?_⟩
  · intro hc
    have hzz := haz
    rw [p15_azim_zero_of_collY v0 v1 w1 b hc] at hzz
    have hz2 : azim v0 v1 w1 w2 = 0 := by linarith
    exact h0.ne' hz2
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • (v1 - v0) + g 1 • (w1 - v0) + g 2 • (b - v0) = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have hzf : (v1 - v0 : V3) ⬝ᵥ f1 = 0 ∧ (v1 - v0 : V3) ⬝ᵥ f2 = 0 :=
      axis_perp hax hon
    have hzax : zOf f1 f2 (v1 - v0) = 0 := by
      show (v1 - v0 : V3) ⬝ᵥ f1 + (v1 - v0 : V3) ⬝ᵥ f2 * Complex.I = 0
      rw [hzf.1, hzf.2]
      simp
    have hz : ((g 1 : ℝ) : ℂ) * ((r1 : ℝ) : ℂ)
        + ((g 2 : ℝ) : ℂ) * Complex.exp ((azim v0 v1 w1 w2 / 2 : ℝ) * Complex.I) = 0 := by
      have hunit : Complex.exp ((-(ψ:ℝ)) * Complex.I)
          * Complex.exp ((ψ:ℝ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        push_cast
        simp
      have harg : (-(ψ:ℝ)) * Complex.I
          + ((ψ + azim v0 v1 w1 w2 / 2 : ℝ) * Complex.I)
          = (azim v0 v1 w1 w2 / 2 : ℝ) * Complex.I := by
        rw [Complex.ofReal_add]
        push_cast
        ring
      have hsplit : Complex.exp ((-(ψ:ℝ)) * Complex.I)
          * Complex.exp ((ψ + azim v0 v1 w1 w2 / 2 : ℝ) * Complex.I)
          = Complex.exp ((azim v0 v1 w1 w2 / 2 : ℝ) * Complex.I) := by
        rw [← Complex.exp_add, harg]
      have hE' : Complex.exp ((-(ψ:ℝ)) * Complex.I) * zOf f1 f2 (w1 - v0)
          = ((r1 : ℝ) : ℂ) := by
        rw [hz1, mul_left_comm, hunit, mul_one]
      have hz2' : Complex.exp ((-(ψ:ℝ)) * Complex.I)
          * (((g 1 : ℝ) : ℂ) * zOf f1 f2 (w1 - v0)
            + ((g 2 : ℝ) : ℂ) * Complex.exp ((ψ + azim v0 v1 w1 w2 / 2 : ℝ) * Complex.I))
          = ((g 1 : ℝ) : ℂ) * ((r1 : ℝ) : ℂ)
            + ((g 2 : ℝ) : ℂ) * Complex.exp ((azim v0 v1 w1 w2 / 2 : ℝ) * Complex.I) := by
        rw [mul_add, mul_left_comm, hE', mul_left_comm, hsplit]
      have h0' := congrArg (zOf f1 f2) hsum
      rw [zOf_add, zOf_add, zOf_smul, zOf_smul, zOf_smul, hzax, hzb] at h0'
      have hr0 : zOf f1 f2 0 = 0 := by simp [zOf]
      rw [hr0, mul_zero, zero_add] at h0'
      have h0'' := congrArg (fun z : ℂ => Complex.exp ((-(ψ:ℝ)) * Complex.I) * z) h0'
      rw [mul_zero] at h0''
      exact hz2'.symm.trans h0''
    have him : (g 2 : ℝ) * Real.sin (azim v0 v1 w1 w2 / 2) = 0 := by
      have hexp2 : Complex.exp ((azim v0 v1 w1 w2 / 2 : ℝ) * Complex.I)
          = Complex.cos ((azim v0 v1 w1 w2 / 2 : ℝ) : ℂ)
            + Complex.sin ((azim v0 v1 w1 w2 / 2 : ℝ) : ℂ) * Complex.I :=
        Complex.exp_mul_I _
      have h4 := congrArg Complex.im hz
      rw [hexp2] at h4
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im,
        Complex.ofReal_re, Complex.cos_ofReal_im, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
        Complex.I_im, zero_mul, zero_add, mul_zero, add_zero] at h4
      simpa using h4
    have hthpos : 0 < azim v0 v1 w1 w2 / 2 := by linarith
    have hthlt : azim v0 v1 w1 w2 / 2 < Real.pi := by
      have h2π := azim_lt_two_pi v0 v1 w1 w2
      linarith
    have hsin : Real.sin (azim v0 v1 w1 w2 / 2) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hthpos hthlt)
    have hg2 : g 2 = 0 := by
      rcases mul_eq_zero.mp him with h | h
      · exact h
      · exact absurd h hsin
    have hre : (g 1 : ℝ) * r1 = 0 := by
      have h're := congrArg Complex.re hz
      rw [hg2] at h're
      simpa [Complex.ofReal_zero, zero_mul, add_zero, Complex.I_re] using h're
    have hg1 : g 1 = 0 := by
      rcases mul_eq_zero.mp hre with h | h
      · exact h
      · exact absurd h hr1.ne'
    rw [hg1, hg2, zero_smul, zero_smul, add_zero, add_zero] at hsum
    rcases smul_eq_zero.mp hsum with h | h
    · intro i; fin_cases i <;> simp [h, hg1, hg2]
    · exact absurd h hdne


/-! ### Kit D: affine-box positivity (p15_box_pos; rebuilt from the GT-3a
continuation map, probe /tmp/gt3a_probeD.lean)

The `¬coplanar` box route: with `LinearIndependent ℝ ![u1 - u0, w1 - u0, w2 - u0]`
(Kit B) the parameter box `G = {v | coords > 0, C1, C2, ‖comboMap v‖ < r, sum < 1}`
is an open neighborhood-invariant region; `p15_mem_of_good` sends every good
parameter point into `conicCap ∩ affGt` and into `conicCap ∩ convexHull`, and the
volume of the image is `|det comboMap| * volume (ball vstar ε) > 0` by
`addHaar_image_linearMap` + `IsOpen.measure_pos` + translation invariance. -/

private def p15_bvec (u0 u1 w1 w2 : V3) : Fin 3 → V3 := ![u1 - u0, w1 - u0, w2 - u0]

private def p15_comboMap (u0 u1 w1 w2 : V3) : V3 →ₗ[ℝ] V3 where
  toFun v := ∑ i : Fin 3, (WithLp.ofLp v) i • p15_bvec u0 u1 w1 w2 i
  map_add' x y := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [WithLp.ofLp_smul, RingHom.id_apply]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, Pi.smul_apply, smul_eq_mul]

private theorem p15_comboMap_apply (u0 u1 w1 w2 : V3) (v : V3) :
    p15_comboMap u0 u1 w1 w2 v = ∑ i : Fin 3, (WithLp.ofLp v) i • p15_bvec u0 u1 w1 w2 i :=
  rfl

private theorem p15_zero_toLp : (WithLp.toLp 2 (0 : Fin 3 → ℝ) : V3) = 0 := by
  have h : (WithLp.toLp 2 (0 : Fin 3 → ℝ) : V3) = (0 : V3) := by
    ext i
    simp
  exact h

private theorem p15_comboMap_ker {u0 u1 w1 w2 : V3}
    (hli : LinearIndependent ℝ (p15_bvec u0 u1 w1 w2)) :
    LinearMap.ker (p15_comboMap u0 u1 w1 w2) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro x y hxy
  have h1 : p15_comboMap u0 u1 w1 w2 (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  rw [p15_comboMap_apply] at h1
  have hg := (Fintype.linearIndependent_iff.mp hli) (fun i => (WithLp.ofLp (x - y)) i) h1
  have h0 : (WithLp.ofLp (x - y)) = 0 := funext hg
  have hv : x - y = WithLp.toLp 2 (WithLp.ofLp (x - y)) := (WithLp.toLp_ofLp 2 _).symm
  exact sub_eq_zero.mp (by rw [hv, h0, p15_zero_toLp])

private theorem p15_comboMap_inj {u0 u1 w1 w2 : V3}
    (hli : LinearIndependent ℝ (p15_bvec u0 u1 w1 w2)) :
    Function.Injective (p15_comboMap u0 u1 w1 w2) :=
  LinearMap.ker_eq_bot.mp (p15_comboMap_ker hli)

private theorem p15_comboMap_det {u0 u1 w1 w2 : V3}
    (hli : LinearIndependent ℝ (p15_bvec u0 u1 w1 w2)) :
    LinearMap.det (p15_comboMap u0 u1 w1 w2) ≠ 0 := by
  have hinj := p15_comboMap_inj hli
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  have hbij : Function.Bijective (p15_comboMap u0 u1 w1 w2) := ⟨hinj, hsurj⟩
  have he : IsUnit (LinearMap.det (p15_comboMap u0 u1 w1 w2)) :=
    LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (p15_comboMap u0 u1 w1 w2) hbij)
  exact he.ne_zero

/-! ## scalar prelude: κ, c, distinctness -/

private theorem p15_kappa_exists {D E F a : ℝ} (hD : 0 < D) (hEF : 0 < E + F) (ha : a < 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ * D > E + F ∧ κ * D * (1 - a) > (1 + a) * (E + F) := by
  by_cases h1a : 0 < 1 + a
  · have hT : 0 < (1 - a) * D := by nlinarith
    have hTne : (1 - a) * D ≠ 0 := ne_of_gt hT
    have hnum : 0 < (2 * ((1 + a) * (E + F)) + (1 - a) * (D + 2 * (E + F))) := by
      have hA : 0 < (1 + a) * (E + F) := by nlinarith
      nlinarith
    refine ⟨(2 * ((1 + a) * (E + F)) + (1 - a) * (D + 2 * (E + F))) / ((1 - a) * D),
      div_pos hnum hT, ?_, ?_⟩
    · have hkey : (E + F) * (1 - a)
            < (2 * ((1 + a) * (E + F)) + (1 - a) * (D + 2 * (E + F)))
              / ((1 - a) * D) * D * (1 - a) := by
        rw [mul_assoc, mul_comm D (1 - a), div_mul_cancel₀ _ hTne]
        nlinarith
      exact lt_of_mul_lt_mul_right hkey (le_of_lt (by linarith))
    · rw [mul_assoc, mul_comm D (1 - a), div_mul_cancel₀ _ hTne]
      nlinarith
  · have hDne : (D:ℝ) ≠ 0 := ne_of_gt hD
    have hnum2 : 0 < D + E + F := by linarith
    have hκD : (D + E + F) / D * D = D + E + F := div_mul_cancel₀ _ hDne
    refine ⟨(D + E + F) / D, div_pos hnum2 hD, ?_, ?_⟩
    · rw [hκD]
      linarith
    · rw [hκD]
      have hn : (1 + a) * (E + F) ≤ 0 := by nlinarith
      have hp : 0 < (D + E + F) * (1 - a) := by nlinarith
      linarith

private theorem p15_c_exists {P Q r : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ c * P < 1 ∧ c * Q < r := by
  refine ⟨min (1 / (2 * P)) (r / (2 * Q)), lt_min (div_pos (by nlinarith) (by nlinarith))
    (div_pos (by nlinarith) (by nlinarith)), ?_, ?_⟩
  · have hle : min (1 / (2 * P)) (r / (2 * Q)) ≤ 1 / (2 * P) := min_le_left _ _
    have h1 : min (1 / (2 * P)) (r / (2 * Q)) * P ≤ (1 / (2 * P)) * P :=
      mul_le_mul_of_nonneg_right hle (le_of_lt hP)
    have h2 : (1 / (2 * P)) * P = 1 / 2 := by field_simp
    rw [h2] at h1
    linarith
  · have hle : min (1 / (2 * P)) (r / (2 * Q)) ≤ r / (2 * Q) := min_le_right _ _
    have h1 : min (1 / (2 * P)) (r / (2 * Q)) * Q ≤ (r / (2 * Q)) * Q :=
      mul_le_mul_of_nonneg_right hle (le_of_lt hQ)
    have h2 : (r / (2 * Q)) * Q = r / 2 := by field_simp
    rw [h2] at h1
    linarith

private theorem p15_ne_of_li {u0 u1 w1 w2 : V3}
    (hli : LinearIndependent ℝ (p15_bvec u0 u1 w1 w2)) :
    u0 ≠ u1 ∧ w1 ≠ u0 ∧ w1 ≠ u1 ∧ w2 ≠ u0 ∧ w2 ≠ u1 ∧ w1 ≠ w2 := by
  have hg := Fintype.linearIndependent_iff.mp hli
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have hz : ∑ j : Fin 3, (![1, 0, 0] : Fin 3 → ℝ) j • p15_bvec u0 u1 w1 w2 j = 0 := by
      rw [Fin.sum_univ_three]
      simp [p15_bvec, he]
    exact absurd (hg ![1, 0, 0] hz 0) (by simp)
  · intro he
    have hz : ∑ j : Fin 3, (![0, 1, 0] : Fin 3 → ℝ) j • p15_bvec u0 u1 w1 w2 j = 0 := by
      rw [Fin.sum_univ_three]
      simp [p15_bvec, he]
    exact absurd (hg ![0, 1, 0] hz 1) (by simp)
  · intro he
    have hz : ∑ j : Fin 3, (![1, -1, 0] : Fin 3 → ℝ) j • p15_bvec u0 u1 w1 w2 j = 0 := by
      rw [Fin.sum_univ_three]
      simp [p15_bvec, he]
    exact absurd (hg ![1, -1, 0] hz 0) (by simp)
  · intro he
    have hz : ∑ j : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) j • p15_bvec u0 u1 w1 w2 j = 0 := by
      rw [Fin.sum_univ_three]
      simp [p15_bvec, he]
    exact absurd (hg ![0, 0, 1] hz 2) (by simp)
  · intro he
    have hz : ∑ j : Fin 3, (![1, 0, -1] : Fin 3 → ℝ) j • p15_bvec u0 u1 w1 w2 j = 0 := by
      rw [Fin.sum_univ_three]
      simp [p15_bvec, he]
    exact absurd (hg ![1, 0, -1] hz 0) (by simp)
  · intro he
    have hz : ∑ j : Fin 3, (![0, 1, -1] : Fin 3 → ℝ) j • p15_bvec u0 u1 w1 w2 j = 0 := by
      rw [Fin.sum_univ_three]
      simp [p15_bvec, he]
    exact absurd (hg ![0, 1, -1] hz 1) (by simp)

/-! ## affGt membership by explicit f-sum -/

private theorem p15_mem_affGt {u0 u1 w1 w2 : V3} {x y z : ℝ} (hy : 0 < y) (hz : 0 < z)
    (h1 : u0 ≠ u1) (h2 : w1 ≠ u0) (h3 : w1 ≠ u1) (h4 : w2 ≠ u0) (h5 : w2 ≠ u1) (h6 : w1 ≠ w2) :
    (1 - x - y - z) • u0 + x • u1 + y • w1 + z • w2 ∈
      affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3) := by
  have hfin : (({u0, u1} : Set V3) ∪ {w1, w2}).Finite :=
    ((Set.finite_singleton u1).insert u0).union ((Set.finite_singleton w2).insert w1)
  set f : V3 → ℝ := fun p => if p = u0 then 1 - x - y - z else if p = u1 then x
    else if p = w1 then y else if p = w2 then z else 0 with hfdef
  have hTF : hfin.toFinset = ({u0, u1, w1, w2} : Finset V3) := by
    apply Finset.ext
    intro p
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hU0 : u0 ∉ insert u1 (insert w1 ({w2} : Finset V3)) := by
    simp [h1, Ne.symm h2, Ne.symm h4]
  have hU1 : u1 ∉ insert w1 ({w2} : Finset V3) := by
    simp [Ne.symm h3, Ne.symm h5]
  have hU2 : w1 ∉ ({w2} : Finset V3) := by simp [h6]
  have hifev : ∀ p : V3, f p = (if p = u0 then 1 - x - y - z else if p = u1 then x
    else if p = w1 then y else if p = w2 then z else 0) := fun p => rfl
  refine ⟨f, hfin, ?_, ?_, ?_⟩
  · rw [hTF, Finset.sum_insert hU0, Finset.sum_insert hU1, Finset.sum_insert hU2,
      Finset.sum_singleton]
    simp only [hifev]
    simp [h2, h3, h4, h5, Ne.symm h1, Ne.symm h6]
    abel
  · intro w hw
    have hw1 : 0 < f w1 := by
      rw [hifev]
      simp only [h2, h3]
      exact hy
    have hw2 : 0 < f w2 := by
      rw [hifev]
      simp only [h4, h5, Ne.symm h6]
      exact hz
    rcases Set.mem_insert_iff.mp hw with he | he
    · rw [he]; exact hw1
    · rw [Set.mem_singleton_iff.mp he]; exact hw2
  · rw [hTF, Finset.sum_insert hU0, Finset.sum_insert hU1, Finset.sum_insert hU2,
      Finset.sum_singleton]
    simp only [hifev]
    simp [h1, h2, h3, h4, h5, h6, Ne.symm h1, Ne.symm h6]
    ring

/-! ## convex hull membership -/

private theorem p15_mem_convexHull {u0 u1 w1 w2 : V3} {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hsum : x + y + z < 1) :
    (1 - x - y - z) • u0 + x • u1 + y • w1 + z • w2 ∈
      convexHull ℝ ({u0, u1, w1, w2} : Set V3) := by
  have hσpos : 0 < y + z := by linarith
  have hden : (1:ℝ) - (y + z) ≠ 0 := by linarith
  have hA : ((1 - x - y - z) / (1 - (y + z))) • u0 + (x / (1 - (y + z))) • u1
      ∈ segment ℝ u0 u1 := by
    refine ⟨(1 - x - y - z) / (1 - (y + z)), x / (1 - (y + z)),
      div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
      ?_, rfl⟩
    rw [← add_div, show (1 - x - y - z) + x = 1 - (y + z) from by ring, div_self hden]
  have hB : (y / (y + z)) • w1 + (z / (y + z)) • w2 ∈ segment ℝ w1 w2 := by
    refine ⟨y / (y + z), z / (y + z), div_nonneg (le_of_lt hy) hσpos.le,
      div_nonneg (le_of_lt hz) hσpos.le, ?_, rfl⟩
    rw [← add_div]
    exact div_self (by linarith)
  have hconv : Convex ℝ (convexHull ℝ ({u0, u1, w1, w2} : Set V3)) := convex_convexHull _ _
  have hAin : ((1 - x - y - z) / (1 - (y + z))) • u0 + (x / (1 - (y + z))) • u1 ∈
      convexHull ℝ ({u0, u1, w1, w2} : Set V3) :=
    (segment_subset_convexHull (by simp) (by simp)) hA
  have hBin : (y / (y + z)) • w1 + (z / (y + z)) • w2 ∈
      convexHull ℝ ({u0, u1, w1, w2} : Set V3) :=
    (segment_subset_convexHull (by simp) (by simp)) hB
  have hq : (1 - x - y - z) • u0 + x • u1 + y • w1 + z • w2
      = (1 - (y + z)) • (((1 - x - y - z) / (1 - (y + z))) • u0
          + (x / (1 - (y + z))) • u1)
        + (y + z) • ((y / (y + z)) • w1 + (z / (y + z)) • w2) := by
    rw [smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul,
      mul_comm (1 - (y + z)) ((1 - x - y - z) / (1 - (y + z))), div_mul_cancel₀ _ hden,
      mul_comm (1 - (y + z)) (x / (1 - (y + z))), div_mul_cancel₀ _ hden,
      mul_comm (y + z) (y / (y + z)), div_mul_cancel₀ _ hσpos.ne',
      mul_comm (y + z) (z / (y + z)), div_mul_cancel₀ _ hσpos.ne']
    abel
  have hseg : (1 - x - y - z) • u0 + x • u1 + y • w1 + z • w2
      ∈ segment ℝ (((1 - x - y - z) / (1 - (y + z))) • u0 + (x / (1 - (y + z))) • u1)
          ((y / (y + z)) • w1 + (z / (y + z)) • w2) :=
    ⟨1 - (y + z), y + z, by linarith, by linarith, by ring, hq.symm⟩
  exact (hconv.segment_subset hAin hBin) hseg


/-! ## membership of a good-coordinate point in cap/affGt/hull -/

private theorem p15_mem_of_good {u0 u1 w1 w2 v : V3} {r a x y z : ℝ} (hr : 0 < r)
    (h1 : u0 ≠ u1) (h2 : w1 ≠ u0) (h3 : w1 ≠ u1) (h4 : w2 ≠ u0) (h5 : w2 ≠ u1) (h6 : w1 ≠ w2)
    (hx : (WithLp.ofLp v) 0 = x) (hy : (WithLp.ofLp v) 1 = y) (hz : (WithLp.ofLp v) 2 = z)
    (hx0 : 0 < x) (hy0 : 0 < y) (hz0 : 0 < z)
    (hC1 : x * dist u0 u1 > y * dist u0 w1 + z * dist u0 w2)
    (hC2 : x * dist u0 u1 * (1 - a) > (1 + a) * (y * dist u0 w1 + z * dist u0 w2))
    (hball : ‖p15_comboMap u0 u1 w1 w2 v‖ < r) (hsum : x + y + z < 1) :
    u0 + p15_comboMap u0 u1 w1 w2 v ∈
        conicCap u0 u1 r a ∩ affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3) ∧
      u0 + p15_comboMap u0 u1 w1 w2 v ∈
        conicCap u0 u1 r a ∩ convexHull ℝ ({u0, u1, w1, w2} : Set V3) := by
  have hD : 0 < dist u0 u1 := dist_pos.mpr h1
  have hE : 0 < dist u0 w1 := dist_pos.mpr (Ne.symm h2)
  have hF : 0 < dist u0 w2 := dist_pos.mpr (Ne.symm h4)
  have hδ1low : -(dist u0 w1 * dist u0 u1) ≤ (w1 - u0) ⬝ᵥ (u1 - u0) := by
    have hcs : |(w1 - u0) ⬝ᵥ (u1 - u0)| ≤ dist u0 w1 * dist u0 u1 := by
      have h2 : (w1 - u0) ⬝ᵥ (u1 - u0) = inner ℝ (w1 - u0) (u1 - u0) :=
        (inner_eq_dot _ _).symm
      calc |(w1 - u0) ⬝ᵥ (u1 - u0)|
          = |inner ℝ (w1 - u0) (u1 - u0)| := by rw [h2]
        _ ≤ ‖(w1 - u0 : V3)‖ * ‖(u1 - u0 : V3)‖ := abs_real_inner_le_norm _ _
        _ = dist w1 u0 * dist u1 u0 := by rw [← dist_eq_norm, ← dist_eq_norm]
        _ = dist u0 w1 * dist u0 u1 := by rw [dist_comm w1 u0, dist_comm u1 u0]
    have hneg := neg_abs_le ((w1 - u0) ⬝ᵥ (u1 - u0))
    linarith
  have hδ2low : -(dist u0 w2 * dist u0 u1) ≤ (w2 - u0) ⬝ᵥ (u1 - u0) := by
    have hcs : |(w2 - u0) ⬝ᵥ (u1 - u0)| ≤ dist u0 w2 * dist u0 u1 := by
      have h2 : (w2 - u0) ⬝ᵥ (u1 - u0) = inner ℝ (w2 - u0) (u1 - u0) :=
        (inner_eq_dot _ _).symm
      calc |(w2 - u0) ⬝ᵥ (u1 - u0)|
          = |inner ℝ (w2 - u0) (u1 - u0)| := by rw [h2]
        _ ≤ ‖(w2 - u0 : V3)‖ * ‖(u1 - u0 : V3)‖ := abs_real_inner_le_norm _ _
        _ = dist w2 u0 * dist u1 u0 := by rw [← dist_eq_norm, ← dist_eq_norm]
        _ = dist u0 w2 * dist u0 u1 := by rw [dist_comm w2 u0, dist_comm u1 u0]
    have hneg := neg_abs_le ((w2 - u0) ⬝ᵥ (u1 - u0))
    linarith
  have h11 : (u1 - u0) ⬝ᵥ (u1 - u0) = dist u0 u1 * dist u0 u1 := by
    calc (u1 - u0) ⬝ᵥ (u1 - u0) = ‖(u1 - u0 : V3)‖ ^ 2 := (norm_sq_eq_dot _).symm
      _ = ‖u1 - u0‖ * ‖u1 - u0‖ := pow_two _
      _ = dist u1 u0 * dist u1 u0 := by rw [← dist_eq_norm]
      _ = dist u0 u1 * dist u0 u1 := by rw [dist_comm]
  have hcmb : p15_comboMap u0 u1 w1 w2 v = x • (u1 - u0) + y • (w1 - u0) + z • (w2 - u0) := by
    rw [p15_comboMap_apply, Fin.sum_univ_three, hx, hy, hz]
    simp [p15_bvec]
  have hdoteq : (p15_comboMap u0 u1 w1 w2 v) ⬝ᵥ (u1 - u0)
      = x * ((u1 - u0) ⬝ᵥ (u1 - u0)) + y * ((w1 - u0) ⬝ᵥ (u1 - u0))
        + z * ((w2 - u0) ⬝ᵥ (u1 - u0)) := by
    rw [hcmb, p15_add_dot, p15_add_dot, p15_smul_dot, p15_smul_dot, p15_smul_dot]
  have hnormUB : ‖p15_comboMap u0 u1 w1 w2 v‖
      ≤ x * dist u0 u1 + (y * dist u0 w1 + z * dist u0 w2) := by
    calc ‖p15_comboMap u0 u1 w1 w2 v‖
        = ‖x • (u1 - u0) + (y • (w1 - u0) + z • (w2 - u0))‖ := by rw [hcmb, add_assoc]
      _ ≤ ‖x • (u1 - u0)‖ + ‖y • (w1 - u0) + z • (w2 - u0)‖ := norm_add_le _ _
      _ ≤ ‖x • (u1 - u0)‖ + (‖y • (w1 - u0)‖ + ‖z • (w2 - u0)‖) :=
            add_le_add_right (norm_add_le _ _) _
      _ = x * dist u0 u1 + (y * dist u0 w1 + z * dist u0 w2) := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hx0,
            Real.norm_eq_abs, abs_of_pos hy0, Real.norm_eq_abs, abs_of_pos hz0,
            ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm u0 u1,
            dist_comm u0 w1, dist_comm u0 w2]
  -- hoisted shared facts
  have hδ1ge : -(y * dist u0 w1 * dist u0 u1) ≤ y * ((w1 - u0) ⬝ᵥ (u1 - u0)) := by
    have h := mul_le_mul_of_nonneg_left
      (show -(dist u0 w1 * dist u0 u1) ≤ (w1 - u0) ⬝ᵥ (u1 - u0) from hδ1low)
      (le_of_lt hy0)
    rwa [mul_neg, ← mul_assoc] at h
  have hδ2ge : -(z * dist u0 w2 * dist u0 u1) ≤ z * ((w2 - u0) ⬝ᵥ (u1 - u0)) := by
    have h := mul_le_mul_of_nonneg_left
      (show -(dist u0 w2 * dist u0 u1) ≤ (w2 - u0) ⬝ᵥ (u1 - u0) from hδ2low)
      (le_of_lt hz0)
    rwa [mul_neg, ← mul_assoc] at h
  rw [h11] at hdoteq
  -- cone membership
  have hconemem : u0 + p15_comboMap u0 u1 w1 w2 v ∈ rconeGt u0 u1 a := by
    have hdist : dist (u0 + p15_comboMap u0 u1 w1 w2 v) u0
        = ‖p15_comboMap u0 u1 w1 w2 v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
    have hsub : u0 + p15_comboMap u0 u1 w1 w2 v - u0 = p15_comboMap u0 u1 w1 w2 v := by
      rw [add_sub_cancel_left]
    show (u0 + p15_comboMap u0 u1 w1 w2 v - u0) ⬝ᵥ (u1 - u0)
      > dist (u0 + p15_comboMap u0 u1 w1 w2 v) u0 * dist u1 u0 * a
    rw [hsub, hdist, dist_comm u1 u0]
    by_cases ha0 : 0 ≤ a
    · have hR : ‖p15_comboMap u0 u1 w1 w2 v‖ * dist u0 u1 * a
          ≤ (x * dist u0 u1 + (y * dist u0 w1 + z * dist u0 w2)) * dist u0 u1 * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnormUB (le_of_lt hD))
          ha0
      have hs : 0 < x * dist u0 u1 - y * dist u0 w1 - z * dist u0 w2
          - a * (x * dist u0 u1 + (y * dist u0 w1 + z * dist u0 w2)) := by linarith
      have hkey := mul_pos hD hs
      have hprod : x * (dist u0 u1 * dist u0 u1)
          - y * dist u0 w1 * dist u0 u1 - z * dist u0 w2 * dist u0 u1
          - (x * dist u0 u1 + (y * dist u0 w1 + z * dist u0 w2)) * dist u0 u1 * a
          = dist u0 u1 * (x * dist u0 u1 - y * dist u0 w1 - z * dist u0 w2
            - a * (x * dist u0 u1 + (y * dist u0 w1 + z * dist u0 w2))) := by ring
      linarith
    · have ha0lt : a < 0 := lt_of_not_ge ha0
      have hDa : dist u0 u1 * a < 0 := by nlinarith
      have hR : ‖p15_comboMap u0 u1 w1 w2 v‖ * dist u0 u1 * a ≤ 0 := by
        nlinarith [norm_nonneg (p15_comboMap u0 u1 w1 w2 v), hDa]
      have hp : 0 < dist u0 u1 * (x * dist u0 u1 - y * dist u0 w1 - z * dist u0 w2) :=
        by nlinarith
      have hprod : x * (dist u0 u1 * dist u0 u1)
          - y * dist u0 w1 * dist u0 u1 - z * dist u0 w2 * dist u0 u1
          = dist u0 u1 * (x * dist u0 u1 - y * dist u0 w1 - z * dist u0 w2) := by ring
      linarith
  have hballmem : u0 + p15_comboMap u0 u1 w1 w2 v ∈ Metric.closedBall u0 r :=
    Metric.mem_closedBall.mpr (le_of_lt (by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hball))
  have hqform : u0 + p15_comboMap u0 u1 w1 w2 v
      = (1 - x - y - z) • u0 + x • u1 + y • w1 + z • w2 := by
    rw [hcmb]
    module
  have hcap : u0 + p15_comboMap u0 u1 w1 w2 v ∈ conicCap u0 u1 r a :=
    Set.mem_inter hballmem hconemem
  have haffmem : u0 + p15_comboMap u0 u1 w1 w2 v ∈
      affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3) := by
    rw [hqform]
    exact p15_mem_affGt hy0 hz0 h1 h2 h3 h4 h5 h6
  have hhullmem : u0 + p15_comboMap u0 u1 w1 w2 v ∈
      convexHull ℝ ({u0, u1, w1, w2} : Set V3) := by
    rw [hqform]
    exact p15_mem_convexHull hx0 hy0 hz0 hsum
  exact ⟨Set.mem_inter hcap haffmem, Set.mem_inter hcap hhullmem⟩


/-! ## the box-positivity main lemma -/

private theorem p15_norm_triple (b1 b2 b3 : V3) (x y z : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) :
    ‖x • b1 + y • b2 + z • b3‖ ≤ x * ‖b1‖ + (y * ‖b2‖ + z * ‖b3‖) := by
  calc ‖x • b1 + y • b2 + z • b3‖
      = ‖x • b1 + (y • b2 + z • b3)‖ := by rw [add_assoc]
    _ ≤ ‖x • b1‖ + ‖y • b2 + z • b3‖ := norm_add_le _ _
    _ ≤ ‖x • b1‖ + (‖y • b2‖ + ‖z • b3‖) := add_le_add_right (norm_add_le _ _) _
    _ = x * ‖b1‖ + (y * ‖b2‖ + z * ‖b3‖) := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hx,
          Real.norm_eq_abs, abs_of_pos hy, Real.norm_eq_abs, abs_of_pos hz]

private theorem p15_box_pos {u0 u1 w1 w2 : V3} {r a : ℝ} (hr : 0 < r) (ha : a < 1)
    (hli : LinearIndependent ℝ (p15_bvec u0 u1 w1 w2)) :
    0 < volume.real (conicCap u0 u1 r a ∩ affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3)) ∧
    0 < volume.real (conicCap u0 u1 r a ∩ convexHull ℝ ({u0, u1, w1, w2} : Set V3)) := by
  -- distinctness
  obtain ⟨hu0u1, hw1u0, hw1u1, hw2u0, hw2u1, hw1w2⟩ := p15_ne_of_li hli
  have hD : 0 < dist u0 u1 := dist_pos.mpr hu0u1
  have hE : 0 < dist u0 w1 := dist_pos.mpr (Ne.symm hw1u0)
  have hF : 0 < dist u0 w2 := dist_pos.mpr (Ne.symm hw2u0)
  -- scalar parameters
  obtain ⟨κ, hκ0, hκ1, hκ2⟩ :=
    p15_kappa_exists (D := dist u0 u1) (E := dist u0 w1) (F := dist u0 w2) hD
      (by linarith) ha
  obtain ⟨c, hc0, hc1, hc2⟩ :=
    p15_c_exists (P := κ + 2) (Q := κ * dist u0 u1 + dist u0 w1 + dist u0 w2)
      (by nlinarith) (by nlinarith) hr
  -- witness coordinates
  set vstar : V3 := WithLp.toLp 2 ![c * κ, c, c] with hvdef
  have hv0 : (WithLp.ofLp vstar) 0 = c * κ := by rw [hvdef]; simp
  have hv1 : (WithLp.ofLp vstar) 1 = c := by rw [hvdef]; simp
  have hv2 : (WithLp.ofLp vstar) 2 = c := by rw [hvdef]; simp
  -- the good region and its openness
  have hcont : ∀ i : Fin 3, Continuous fun v : V3 => (WithLp.ofLp v) i := fun i =>
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have hc0c : Continuous fun v : V3 => (WithLp.ofLp v) 0 * dist u0 u1 :=
    (hcont 0).mul continuous_const
  have hc1c : Continuous fun v : V3 => (WithLp.ofLp v) 1 * dist u0 w1 :=
    (hcont 1).mul continuous_const
  have hc2c : Continuous fun v : V3 => (WithLp.ofLp v) 2 * dist u0 w2 :=
    (hcont 2).mul continuous_const
  set G : Set V3 := (fun v : V3 => (WithLp.ofLp v) 0) ⁻¹' Set.Ioi (0:ℝ) ∩
    (fun v : V3 => (WithLp.ofLp v) 1) ⁻¹' Set.Ioi (0:ℝ) ∩
    (fun v : V3 => (WithLp.ofLp v) 2) ⁻¹' Set.Ioi (0:ℝ) ∩
    (fun v : V3 => (WithLp.ofLp v) 0 * dist u0 u1 -
      ((WithLp.ofLp v) 1 * dist u0 w1 + (WithLp.ofLp v) 2 * dist u0 w2)) ⁻¹'
      Set.Ioi (0:ℝ) ∩
    (fun v : V3 => (WithLp.ofLp v) 0 * dist u0 u1 * (1 - a) -
      (1 + a) * ((WithLp.ofLp v) 1 * dist u0 w1 + (WithLp.ofLp v) 2 * dist u0 w2)) ⁻¹'
      Set.Ioi (0:ℝ) ∩
    (fun v : V3 => (WithLp.ofLp v) 0 + (WithLp.ofLp v) 1 + (WithLp.ofLp v) 2) ⁻¹'
      Set.Ioo (0:ℝ) (1:ℝ) ∩
    (p15_comboMap u0 u1 w1 w2) ⁻¹' Metric.ball (0:V3) r with hGdef
  have hGeq : ∀ v : V3, v ∈ G ↔ 0 < (WithLp.ofLp v) 0 ∧ 0 < (WithLp.ofLp v) 1 ∧
      0 < (WithLp.ofLp v) 2 ∧
      (WithLp.ofLp v) 1 * dist u0 w1 + (WithLp.ofLp v) 2 * dist u0 w2 <
        (WithLp.ofLp v) 0 * dist u0 u1 ∧
      (1 + a) * ((WithLp.ofLp v) 1 * dist u0 w1 + (WithLp.ofLp v) 2 * dist u0 w2) <
        (WithLp.ofLp v) 0 * dist u0 u1 * (1 - a) ∧
      0 < (WithLp.ofLp v) 0 + (WithLp.ofLp v) 1 + (WithLp.ofLp v) 2 ∧
      (WithLp.ofLp v) 0 + (WithLp.ofLp v) 1 + (WithLp.ofLp v) 2 < 1 ∧
      ‖p15_comboMap u0 u1 w1 w2 v‖ < r := by
    intro v
    simp only [hGdef, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Ioo,
      sub_pos, Metric.mem_ball, dist_zero_right, sub_zero, and_assoc]
  have hcmbv : p15_comboMap u0 u1 w1 w2 vstar
      = (c * κ) • (u1 - u0) + c • (w1 - u0) + c • (w2 - u0) := by
    rw [p15_comboMap_apply, Fin.sum_univ_three, hv0, hv1, hv2]
    simp [p15_bvec]
  have hnb : ‖p15_comboMap u0 u1 w1 w2 vstar‖
      ≤ c * κ * dist u0 u1 + (c * dist u0 w1 + c * dist u0 w2) := by
    have h := p15_norm_triple (u1 - u0) (w1 - u0) (w2 - u0) (c * κ) c c
      (mul_pos hc0 hκ0) hc0 hc0
    have hD1 : ‖(u1 - u0 : V3)‖ = dist u0 u1 := by rw [norm_sub_rev, dist_eq_norm]
    have hE1 : ‖(w1 - u0 : V3)‖ = dist u0 w1 := by rw [norm_sub_rev, dist_eq_norm]
    have hF1 : ‖(w2 - u0 : V3)‖ = dist u0 w2 := by rw [norm_sub_rev, dist_eq_norm]
    rw [hD1, hE1, hF1] at h
    rw [hcmbv]
    exact h
  have hGopen : IsOpen G := by
    have p1 : IsOpen ((fun v : V3 => (WithLp.ofLp v) 0) ⁻¹' Set.Ioi (0:ℝ)) :=
      isOpen_Ioi.preimage (hcont 0)
    have p2 : IsOpen ((fun v : V3 => (WithLp.ofLp v) 1) ⁻¹' Set.Ioi (0:ℝ)) :=
      isOpen_Ioi.preimage (hcont 1)
    have p3 : IsOpen ((fun v : V3 => (WithLp.ofLp v) 2) ⁻¹' Set.Ioi (0:ℝ)) :=
      isOpen_Ioi.preimage (hcont 2)
    have p4 : IsOpen ((fun v : V3 => (WithLp.ofLp v) 0 * dist u0 u1 -
        ((WithLp.ofLp v) 1 * dist u0 w1 + (WithLp.ofLp v) 2 * dist u0 w2)) ⁻¹'
        Set.Ioi (0:ℝ)) :=
      isOpen_Ioi.preimage (hc0c.sub (hc1c.add hc2c))
    have p5 : IsOpen ((fun v : V3 => (WithLp.ofLp v) 0 * dist u0 u1 * (1 - a) -
        (1 + a) * ((WithLp.ofLp v) 1 * dist u0 w1 + (WithLp.ofLp v) 2 * dist u0 w2)) ⁻¹'
        Set.Ioi (0:ℝ)) :=
      isOpen_Ioi.preimage ((hc0c.mul (continuous_const (y := 1 - a))).sub
        ((continuous_const (y := 1 + a)).mul (hc1c.add hc2c)))
    have p6 : IsOpen ((fun v : V3 => (WithLp.ofLp v) 0 + (WithLp.ofLp v) 1 +
        (WithLp.ofLp v) 2) ⁻¹' Set.Ioo (0:ℝ) (1:ℝ)) :=
      isOpen_Ioo.preimage (((hcont 0).add (hcont 1)).add (hcont 2))
    have p7 : IsOpen (p15_comboMap u0 u1 w1 w2 ⁻¹' Metric.ball (0:V3) r) :=
      Metric.isOpen_ball.preimage (LinearMap.continuous_of_finiteDimensional
        (p15_comboMap u0 u1 w1 w2))
    exact IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter (IsOpen.inter
      (IsOpen.inter p1 p2) p3) p4) p5) p6) p7
  have hvG : vstar ∈ G := by
    rw [hGeq vstar, hv0, hv1, hv2]
    refine ⟨mul_pos hc0 hκ0, hc0, hc0, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [hκ1, hc0, hE, hF]
    · nlinarith [hκ2, hc0, hE, hF]
    · nlinarith [hc0, hκ0]
    · have hre : c * κ + c + c = c * (κ + 2) := by ring
      rw [hre]
      linarith
    · rw [hcmbv]
      refine lt_of_le_of_lt (p15_norm_triple (u1 - u0) (w1 - u0) (w2 - u0) (c * κ) c c
        (mul_pos hc0 hκ0) hc0 hc0) ?_
      have hD1 : ‖(u1 - u0 : V3)‖ = dist u0 u1 := by rw [norm_sub_rev, dist_eq_norm]
      have hE1 : ‖(w1 - u0 : V3)‖ = dist u0 w1 := by rw [norm_sub_rev, dist_eq_norm]
      have hF1 : ‖(w2 - u0 : V3)‖ = dist u0 w2 := by rw [norm_sub_rev, dist_eq_norm]
      have hre : c * κ * dist u0 u1 + (c * dist u0 w1 + c * dist u0 w2)
          = c * (κ * dist u0 u1 + dist u0 w1 + dist u0 w2) := by ring
      rw [hD1, hE1, hF1, hre]
      linarith
  -- the open box
  obtain ⟨ε, hε0, hεsub⟩ := Metric.isOpen_iff.mp hGopen vstar hvG
  have hposB : 0 < volume.real (Metric.ball vstar ε) := by
    rw [Measure.real_def]
    refine ENNReal.toReal_pos (ne_of_gt (IsOpen.measure_pos volume Metric.isOpen_ball
      ⟨vstar, Metric.mem_ball_self hε0⟩)) ?_
    exact ne_of_lt (measure_ball_lt_top (x := vstar) (r := ε))
  have hdet : LinearMap.det (p15_comboMap u0 u1 w1 w2) ≠ 0 := p15_comboMap_det hli
  have hvolB : volume.real (p15_comboMap u0 u1 w1 w2 '' Metric.ball vstar ε)
      = |LinearMap.det (p15_comboMap u0 u1 w1 w2)| * volume.real (Metric.ball vstar ε) := by
    rw [Measure.real_def, Measure.real_def, Measure.addHaar_image_linearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have himg : (fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε
      = (fun p : V3 => u0 + p) ''
        (p15_comboMap u0 u1 w1 w2 '' Metric.ball vstar ε) := by
    rw [← Set.image_comp]
    rfl
  have hposI : 0 < volume.real
      ((fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε) := by
    rw [himg, volume_real_add_left u0, hvolB]
    exact mul_pos (abs_pos.mpr hdet) hposB
  -- containment of the image
  have hsub1 : ∀ v ∈ Metric.ball vstar ε,
      u0 + p15_comboMap u0 u1 w1 w2 v ∈
        conicCap u0 u1 r a ∩ affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3) := by
    intro v hv
    have hvG : v ∈ G := hεsub hv
    rw [hGeq v] at hvG
    obtain ⟨hx0, hy0, hz0, hC1, hC2, hsum0, hsum, hball⟩ := hvG
    exact (p15_mem_of_good hr hu0u1 hw1u0 hw1u1 hw2u0 hw2u1 hw1w2 rfl rfl rfl
      hx0 hy0 hz0 hC1 hC2 hball hsum).1
  have hsub2 : ∀ v ∈ Metric.ball vstar ε,
      u0 + p15_comboMap u0 u1 w1 w2 v ∈
        conicCap u0 u1 r a ∩ convexHull ℝ ({u0, u1, w1, w2} : Set V3) := by
    intro v hv
    have hvG : v ∈ G := hεsub hv
    rw [hGeq v] at hvG
    obtain ⟨hx0, hy0, hz0, hC1, hC2, hsum0, hsum, hball⟩ := hvG
    exact (p15_mem_of_good hr hu0u1 hw1u0 hw1u1 hw2u0 hw2u1 hw1w2 rfl rfl rfl
      hx0 hy0 hz0 hC1 hC2 hball hsum).2
  -- volume transport
  have hTfin : ∀ T : Set V3, T ⊆ Metric.closedBall u0 r → volume T ≠ ⊤ := by
    intro T hT htop
    have h1 : volume T ≤ volume (Metric.ball u0 (r + 1)) :=
      measure_mono (fun p hp => Metric.mem_ball.mpr (by
        have hd := Metric.mem_closedBall.mp (hT hp)
        linarith))
    exact absurd htop (ne_of_lt (h1.trans_lt measure_ball_lt_top))
  have hmonofin : volume
      ((fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε) ≠ ⊤ :=
    hTfin _ (by
      rintro p ⟨v, hv, rfl⟩
      have hvG : v ∈ G := hεsub hv
      rw [hGeq v] at hvG
      obtain ⟨hx0, hy0, hz0, hC1, hC2, hsum0, hsum, hball⟩ := hvG
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact le_of_lt hball)
  have hsubimg1 : (fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε ⊆
      conicCap u0 u1 r a ∩ affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3) := by
    rintro p ⟨v, hv, rfl⟩
    exact hsub1 v hv
  have hsubimg2 : (fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε ⊆
      conicCap u0 u1 r a ∩ convexHull ℝ ({u0, u1, w1, w2} : Set V3) := by
    rintro p ⟨v, hv, rfl⟩
    exact hsub2 v hv
  have hfin1 : volume (conicCap u0 u1 r a ∩ affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3))
      ≠ ⊤ :=
    hTfin _ ((Set.inter_subset_left (s := conicCap u0 u1 r a)
      (t := affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3))).trans
      (Set.inter_subset_left (s := Metric.closedBall u0 r) (t := rconeGt u0 u1 a)))
  have hfin2 : volume
      (conicCap u0 u1 r a ∩ convexHull ℝ ({u0, u1, w1, w2} : Set V3)) ≠ ⊤ :=
    hTfin _ ((Set.inter_subset_left (s := conicCap u0 u1 r a)
      (t := convexHull ℝ ({u0, u1, w1, w2} : Set V3))).trans
      (Set.inter_subset_left (s := Metric.closedBall u0 r) (t := rconeGt u0 u1 a)))
  have hmono1 : volume.real
      ((fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε) ≤
      volume.real (conicCap u0 u1 r a ∩ affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3)) := by
    rw [Measure.real_def, Measure.real_def]
    exact (ENNReal.toReal_le_toReal hmonofin hfin1).mpr (measure_mono hsubimg1)
  have hmono2 : volume.real
      ((fun v : V3 => u0 + p15_comboMap u0 u1 w1 w2 v) '' Metric.ball vstar ε) ≤
      volume.real (conicCap u0 u1 r a ∩ convexHull ℝ ({u0, u1, w1, w2} : Set V3)) := by
    rw [Measure.real_def, Measure.real_def]
    exact (ENNReal.toReal_le_toReal hmonofin hfin2).mpr (measure_mono hsubimg2)
  exact ⟨lt_of_lt_of_le hposI hmono1, lt_of_lt_of_le hposI hmono2⟩

/-- Mathlib's `Coplanar` (vectorSpan rank ≤ 2) is implied by the chapter's
`Kepler.Geom.Coplanar` (`s ⊆ affineSpan {u, v, w}`): `vectorSpan s` is spanned by
the differences of points of `s`, all of which lie in the direction of
`affineSpan {u, v, w} = span {u - v, w - v}` (≤ 2-dim). -/
private theorem p15_coplML {s : Set V3} (h : Coplanar s) : Coplanar ℝ s := by
  obtain ⟨u, v, w, hsub⟩ := h
  have hdir : vectorSpan ℝ s ≤ Submodule.span ℝ ({u - v, w - v} : Set V3) := by
    have hstep : ∀ z ∈ s, z - v ∈ Submodule.span ℝ ({u - v, w - v} : Set V3) := by
      intro z hz
      refine affineSpan_induction (h := hsub hz) ?mem ?smul_vsub_vadd
      · intro p hp
        rcases Set.mem_insert_iff.mp hp with rfl | hp
        · exact Submodule.subset_span (by simp)
        · rcases Set.mem_insert_iff.mp hp with rfl | hp
          · rw [sub_self]
            exact Submodule.zero_mem _
          · rcases Set.mem_singleton_iff.mp hp with rfl
            exact Submodule.subset_span (by simp)
      · intro c u' v' w' hu' hv' hw'
        have h1' : c • (u' -ᵥ v') ∈ Submodule.span ℝ ({u - v, w - v} : Set V3) := by
          have heq : u' -ᵥ v' = (u' -ᵥ v) - (v' -ᵥ v) := by
            rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]
            module
          rw [heq, smul_sub]
          exact Submodule.sub_mem _ (Submodule.smul_mem _ c hu')
            (Submodule.smul_mem _ c hv')
        rw [show (c • (u' -ᵥ v') +ᵥ w') - v
            = c • (u' - v') + (w' - v) from by
            rw [vadd_eq_add, vsub_eq_sub]
            module]
        exact Submodule.add_mem _ h1' hw'
    rw [vectorSpan_def, Submodule.span_le]
    rintro p hp
    rw [Set.mem_vsub] at hp
    obtain ⟨x, hx, y, hy, rfl⟩ := hp
    have hxv := hstep x hx
    have hyv := hstep y hy
    have hab : x - y = (x - v) - (y - v) := by abel
    rw [vsub_eq_sub, hab]
    exact Submodule.sub_mem _ hxv hyv
  have hmono : Module.finrank ℝ (vectorSpan ℝ s) ≤
      Module.finrank ℝ (Submodule.span ℝ ({u - v, w - v} : Set V3)) :=
    Submodule.finrank_mono hdir
  have hspan2 : Module.finrank ℝ (Submodule.span ℝ ({u - v, w - v} : Set V3)) ≤ 2 := by
    have h2 := finrank_span_finset_le_card (R := ℝ) ({u - v, w - v} : Finset V3)
    unfold Set.finrank at h2
    rcases eq_or_ne (u - v) (w - v) with he | he
    · rw [he] at h2 ⊢
      have hco : (({w - v, w - v} : Finset V3) : Set V3)
          = ({w - v, w - v} : Set V3) := by simp
      rw [hco] at h2
      have hc : (({w - v, w - v} : Finset V3).card : ℕ) = 1 := by simp
      rw [hc] at h2
      exact le_trans h2 (by norm_num)
    · have hnm : u - v ∉ ({w - v} : Finset V3) := by
        intro hcon
        exact he (by simpa using hcon)
      rw [Finset.card_insert_of_notMem hnm] at h2
      have hco : (({u - v, w - v} : Finset V3) : Set V3)
          = ({u - v, w - v} : Set V3) := by simp
      rw [hco] at h2
      have hc : (({w - v} : Finset V3).card : ℕ) = 1 := by simp
      rw [hc] at h2
      omega
  rw [coplanar_iff_finrank_le_two]
  exact le_trans hmono hspan2

/-! ## marchal3.hl:2623-3671: conic caps, measurability, pair calculus -/

/-- marchal3.hl:2623 `CONIC_CAP_WEDGE_EQ_0`. -/
theorem CONIC_CAP_WEDGE_EQ_0 (v0 v1 : V3) (a r : ℝ) (w1 w2 : V3) (ha : a < 1) (hr : 0 < r)
    (h : volume.real (conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) = 0) :
    Coplanar ℝ ({v0, v1, w1, w2} : Set V3) := by
  by_contra hcop
  have hcopG : ¬ Coplanar ({v0, v1, w1, w2} : Set V3) := fun hc => hcop (p15_coplML hc)
  have h1 : ¬ Collinear3 v0 v1 w1 := p15_nc1 hcopG
  have h2 : ¬ Collinear3 v0 v1 w2 := p15_nc2 hcopG
  have hθ0 : 0 < azim v0 v1 w1 w2 :=
    lt_of_le_of_ne (azim_nonneg v0 v1 w1 w2) (Ne.symm (p15_copl_of_azim_zero hcopG))
  have hθlt : azim v0 v1 w1 w2 < 2 * Real.pi := azim_lt_two_pi v0 v1 w1 w2
  obtain ⟨b, hbz, hbnc, hbli⟩ := p15_bisector_exists h1 h2 hθ0
  have hθ2pos : 0 < azim v0 v1 w1 w2 / 2 := by linarith
  have hθ2lt : azim v0 v1 w1 w2 / 2 < Real.pi := by linarith
  have hbw : wedge v0 v1 w1 b = affGt ({v0, v1} : Set V3) ({w1, b} : Set V3) := by
    refine wedge_eq_affGt h1 hbnc ?_ ?_
    · rw [hbz]; exact hθ2pos
    · rw [hbz]; exact hθ2lt
  have hsub : wedge v0 v1 w1 b ⊆ wedge v0 v1 w1 w2 := by
    intro y hy
    obtain ⟨hnc, hpos, hlt⟩ := hy
    rw [hbz] at hlt
    exact ⟨hnc, hpos, by linarith⟩
  have hbox := (p15_box_pos hr ha hbli).1
  rw [← hbw] at hbox
  have hBne : volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) ≠ ⊤ := by
    intro htop
    have h1 : volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) ≤
        volume (Metric.ball v0 (r + 1)) :=
      measure_mono (fun p hp => Metric.mem_ball.mpr (by
        have hd := Metric.mem_closedBall.mp hp.1.1
        linarith))
    exact absurd htop (ne_of_lt (h1.trans_lt measure_ball_lt_top))
  have hB0 : volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) = 0 := by
    by_contra hB0'
    have hpos : 0 < (volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2)).toReal := by
      refine ENNReal.toReal_pos (Ne.symm ?_) hBne
      exact Ne.symm hB0'
    exact absurd h hpos.ne'
  have hle' : volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 b) ≤
      volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) :=
    measure_mono (fun p hp => ⟨hp.1, hsub hp.2⟩)
  rw [hB0] at hle'
  have hA0 : volume (conicCap v0 v1 r a ∩ wedge v0 v1 w1 b) = 0 :=
    le_antisymm hle' bot_le
  exact absurd hbox (by rw [Measure.real_def, hA0]; simp)

/-- marchal3.hl:2657 `CONIC_CAP_AFF_GT_EQ_0`. -/
theorem CONIC_CAP_AFF_GT_EQ_0 (v0 v1 : V3) (a r : ℝ) (w1 w2 : V3) (ha : a < 1) (hr : 0 < r)
    (h : volume.real (conicCap v0 v1 r a ∩ affGt {v0, v1} {w1, w2}) = 0) :
    Coplanar ℝ ({v0, v1, w1, w2} : Set V3) := by
  by_contra hcop
  have hcopG : ¬ Coplanar ({v0, v1, w1, w2} : Set V3) := fun hc => hcop (p15_coplML hc)
  have hli := p15_li_of_ncopl hcopG
  exact absurd (p15_box_pos hr ha hli).1 (by rw [h]; exact lt_irrefl 0)

/-- marchal3.hl:2708 `CONIC_CAP_INTER_CONVEX_HULL_4_GT_0`. -/
theorem CONIC_CAP_INTER_CONVEX_HULL_4_GT_0 (u0 u1 w1 w2 : V3) (r a : ℝ) (hr : 0 < r)
    (ha : a < 1) (ha0 : 0 ≤ a) (hcop : ¬Coplanar ℝ ({u0, u1, w1, w2} : Set V3)) :
    0 < volume.real (conicCap u0 u1 r a ∩ convexHull ℝ {u0, u1, w1, w2}) := by
  have hcopG : ¬ Coplanar ({u0, u1, w1, w2} : Set V3) := fun hc => hcop (p15_coplML hc)
  have hli := p15_li_of_ncopl hcopG
  exact (p15_box_pos hr ha hli).2

/-- `affGe s t` is convex (this chapter needs it for `MEASURABLE_BALL_AFF_GE`;
the PackingAuto12 copy `p12_convex_affGe` is private). -/
private theorem p15_convex_affGe (s t : Set V3) : Convex ℝ (affGe s t) := by
  intro x hx y hy a b ha hb hab
  simp only [affGe, Set.mem_setOf_eq, Affsign] at hx hy ⊢
  obtain ⟨f1, h1fin, h1sum, h1pos, h1lin⟩ := hx
  obtain ⟨f2, h2fin, h2sum, h2pos, h2lin⟩ := hy
  have hsup : (s ∪ t).Finite := by
    have h := h1fin.union h2fin
    rwa [Set.union_self] at h
  have hU1 : h1fin.toFinset ⊆ hsup.toFinset := by
    intro x hx
    have hx' : x ∈ s ∪ t := (Set.Finite.mem_toFinset h1fin).mp hx
    rw [Set.Finite.mem_toFinset]
    exact hx'
  have hU2 : h2fin.toFinset ⊆ hsup.toFinset := by
    intro x hx
    have hx' : x ∈ s ∪ t := (Set.Finite.mem_toFinset h2fin).mp hx
    rw [Set.Finite.mem_toFinset]
    exact hx'
  have g1 : ∀ g : V3 → ℝ,
      ∑ w ∈ hsup.toFinset,
        (fun w => (if w ∈ h1fin.toFinset then g w else 0) • w) w =
        ∑ w ∈ h1fin.toFinset, g w • w := by
    intro g
    refine Eq.trans ?_ (Finset.sum_congr rfl fun w hw => by
      show (if w ∈ h1fin.toFinset then g w else 0) • w = g w • w
      rw [if_pos hw])
    exact (Finset.sum_subset hU1 (fun w _ hw' => by rw [if_neg hw', zero_smul])).symm
  have g2 : ∀ g : V3 → ℝ,
      ∑ w ∈ hsup.toFinset,
        (fun w => (if w ∈ h2fin.toFinset then g w else 0) • w) w =
        ∑ w ∈ h2fin.toFinset, g w • w := by
    intro g
    refine Eq.trans ?_ (Finset.sum_congr rfl fun w hw => by
      show (if w ∈ h2fin.toFinset then g w else 0) • w = g w • w
      rw [if_pos hw])
    exact (Finset.sum_subset hU2 (fun w _ hw' => by rw [if_neg hw', zero_smul])).symm
  have g3 : ∀ g : V3 → ℝ,
      ∑ w ∈ hsup.toFinset,
        (fun w => (if w ∈ h1fin.toFinset then g w else 0)) w =
        ∑ w ∈ h1fin.toFinset, g w := by
    intro g
    refine Eq.trans ?_ (Finset.sum_congr rfl fun w hw => by
      show (if w ∈ h1fin.toFinset then g w else 0) = g w
      rw [if_pos hw])
    exact (Finset.sum_subset hU1 (fun w _ hw' => by rw [if_neg hw'])).symm
  have g4 : ∀ g : V3 → ℝ,
      ∑ w ∈ hsup.toFinset,
        (fun w => (if w ∈ h2fin.toFinset then g w else 0)) w =
        ∑ w ∈ h2fin.toFinset, g w := by
    intro g
    refine Eq.trans ?_ (Finset.sum_congr rfl fun w hw => by
      show (if w ∈ h2fin.toFinset then g w else 0) = g w
      rw [if_pos hw])
    exact (Finset.sum_subset hU2 (fun w _ hw' => by rw [if_neg hw'])).symm
  have hE : ∀ w ∈ hsup.toFinset,
      (fun w => a * (if w ∈ h1fin.toFinset then f1 w else 0) +
        b * (if w ∈ h2fin.toFinset then f2 w else 0)) w • w =
      (a * (if w ∈ h1fin.toFinset then f1 w else 0)) • w +
        (b * (if w ∈ h2fin.toFinset then f2 w else 0)) • w := by
    intro w _
    rw [add_smul]
  refine ⟨fun w => a * (if w ∈ h1fin.toFinset then f1 w else 0) +
    b * (if w ∈ h2fin.toFinset then f2 w else 0), hsup, ?_, ?_, ?_⟩
  · have hchain : ∑ w ∈ hsup.toFinset,
          (fun w => a * (if w ∈ h1fin.toFinset then f1 w else 0) +
            b * (if w ∈ h2fin.toFinset then f2 w else 0)) w • w = a • x + b • y := by
      calc ∑ w ∈ hsup.toFinset,
            (fun w => a * (if w ∈ h1fin.toFinset then f1 w else 0) +
              b * (if w ∈ h2fin.toFinset then f2 w else 0)) w • w
        _ = ∑ w ∈ hsup.toFinset,
              ((a * (if w ∈ h1fin.toFinset then f1 w else 0)) • w +
                (b * (if w ∈ h2fin.toFinset then f2 w else 0)) • w) :=
            Finset.sum_congr rfl fun w hw => hE w hw
        _ = ∑ w ∈ hsup.toFinset,
              (a * (if w ∈ h1fin.toFinset then f1 w else 0)) • w +
              ∑ w ∈ hsup.toFinset,
                (b * (if w ∈ h2fin.toFinset then f2 w else 0)) • w :=
            Finset.sum_add_distrib
        _ = a • ∑ w ∈ hsup.toFinset,
              (fun w => (if w ∈ h1fin.toFinset then f1 w else 0) • w) w +
              b • ∑ w ∈ hsup.toFinset,
                (fun w => (if w ∈ h2fin.toFinset then f2 w else 0) • w) w := by
            have hC : ∑ w ∈ hsup.toFinset,
                (fun w => (a * (if w ∈ h1fin.toFinset then f1 w else 0)) • w) w =
                a • ∑ w ∈ hsup.toFinset,
                  (fun w => (if w ∈ h1fin.toFinset then f1 w else 0) • w) w := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun w _ => by rw [smul_smul]
            have hD : ∑ w ∈ hsup.toFinset,
                (fun w => (b * (if w ∈ h2fin.toFinset then f2 w else 0)) • w) w =
                b • ∑ w ∈ hsup.toFinset,
                  (fun w => (if w ∈ h2fin.toFinset then f2 w else 0) • w) w := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun w _ => by rw [smul_smul]
            rw [hC, hD]
        _ = a • ∑ w ∈ h1fin.toFinset, f1 w • w +
              b • ∑ w ∈ h2fin.toFinset, f2 w • w := by
            rw [g1 f1, g2 f2]
        _ = a • x + b • y := by rw [h1sum, h2sum]
    rw [hchain]
  · intro w hw
    have q1 : 0 ≤ (if w ∈ h1fin.toFinset then f1 w else 0) := by
      split_ifs with hm
      · exact h1pos w hw
      · exact le_refl 0
    have q2 : 0 ≤ (if w ∈ h2fin.toFinset then f2 w else 0) := by
      split_ifs with hm
      · exact h2pos w hw
      · exact le_refl 0
    refine add_nonneg (mul_nonneg ha q1) (mul_nonneg hb q2)
  · calc ∑ w ∈ hsup.toFinset,
          (fun w => a * (if w ∈ h1fin.toFinset then f1 w else 0) +
            b * (if w ∈ h2fin.toFinset then f2 w else 0)) w
        _ = ∑ w ∈ hsup.toFinset,
              (fun w => a * (if w ∈ h1fin.toFinset then f1 w else 0)) w +
            ∑ w ∈ hsup.toFinset,
              (fun w => b * (if w ∈ h2fin.toFinset then f2 w else 0)) w :=
          Finset.sum_add_distrib
        _ = a * ∑ w ∈ h1fin.toFinset, f1 w + b * ∑ w ∈ h2fin.toFinset, f2 w := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, g3 f1, g4 f2]
        _ = 1 := by
          rw [h1lin, h2lin, mul_one, mul_one, ← hab]

/-- marchal3.hl:3573 `MEASURABLE_BALL_AFF_GE`. HOL `measurable` is rendered
as `NullMeasurableSet · volume`: the unconditional Mathlib fact for convex
sets is `Convex.nullMeasurableSet` and no `Measure.IsComplete volume`
instance exists to upgrade it to `MeasurableSet`. -/
theorem MEASURABLE_BALL_AFF_GE (z : V3) (r : ℝ) (s t : Set V3) :
    NullMeasurableSet (Metric.ball z r ∩ affGe s t) volume :=
  Convex.nullMeasurableSet (μ := volume)
    ((convex_ball z r).inter (p15_convex_affGe s t))

/-- marchal3.hl:3582 `FINITE_LIST_KY_LEMMA_2`. -/
theorem FINITE_LIST_KY_LEMMA_2 {α : Type*} (s : Set α) (hs : s.Finite) :
    {y : List α | ∃ u0 ∈ s, ∃ u1 ∈ s, y = [u0, u1]}.Finite := by
  have heq : {y : List α | ∃ u0 ∈ s, ∃ u1 ∈ s, y = [u0, u1]}
      = (fun p : α × α => [p.1, p.2]) '' (s ×ˢ s) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_prod]
    constructor
    · rintro ⟨u0, hu0, u1, hu1, rfl⟩
      exact ⟨(u0, u1), ⟨hu0, hu1⟩, rfl⟩
    · rintro ⟨p, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨p.1, hu0, p.2, hu1, rfl⟩
  rw [heq]
  exact (hs.prod hs).image _

/-- marchal3.hl:3597 `FINITE_SET_PRODUCT_KY_LEMMA`. -/
theorem FINITE_SET_PRODUCT_KY_LEMMA {α : Type*} (s : Set α) (hs : s.Finite) :
    {e : Set α | ∃ u0 ∈ s, ∃ u1 ∈ s, e = {u0, u1}}.Finite := by
  have heq : {e : Set α | ∃ u0 ∈ s, ∃ u1 ∈ s, e = {u0, u1}}
      = (fun p : α × α => {p.1, p.2}) '' (s ×ˢ s) := by
    ext e
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_prod]
    constructor
    · rintro ⟨u0, hu0, u1, hu1, rfl⟩
      exact ⟨(u0, u1), ⟨hu0, hu1⟩, rfl⟩
    · rintro ⟨p, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨p.1, hu0, p.2, hu1, rfl⟩
  rw [heq]
  exact (hs.prod hs).image _


end Kepler.Text
