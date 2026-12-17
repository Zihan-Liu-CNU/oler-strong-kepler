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

@[expose] public section

/-!
# Leaf Cells: Cayley–Menger Coplanarity Bridge and Marchal-Cell Convexity

Flyspeck source: `packing/leaf_cell.hl` (lines 1529–2177) and `Collect_geom2`.

Proves non-degeneracy of 3-cells (`CELL3_NONDEG`, `CELL_NN`), the `delta_x`
coplanarity bridge (`delta_delta_x`, `POS_EQ_NOT_COPLANANR`, `ZWVCBMN`), Voronoi-list
identities (`MXI_IN_VORONOI_LIST`, `VORONOI_LIST_EQ`, `MCELL3_NONPLANAR`), convexity
of Marchal cells (`MCELL2_SUBSET_AFF_GE`, `CONVEX_PLANE_INTER`, `CONVEX_R3_INTER`,
`MCELL2_CONVEX`, `MCELL_CONVEX`), and `chiMsb` positivity (`CHI_MSB_AFF_GT_0`,
`CHI_MSB_POS2`, `MCELL_ARG_REDUCE`, `AJRIPQN_0`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

/-! ## leaf_cell.hl: the cc_cell block -/

/-- HOL `CELL3_NONDEG` (leaf_cell.hl:1529-1575): the `k = 3` apex `mxi` sits
on the `o2–o3` segment with `o2` the stem circumcenter (`chi_msb` zero
there) and `o3 = cc_pe1` (`chi_msb` positive), with a positive weight. -/
theorem CELL3_NONDEG {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h3 : ccKe V ul = 3) :
    (mxi V (ccUh V ul)) ∉ affineSpan ℝ (setOfList ul) ∧
      0 < chiMsb ul (mxi V (ccUh V ul)) := by
  have hbar := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  have hQ := Classical.choose_spec (Classical.choose_spec (cc_pe_exists V ul)) hp hs hl'
  have hlen4 : (ccUh V ul).length = 4 := hbar.1.1
  have htr : truncateSimplex 2 (ccUh V ul) = ul := hbar.2.1
  have ho3 : omegaListN V (ccUh V ul) 3 = ccPe1 V ul := by
    have h1 : omegaList V (ccUh V ul) = omegaListN V (ccUh V ul) 3 := by
      simp only [omegaList, hlen4]
    rw [← h1]
    exact hbar.2.2
  have ho2 : omegaListN V (ccUh V ul) 2 = circumcenter (setOfList ul) := by
    have hstab : omegaListN V (ccUh V ul) 2
        = omegaListN V (truncateSimplex 2 (ccUh V ul)) 2 :=
      OMEGA_LIST_N_LEMMA V (ccUh V ul) 2 0 (by rw [hlen4]; omega)
    have hstab2 : omegaListN V ul 2 = omegaList V ul := by
      simp only [omegaList, hl'.1.1]
    rw [hstab, htr, hstab2, XNHPWAB1 V ul 2 hp hl'.1 hl'.2]
  obtain ⟨⟨t, ht0, ht1, hmxi⟩, hdist⟩ := MXI_BETWEEN hp hs hl' h3 rfl
  have hchi : chiMsb ul (mxi V (ccUh V ul))
      = t * chiMsb ul (ccPe1 V ul) := by
    rw [hmxi, CHI_MSB_ADDITIVE ul _ _ (1 - t) t (by ring), ho2, ho3,
      JDHAWAY_1 hp hs hl', mul_zero, zero_add]
  have htpos : 0 < t := by
    by_contra hcon
    push_neg at hcon
    have htz : t = 0 := le_antisymm hcon ht0
    have hmx0 : mxi V (ccUh V ul) = circumcenter (setOfList ul) := by
      simp [hmxi, htz, ho2, ho3, one_smul, zero_smul, add_zero]
    have hd : dist ((ccUh V ul).getD 0 0) (circumcenter (setOfList ul))
        = Real.sqrt 2 := by rw [← hmx0]; exact hdist
    obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl'
    have hd0 : (ccUh V ul).getD 0 0 = hdV ul := by
      rw [e0]
      show ul.getD 0 0 = List.headD ul 0
      cases ul <;> rfl
    have hHL : hl ul = dist (circumcenter (setOfList ul)) (hdV ul) :=
      HL_EQ_DIST0 V 2 ul hp hl'.1
    rw [dist_comm] at hd
    rw [hd0, ← hHL] at hd
    linarith [hd, hl'.2]
  refine ⟨fun hmem => ?_, by rw [hchi]; exact mul_pos htpos hQ.2.2⟩
  exact absurd (AFFINE_IMP_CHI_MSB_0 ul _ hl'.1.1 hmem) (ne_of_gt
    (by rw [hchi]; exact mul_pos htpos hQ.2.2))

/-- HOL `CELL_NN` (leaf_cell.hl:1529-1575): `chi_msb` is convex, the stem
triple lies in its own affine span (value zero), and the apex is positive
(`CELL3_NONDEG` / `K4_CHI_MSB_POS`), so the whole `cc_cell` hull is in the
nonnegative half-space. -/
theorem CELL_NN {V : Set V3} {ul : List V3} {p : V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (hp' : p ∈ ccCell V ul) :
    0 ≤ chiMsb ul p := by
  have h34 := CC_CELL34 (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0)
    hp hs hl' rfl
  have hconv := CHI_MSB_CONVEX ul
  have h3l : ul.length = 3 := hl'.1.1
  have hul3 : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := list3_eq ul h3l
  have hmem0 : ul.getD 0 0 ∈ setOfList ul := by rw [hul3]; simp [setOfList]
  have hmem1 : ul.getD 1 0 ∈ setOfList ul := by rw [hul3]; simp [setOfList]
  have hmem2 : ul.getD 2 0 ∈ setOfList ul := by rw [hul3]; simp [setOfList]
  have hmem0' : ul.getD 0 0 ∈ affineSpan ℝ (setOfList ul) := mem_affineSpan ℝ hmem0
  have hmem1' : ul.getD 1 0 ∈ affineSpan ℝ (setOfList ul) := mem_affineSpan ℝ hmem1
  have hmem2' : ul.getD 2 0 ∈ affineSpan ℝ (setOfList ul) := mem_affineSpan ℝ hmem2
  have hsub : ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
      (if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0)} : Set V3) ⊆
      {q | 0 ≤ chiMsb ul q} := by
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq] at hq
    obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl'
    rcases hq with rfl | rfl | rfl | rfl
    · rw [f0]
      show 0 ≤ chiMsb ul (ul.getD 0 0)
      rw [AFFINE_IMP_CHI_MSB_0 ul _ h3l hmem0']
    · rw [f1]
      show 0 ≤ chiMsb ul (ul.getD 1 0)
      rw [AFFINE_IMP_CHI_MSB_0 ul _ h3l hmem1']
    · rw [f2]
      show 0 ≤ chiMsb ul (ul.getD 2 0)
      rw [AFFINE_IMP_CHI_MSB_0 ul _ h3l hmem2']
    · by_cases h3 : ccKe V ul = 3
      · rw [if_pos h3]
        exact le_of_lt (CELL3_NONDEG hp hs hl' h3).2
      · have h4 : ccKe V ul = 4 := by
          rcases CC_KE_34 V ul with hh | hh
          · exact absurd hh h3
          · exact hh
        rw [if_neg h3]
        exact le_of_lt (K4_CHI_MSB_POS hp hs hl' h4)
  rw [h34] at hp'
  exact convexHull_min hsub hconv hp'

/-- HOL `delta_delta_x` (leaf_cell.hl:1576-1584): the two Cayley–Menger
encodings agree. -/
theorem delta_delta_x (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaP x1 x2 x3 x6 x5 x4 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaP, deltaX]
  ring

/-! ### Collect_geom2: the delta ↔ coplanarity bridge -/

/-- The Cayley–Menger style `delta` on the six squared pairwise distances of a
tetrahedron equals four times the squared scalar triple product (helper for
`POS_EQ_NOT_COPLANANR`); split as a 6-variable polynomial identity plus the
Gram determinant identity `chi² = det[⟨a,a⟩ …]`. -/
private theorem pa18_deltaP_eq_chi (x1 x2 x3 x4 : V3) :
    deltaP (dist x1 x2 ^ 2) (dist x1 x3 ^ 2) (dist x1 x4 ^ 2)
        (dist x2 x3 ^ 2) (dist x2 x4 ^ 2) (dist x3 x4 ^ 2)
      = 4 * (crossProduct ((x2 - x1 : V3) : Fin 3 → ℝ)
          ((x3 - x1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((x4 - x1 : V3) : Fin 3 → ℝ)) ^ 2 := by
  set a : Fin 3 → ℝ := ((x2 - x1 : V3) : Fin 3 → ℝ) with hda
  set b : Fin 3 → ℝ := ((x3 - x1 : V3) : Fin 3 → ℝ) with hdb
  set c : Fin 3 → ℝ := ((x4 - x1 : V3) : Fin 3 → ℝ) with hdc
  have e12 : dist x1 x2 ^ 2 = a ⬝ᵥ a := by
    rw [dist_eq_norm, show ((x1 : V3) - x2) = -(x2 - x1) from by abel, norm_neg,
      norm_sq_eq_dot, ← hda]
  have e13 : dist x1 x3 ^ 2 = b ⬝ᵥ b := by
    rw [dist_eq_norm, show ((x1 : V3) - x3) = -(x3 - x1) from by abel, norm_neg,
      norm_sq_eq_dot, ← hdb]
  have e14 : dist x1 x4 ^ 2 = c ⬝ᵥ c := by
    rw [dist_eq_norm, show ((x1 : V3) - x4) = -(x4 - x1) from by abel, norm_neg,
      norm_sq_eq_dot, ← hdc]
  have h32 : ((x2 - x3 : V3) : Fin 3 → ℝ) = a - b := by
    have h := congrArg (fun z : V3 => (z : Fin 3 → ℝ))
      (show (x2 : V3) - x3 = (x2 - x1) - (x3 - x1) from by abel)
    rw [h, hda, hdb]
    exact coe_sub18 _ _
  have h42 : ((x2 - x4 : V3) : Fin 3 → ℝ) = a - c := by
    have h := congrArg (fun z : V3 => (z : Fin 3 → ℝ))
      (show (x2 : V3) - x4 = (x2 - x1) - (x4 - x1) from by abel)
    rw [h, hda, hdc]
    exact coe_sub18 _ _
  have h43 : ((x3 - x4 : V3) : Fin 3 → ℝ) = b - c := by
    have h := congrArg (fun z : V3 => (z : Fin 3 → ℝ))
      (show (x3 : V3) - x4 = (x3 - x1) - (x4 - x1) from by abel)
    rw [h, hdb, hdc]
    exact coe_sub18 _ _
  have e23 : dist x2 x3 ^ 2 = (a - b) ⬝ᵥ (a - b) := by
    rw [dist_eq_norm, norm_sq_eq_dot, h32]
  have e24 : dist x2 x4 ^ 2 = (a - c) ⬝ᵥ (a - c) := by
    rw [dist_eq_norm, norm_sq_eq_dot, h42]
  have e34 : dist x3 x4 ^ 2 = (b - c) ⬝ᵥ (b - c) := by
    rw [dist_eq_norm, norm_sq_eq_dot, h43]
  have dmix : ∀ f g : Fin 3 → ℝ, (f - g) ⬝ᵥ (f - g) = f ⬝ᵥ f + g ⬝ᵥ g - 2 * (f ⬝ᵥ g) := by
    intro f g
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm f g]
    ring
  have k1 : ∀ (A B C AB AC BC : ℝ),
      deltaP A B C (A + B - 2 * AB) (A + C - 2 * AC) (B + C - 2 * BC)
        = 4 * (A * B * C + 2 * (AB * AC * BC) - A * (BC * BC) - B * (AC * AC) - C * (AB * AB)) := by
    intro A B C AB AC BC
    simp only [deltaP]
    ring
  have k2 : ∀ (a b c : Fin 3 → ℝ),
      (crossProduct a b ⬝ᵥ c) ^ 2
        = (a ⬝ᵥ a) * (b ⬝ᵥ b) * (c ⬝ᵥ c) + 2 * ((a ⬝ᵥ b) * (a ⬝ᵥ c) * (b ⬝ᵥ c))
          - (a ⬝ᵥ a) * (b ⬝ᵥ c) ^ 2 - (b ⬝ᵥ b) * (a ⬝ᵥ c) ^ 2 - (c ⬝ᵥ c) * (a ⬝ᵥ b) ^ 2 := by
    intro a b c
    rw [cross_apply]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.head_cons, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have step : deltaP (a ⬝ᵥ a) (b ⬝ᵥ b) (c ⬝ᵥ c) ((a - b) ⬝ᵥ (a - b)) ((a - c) ⬝ᵥ (a - c))
        ((b - c) ⬝ᵥ (b - c))
      = 4 * (crossProduct a b ⬝ᵥ c) ^ 2 := by
    rw [dmix a b, dmix a c, dmix b c,
      k1 (a ⬝ᵥ a) (b ⬝ᵥ b) (c ⬝ᵥ c) (a ⬝ᵥ b) (a ⬝ᵥ c) (b ⬝ᵥ c), k2 a b c]
    ring
  rw [e12, e13, e14, e23, e24, e34, step]

/-- HOL `POS_EQ_NOT_COPLANANR` (Collect_geom2, collect_geom2.hl:979-988):
positivity of the Cayley–Menger delta on the squared distances of four points
is equivalent to the points not being coplanar. Bridge: `deltaP = 4 * chi²`
(`pa18_deltaP_eq_chi`), `chi = 0 → Coplanar` (contrapositive of
`coplanar_cross_dot`), and `Coplanar → chi = 0`
(`pa18_coplanar_chi_zero`) via `coplanar_eq_coplanar_alt`. -/
theorem POS_EQ_NOT_COPLANANR (x1 x2 x3 x4 : V3) :
    0 < deltaP (dist x1 x2 ^ 2) (dist x1 x3 ^ 2) (dist x1 x4 ^ 2)
        (dist x2 x3 ^ 2) (dist x2 x4 ^ 2) (dist x3 x4 ^ 2) ↔
      ¬ CoplanarAlt ({x1, x2, x3, x4} : Set V3) := by
  have hchi := pa18_deltaP_eq_chi x1 x2 x3 x4
  constructor
  · intro h hcopalt
    obtain ⟨u, v, w, hsub⟩ := coplanar_eq_coplanar_alt.mpr hcopalt
    have h0 : deltaP (dist x1 x2 ^ 2) (dist x1 x3 ^ 2) (dist x1 x4 ^ 2)
        (dist x2 x3 ^ 2) (dist x2 x4 ^ 2) (dist x3 x4 ^ 2) = 0 := by
      rw [hchi, pa18_coplanar_chi_zero hsub]
      norm_num
    rw [h0] at h
    norm_num at h
  · intro hnc
    have hncop : ¬ Coplanar ({x1, x2, x3, x4} : Set V3) :=
      fun hc => hnc (coplanar_eq_coplanar_alt.mp hc)
    have hne := coplanar_cross_dot x1 x2 x3 x4 hncop
    rw [hchi]
    exact mul_pos (by norm_num) (sq_pos_iff.2 hne)

/-- The vectorSpan of a 4-point set is the span of the three difference
vectors off the first point (ZWVCBMN support). -/
private theorem pa18_vol4_vectorSpan4 (a b c d : V3) :
    vectorSpan ℝ ({a, b, c, d} : Set V3)
      = Submodule.span ℝ ({b - a, c - a, d - a} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ ({a, b, c, d} : Set V3) from by simp)]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro z ⟨p, hp, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  · rw [Submodule.span_le]
    rintro z (rfl | rfl | rfl)
    · exact Submodule.subset_span ⟨b, by simp, rfl⟩
    · exact Submodule.subset_span ⟨c, by simp, rfl⟩
    · exact Submodule.subset_span ⟨d, by simp, rfl⟩

/-- The finrank of the span of two vectors is at most two (ZWVCBMN support;
local copy since the file's own `pa18_finrank_span_pair_le_two` sits below). -/
theorem pa18_vol4_span_pair_le (x y : V3) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set V3)) ≤ 2 := by
  have h2 := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset V3)
  unfold Set.finrank at h2
  rw [show (({x, y} : Finset V3) : Set V3) = ({x, y} : Set V3) from by simp] at h2
  refine h2.trans ?_
  calc ({x, y} : Finset V3).card ≤ ({y} : Finset V3).card + 1 := Finset.card_insert_le x {y}
    _ = 2 := by simp

/-- A non-coplanar 4-point set has linearly independent difference vectors
(ZWVCBMN support; contrapositive through the coplanar finrank bridge). -/
private theorem pa18_vol4_linInd {a b c d : V3}
    (h : ¬Coplanar ({a, b, c, d} : Set V3)) :
    LinearIndependent ℝ ![b - a, c - a, d - a] := by
  set S : Set V3 := ({a, b, c, d} : Set V3) with hS
  have hne : S.Nonempty := ⟨a, by simp [hS]⟩
  rw [linearIndependent_iff_card_eq_finrank_span]
  rw [show Set.range ![b - a, c - a, d - a] = ({b - a, c - a, d - a} : Set V3) from by
    ext x; simp; tauto]
  by_contra hfr
  simp only [Fintype.card_fin] at hfr
  have h3le : ({b - a, c - a, d - a} : Set V3).finrank ℝ ≤ 3 := by
    unfold Set.finrank
    have h1 : Submodule.span ℝ ({b - a, c - a, d - a} : Set V3)
        ≤ (⊤ : Submodule ℝ V3) := Submodule.span_le.2 (Set.subset_univ _)
    exact le_trans (Submodule.finrank_mono h1) (by simp)
  have h2 : ({b - a, c - a, d - a} : Set V3).finrank ℝ ≤ 2 := by omega
  have h2' : Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 := by
    rw [pa18_vol4_vectorSpan4 a b c d]
    exact h2
  have haff : affDim S ≤ 2 := by
    rw [affDim]
    split
    · norm_num
    · exact_mod_cast h2'
  exact h (AFF_DIM_LE_2_IMP_COPLANAR S haff)

/-- Positive volume of the hull of four points with linearly independent
difference vectors: the linear equiv carrying the standard basis to the
three difference vectors maps the coordinate simplex (which contains a
ball, hence has positive volume) into the hull, and Haar preimage scaling
under the equiv transfers positivity (ZWVCBMN support). -/
private theorem pa18_vol4_hull_pos {a b c d : V3}
    (hind : LinearIndependent ℝ ![b - a, c - a, d - a]) :
    0 < MeasureTheory.volume (convexHull ℝ ({a, b, c, d} : Set V3)) := by
  classical
  set b0 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb0
  set w : Fin 3 → V3 := ![b - a, c - a, d - a] with hw
  set f : V3 →ₗ[ℝ] V3 := b0.constr ℝ w with hfdef
  have hfapp : ∀ i, f (b0 i) = w i := fun i => b0.constr_basis (S := ℝ) w i
  have hfeq : ∀ t, f t = ∑ i, b0.equivFun t i • w i := by
    intro t
    have h1 : f t = f (∑ i, b0.equivFun t i • b0 i) := by
      congr 1
      exact (b0.sum_equivFun t).symm
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hfapp]
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro t ht
    have h0 : ∀ i, b0.equivFun t i = 0 := fun i =>
      Fintype.linearIndependent_iff.mp hind (b0.equivFun t) (hfeq t ▸ ht) i
    have h2 : b0.equivFun t = 0 := funext h0
    have h3 : t = b0.equivFun.symm (b0.equivFun t) := (b0.equivFun.symm_apply_apply t).symm
    rw [h3, h2, LinearEquiv.map_zero]
  have hkerinj : Function.Injective f := LinearMap.ker_eq_bot.mp hker
  have hbij : Function.Bijective f :=
    ⟨hkerinj, (LinearMap.injective_iff_surjective).mp hkerinj⟩
  set e : V3 ≃ₗ[ℝ] V3 := LinearEquiv.ofBijective f hbij with he
  -- the coordinate simplex
  set σ : Set V3 := {t | ∀ i, 0 ≤ b0.equivFun t i ∧
    b0.equivFun t 0 + b0.equivFun t 1 + b0.equivFun t 2 ≤ 1} with hσ
  set u : V3 := b0.equivFun.symm (fun _ => (1 / 4 : ℝ)) with hu
  have hucoord : ∀ i, b0.equivFun u i = 1 / 4 := by
    intro i
    rw [hu, b0.equivFun.apply_symm_apply]
  -- coordinate bound: |coord(t) i - coord(u) i| ≤ ‖t - u‖
  have hcoord : ∀ (t : V3) (i : Fin 3),
      |b0.equivFun t i - b0.equivFun u i| ≤ ‖t - u‖ := by
    intro t i
    have hmap : b0.equivFun (t - u) i = b0.equivFun t i - b0.equivFun u i := by
      rw [map_sub]; rfl
    have hsq : (b0.equivFun t i - b0.equivFun u i) ^ 2 ≤ ‖t - u‖ ^ 2 := by
      rw [← hmap, EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun j : Fin 3 => (b0.equivFun (t - u) j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq hsq (norm_nonneg _)
  -- the ball inside the simplex
  have hball : Metric.ball u (1 / 12) ⊆ σ := by
    intro t ht
    have hnorm : ‖t - u‖ < (1:ℝ)/12 := Metric.mem_ball.1 ht
    have hi0 := hcoord t 0
    have hi1 := hcoord t 1
    have hi2 := hcoord t 2
    rw [hucoord 0] at hi0
    rw [hucoord 1] at hi1
    rw [hucoord 2] at hi2
    refine fun i => ?_
    have hi : |b0.equivFun t i - 1 / 4| ≤ ‖t - u‖ := by
      have hx := hcoord t i
      rw [hucoord i] at hx
      exact hx
    have hile := abs_le.1 hi
    constructor
    · linarith
    · have a0 := abs_le.1 hi0
      have a1 := abs_le.1 hi1
      have a2 := abs_le.1 hi2
      have e0 : b0.equivFun t 0 ≤ 1 / 4 + 1 / 12 := by linarith
      have e1 : b0.equivFun t 1 ≤ 1 / 4 + 1 / 12 := by linarith
      have e2 : b0.equivFun t 2 ≤ 1 / 4 + 1 / 12 := by linarith
      linarith
  -- positive volume of the simplex
  have hone : (0 : ℝ) < 1 / 12 := by norm_num
  have hballpos : 0 < MeasureTheory.volume (Metric.ball u (1 / 12)) :=
    IsOpen.measure_pos _ Metric.isOpen_ball ⟨u, Metric.mem_ball_self hone⟩
  have hσpos : 0 < MeasureTheory.volume σ :=
    lt_of_lt_of_le hballpos (MeasureTheory.measure_mono hball)
  -- the simplex maps into the hull
  have hσsub : σ ⊆ e ⁻¹' ((fun x => a + x) ⁻¹'
      (convexHull ℝ ({a, b, c, d} : Set V3))) := by
    intro t ht
    rw [Set.mem_preimage, Set.mem_preimage]
    have htc0 : 0 ≤ b0.repr t 0 := (ht 0).1
    have htc1 : 0 ≤ b0.repr t 1 := (ht 1).1
    have htc2 : 0 ≤ b0.repr t 2 := (ht 2).1
    have htcsum : b0.repr t 0 + b0.repr t 1 + b0.repr t 2 ≤ 1 := (ht 0).2
    refine mem_convexHull_of_exists_fintype
      (w := ![1 - (b0.repr t 0 + b0.repr t 1 + b0.repr t 2),
        b0.repr t 0, b0.repr t 1, b0.repr t 2]) (z := ![a, b, c, d]) ?_ ?_ ?_ ?_
    · intro i
      fin_cases i
      · show 0 ≤ 1 - (b0.repr t 0 + b0.repr t 1 + b0.repr t 2)
        linarith
      · show 0 ≤ b0.repr t 0
        omega
      · show 0 ≤ b0.repr t 1
        omega
      · show 0 ≤ b0.repr t 2
        omega
    · rw [Fin.sum_univ_four]
      show (1 - (b0.repr t 0 + b0.repr t 1 + b0.repr t 2)) + b0.repr t 0 + b0.repr t 1
        + b0.repr t 2 = 1
      ring
    · intro i
      fin_cases i <;> simp
    · have heq' : (e : V3 ≃ₗ[ℝ] V3) t = f t := rfl
      rw [heq', hfeq t, hw, Fin.sum_univ_three, Fin.sum_univ_four]
      simp only [Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons]
      show (1 - (b0.equivFun t 0 + b0.equivFun t 1 + b0.equivFun t 2)) • a
          + b0.equivFun t 0 • b + b0.equivFun t 1 • c + b0.equivFun t 2 • d
        = a + (b0.equivFun t 0 • (b - a) + b0.equivFun t 1 • (c - a)
          + b0.equivFun t 2 • (d - a))
      module
  -- the measure chain
  have hdetsymm : LinearMap.det (e.symm : V3 →ₗ[ℝ] V3) ≠ 0 :=
    (LinearEquiv.isUnit_det' e.symm).ne_zero
  have hcpos : 0 < ENNReal.ofReal |LinearMap.det (e.symm : V3 →ₗ[ℝ] V3)| :=
    ENNReal.ofReal_pos.2 (abs_pos.2 hdetsymm)
  by_contra h0
  have hzero : MeasureTheory.volume (convexHull ℝ ({a, b, c, d} : Set V3)) = 0 :=
    le_antisymm (not_lt.1 h0) (by simp)
  have hle : MeasureTheory.volume σ ≤ 0 := by
    refine le_trans (MeasureTheory.measure_mono hσsub) ?_
    rw [MeasureTheory.Measure.addHaar_preimage_linearEquiv MeasureTheory.volume e _,
      MeasureTheory.measure_preimage_add _ _ _, hzero, mul_zero]
  exact absurd hσpos (not_lt.2 hle)

/-- HOL `ZWVCBMN` (leaf_cell.hl:1585-1629): positive volume of a
non-coplanar tetrahedron hull, via linear independence of the difference
vectors (contrapositive of the `AFF_DIM_LE_2_IMP_COPLANAR` finrank bridge)
and Haar scaling of the coordinate-simplex image. -/
theorem ZWVCBMN (a b c d : V3) (h : ¬Coplanar ({a, b, c, d} : Set V3)) :
    0 < MeasureTheory.volume (convexHull ℝ ({a, b, c, d} : Set V3)) :=
  pa18_vol4_hull_pos (pa18_vol4_linInd h)

/-- `¬Collinear3` for a triple keeps the triple-set affinely independent
(the bridge `OAPVION2_concl` needs; direction finrank 2 on both sides). -/
private theorem pa18_ncol3_affDep {a b c : V3} (h : ¬Collinear3 a b c) :
    ¬affineDependent ({a, b, c} : Set V3) := by
  have hdim := NOT_COLLINEAR_AFF_DIM2 a b c h
  have hne : ({a, b, c} : Set V3) ≠ ∅ := by
    intro hc
    rw [affDim, hc] at hdim
    norm_num at hdim
  have hfin : Module.finrank ℝ (vectorSpan ℝ ({a, b, c} : Set V3)) = 2 := by
    rw [affDim, if_neg hne] at hdim
    exact_mod_cast hdim
  have hne12 : a ≠ b := ne₁₂_of_not_collinear h
  have hne13 : a ≠ c := ne₁₃_of_not_collinear h
  have hne23 : b ≠ c := ne₂₃_of_not_collinear h
  have hcard : Nat.card ({a, b, c} : Set V3) = 3 := by
    have h1 : ({a, b, c} : Set V3).ncard = ({b, c} : Set V3).ncard + 1 :=
      Set.ncard_insert_of_notMem (by simp [hne12, hne13])
    have h2 : ({b, c} : Set V3).ncard = ({c} : Set V3).ncard + 1 :=
      Set.ncard_insert_of_notMem (by simp [hne23])
    have h3 : ({c} : Set V3).ncard = 1 := Set.ncard_singleton c
    have he : Nat.card ({a, b, c} : Set V3) = ({a, b, c} : Set V3).ncard := rfl
    omega
  have hcardfi : Fintype.card ↥({a, b, c} : Set V3) = 3 := by
    rwa [Nat.card_eq_fintype_card] at hcard
  have hrange : Set.range (fun x : ↥({a, b, c} : Set V3) => (x : V3))
      = ({a, b, c} : Set V3) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact x.2
    · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
  intro hdep
  rw [affineDependent] at hdep
  refine hdep ?_
  rw [affineIndependent_iff_le_finrank_vectorSpan ℝ
    (fun x : ↥({a, b, c} : Set V3) => (x : V3)) (n := 2) hcardfi, hrange]
  exact hfin.ge

/-- HOL `MXI_IN_VORONOI_LIST` (leaf_cell.hl:1630-1665): `mxi` sits on the
`omega_list_n` 2–3 segment, so it lands in the stem's Voronoi face at
distance `sqrt 2`. -/
theorem MXI_IN_VORONOI_LIST {V : Set V3} {vl : List V3} (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 vl) (h1 : Real.sqrt 2 ≤ hl vl)
    (h2 : hl (truncateSimplex 2 vl) < Real.sqrt 2) :
    mxi V vl ∈ voronoiList V (truncateSimplex 2 vl) ∧
      dist (vl.getD 0 0) (mxi V vl) = Real.sqrt 2 := by
  have ho2 : omegaListN V vl 2 ∈ voronoiList V (truncateSimplex 2 vl) :=
    OMEGA_LIST_N_IN_VORONOI_LIST_GEN V vl 3 2 2 hp hs hb (le_refl 2) (by omega)
  have ho3 : omegaListN V vl 3 ∈ voronoiList V (truncateSimplex 2 vl) :=
    OMEGA_LIST_N_IN_VORONOI_LIST_GEN V vl 3 2 3 hp hs hb (by omega) (by omega)
  have hconv := CONVEX_VORONOI_LIST V (truncateSimplex 2 vl)
  have hsub2 : convexHull ℝ ({omegaListN V vl 2, omegaListN V vl 3} : Set V3) ⊆
      voronoiList V (truncateSimplex 2 vl) := by
    refine convexHull_min ?_ hconv
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact ho2
    · exact ho3
  obtain ⟨s, hseg, hdist, hmxi⟩ :=
    MXI_EXPLICIT V vl (vl.getD 0 0) (vl.getD 1 0) (vl.getD 2 0) (vl.getD 3 0) hs hp hb
      (list4_eq vl hb.1) h2 h1
  have hseg' : mxi V vl ∈ segment ℝ (omegaListN V vl 2) (omegaListN V vl 3) := by
    rw [← hmxi]; exact hseg
  have hdist' : dist (vl.getD 0 0) (mxi V vl) = Real.sqrt 2 := by
    rw [show vl.getD 0 0 = hdV vl from by cases vl <;> simp [hdV], ← hmxi]
    exact hdist
  exact ⟨hsub2 (by rw [convexHull_pair]; exact hseg'), hdist'⟩

/-- HOL `VORONOI_LIST_EQ` (leaf_cell.hl:1666-1687): every point of a Voronoi
list cell is equidistant from the list points (the pairwise `voronoi_closed`
inequalities close up to equalities). -/
theorem VORONOI_LIST_EQ {V : Set V3} {ul : List V3} {p : V3} {k : ℕ}
    (hp : p ∈ voronoiList V ul) (hb : barV V k ul) :
    ∃ r : ℝ, ∀ q ∈ setOfList ul, dist p q = r := by
  rw [voronoiList, voronoiSet, Set.mem_sInter] at hp
  have hle : ∀ v ∈ setOfList ul, ∀ w ∈ V, dist p v ≤ dist p w := by
    intro v hv
    have hv2 : voronoiClosed V v ∈ {voronoiClosed V v | v ∈ setOfList ul} :=
      ⟨v, hv, rfl⟩
    exact (hp _ hv2)
  refine ⟨dist p (hdV ul), fun q hq => ?_⟩
  have hh : 1 ≤ ul.length := by
    have := hb.1
    omega
  have hsub : setOfList ul ⊆ V := BARV_SUBSET V k ul hb
  have h1 : dist p q ≤ dist p (hdV ul) := hle q hq (hdV ul) (hsub (HD_IN_SET_OF_LIST ul hh))
  have h2 : dist p (hdV ul) ≤ dist p q := hle (hdV ul) (HD_IN_SET_OF_LIST ul hh) q (hsub hq)
  exact le_antisymm h1 h2

/-- HOL `NOT_COL_IMP_RADV` (leaf_cell.hl:1688-1869): immediate from
`OAPVION2_concl` via the `pa18_ncol3_affDep` bridge. -/
theorem NOT_COL_IMP_RADV (va vb vc : V3) (h : ¬Collinear3 va vb vc) :
    ∀ w ∈ ({va, vb, vc} : Set V3),
      radV ({va, vb, vc} : Set V3) = dist (circumcenter ({va, vb, vc} : Set V3)) w :=
  OAPVION2_concl ({va, vb, vc} : Set V3) (pa18_ncol3_affDep h)

/-- HOL `MCELL3_NONPLANAR` (leaf_cell.hl:1698-1794): the `mcell3` hull
contains a non-collinear stem triple plus `mxi`, which provably stays off
the stem's affine span (else it would be the stem circumcenter at radius
`sqrt 2 > hl`); coplanarity would force `affDim` past 2. -/
theorem MCELL3_NONPLANAR {V : Set V3} {vl : List V3} (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 vl) (h1 : Real.sqrt 2 ≤ hl vl)
    (h2 : hl (truncateSimplex 2 vl) < Real.sqrt 2) :
    ¬Coplanar (mcell3 V vl) := by
  have e0 : truncateSimplex 2 vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] :=
    BARV3_TRUNC2 hb
  have hb2 : barV V 2 (truncateSimplex 2 vl) := TRUNCATE_SIMPLEX_BARV V 2 3 vl hb (by omega)
  have hleaf : leaf V (truncateSimplex 2 vl) := ⟨hb2, h2⟩
  have hT : setOfList (truncateSimplex 2 vl)
      = ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) := by
    rw [e0]
    ext t
    simp [setOfList]
  have hncol : ¬Collinear3 (vl.getD 0 0) (vl.getD 1 0) (vl.getD 2 0) := by
    rw [show vl.getD 0 0 = (truncateSimplex 2 vl)[0]! from by rw [e0]; simp,
      show vl.getD 1 0 = (truncateSimplex 2 vl)[1]! from by rw [e0]; simp,
      show vl.getD 2 0 = (truncateSimplex 2 vl)[2]! from by rw [e0]; simp]
    exact GBEWYFX hp hs hleaf
  have hmxi := MXI_IN_VORONOI_LIST hp hs hb h1 h2
  -- mxi is NOT in the stem's affine span (else it is the circumcenter at radius sqrt 2)
  have hnotin : mxi V vl ∉ (affineSpan ℝ (setOfList (truncateSimplex 2 vl)) : Set V3) := by
    intro hmem
    obtain ⟨r, hr⟩ := VORONOI_LIST_EQ hmxi.1 hb2
    have hd0 : dist (mxi V vl) (vl.getD 0 0) = Real.sqrt 2 := by
      rw [dist_comm]; exact hmxi.2
    have hr0 : dist (mxi V vl) (vl.getD 0 0) = r := hr _ (by rw [hT]; simp)
    have heqall : ∃ c : ℝ, ∀ w ∈ setOfList (truncateSimplex 2 vl), dist (mxi V vl) w = c :=
      ⟨Real.sqrt 2, fun w hw => by rw [hr w hw, ← hr0, hd0]⟩
    have hcirc : mxi V vl = circumcenter (setOfList (truncateSimplex 2 vl)) :=
      OAPVION3 (setOfList (truncateSimplex 2 vl)) (by rw [hT]; exact pa18_ncol3_affDep hncol)
        (mxi V vl) hmem heqall
    have hhlbad : hl (truncateSimplex 2 vl) = Real.sqrt 2 := by
      show radV (setOfList (truncateSimplex 2 vl)) = Real.sqrt 2
      rw [hT] at hcirc
      rw [hT, NOT_COL_IMP_RADV (vl.getD 0 0) (vl.getD 1 0) (vl.getD 2 0) hncol
        (vl.getD 0 0) (by simp), ← hcirc]
      exact hd0
    rw [hhlbad] at h2
    exact absurd h2 (by norm_num)
  -- coplanarity of the cell contradicts the dimension jump (HOL 1b/1c)
  intro hcFalse
  obtain ⟨u, v, w, hcsub⟩ := hcFalse
  have hm3 : mcell3 V vl = convexHull ℝ (setOfList (truncateSimplex 2 vl) ∪ {mxi V vl}) := by
    rw [mcell3, if_pos ⟨h2, h1⟩]
  have hnotin2 : mxi V vl ∉ (affineSpan ℝ ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3)) := by
    rw [hT] at hnotin
    exact hnotin
  have hcopU : Coplanar (({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) ∪ {mxi V vl}) := by
    refine ⟨u, v, w, fun q hq => hcsub (by
      rw [hm3]; exact subset_convexHull ℝ _ (by rw [hT]; exact hq))⟩
  have hdimU : affDim (({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) ∪ {mxi V vl}) ≤ 2 :=
    COPLANAR_IMP_AFF_DIM hcopU
  have hUnion : (({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) ∪ {mxi V vl})
      = insert (mxi V vl) ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) := by
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hdimT : affDim ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) = 2 :=
    NOT_COLLINEAR_AFF_DIM2 (vl.getD 0 0) (vl.getD 1 0) (vl.getD 2 0) hncol
  rw [hUnion, pa18_affDim_insert ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) (mxi V vl)
    ⟨vl.getD 0 0, by simp⟩ hnotin2, hdimT] at hdimU
  norm_num at hdimU

/-- HOL `MCELL2_SUBSET_AFF_GE` (leaf_cell.hl:1870-?). -/
theorem MCELL2_SUBSET_AFF_GE (V : Set V3) (ul : List V3) :
    mcell2 V ul ⊆ affGe {hdV ul, hdV ul.tail} {mxi V ul, omegaListN V ul 3} := by
  by_cases h : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
  · rw [mcell2, if_pos h]
    intro x hx
    exact hx.2
  · rw [mcell2, if_neg h]
    exact Set.empty_subset _

/-- HOL `CONDS_IN_CONV2_pa18` (leaf_cell.hl:1870-?). -/
theorem CONDS_IN_CONV2_pa18 {v w : V3} {t2 t3 : ℝ} (h2 : 0 ≤ t2) (h3 : 0 ≤ t3)
    (hne : ¬(t2 = 0 ∧ t3 = 0)) :
    (t2 / (t2 + t3)) • v + (t3 / (t2 + t3)) • w ∈ convexHull ℝ ({v, w} : Set V3) := by
  have hpos : 0 < t2 + t3 := by
    by_contra hcon
    push_neg at hcon
    exact hne ⟨by linarith, by linarith⟩
  have hsum1 : t2 / (t2 + t3) + t3 / (t2 + t3) = 1 := by field_simp
  rw [convexHull_pair]
  simp only [segment, Set.mem_setOf_eq]
  exact ⟨t2 / (t2 + t3), t3 / (t2 + t3), div_nonneg h2 hpos.le, div_nonneg h3 hpos.le,
    hsum1, rfl⟩

private theorem pa18_mem_convexHull_triple {a b c p : V3} :
    c ∈ convexHull ℝ ({a, b, p} : Set V3) ↔
      ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
        c = u • a + v • b + w • p := by
  have hset : ({a, b, p, p} : Set V3) = ({a, b, p} : Set V3) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [← hset, CONVEX_HULL_4]
  constructor
  · rintro ⟨t1, t2, t3, t4, hh1, hh2, hh3, hh4, hsum, hc⟩
    refine ⟨t1, t2, t3 + t4, hh1, hh2, add_nonneg hh3 hh4, by linarith, ?_⟩
    rw [hc]
    module
  · rintro ⟨u, v, w, hh1, hh2, hh3, hsum, hc⟩
    refine ⟨u, v, w, 0, hh1, hh2, hh3, le_refl _, by linarith, ?_⟩
    rw [hc]
    module

/-- HOL `CONVEX_PLANE_INTER` (leaf_cell.hl:1870-2053). -/
theorem CONVEX_PLANE_INTER (a b p q : V3) (hab : a ≠ b) (hd : a ≠ p ∧ b ≠ p)
    (hq : q ∈ affGt {a, b} {p}) :
    ∃ c, c ∈ affGt {a, b} {p} ∧
      c ∈ convexHull ℝ ({a, b, p} : Set V3) ∩ convexHull ℝ ({a, b, q} : Set V3) := by
  -- q = (1 - t2 - t3) • a + t2 • b + t3 • p with 0 < t3 (AFF_GT_2_1 shape)
  obtain ⟨t3, ht3, t2, hvec⟩ :=
    (affGt_pair_iff (v0 := a) (v1 := b) (x := p) hab (Ne.symm hd.1)
      (Ne.symm hd.2)).1 hq
  have hqrep : q = (1 - t2 - t3) • a + t2 • b + t3 • p := by
    have hqa : q = a + (q - a) := by module
    rw [hqa, hvec]
    module
  -- tip weight τ := t3 / D, D := 2 max (1-t2-t3) 0 + 2 max t2 0 + t3 + 1
  have hm1 : (0:ℝ) ≤ max (1 - t2 - t3) 0 := le_max_right _ _
  have hm2 : (0:ℝ) ≤ max t2 0 := le_max_right _ _
  have hle1 : (1:ℝ) - t2 - t3 ≤ max (1 - t2 - t3) 0 := le_max_left _ _
  have hle2 : t2 ≤ max t2 0 := le_max_left _ _
  have hDpos : (0:ℝ) < 2 * max (1 - t2 - t3) 0 + 2 * max t2 0 + t3 + 1 := by
    linarith
  set D := 2 * max (1 - t2 - t3) 0 + 2 * max t2 0 + t3 + 1 with hDdef
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hτpos : (0:ℝ) < t3 / D := div_pos ht3 hDpos
  have hτ1 : t3 / D ≤ 1 := by
    rw [div_le_one hDpos]
    linarith
  refine ⟨((1 - t3 / D) / 2) • a + ((1 - t3 / D) / 2) • b + (t3 / D) • p, ?_, ?_, ?_⟩
  · -- the open wedge: tip weight t3 / D
    rw [affGt_pair_iff hab (Ne.symm hd.1) (Ne.symm hd.2)]
    exact ⟨t3 / D, hτpos, (1 - t3 / D) / 2, by module⟩
  · -- hull {a,b,p}: weights ((1-τ)/2, (1-τ)/2, τ)
    rw [pa18_mem_convexHull_triple]
    exact ⟨(1 - t3 / D) / 2, (1 - t3 / D) / 2, t3 / D, by linarith, by linarith, hτpos.le,
      by ring, rfl⟩
  · -- hull {a,b,q}: weights ((1-τ)/2 - (1-t2-t3)/D, (1-τ)/2 - t2/D, 1/D)
    have hw1 : 0 ≤ (1 - t3 / D) / 2 - (1 - t2 - t3) / D := by
      have hform : (1 - t3 / D) / 2 - (1 - t2 - t3) / D
          = (2 * max t2 0 + 1 + 2 * (max (1 - t2 - t3) 0 - (1 - t2 - t3))) / (2 * D) := by
        rw [hDdef]
        field_simp
        ring
      rw [hform]
      exact div_nonneg (by linarith) (by linarith)
    have hw2 : 0 ≤ (1 - t3 / D) / 2 - t2 / D := by
      have hform : (1 - t3 / D) / 2 - t2 / D
          = (2 * max (1 - t2 - t3) 0 + 1 + 2 * (max t2 0 - t2)) / (2 * D) := by
        rw [hDdef]
        field_simp
        ring
      rw [hform]
      exact div_nonneg (by linarith) (by linarith)
    have hsum : (1 - t3 / D) / 2 - (1 - t2 - t3) / D + ((1 - t3 / D) / 2 - t2 / D)
        + 1 / D = 1 := by
      field_simp
      ring
    have hpt : ((1 - t3 / D) / 2) • a + ((1 - t3 / D) / 2) • b + (t3 / D) • p
        = ((1 - t3 / D) / 2 - (1 - t2 - t3) / D) • a
          + ((1 - t3 / D) / 2 - t2 / D) • b + (1 / D) • q := by
      rw [hqrep]
      apply WithLp.ofLp_injective
      funext i
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [pa18_mem_convexHull_triple]
    exact ⟨(1 - t3 / D) / 2 - (1 - t2 - t3) / D, (1 - t3 / D) / 2 - t2 / D, 1 / D,
      hw1, hw2, div_nonneg zero_le_one hDpos.le, hsum, hpt⟩

/-- HOL `CONVEX_R3_INTER` (leaf_cell.hl:1870-2053). -/
theorem CONVEX_R3_INTER (a b c p q : V3) (hnc : ¬Coplanar ({a, b, c, p} : Set V3))
    (hq : q ∈ affGt {a, b, c} {p}) :
    ∃ d : V3, ¬Coplanar ({a, b, c, d} : Set V3) ∧
      d ∈ convexHull ℝ ({a, b, c, p} : Set V3) ∩ convexHull ℝ ({a, b, c, q} : Set V3) := by
  -- p misses the stem triple (else the 4-point set is coplanar outright)
  have hdis : Disjoint ({a, b, c} : Set V3) {p} := by
    rw [Set.disjoint_singleton_right]
    intro hmem
    refine hnc ⟨a, b, c, fun t ht => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with h1 | h2 | h3 | h4
    · rw [h1]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Set.mem_insert a ({b, c} : Set V3)))
    · rw [h2]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Or.inr (Set.mem_insert b ({c} : Set V3))))
    · rw [h3]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Or.inr (Or.inr (Set.mem_singleton c))))
    · rw [h4]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ hmem)
  -- q = t1 • a + t2 • b + t3 • c + t4 • p with 0 < t4, sum = 1 (AFF_GT_3_1)
  rw [AFF_GT_3_1 a b c p hdis] at hq
  simp only [Set.mem_setOf_eq] at hq
  obtain ⟨t1, t2, t3, t4, ht4, hsum4, hpoint⟩ := hq
  -- s := 1/D with D := 4 + 3|t1| + 3|t2| + 3|t3| (HOL's abs-form; the max-form
  -- is unsound when some tᵢ are very negative)
  have hDpos : (0:ℝ) < 4 + 3 * |t1| + 3 * |t2| + 3 * |t3| := by positivity
  set D := 4 + 3 * |t1| + 3 * |t2| + 3 * |t3| with hDdef
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have b11 : (0:ℝ) ≤ |t1| := by
    have h := neg_abs_le (α := ℝ) (-t1)
    simpa using h
  have b22 : (0:ℝ) ≤ |t2| := by
    have h := neg_abs_le (α := ℝ) (-t2)
    simpa using h
  have b33 : (0:ℝ) ≤ |t3| := by
    have h := neg_abs_le (α := ℝ) (-t3)
    simpa using h
  have hs1 : 1 / D ≤ 1 := (div_le_one hDpos).2 (by linarith)
  have e11 : (0:ℝ) ≤ |t1| + t1 := by
    have h := neg_abs_le (α := ℝ) t1
    linarith
  have e22 : (0:ℝ) ≤ |t2| + t2 := by
    have h := neg_abs_le (α := ℝ) t2
    linarith
  have e33 : (0:ℝ) ≤ |t3| + t3 := by
    have h := neg_abs_le (α := ℝ) t3
    linarith
  have hw1 : 0 ≤ (1 - 1 / D) / 3 + 1 / D * t1 := by
    field_simp
    linarith
  have hw2 : 0 ≤ (1 - 1 / D) / 3 + 1 / D * t2 := by
    field_simp
    linarith
  have hw3 : 0 ≤ (1 - 1 / D) / 3 + 1 / D * t3 := by
    field_simp
    linarith
  have hcomb : (1 - 1 / D) / 3 + 1 / D * t1 + ((1 - 1 / D) / 3 + 1 / D * t2)
      + ((1 - 1 / D) / 3 + 1 / D * t3) + 1 / D * t4 = 1 := by
    field_simp
    linarith
  -- non-coplanarity of the witness: chi(D) = (t4/D) * chi(p) with t4 > 0
  have hχp : chiMsb [a, b, c] p ≠ 0 := fun h0 => hnc ((CHI_MSB_COPLANAR a b c p).2 h0)
  have hdcomb : ((1 - 1 / D) / 3) • a + ((1 - 1 / D) / 3) • b + ((1 - 1 / D) / 3) • c
      + (1 / D) • q
      = ((1 - 1 / D) / 3 + 1 / D * t1) • a + ((1 - 1 / D) / 3 + 1 / D * t2) • b
        + ((1 - 1 / D) / 3 + 1 / D * t3) • c + (1 / D * t4) • p := by
    rw [hpoint]
    module
  have hd0 : chiMsb [a, b, c] (((1 - 1 / D) / 3) • a + ((1 - 1 / D) / 3) • b
      + ((1 - 1 / D) / 3) • c + (1 / D) • q) ≠ 0 := by
    rw [hdcomb]
    intro h0
    rw [chi_msb_additive_d a b c p ((1 - 1 / D) / 3 + 1 / D * t1)
      ((1 - 1 / D) / 3 + 1 / D * t2) ((1 - 1 / D) / 3 + 1 / D * t3) (1 / D * t4)
      hcomb] at h0
    exact hχp ((mul_eq_zero.1 h0).resolve_left
      (mul_ne_zero (div_ne_zero one_ne_zero hDpos.ne') (ne_of_gt ht4)))
  refine ⟨((1 - 1 / D) / 3) • a + ((1 - 1 / D) / 3) • b + ((1 - 1 / D) / 3) • c
      + (1 / D) • q, ?_, ?_, ?_⟩
  · intro hc
    exact hd0 ((CHI_MSB_COPLANAR a b c _).1 hc)
  · -- hull {a,b,c,p}: the combined weights, via hdcomb
    rw [CONVEX_HULL_4]
    exact ⟨(1 - 1 / D) / 3 + 1 / D * t1, (1 - 1 / D) / 3 + 1 / D * t2,
      (1 - 1 / D) / 3 + 1 / D * t3, 1 / D * t4, hw1, hw2, hw3,
      mul_nonneg (le_of_lt (div_pos one_pos hDpos)) ht4.le, hcomb, hdcomb⟩
  · -- hull {a,b,c,q}: the witness is already a convex rep
    rw [CONVEX_HULL_4]
    exact ⟨(1 - 1 / D) / 3, (1 - 1 / D) / 3, (1 - 1 / D) / 3, 1 / D, by linarith,
      by linarith, by linarith, le_of_lt (div_pos one_pos hDpos), by ring, rfl⟩

private theorem pa18_convex_affGe {s t : Set V3} (hfin : (s ∪ t).Finite) :
    Convex ℝ (affGe s t) := by
  intro x hx y hy a b ha hb hab
  simp only [affGe, Affsign, Set.mem_setOf_eq] at hx hy
  obtain ⟨f1, _, hx1, hx2, hx3⟩ := hx
  obtain ⟨f2, _, hy1, hy2, hy3⟩ := hy
  refine ⟨fun p => a * f1 p + b * f2 p, hfin, ?_, ?_, ?_⟩
  · have key : ∀ (g : V3 → ℝ) (c : ℝ), ∑ q ∈ hfin.toFinset, (c * g q) • q
        = c • ∑ q ∈ hfin.toFinset, g q • q := by
      intro g c
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [smul_smul]
    have hsum1 : ∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q) • q
        = ∑ q ∈ hfin.toFinset, ((a * f1 q) • q + (b * f2 q) • q) := by
      exact Finset.sum_congr rfl fun q _ => by rw [add_smul]
    rw [hsum1, Finset.sum_add_distrib, key, key, hx1, hy1]
  · intro p hp
    have h1 : 0 ≤ f1 p := hx2 p hp
    have h2 : 0 ≤ f2 p := hy2 p hp
    show 0 ≤ a * f1 p + b * f2 p
    exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
  · show (∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q)) = 1
    have h3' : ∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q)
        = a * ∑ q ∈ hfin.toFinset, f1 q + b * ∑ q ∈ hfin.toFinset, f2 q := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h3', hx3, hy3]
    simp only [mul_one]
    exact hab

/-- HOL `MCELL2_CONVEX` (leaf_cell.hl:2054-2131). -/
theorem MCELL2_CONVEX {V : Set V3} {vl : List V3} (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 vl) : Convex ℝ (mcell2 V vl) := by
  by_cases h : hl (truncateSimplex 1 vl) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl vl
  · rw [mcell2, if_pos h]
    show Convex ℝ (((rconeGe (hdV vl) (hdV vl.tail)
        (hl (truncateSimplex 1 vl) / Real.sqrt 2) ∩
      rconeGe (hdV vl.tail) (hdV vl) (hl (truncateSimplex 1 vl) / Real.sqrt 2)) ∩
      affGe {hdV vl, hdV vl.tail} {mxi V vl, omegaListN V vl 3}))
    have hrcone : 0 ≤ hl (truncateSimplex 1 vl) / Real.sqrt 2 :=
      div_nonneg (BARV_IMP_HL_1_POS_LT V vl hs hp hb).le (Real.sqrt_nonneg 2)
    have hafffin : (({hdV vl, hdV vl.tail} ∪ {mxi V vl, omegaListN V vl 3} : Set V3).Finite) :=
      Set.Finite.union (Set.Finite.insert _ (Set.finite_singleton _))
        (Set.Finite.insert _ (Set.finite_singleton _))
    exact ((CONVEX_RCONE_GE _ _ _ hrcone).inter
      (CONVEX_RCONE_GE _ _ _ hrcone)).inter (pa18_convex_affGe hafffin)
  · rw [mcell2, if_neg h]
    exact convex_empty

/-- HOL `MCELL_CONVEX` (leaf_cell.hl:2054-2131). -/
theorem MCELL_CONVEX {V : Set V3} {vl : List V3} {k : ℕ} (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 vl) (hk : 2 ≤ k) : Convex ℝ (mcell k V vl) := by
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · have h2 : k = 2 := by omega
    subst h2
    exact MCELL2_CONVEX hs hp hb
  · rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · have h3 : k = 3 := by omega
      subst h3
      show Convex ℝ (mcell3 V vl)
      unfold mcell3
      split
      · exact convex_convexHull ℝ _
      · exact convex_empty
    · have h0 : ¬(k = 0) := by omega
      have h1 : ¬(k = 1) := by omega
      have h2 : ¬(k = 2) := by omega
      have h3 : ¬(k = 3) := by omega
      simp only [mcell, if_neg h0, if_neg h1, if_neg h2, if_neg h3]
      unfold mcell4
      split
      · exact convex_convexHull ℝ _
      · exact convex_empty

private theorem pa18_mem_affineSpan_triple {u v w z : V3} {s1 s2 : ℝ}
    (hz : z = (1 - s1 - s2) • u + s1 • v + s2 • w) :
    z ∈ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) := by
  rw [SetLike.mem_coe, mem_affineSpan_iff_exists]
  refine ⟨v, Or.inr (Set.mem_insert v ({w} : Set V3)), z -ᵥ v, ?_, by rw [vsub_vadd]⟩
  have hvsub : (z -ᵥ v : V3) = z - v := rfl
  have hle : Submodule.span ℝ ({u - v, w - v} : Set V3) ≤
      vectorSpan ℝ ({u, v, w} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right (k := ℝ)
      (Set.mem_insert_of_mem u (Set.mem_insert v ({w} : Set V3))), Submodule.span_le]
    rintro y (rfl | rfl)
    · exact Submodule.subset_span ⟨u, Set.mem_insert u ({v, w} : Set V3), rfl⟩
    · exact Submodule.subset_span ⟨w, Or.inr (Or.inr (Set.mem_singleton w)), rfl⟩
  show (z -ᵥ v : V3) ∈ vectorSpan ℝ ({u, v, w} : Set V3)
  rw [hvsub]
  refine hle (Submodule.mem_span_pair.2 ⟨1 - s1 - s2, s2, ?_⟩)
  rw [hz]
  module

private theorem pa18_linearIndependent_of_notCoplanar (a b c q : V3)
    (hnc : ¬Coplanar ({a, b, c, q} : Set V3)) :
    LinearIndependent ℝ ![q - a, b - a, c - a] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hcon
  push_neg at hcon
  obtain ⟨i, hi⟩ := hcon
  have hrel : g 0 • (q - a) + g 1 • (b - a) + g 2 • (c - a) = (0 : V3) := by
    simpa [Fin.sum_univ_three] using hg
  fin_cases i
  · have hg0 : g 0 ≠ 0 := hi
    have hstep : q - a = (-g 1 / g 0) • (b - a) + (-g 2 / g 0) • (c - a) := by
      refine smul_right_injective (M := V3) hg0 ?_
      simp only
      rw [smul_add, smul_smul, smul_smul]
      have h1 : g 0 * (-g 1 / g 0) = -g 1 := by field_simp
      have h2 : g 0 * (-g 2 / g 0) = -g 2 := by field_simp
      rw [h1, h2]
      linear_combination (norm := module) hrel
    have hq : q = (1 - -g 1 / g 0 - -g 2 / g 0) • a + (-g 1 / g 0) • b + (-g 2 / g 0) • c := by
      have hqa : q = a + (q - a) := by module
      rw [hqa, hstep]
      module
    refine hnc ⟨a, b, c, fun t ht => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with h1 | h2 | h3 | h4
    · rw [h1]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Set.mem_insert a ({b, c} : Set V3)))
    · rw [h2]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Or.inr (Set.mem_insert b ({c} : Set V3))))
    · rw [h3]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Or.inr (Or.inr (Set.mem_singleton c))))
    · rw [h4]
      exact pa18_mem_affineSpan_triple (u := a) (v := b) (w := c)
        (s1 := -g 1 / g 0) (s2 := -g 2 / g 0) hq
  · have hg1 : g 1 ≠ 0 := hi
    have hstep : b - a = (-g 0 / g 1) • (q - a) + (-g 2 / g 1) • (c - a) := by
      refine smul_right_injective (M := V3) hg1 ?_
      simp only
      rw [smul_add, smul_smul, smul_smul]
      have h1 : g 1 * (-g 0 / g 1) = -g 0 := by field_simp
      have h2 : g 1 * (-g 2 / g 1) = -g 2 := by field_simp
      rw [h1, h2]
      linear_combination (norm := module) hrel
    have hb : b = (1 - -g 0 / g 1 - -g 2 / g 1) • a + (-g 0 / g 1) • q + (-g 2 / g 1) • c := by
      have hba : b = a + (b - a) := by module
      rw [hba, hstep]
      module
    refine hnc ⟨a, q, c, fun t ht => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with h1 | h2 | h3 | h4
    · rw [h1]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Set.mem_insert a ({q, c} : Set V3)))
    · rw [h2]
      exact pa18_mem_affineSpan_triple (u := a) (v := q) (w := c)
        (s1 := -g 0 / g 1) (s2 := -g 2 / g 1) hb
    · rw [h3]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Or.inr (Or.inr (Set.mem_singleton c))))
    · rw [h4]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Or.inr (Set.mem_insert q ({c} : Set V3))))
  · have hg2 : g 2 ≠ 0 := hi
    have hstep : c - a = (-g 0 / g 2) • (q - a) + (-g 1 / g 2) • (b - a) := by
      refine smul_right_injective (M := V3) hg2 ?_
      simp only
      rw [smul_add, smul_smul, smul_smul]
      have h1 : g 2 * (-g 0 / g 2) = -g 0 := by field_simp
      have h2 : g 2 * (-g 1 / g 2) = -g 1 := by field_simp
      rw [h1, h2]
      linear_combination (norm := module) hrel
    have hc : c = (1 - -g 0 / g 2 - -g 1 / g 2) • a + (-g 0 / g 2) • q + (-g 1 / g 2) • b := by
      have hca : c = a + (c - a) := by module
      rw [hca, hstep]
      module
    refine hnc ⟨a, q, b, fun t ht => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with h1 | h2 | h3 | h4
    · rw [h1]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Set.mem_insert a ({q, b} : Set V3)))
    · rw [h2]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Or.inr (Or.inr (Set.mem_singleton b))))
    · rw [h3]
      exact pa18_mem_affineSpan_triple (u := a) (v := q) (w := b)
        (s1 := -g 0 / g 2) (s2 := -g 1 / g 2) hc
    · rw [h4]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Or.inr (Set.mem_insert q ({b} : Set V3))))

/-- HOL `CHI_MSB_AFF_GT_0` (leaf_cell.hl:2132-2177). -/
theorem CHI_MSB_AFF_GT_0 (a b c q q' : V3)
    (hnc : ¬Coplanar ({a, b, c, q} : Set V3))
    (hq : 0 < chiMsb [a, b, c] q) (hq' : 0 < chiMsb [a, b, c] q') :
    q' ∈ affGt {a, b, c} {q} := by
  have hchi : chiMsb [a, b, c] q ≠ 0 := by
    intro hcon
    exact hnc ((CHI_MSB_COPLANAR a b c q).2 hcon)
  have hli := pa18_linearIndependent_of_notCoplanar a b c q hnc
  have hspan : Submodule.span ℝ (Set.range ![q - a, b - a, c - a]) = (⊤ : Submodule ℝ V3) := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![q - a, b - a, c - a])) = 3 := by
      rw [finrank_span_eq_card hli]
      simp
    have h2 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
    exact Submodule.eq_top_of_finrank_eq (by rw [h1, h2])
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)
    (x := (q' - a : V3)) (v := ![q - a, b - a, c - a])).1
    (by rw [hspan]; exact Submodule.mem_top)
  have hdec : f 0 • (q - a) + f 1 • (b - a) + f 2 • (c - a) = q' - a := by
    simpa [Fin.sum_univ_three] using hf
  have hrep : q' = (1 - f 0 - f 1 - f 2) • a + f 1 • b + f 2 • c + f 0 • q := by
    have hqa : q' = a + (q' - a) := by module
    rw [hqa, ← hdec]
    module
  have hchiq' : chiMsb [a, b, c] q' = f 0 * chiMsb [a, b, c] q := by
    rw [hrep]
    exact chi_msb_additive_d a b c q _ _ _ _ (by ring)
  have hf0 : 0 < f 0 := by
    by_contra hcon
    push_neg at hcon
    have hle : f 0 * chiMsb [a, b, c] q ≤ 0 := by nlinarith
    rw [hchiq'] at hq'
    linarith
  have hdis : Disjoint ({a, b, c} : Set V3) {q} := by
    rw [Set.disjoint_singleton_right]
    intro hqin
    refine hnc ⟨a, b, c, fun t ht => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with h1 | h2 | h3 | h4
    · rw [h1]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Set.mem_insert a ({b, c} : Set V3)))
    · rw [h2]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Or.inr (Set.mem_insert b ({c} : Set V3))))
    · rw [h3]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ (Or.inr (Or.inr (Set.mem_singleton c))))
    · rw [h4]
      exact SetLike.mem_coe.mpr (mem_affineSpan ℝ hqin)
  rw [AFF_GT_3_1 a b c q hdis]
  exact ⟨1 - f 0 - f 1 - f 2, f 1, f 2, f 0, hf0, by ring, hrep⟩

/-- HOL `CHI_MSB_POS2` (leaf_cell.hl:2132-2177). -/
theorem CHI_MSB_POS2 (a b c d p : V3) (hd : a ≠ b ∧ b ≠ c)
    (hd' : d ∈ affGt {a, b} {c}) :
    reEqvl (chiMsb [a, b, d] p) (chiMsb [a, b, c] p) := by
  by_cases hcab : c = a ∨ c = b
  · -- degenerate: the tip collapses into the base pair, both sides vanish
    obtain hca | hcb := hcab
    · have hzc : chiMsb [a, b, c] p = 0 := by
        rw [hca, chiMsb_det]
        exact Matrix.det_eq_zero_of_row_eq_zero 2 (by intro j; simp)
      have hd0 : chiMsb [a, b, d] p = 0 := by
        rw [chi_msb_swap_23 a b d p, neg_eq_zero]
        obtain ⟨f, hfin, hdsum, -, hdsum1⟩ := hd'
        have hpts : ∀ w ∈ ({a, b} : Set V3) ∪ {c}, w = a ∨ w = b := by
          intro w hw
          rcases hw with hw | hw
          · rcases hw with hw | hw
            · exact Or.inl hw
            · exact Or.inr hw
          · exact Or.inl (hw.trans hca)
        have hE : hfin.toFinset = insert a ({b} : Finset V3) := by
          ext w
          simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton, hca]
          tauto
        have hnb : a ∉ ({b} : Finset V3) := by simp [hd.1]
        rw [hE, Finset.sum_insert hnb, Finset.sum_singleton] at hdsum hdsum1
        have hfa : f a = 1 - f b := by linarith
        have hd2 : d = (1 - f b) • a + f b • b := by
          rw [hdsum, hfa]
        refine AFFINE_IMP_CHI_MSB_0 [a, b, p] d (by norm_num) ?_
        have hset : setOfList [a, b, p] = ({a, b, p} : Set V3) := by
          ext t
          simp [setOfList]
        rw [hset]
        refine pa18_mem_affineSpan_triple (u := a) (v := b) (w := p) (s1 := f b) (s2 := 0) ?_
        rw [hd2]
        module
      rw [hd0, hzc]
      exact ⟨1, one_pos, by ring⟩
    · have hzc : chiMsb [a, b, c] p = 0 := by
        rw [chi_msb_swap_23 a b c p, neg_eq_zero]
        refine AFFINE_IMP_CHI_MSB_0 [a, b, p] c (by norm_num) ?_
        have hset : setOfList [a, b, p] = ({a, b, p} : Set V3) := by
          ext t
          simp [setOfList]
        rw [hset]
        exact pa18_mem_affineSpan_triple (u := a) (v := b) (w := p)
          (s1 := 1) (s2 := 0) (by rw [hcb]; module)
      have hd0 : chiMsb [a, b, d] p = 0 := by
        rw [chi_msb_swap_23 a b d p, neg_eq_zero]
        obtain ⟨f, hfin, hdsum, -, hdsum1⟩ := hd'
        have hpts : ∀ w ∈ ({a, b} : Set V3) ∪ {c}, w = a ∨ w = b := by
          intro w hw
          rcases hw with hw | hw
          · rcases hw with hw | hw
            · exact Or.inl hw
            · exact Or.inr hw
          · exact Or.inr (hw.trans hcb)
        have hE : hfin.toFinset = insert a ({b} : Finset V3) := by
          ext w
          simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton, hcb]
          tauto
        have hnb : a ∉ ({b} : Finset V3) := by simp [hd.1]
        rw [hE, Finset.sum_insert hnb, Finset.sum_singleton] at hdsum hdsum1
        have hfa : f a = 1 - f b := by linarith
        have hd2 : d = (1 - f b) • a + f b • b := by
          rw [hdsum, hfa]
        refine AFFINE_IMP_CHI_MSB_0 [a, b, p] d (by norm_num) ?_
        have hset : setOfList [a, b, p] = ({a, b, p} : Set V3) := by
          ext t
          simp [setOfList]
        rw [hset]
        refine pa18_mem_affineSpan_triple (u := a) (v := b) (w := p) (s1 := f b) (s2 := 0) ?_
        rw [hd2]
        module
      rw [hd0, hzc]
      exact ⟨1, one_pos, by ring⟩
  · -- non-degenerate: pull the tip out via affGt_pair_iff and chi additivity
    obtain ⟨t3, ht3, hcoe, hdvec⟩ :=
      (affGt_pair_iff (v0 := a) (v1 := b) (x := c) hd.1
        (fun hcon => hcab (Or.inl hcon))
        (fun hcon => hcab (Or.inr hcon))).1 hd'
    have hdrep : d = (1 - hcoe - t3) • a + hcoe • b + 0 • p + t3 • c := by
      have hda : d = a + (d - a) := by module
      rw [hda, hdvec]
      module
    have hadd : chiMsb [a, b, p] d = t3 * chiMsb [a, b, p] c := by
      rw [chiMsb_det a b p d, chiMsb_det a b p c, hdvec]
      simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val',
        WithLp.ofLp_add, WithLp.ofLp_smul, coe_sub18, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨t3, ht3, ?_⟩
    linear_combination (chi_msb_swap_23 a b d p) - hadd
      - t3 * (chi_msb_swap_23 a b c p)

/-- HOL `MCELL_ARG_REDUCE` (leaf_cell.hl:2132-2177): every Marchal cell is
one of `mcell j`, `j ≤ 4`. -/
theorem MCELL_ARG_REDUCE (V : Set V3) (ul : List V3) (i : ℕ) :
    ∃ j, j ≤ 4 ∧ mcell i V ul = mcell j V ul := by
  match i with
  | 0 => exact ⟨0, by omega, rfl⟩
  | 1 => exact ⟨1, by omega, rfl⟩
  | 2 => exact ⟨2, by omega, rfl⟩
  | 3 => exact ⟨3, by omega, rfl⟩
  | n + 4 => exact ⟨4, by omega, by simp [mcell]⟩

/-- HOL `AJRIPQN_0` (leaf_cell.hl:2132-2177): `MCELL_ARG_REDUCE` brings both
dispatch values into `AJRIPQN`'s `≤ 4` range. -/
theorem AJRIPQN_0 {V : Set V3} {ul vl : List V3} {i j : ℕ} (hp : Packing V)
    (hs : saturated V) (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (hvol : ¬nullSet (mcell i V ul ∩ mcell j V vl)) :
    mcell j V vl = mcell i V ul := by
  obtain ⟨i', hi', hi'e⟩ := MCELL_ARG_REDUCE V ul i
  obtain ⟨j', hj', hj'e⟩ := MCELL_ARG_REDUCE V vl j
  have hmem : ∀ n : ℕ, n ≤ 4 → n ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    intro n hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hkey := AJRIPQN V ul vl i' j' hs hp hb1 hb2 (hmem i' hi') (hmem j' hj')
    (by rw [← hi'e, ← hj'e]; exact hvol)
  rw [hi'e, hj'e]
  exact hkey.2.symm


end

end Kepler.Text
