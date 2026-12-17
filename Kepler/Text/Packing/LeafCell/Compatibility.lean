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

@[expose] public section

/-!
# Leaf Cells: `CFFONNL` Compatibility and Extreme-Point Rigidity (`FUEIMOV`)

Flyspeck source: `packing/leaf_cell.hl` (lines 2178–3103).

Proves the leaf-cell compatibility theorem (`CFFONNL`), orientation-swap separation
(`pa18_ccCell_swap_ne`), cell membership and non-nullity (`CC_CELL_IN_MCELL_SET`,
`CARD4_ALL_DISTINCT`, `CC_CELL_NOT_COPLANAR`, `CC_CELL_NOT_NULLSET`,
`CC_CELL_EXTREME_CARD`, `CC_CELL_INDEPENDENT`), and extreme-point characterizations
for 3- and 4-cells (`FUEIMOV_K`, `MCELL4_EXTREME_POINT`, `STEM_OF_LEAF`, `FUEIMOV_4`,
`MXI_NOT_IN_V`, `MCELL_V_INTER_EXTREME`, `MCELL_EXTREME_DIFF_V`, `FUEIMOV_3`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

/-! ### CFFONNL assembly kit (leaf_cell.hl:2178-2514) -/

/-- `getD` reads a 3-list positionally. -/
theorem pa18_getD3_0 (a b c : V3) : ([a, b, c] : List V3).getD 0 0 = a := rfl

theorem pa18_getD3_1 (a b c : V3) : ([a, b, c] : List V3).getD 1 0 = b := rfl

theorem pa18_getD3_2 (a b c : V3) : ([a, b, c] : List V3).getD 2 0 = c := rfl

theorem pa18_set3 (a b c : V3) :
    setOfList [a, b, c] = ({a, b, c} : Set V3) := by
  ext t
  simp [setOfList]
  all_goals tauto

/-- `COPLANAR_IMP_NEGLIGIBLE` content, Geom `Coplanar` form (PA17/PA23 keep
private twins; inlined here for the CFFONNL assembly): subsets of a coplanar
set are Lebesgue-null — the set sits in a proper affine subspace
(`Measure.addHaar_affineSubspace`) and `measure_mono_null` needs no
measurability. -/
private theorem pa18_finrank_span_pair_le_two (x y : V3) :
    Module.finrank ℝ (Submodule.span ℝ ({x, y} : Set V3)) ≤ 2 := by
  have h2 := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset V3)
  unfold Set.finrank at h2
  rw [show (({x, y} : Finset V3) : Set V3) = ({x, y} : Set V3) from by simp] at h2
  refine h2.trans ?_
  calc ({x, y} : Finset V3).card ≤ ({y} : Finset V3).card + 1 := Finset.card_insert_le x {y}
    _ = 2 := by simp

theorem pa18_coplanar_measure_null {s t : Set V3} (hcop : Coplanar s)
    (hsub : t ⊆ s) : MeasureTheory.volume t = 0 := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  have hvs : vectorSpan ℝ ({u, v, w} : Set V3)
      = Submodule.span ℝ ({v - u, w - u} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show u ∈ ({u, v, w} : Set V3) from by simp)]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro z ⟨q, hq, rfl⟩
      rcases hq with rfl | rfl | rfl
      · simp
      · exact Submodule.subset_span (by left; rfl)
      · exact Submodule.subset_span (by right; rfl)
    · rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · exact Submodule.subset_span ⟨v, by simp, rfl⟩
      · exact Submodule.subset_span ⟨w, by simp, rfl⟩
  have hne : (affineSpan ℝ ({u, v, w} : Set V3) : AffineSubspace ℝ V3) ≠ ⊤ := by
    intro htop
    have hdir : (affineSpan ℝ ({u, v, w} : Set V3)).direction = ⊤ := by
      rw [htop]; exact AffineSubspace.direction_top ℝ V3 V3
    have hle : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction ≤ 2 := by
      rw [direction_affineSpan, hvs]
      exact pa18_finrank_span_pair_le_two (v - u) (w - u)
    rw [hdir, finrank_top] at hle
    exact absurd hle (by norm_num)
  exact MeasureTheory.measure_mono_null (hsub.trans hsp)
    (MeasureTheory.Measure.addHaar_affineSubspace MeasureTheory.volume _ hne)

/-! The scoped swap statement `pa18_ccCell_swap` that stood here (a frozen
`sorry`) was REFUTED machine-checkably by `pa18_ccCell_swap_ne` below (the two
cc-cell orientations live in opposite closed halfspaces of the stem plane,
via `chi_msb_swap_01` antisymmetry + the `cc_pe_exists` characterization) and
is deleted by SF-50: with the CFFONNL hypothesis restored to its HOL original
order (leaf_cell.hl:2181 `~(X = cc_cell V ul)`), the orientation dispatch in
CFFONNL's step 10 closes by direct contradiction and no swap lemma is ever
needed. The refutation kit below is retained as a permanent public asset —
any future cc-uniqueness/separation argument (e.g. WEDGE_UNIQUE_CC_CELL) can
consume it. -/

/-- HOL `CFFONNL` (leaf_cell.hl:2178-2514). -/
theorem CFFONNL {V : Set V3} {ul : List V3} {X : Set V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (hX : X ∈ mcellSet V)
    (he : {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0} ∈ edgeX V X)
    (hA : X ∩ ccA0 ul ≠ ∅) (hne : X ≠ ccCell V ul) :
    X = ccCell V [(ccUh V ul).getD 1 0, (ccUh V ul).getD 0 0, (ccUh V ul).getD 2 0] := by
  -- 0. reduce the cc_uh accessor syntax to the stem of `ul`
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := ul) hp hs hl'
  obtain ⟨u0, u1, u2, hul⟩ : ∃ u0 u1 u2, ul = [u0, u1, u2] :=
    ⟨_, _, _, list3_eq ul hl'.1.1⟩
  subst hul
  rw [e0, e1] at he
  rw [e1, e0, e2] at ⊢
  rw [pa18_getD3_0, pa18_getD3_1] at he
  rw [pa18_getD3_1, pa18_getD3_0, pa18_getD3_2] at ⊢
  -- 1. distinctness of the stem triple (GBEWYFX), the mcell witness, and
  --    non-nullness + non-coplanarity of X
  have hcol0 := GBEWYFX (V := V) (ul := [u0, u1, u2]) hp hs hl'
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hcol0
  have hne01 : u0 ≠ u1 := ne₁₂_of_not_collinear hcol0
  have hne02 : u0 ≠ u2 := ne₁₃_of_not_collinear hcol0
  have hne12 : u1 ≠ u2 := ne₂₃_of_not_collinear hcol0
  simp only [mcellSet, Set.mem_setOf_eq] at hX
  obtain ⟨i, ul2, hXeq, hbar2⟩ := hX
  have hnullX : ¬nullSet X := by
    intro hcon
    rw [hXeq] at hcon
    rw [hXeq, BumpP4.RIJRIED V ul2 i hcon] at he
    exact he
  have hXcop : ¬Coplanar X := fun hc =>
    hnullX (pa18_coplanar_measure_null hc (subset_refl _))
  -- 2. the wedge point p ∈ X and the off-span point q ∈ X
  simp only [ccA0, List.getElem!_cons_zero, List.getElem!_cons_succ] at hA
  rw [← Set.nonempty_iff_ne_empty] at hA
  obtain ⟨p, hpX, hpA⟩ := hA
  have hdim2 : affDim ({u0, u1, u2} : Set V3) = 2 := by
    rw [← pa18_set3]
    exact MHFTTZN1 V [u0, u1, u2] 2 hp hl'.1
  have hsubspan : ¬(X ⊆ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3)) := by
    intro hc
    exact hXcop ⟨u0, u1, u2, hc⟩
  obtain ⟨q, hqX, hqspan⟩ :
      ∃ q, q ∈ X ∧ q ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
    by_contra hcon
    push_neg at hcon
    exact hsubspan (fun x hx => hcon x hx)
  have hsetins : (insert q ({u0, u1, u2} : Set V3)) = ({u0, u1, u2, q} : Set V3) := by
    ext t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hχq : chiMsb [u0, u1, u2] q ≠ 0 := by
    intro h0
    refine hqspan (COPLANAR_INSERT q hdim2 ?_)
    rw [hsetins]
    exact (CHI_MSB_COPLANAR u0 u1 u2 q).2 h0
  -- 3. the stem edge lies in X; the dispatch index is ≥ 2; X is a convex hull
  have hstemsub : ({u0, u1} : Set V3) ⊆ X :=
    EDGEX_SUBSET_MCELL V X ({u0, u1} : Set V3) hp hs ⟨i, ul2, hXeq, hbar2⟩ he
  have hik2 : 2 ≤ i := by
    by_contra hcon
    push_neg at hcon
    have hle : i ≤ 1 := by omega
    rw [hXeq, BumpP4.EDGE_IMP_K2 V ul2 i hs hp hbar2 hle] at he
    exact he
  have hconvX : Convex ℝ X := by
    rw [hXeq]
    exact MCELL_CONVEX hs hp hbar2 hik2
  have hXX : convexHull ℝ X = X := hconvX.convexHull_eq
  have hsubpq : convexHull ℝ ({u0, u1, p, q} : Set V3) ⊆ X := by
    have h4 : ({u0, u1, p, q} : Set V3) ⊆ X := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz | hz | hz
      · rw [hz]; exact hstemsub (Set.mem_insert u0 ({u1} : Set V3))
      · rw [hz]; exact hstemsub (Set.mem_insert_of_mem u0 (Set.mem_singleton u1))
      · rw [hz]; exact hpX
      · rw [hz]; exact hqX
    have h1 := convexHull_mono (𝕜 := ℝ) h4
    rwa [hXX] at h1
  -- 4. the sign-oriented twin list wl: the one of {[u0,u1,u2], [u1,u0,u2]}
  --    on which `chi_msb wl q` is positive
  obtain ⟨wl, hwlpos, hwlleaf, hwlen, hwlset, hwlast, hwlpair, hwne01, hwne12, hwlcase⟩ :
      ∃ wl : List V3, 0 < chiMsb wl q ∧ leaf V wl ∧ wl.length = 3 ∧
        setOfList wl = ({u0, u1, u2} : Set V3) ∧
        wl.getD 2 0 = u2 ∧
        ({wl.getD 0 0, wl.getD 1 0} : Set V3) = ({u0, u1} : Set V3) ∧
        wl.getD 0 0 ≠ wl.getD 1 0 ∧ wl.getD 1 0 ≠ wl.getD 2 0 ∧
        (wl = [u0, u1, u2] ∨ wl = [u1, u0, u2]) := by
    by_cases hsign : 0 < chiMsb [u0, u1, u2] q
    · refine ⟨[u0, u1, u2], hsign, hl', hl'.1.1, pa18_set3 u0 u1 u2, rfl,
        by rw [pa18_getD3_0, pa18_getD3_1],
        by rw [pa18_getD3_0, pa18_getD3_1]; exact hne01,
        by rw [pa18_getD3_1, pa18_getD3_2]; exact hne12, Or.inl rfl⟩
    · have hneg : chiMsb [u0, u1, u2] q < 0 :=
        lt_of_le_of_ne (le_of_not_gt hsign) hχq
      refine ⟨[u1, u0, u2], ?_, (ZASUVOR hp hs hl').1, by simp,
        by rw [pa18_set3]; ext t; simp; tauto, rfl,
        by rw [pa18_getD3_0, pa18_getD3_1]; ext t; simp; tauto,
        by rw [pa18_getD3_0, pa18_getD3_1]; exact hne01.symm,
        by rw [pa18_getD3_1, pa18_getD3_2]; exact hne02, Or.inr rfl⟩
      rw [chi_msb_swap_01 u1 u0 u2 q]
      exact neg_pos.2 hneg
  -- 5. the twin cell Y = cc_cell V wl, its convexity, and its apex point q'
  have hbarY : barV V 3 (ccUh V wl) :=
    (Classical.choose_spec (cc_uh_exists V wl)) hp hs hwlleaf |>.1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH (V := V) (ul := wl) hp hs hwlleaf
  have hcc34 := CC_CELL34 (V := V) (ul := wl)
    (pp := if ccKe V wl = 3 then mxi V (ccUh V wl) else (ccUh V wl).getD 3 0)
    hp hs hwlleaf rfl
  rw [f0, f1, f2] at hcc34
  have hconvY : Convex ℝ (ccCell V wl) := by
    unfold ccCell
    rcases CC_KE_34 V wl with hk | hk
    · rw [hk]; exact MCELL_CONVEX hs hp hbarY (by omega)
    · rw [hk]; exact MCELL_CONVEX hs hp hbarY (by omega)
  have hYY : convexHull ℝ (ccCell V wl) = ccCell V wl := hconvY.convexHull_eq
  have hwl3 : [wl.getD 0 0, wl.getD 1 0, wl.getD 2 0] = wl := by
    cases wl with
    | nil => simp at hwlen
    | cons x xs =>
      cases xs with
      | nil => simp at hwlen
      | cons y ys =>
        cases ys with
        | nil => simp at hwlen
        | cons z zs =>
          cases zs with
          | nil => rfl
          | cons w ws => simp at hwlen
  have hwlen3 : ({wl.getD 0 0, wl.getD 1 0, wl.getD 2 0} : Set V3)
      = ({u0, u1, u2} : Set V3) := by
    cases wl with
    | nil => simp at hwlen
    | cons x xs =>
      cases xs with
      | nil => simp at hwlen
      | cons y ys =>
        cases ys with
        | nil => simp at hwlen
        | cons z zs =>
          cases zs with
          | nil =>
            rw [pa18_getD3_0, pa18_getD3_1, pa18_getD3_2]
            rw [pa18_set3] at hwlset
            exact hwlset
          | cons w ws => simp at hwlen
  have hmemY : ({u0, u1, u2} : Set V3) ⊆ ccCell V wl := by
    rw [hcc34]
    intro z hz
    refine subset_convexHull ℝ _ ?_
    have hzin : z ∈ ({wl.getD 0 0, wl.getD 1 0, wl.getD 2 0} : Set V3) := by
      rw [hwlen3]
      exact hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzin ⊢
    rcases hzin with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  obtain ⟨q', hq'Y, hq'χ⟩ : ∃ q', q' ∈ ccCell V wl ∧ 0 < chiMsb wl q' := by
    by_cases hk : ccKe V wl = 3
    · refine ⟨mxi V (ccUh V wl), ?_, (CELL3_NONDEG hp hs hwlleaf hk).2⟩
      rw [hcc34, if_pos hk]
      exact subset_convexHull ℝ _ (by simp)
    · rcases CC_KE_34 V wl with h34 | h34
      · exact absurd h34 hk
      · refine ⟨(ccUh V wl).getD 3 0, ?_, K4_CHI_MSB_POS hp hs hwlleaf h34⟩
        rw [hcc34, if_neg hk]
        exact subset_convexHull ℝ _ (by simp)
  -- 6. the crossing point c (CONVEX_PLANE_INTER) and the orientation transfer
  --    from the stem triple to the wl-triple (CHI_MSB_POS2)
  obtain ⟨c, hcA, hcH1, hcH2⟩ := CONVEX_PLANE_INTER u0 u1 u2 p hne01 ⟨hne02, hne12⟩ hpA
  have hχtail : ∀ r : V3, chiMsb [wl.getD 0 0, wl.getD 1 0, wl.getD 2 0] r = chiMsb wl r :=
    fun r => by rw [hwl3]
  have hcp2q := CHI_MSB_POS2 (wl.getD 0 0) (wl.getD 1 0) (wl.getD 2 0) c q
    ⟨hwne01, hwne12⟩ (by rw [hwlpair, hwlast]; exact hcA)
  have hcp2q' := CHI_MSB_POS2 (wl.getD 0 0) (wl.getD 1 0) (wl.getD 2 0) c q'
    ⟨hwne01, hwne12⟩ (by rw [hwlpair, hwlast]; exact hcA)
  obtain ⟨k1, hk1, heq1⟩ := hcp2q
  obtain ⟨k2, hk2, heq2⟩ := hcp2q'
  have hχcq : 0 < chiMsb [wl.getD 0 0, wl.getD 1 0, c] q := by
    rw [heq1, hχtail]
    exact mul_pos hk1 hwlpos
  have hχcq' : 0 < chiMsb [wl.getD 0 0, wl.getD 1 0, c] q' := by
    rw [heq2, hχtail]
    exact mul_pos hk2 hq'χ
  -- 7. the deep point d on both cells (CONVEX_R3_INTER at the wl-triple)
  have hncq : ¬Coplanar ({wl.getD 0 0, wl.getD 1 0, c, q} : Set V3) := fun hc =>
    ne_of_gt hχcq ((CHI_MSB_COPLANAR (wl.getD 0 0) (wl.getD 1 0) c q).1 hc)
  have hq'aff : q' ∈ affGt ({wl.getD 0 0, wl.getD 1 0, c} : Set V3) ({q} : Set V3) :=
    CHI_MSB_AFF_GT_0 (wl.getD 0 0) (wl.getD 1 0) c q q' hncq hχcq hχcq'
  obtain ⟨d, hdnc, hdH1, hdH2⟩ :=
    CONVEX_R3_INTER (wl.getD 0 0) (wl.getD 1 0) c q q' hncq hq'aff
  -- 8. hull bookkeeping: {wl0, wl1, c, d} sits inside X ∩ Y
  have hwl0u : wl.getD 0 0 ∈ ({u0, u1} : Set V3) := by rw [← hwlpair]; simp
  have hwl1u : wl.getD 1 0 ∈ ({u0, u1} : Set V3) := by rw [← hwlpair]; simp
  have hwl02 : wl.getD 0 0 ∈ ({u0, u1, u2} : Set V3) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwl0u ⊢
    rcases hwl0u with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hwl12 : wl.getD 1 0 ∈ ({u0, u1, u2} : Set V3) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwl1u ⊢
    rcases hwl1u with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hcX : c ∈ X := hsubpq (by
    refine convexHull_mono (s := ({u0, u1, p} : Set V3))
      (t := ({u0, u1, p, q} : Set V3)) ?_ hcH2
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz
    · rw [hz]; exact Or.inl rfl
    · rw [hz]; exact Or.inr (Or.inl rfl)
    · rw [hz]; exact Or.inr (Or.inr (Or.inl rfl)))
  have hcY : c ∈ ccCell V wl := by
    have h5 : convexHull ℝ ({u0, u1, u2} : Set V3) ⊆ ccCell V wl := by
      have := convexHull_mono (𝕜 := ℝ) hmemY
      rw [hYY] at this
      exact this
    exact h5 hcH1
  have hdX : d ∈ X := by
    have h4 : ({wl.getD 0 0, wl.getD 1 0, c, q} : Set V3) ⊆ X := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz | hz | hz
      · rw [hz]; exact hstemsub hwl0u
      · rw [hz]; exact hstemsub hwl1u
      · rw [hz]; exact hcX
      · rw [hz]; exact hqX
    have h5 := convexHull_mono (𝕜 := ℝ) h4
    rw [hXX] at h5
    exact h5 hdH1
  have hdY : d ∈ ccCell V wl := by
    have h4 : ({wl.getD 0 0, wl.getD 1 0, c, q'} : Set V3) ⊆ ccCell V wl := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz | hz | hz
      · rw [hz]; exact hmemY hwl02
      · rw [hz]; exact hmemY hwl12
      · rw [hz]; exact hcY
      · rw [hz]; exact hq'Y
    have h5 := convexHull_mono (𝕜 := ℝ) h4
    rw [hYY] at h5
    exact h5 hdH2
  have h4dX : ({wl.getD 0 0, wl.getD 1 0, c, d} : Set V3) ⊆ X := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz | hz
    · rw [hz]; exact hstemsub hwl0u
    · rw [hz]; exact hstemsub hwl1u
    · rw [hz]; exact hcX
    · rw [hz]; exact hdX
  have h4dY : ({wl.getD 0 0, wl.getD 1 0, c, d} : Set V3) ⊆ ccCell V wl := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz | hz
    · rw [hz]; exact hmemY hwl02
    · rw [hz]; exact hmemY hwl12
    · rw [hz]; exact hcY
    · rw [hz]; exact hdY
  have hsubXY : convexHull ℝ ({wl.getD 0 0, wl.getD 1 0, c, d} : Set V3)
      ⊆ X ∩ ccCell V wl := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have h6 := convexHull_mono h4dX hz
      rwa [hXX] at h6
    · have h6 := convexHull_mono h4dY hz
      rwa [hYY] at h6
  -- 9. the intersection is not null (ZWVCBMN on the off-plane point d), so
  --    AJRIPQN_0 identifies the two cells
  have hvolpos := ZWVCBMN (wl.getD 0 0) (wl.getD 1 0) c d hdnc
  have hnullXY : ¬nullSet (X ∩ ccCell V wl) := by
    intro h0
    rw [nullSet] at h0
    have hle : MeasureTheory.volume
        (convexHull ℝ ({wl.getD 0 0, wl.getD 1 0, c, d} : Set V3))
        ≤ MeasureTheory.volume (X ∩ ccCell V wl) :=
      MeasureTheory.measure_mono hsubXY
    rw [h0] at hle
    exact absurd hvolpos (not_lt.2 hle)
  have hres := AJRIPQN_0 (V := V) (ul := ul2) (vl := ccUh V wl) (i := i)
    (j := ccKe V wl) hp hs hbar2 hbarY (by rw [← hXeq]; exact hnullXY)
  have hXYc : X = ccCell V wl := by
    rw [hXeq]
    exact hres.symm
  -- 10. resolve the orientation
  rcases hwlcase with rfl | rfl
  · exact absurd hXYc hne
  · exact hXYc

/-! ### Swap-refutation kit (2026-10-23, lane pa18a7): the two cc-cell
orientations are genuinely different sets. This block discharged the A7
re-evaluation: the former scoped statement `pa18_ccCell_swap` (deleted by
SF-50) is refuted machine-checkably, and the CFFONNL hypothesis deviation
from its HOL original — the real debt — is fixed by SF-50. -/

/-- `chiMsb ul ·` is affine in the point (`CHI_MSB_ADDITIVE`), so its
nonnegative halfspace is convex. -/
theorem pa18_chi_halfspace_convex (ul : List V3) :
    Convex ℝ {z : V3 | 0 ≤ chiMsb ul z} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [CHI_MSB_ADDITIVE ul x y a b hab]
  exact add_nonneg (mul_nonneg (le_of_lt ha) hx) (mul_nonneg (le_of_lt hb) hy)

/-- The apex of the cc-cell (the `k = 3` `mxi` point, resp. the `k = 4` fourth
point of `cc_uh`) lies in the cell with strictly positive `chi_msb`. -/
theorem pa18_ccCell_apex_pos {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    ∃ a : V3, a ∈ ccCell V ul ∧ 0 < chiMsb ul a := by
  have h34 := CC_CELL34 (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0)
    hp hs hl' rfl
  by_cases hk : ccKe V ul = 3
  · rw [h34, if_pos hk]
    exact ⟨mxi V (ccUh V ul), subset_convexHull ℝ _ (by simp),
      (CELL3_NONDEG hp hs hl' hk).2⟩
  · have h4 : ccKe V ul = 4 := by
      rcases CC_KE_34 V ul with h | h
      · exact absurd h hk
      · exact h
    rw [h34, if_neg hk]
    exact ⟨(ccUh V ul).getD 3 0, subset_convexHull ℝ _ (by simp),
      K4_CHI_MSB_POS hp hs hl' h4⟩

/-- Every point of the cc-cell has nonnegative `chi_msb`: by `CC_CELL34` the
cell is the convex hull of the stem triple (`chi_msb = 0` on the stem's affine
span, `AFFINE_IMP_CHI_MSB_0`) and the apex (strictly positive), and the
nonnegative halfspace is convex (`pa18_chi_halfspace_convex`). -/
theorem pa18_ccCell_chi_nonneg {V : Set V3} {u0 u1 u2 : V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V [u0, u1, u2]) :
    ∀ z ∈ ccCell V [u0, u1, u2], 0 ≤ chiMsb [u0, u1, u2] z := by
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, u2]) hp hs hl'
  have hspan : ∀ w ∈ ({u0, u1, u2} : Set V3),
      w ∈ (affineSpan ℝ (setOfList [u0, u1, u2]) : Set V3) := fun w hw =>
    subset_affineSpan ℝ _ (by simp [setOfList]; tauto)
  have hs0 : ([u0, u1, u2] : List V3).getD 0 0 = u0 := rfl
  have hs1 : ([u0, u1, u2] : List V3).getD 1 0 = u1 := rfl
  have hs2 : ([u0, u1, u2] : List V3).getD 2 0 = u2 := rfl
  have hvtx : ({(ccUh V [u0, u1, u2]).getD 0 0, (ccUh V [u0, u1, u2]).getD 1 0,
      (ccUh V [u0, u1, u2]).getD 2 0,
      if ccKe V [u0, u1, u2] = 3 then mxi V (ccUh V [u0, u1, u2])
      else (ccUh V [u0, u1, u2]).getD 3 0} : Set V3)
      ⊆ {z : V3 | 0 ≤ chiMsb [u0, u1, u2] z} := by
    intro w hw
    simp only [Set.mem_setOf_eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hw | hw | hw | hw
    · rw [hw, e0, hs0]
      exact (AFFINE_IMP_CHI_MSB_0 [u0, u1, u2] u0 (by simp)
        (hspan u0 (by simp))).symm.le
    · rw [hw, e1, hs1]
      exact (AFFINE_IMP_CHI_MSB_0 [u0, u1, u2] u1 (by simp)
        (hspan u1 (by simp))).symm.le
    · rw [hw, e2, hs2]
      exact (AFFINE_IMP_CHI_MSB_0 [u0, u1, u2] u2 (by simp)
        (hspan u2 (by simp))).symm.le
    · by_cases hk : ccKe V [u0, u1, u2] = 3
      · rw [hw, if_pos hk]
        exact (CELL3_NONDEG hp hs hl' hk).2.le
      · rw [hw, if_neg hk]
        exact (K4_CHI_MSB_POS hp hs hl'
          (by rcases CC_KE_34 V [u0, u1, u2] with h | h
              · exact absurd h hk
              · exact h)).le
  intro z hz
  have h34 := CC_CELL34 (V := V) (ul := [u0, u1, u2])
    (pp := if ccKe V [u0, u1, u2] = 3 then mxi V (ccUh V [u0, u1, u2])
      else (ccUh V [u0, u1, u2]).getD 3 0) hp hs hl' rfl
  rw [h34] at hz
  exact convexHull_min hvtx (pa18_chi_halfspace_convex [u0, u1, u2]) hz

/-- **The machine-checked refutation of the former scoped swap statement
`pa18_ccCell_swap` (deleted by SF-50)**: the two orientations of the cc-cell
are different sets — the apex of each lies strictly on its own side of the
stem plane (`pa18_ccCell_apex_pos`), so the cells sit in opposite closed
halfspaces (`pa18_ccCell_chi_nonneg` composed with `chi_msb_swap_01`). The
CFFONNL root cause (hypothesis order deviation from HOL leaf_cell.hl:2181)
is fixed by SF-50. -/
theorem pa18_ccCell_swap_ne {V : Set V3} {u0 u1 u2 : V3} (hp : Packing V)
    (hs : saturated V) (hl : leaf V [u0, u1, u2]) :
    ccCell V [u0, u1, u2] ≠ ccCell V [u1, u0, u2] := by
  intro hEq
  obtain ⟨a, haY, haχ⟩ := pa18_ccCell_apex_pos hp hs hl
  have hl' : leaf V [u1, u0, u2] := (ZASUVOR hp hs hl).1
  have hsub := pa18_ccCell_chi_nonneg (V := V) (u0 := u1) (u1 := u0) (u2 := u2)
    hp hs hl'
  have haY' : a ∈ ccCell V [u1, u0, u2] := by rw [← hEq]; exact haY
  have h1 : 0 ≤ chiMsb [u1, u0, u2] a := hsub a haY'
  rw [chi_msb_swap_01 u1 u0 u2 a] at h1
  linarith

/-- HOL `CC_CELL_IN_MCELL_SET` (leaf_cell.hl:2515-2584). -/
theorem CC_CELL_IN_MCELL_SET {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) : ccCell V ul ∈ mcellSet V := by
  rw [ccCell, mcellSet]
  exact ⟨ccKe V ul, ccUh V ul, rfl,
    ((Classical.choose_spec (cc_uh_exists V ul)) hp hs hl').1⟩

/-- HOL `CARD4_ALL_DISTINCT` (leaf_cell.hl:2585-?). -/
theorem CARD4_ALL_DISTINCT {a b c d : V3} (h4 : Nat.card ({a, b, c, d} : Set V3) = 4) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have h3le : ∀ (q r s : V3), Nat.card ({q, r, s} : Set V3) ≤ 3 := by
    intro q r s
    have h1 : ({q, r, s} : Set V3).ncard ≤ ({r, s} : Set V3).ncard + 1 :=
      Set.ncard_insert_le q _
    have h2 : ({r, s} : Set V3).ncard ≤ ({s} : Set V3).ncard + 1 := Set.ncard_insert_le r _
    have h3 : ({s} : Set V3).ncard = 1 := Set.ncard_singleton s
    have he : Nat.card ({q, r, s} : Set V3) = ({q, r, s} : Set V3).ncard := rfl
    omega
  have hdupe : ∀ (p q : V3), p = q → ∀ (r s : V3),
      Nat.card ({p, q, r, s} : Set V3) ≤ 3 := by
    intro p q hpq r s
    have hset : ({p, q, r, s} : Set V3) = {q, r, s} := by
      rw [← hpq]; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hh := h3le q r s
    rw [← hset] at hh
    exact hh
  refine ⟨fun hcon => absurd (hdupe a b hcon c d) (by omega),
    fun hcon => by
      have hh := hdupe a c hcon b d
      have hperm : ({a, b, c, d} : Set V3) = {a, c, b, d} := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [← hperm] at hh
      exact absurd hh (by omega),
    fun hcon => by
      have hh := hdupe a d hcon b c
      have hperm : ({a, b, c, d} : Set V3) = {a, d, b, c} := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [← hperm] at hh
      exact absurd hh (by omega),
    fun hcon => by
      have hh := hdupe b c hcon a d
      have hperm : ({a, b, c, d} : Set V3) = {b, c, a, d} := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [← hperm] at hh
      exact absurd hh (by omega),
    fun hcon => by
      have hh := hdupe b d hcon a c
      have hperm : ({a, b, c, d} : Set V3) = {b, d, a, c} := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [← hperm] at hh
      exact absurd hh (by omega),
    fun hcon => by
      have hh := hdupe c d hcon a b
      have hperm : ({a, b, c, d} : Set V3) = {c, d, a, b} := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [← hperm] at hh
      exact absurd hh (by omega)⟩

/-- HOL `LENGTH4_SET2` (leaf_cell.hl:2585-?). -/
theorem LENGTH4_SET2 {a b c d e f : V3} (h4 : Nat.card ({a, b, c, d} : Set V3) = 4)
    (hset : setOfList [a, b, c, d] = setOfList [a, b, e, f]) :
    (e = c ∧ f = d) ∨ (e = d ∧ f = c) := by
  have hset4 : ({a, b, c, d} : Set V3) = setOfList [a, b, c, d] := by
    apply Set.ext (fun t => ?_)
    simp [setOfList]
  have h4abef : Nat.card ({a, b, e, f} : Set V3) = 4 := by
    have hR : ({a, b, e, f} : Set V3) = setOfList [a, b, e, f] := by
      apply Set.ext (fun t => ?_)
      simp [setOfList]
    have hL : Nat.card (setOfList [a, b, e, f])
        = Nat.card (setOfList [a, b, c, d]) := by
      rw [hset]
    rw [hR, hL, ← hset4]
    exact h4
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := CARD4_ALL_DISTINCT h4
  obtain ⟨hab', hae, haf, hbe, hbf, hef⟩ := CARD4_ALL_DISTINCT h4abef
  have hemem : e ∈ ({a, b, c, d} : Set V3) := by
    rw [hset4, hset]
    simp only [setOfList, List.mem_cons]
    exact Or.inr (Or.inr (Or.inl rfl))
  have hfcases : ∀ g : V3, g ∈ ({a, b, c, d} : Set V3) → g ≠ a → g ≠ b →
      g = c ∨ g = d := by
    intro g hg hga hgb
    rcases Set.mem_insert_iff.1 hg with hg1 | hg2
    · exact absurd hg1 hga
    · rcases Set.mem_insert_iff.1 hg2 with hg3 | hg4
      · exact absurd hg3 hgb
      · rcases Set.mem_insert_iff.1 hg4 with hg5 | hg6
        · exact Or.inl hg5
        · exact Or.inr (Set.mem_singleton_iff.1 hg6)
  have he : e = c ∨ e = d := hfcases e hemem hae.symm hbe.symm
  have hfmem : f ∈ ({a, b, c, d} : Set V3) := by
    rw [hset4, hset]
    simp only [setOfList, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hf : f = c ∨ f = d := hfcases f hfmem haf.symm hbf.symm
  rcases he with hec | hed
  · refine Or.inl ⟨hec, ?_⟩
    rcases hf with hfc | hfd
    · exact absurd (hec.trans hfc.symm) hef
    · exact hfd
  · refine Or.inr ⟨hed, ?_⟩
    rcases hf with hfc | hfd
    · exact hfc
    · exact absurd (hed.trans hfd.symm) hef

/-- HOL `LENGTH4_SET2_SWAP01` (leaf_cell.hl:2585-?). -/
theorem LENGTH4_SET2_SWAP01 {a b c d e f : V3}
    (h4 : Nat.card ({a, b, c, d} : Set V3) = 4)
    (hset : setOfList [a, b, c, d] = setOfList [b, a, e, f]) :
    (e = c ∧ f = d) ∨ (e = d ∧ f = c) := by
  refine LENGTH4_SET2 h4 ?_
  rw [hset]
  apply Set.ext (fun t => ?_)
  simp [setOfList]
  all_goals tauto

/-- HOL `MCELL4_NONPLANAR` (leaf_cell.hl:1608-1629): the `k = 4` cell is the
Delaunay tetrahedron hull, whose vertex set has affine dimension 3
(`MHFTTZN1`), so it cannot be coplanar. -/
private theorem pa18_mcell4_nonplanar {V : Set V3} {vl : List V3} (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 vl) (hhl : hl vl < Real.sqrt 2) :
    ¬Coplanar (mcell4 V vl) := by
  rw [mcell4, if_pos hhl]
  intro hcop
  obtain ⟨x, hplane, hsub⟩ := coplanar_eq_coplanar_alt.1 hcop
  have hc2 : Coplanar (setOfList vl) :=
    coplanar_eq_coplanar_alt.2 ⟨x, hplane, fun q hq => hsub (subset_convexHull ℝ _ hq)⟩
  have h1 : affDim (setOfList vl) ≤ 2 := COPLANAR_IMP_AFF_DIM hc2
  have h2 := MHFTTZN1 V vl 3 hp hb
  omega

/-- HOL `CC_CELL_NOT_COPLANAR` (leaf_cell.hl:2585-2621): dispatch on
`cc_ke` to `MCELL3_NONPLANAR` / `pa18_mcell4_nonplanar`. -/
theorem CC_CELL_NOT_COPLANAR {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) : ¬Coplanar (ccCell V ul) := by
  have hbar := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  have hb : barV V 3 (ccUh V ul) := hbar.1
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl'
  have hul3 : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := list3_eq ul hl'.1.1
  rcases CC_KE_34 V ul with h3 | h4
  · rw [ccCell, h3, (MCELL_EXPLICIT 3 V (ccUh V ul)).2.2.2.1]
    refine MCELL3_NONPLANAR hp hs hb ?_ ?_
    · unfold ccKe at h3
      by_contra hcon
      rw [if_pos (lt_of_not_ge hcon)] at h3
      norm_num at h3
    · rw [BARV3_TRUNC2 hb, e0, e1, e2, ← hul3]
      exact hl'.2
  · rw [ccCell, h4, (MCELL_EXPLICIT 4 V (ccUh V ul)).2.2.2.2 (Nat.le_refl 4)]
    refine pa18_mcell4_nonplanar hp hs hb ?_
    unfold ccKe at h4
    by_contra hcon
    rw [if_neg hcon] at h4
    norm_num at h4

/-- HOL `CC_CELL_NOT_COPLANAR_EXTREME` (leaf_cell.hl:2622-2640). -/
theorem CC_CELL_NOT_COPLANAR_EXTREME {V : Set V3} {ul : List V3} {pp : V3}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hpp : pp = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) :
    ¬Coplanar ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0, pp} : Set V3) := by
  intro hcop
  obtain ⟨u2, v2, w2, hcpsub⟩ := hcop
  refine CC_CELL_NOT_COPLANAR hp hs hl' ⟨u2, v2, w2, ?_⟩
  rw [CC_CELL34 (V := V) (ul := ul) (pp := pp) hp hs hl' hpp]
  refine convexHull_min ?_ (AffineSubspace.convex _)
  exact hcpsub

/-- HOL `CC_CELL_NOT_NULLSET` (leaf_cell.hl:2641-2661): the cc cell is the
hull of the four non-coplanar extreme points (CC_CELL34 +
CC_CELL_NOT_COPLANAR_EXTREME), so ZWVCBMN gives positive volume. -/
theorem CC_CELL_NOT_NULLSET {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) : ¬nullSet (ccCell V ul) := by
  intro hnull
  rw [nullSet] at hnull
  have h34 := CC_CELL34 (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) hp hs hl' rfl
  have hnc := CC_CELL_NOT_COPLANAR_EXTREME (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) hp hs hl' rfl
  rw [h34] at hnull
  exact absurd hnull (Ne.symm (ZWVCBMN _ _ _ _ hnc).ne)

/-- Four pairwise-distinct points give a 4-element set. -/
theorem pa18_card4_of_distinct {a b c d : V3} (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) :
    Nat.card ({a, b, c, d} : Set V3) = 4 := by
  have e1 : ({a, b, c, d} : Set V3).ncard = ({b, c, d} : Set V3).ncard + 1 :=
    Set.ncard_insert_of_notMem (by simp; tauto)
  have e2 : ({b, c, d} : Set V3).ncard = ({c, d} : Set V3).ncard + 1 :=
    Set.ncard_insert_of_notMem (by simp; tauto)
  have e3 : ({c, d} : Set V3).ncard = ({d} : Set V3).ncard + 1 :=
    Set.ncard_insert_of_notMem (by simp; tauto)
  have e4 : ({d} : Set V3).ncard = 1 := Set.ncard_singleton d
  have he : Nat.card ({a, b, c, d} : Set V3) = ({a, b, c, d} : Set V3).ncard := rfl
  omega

private theorem pa18_mem_affspan3 {q x y z : V3} (h : q ∈ ({x, y, z} : Set V3)) :
    q ∈ (affineSpan ℝ ({x, y, z} : Set V3) : Set V3) :=
  mem_affineSpan ℝ h

/-- A 4-point set with fewer than 4 elements is coplanar (any collision
drops it to a triple). -/
private theorem pa18_coplanar4_of_card_ne4 {a b c d : V3}
    (hcard : Nat.card ({a, b, c, d} : Set V3) ≠ 4) :
    Coplanar ({a, b, c, d} : Set V3) := by
  rcases eq_or_ne a b with heq | hab
  · subst heq
    exact ⟨a, c, d, fun q hq => pa18_mem_affspan3 (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto)⟩
  rcases eq_or_ne a c with heq | hac
  · subst heq
    exact ⟨a, b, d, fun q hq => pa18_mem_affspan3 (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto)⟩
  rcases eq_or_ne a d with heq | had
  · subst heq
    exact ⟨a, b, c, fun q hq => pa18_mem_affspan3 (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto)⟩
  rcases eq_or_ne b c with heq | hbc
  · subst heq
    exact ⟨a, b, d, fun q hq => pa18_mem_affspan3 (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto)⟩
  rcases eq_or_ne b d with heq | hbd
  · subst heq
    exact ⟨a, b, c, fun q hq => pa18_mem_affspan3 (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto)⟩
  rcases eq_or_ne c d with heq | hcd
  · subst heq
    exact ⟨a, b, c, fun q hq => pa18_mem_affspan3 (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto)⟩
  exact absurd (pa18_card4_of_distinct hab hac had hbc hbd hcd) hcard

/-- HOL `CC_CELL_EXTREME_CARD` (leaf_cell.hl:2662-2678): the four extreme
points are pairwise distinct because the tetrahedron is non-coplanar. -/
theorem CC_CELL_EXTREME_CARD {V : Set V3} {ul : List V3} {pp : V3}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hpp : pp = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) :
    Nat.card ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0, pp} : Set V3)
      = 4 := by
  by_contra hcon
  exact CC_CELL_NOT_COPLANAR_EXTREME hp hs hl' hpp (pa18_coplanar4_of_card_ne4 hcon)

/-- HOL `CC_CELL_INDEPENDENT` (leaf_cell.hl:2679-2708). -/
theorem CC_CELL_INDEPENDENT {V : Set V3} {ul : List V3} {pp : V3}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hpp : pp = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) :
    AffineIndependent ℝ (fun x : ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, pp} : Set V3) => (x : V3)) := by
  set S : Set V3 := {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0, pp} with hS
  have hcard := CC_CELL_EXTREME_CARD hp hs hl' hpp
  have hne : S ≠ ∅ := by
    intro hc
    have hmem : (ccUh V ul).getD 0 0 ∈ S := by rw [hS]; simp
    rw [hc] at hmem
    simp at hmem
  have hfin : S.Finite := by
    rw [hS]
    refine Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _
      (Set.finite_singleton pp)))
  haveI : Fintype ↥S := hfin.fintype
  have hcardfi : Fintype.card ↥S = 4 := by
    rwa [Nat.card_eq_fintype_card] at hcard
  have hrange : Set.range (fun x : ↥S => (x : V3)) = S := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact x.2
    · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
  rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ (fun x : ↥S => (x : V3)) (n := 2)
    hcardfi, hrange]
  intro hle
  have hdim : affDim S ≤ 2 := by
    rw [affDim, if_neg hne]
    exact_mod_cast hle
  exact CC_CELL_NOT_COPLANAR_EXTREME hp hs hl' hpp (AFF_DIM_LE_2_IMP_COPLANAR S hdim)

/-- HOL `CC_CELL_CONVEX_HULL_INJ` (leaf_cell.hl:2709-2731). -/
theorem CC_CELL_CONVEX_HULL_INJ {V : Set V3} {ul vl : List V3} {pu pv : V3}
    (hp : Packing V) (hs : saturated V) (hl1 : leaf V ul) (hl2 : leaf V vl)
    (hpu : pu = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0)
    (hpv : pv = if ccKe V vl = 3 then mxi V (ccUh V vl) else (ccUh V vl).getD 3 0)
    (heq : ccCell V ul = ccCell V vl) :
    ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0, pu} : Set V3)
      = {(ccUh V vl).getD 0 0, (ccUh V vl).getD 1 0, (ccUh V vl).getD 2 0, pv} := by
  have hdep1 := CC_CELL_INDEPENDENT hp hs hl1 hpu
  have hdep2 := CC_CELL_INDEPENDENT hp hs hl2 hpv
  have hul := CC_CELL34 (V := V) (ul := ul) (pp := pu) hp hs hl1 hpu
  have hvl := CC_CELL34 (V := V) (ul := vl) (pp := pv) hp hs hl2 hpv
  have hhull : convexHull ℝ ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, pu} : Set V3)
      = convexHull ℝ ({(ccUh V vl).getD 0 0, (ccUh V vl).getD 1 0,
      (ccUh V vl).getD 2 0, pv} : Set V3) := by
    rw [← hul, ← hvl]; exact heq
  exact (CONVEX_HULL_EQ_EQ_SET_EQ _ _
    (show ¬affineDependent ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, pu} : Set V3) from fun hdep => hdep hdep1)
    (show ¬affineDependent ({(ccUh V vl).getD 0 0, (ccUh V vl).getD 1 0,
      (ccUh V vl).getD 2 0, pv} : Set V3) from fun hdep => hdep hdep2)).1 hhull

/-- HOL `FUEIMOV_K` (leaf_cell.hl:2732-2749). -/
theorem FUEIMOV_K {V : Set V3} {ul vl : List V3} (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V ul) (hl2 : leaf V vl) (heq : ccCell V ul = ccCell V vl) :
    ccKe V ul = ccKe V vl := by
  have hb1 : barV V 3 (ccUh V ul) :=
    (Classical.choose_spec (cc_uh_exists V ul) hp hs hl1).1
  have hb2 : barV V 3 (ccUh V vl) :=
    (Classical.choose_spec (cc_uh_exists V vl) hp hs hl2).1
  have hi : ccKe V ul ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    rcases CC_KE_34 V ul with h | h <;> simp [h]
  have hj : ccKe V vl ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    rcases CC_KE_34 V vl with h | h <;> simp [h]
  have hvol : ¬nullSet (ccCell V ul ∩ ccCell V vl) := by
    rw [heq, Set.inter_self]
    exact CC_CELL_NOT_NULLSET hp hs hl2
  exact (AJRIPQN V (ccUh V ul) (ccUh V vl) (ccKe V ul) (ccKe V vl) hs hp hb1 hb2 hi
    hj hvol).1

/-- HOL `MCELL4_EXTREME_POINT` (leaf_cell.hl:2793-?). -/
theorem MCELL4_EXTREME_POINT {V : Set V3} {ul vl : List V3} (hs : saturated V)
    (hp : Packing V) (hl1 : leaf V ul) (hl2 : leaf V vl)
    (heq : ccCell V ul = ccCell V vl) (h4 : ccKe V ul = 4) :
    setOfList (ccUh V ul) = setOfList (ccUh V vl) := by
  have h4v : ccKe V vl = 4 := (FUEIMOV_K hs hp hl1 hl2 heq).symm.trans h4
  have hnu : ¬(ccKe V ul = 3) := by omega
  have hnv : ¬(ccKe V vl = 3) := by omega
  have hpu : (ccUh V ul).getD 3 0
      = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0 := by
    rw [if_neg hnu]
  have hpv : (ccUh V vl).getD 3 0
      = if ccKe V vl = 3 then mxi V (ccUh V vl) else (ccUh V vl).getD 3 0 := by
    rw [if_neg hnv]
  rw [SET_OF_LIST_CC_UH hs hp hl1, SET_OF_LIST_CC_UH hs hp hl2]
  exact CC_CELL_CONVEX_HULL_INJ (V := V) (ul := ul) (vl := vl)
    (pu := (ccUh V ul).getD 3 0) (pv := (ccUh V vl).getD 3 0) hp hs hl1 hl2 hpu hpv heq


/-- HOL `STEM_OF_LEAF` (leaf_cell.hl:2793-?). -/
theorem STEM_OF_LEAF {V : Set V3} {ul : List V3} (hl' : leaf V ul) :
    stem ul = {ul.getD 0 0, ul.getD 1 0} := by
  have h3 : ul.length = 3 := hl'.1.1
  rw [stem, list3_eq ul h3]
  have hinit : initialSublist [ul.getD 0 0, ul.getD 1 0]
      [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := ⟨[ul.getD 2 0], rfl⟩
  rw [((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 1 _ _).2 ⟨hinit, by simp⟩).1]
  ext t
  simp [setOfList]
  all_goals tauto

/-- HOL `FUEIMOV_4` (leaf_cell.hl:2793-?). -/
theorem FUEIMOV_4 {V : Set V3} {ul vl : List V3} (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V ul) (hl2 : leaf V vl) (heq : ccCell V ul = ccCell V vl)
    (hst : stem ul = stem vl) (h4 : ccKe V ul = 4) (hne : ul ≠ vl) :
    ccUh V vl = [(ccUh V ul).getD 1 0, (ccUh V ul).getD 0 0, (ccUh V ul).getD 3 0,
      (ccUh V ul).getD 2 0] := by
-- leaf_cell.hl:2810-2894: stem-swap rigidity, two orderings of the stem pair.
  have h4v : ccKe V vl = 4 := (FUEIMOV_K hs hp hl1 hl2 heq).symm.trans h4
  have hset : setOfList (ccUh V ul) = setOfList (ccUh V vl) :=
    MCELL4_EXTREME_POINT hs hp hl1 hl2 heq h4
  have hset4 : ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
      (ccUh V ul).getD 3 0} : Set V3) = {(ccUh V vl).getD 0 0, (ccUh V vl).getD 1 0,
      (ccUh V vl).getD 2 0, (ccUh V vl).getD 3 0} := by
    rw [← SET_OF_LIST_CC_UH hs hp hl1, ← SET_OF_LIST_CC_UH hs hp hl2]
    exact hset
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl2
  have hnu3 : ¬(ccKe V ul = 3) := by omega
  have hcard4 : Nat.card ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0,
      (ccUh V ul).getD 3 0} : Set V3) = 4 := by
    rw [← e0, ← e1, ← e2]
    exact CC_CELL_EXTREME_CARD (V := V) (ul := ul) (pp := (ccUh V ul).getD 3 0) hp hs hl1
      (by rw [if_neg hnu3])
  have hul3 : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := list3_eq ul hl1.1.1
  have hvl3 : vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] := list3_eq vl hl2.1.1
  have hchiU : 0 < chiMsb ul ((ccUh V ul).getD 3 0) := K4_CHI_MSB_POS hp hs hl1 h4
  have hchiV : 0 < chiMsb vl ((ccUh V vl).getD 3 0) := K4_CHI_MSB_POS hp hs hl2 h4v
  -- transport `chiMsb` onto the explicit leaf triples (second argument kept
  -- abstract so the rewrite cannot enter `ccUh V ul`)
  have hUstep : ∀ q : V3, chiMsb ul q
      = chiMsb [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] q := by
    intro q
    conv_lhs => rw [hul3]
  have hVstep : ∀ q : V3, chiMsb vl q
      = chiMsb [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] q := by
    intro q
    conv_lhs => rw [hvl3]
  have hU3 : 0 < chiMsb [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0]
      ((ccUh V ul).getD 3 0) := by
    rw [← hUstep]
    exact hchiU
  have hV3 : 0 < chiMsb [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0]
      ((ccUh V vl).getD 3 0) := by
    rw [← hVstep]
    exact hchiV
  have sol4 : ∀ (a b c d : V3), ({a, b, c, d} : Set V3) = setOfList [a, b, c, d] := by
    intro a b c d
    apply Set.ext (fun t => ?_)
    simp [setOfList]
  have hstem : ({ul.getD 0 0, ul.getD 1 0} : Set V3) = {vl.getD 0 0, vl.getD 1 0} := by
    rw [← STEM_OF_LEAF hl1, ← STEM_OF_LEAF hl2]
    exact hst
  have hpair : (vl.getD 0 0 = ul.getD 0 0 ∧ vl.getD 1 0 = ul.getD 1 0)
      ∨ (vl.getD 0 0 = ul.getD 1 0 ∧ vl.getD 1 0 = ul.getD 0 0) := by
    have h1 : vl.getD 0 0 ∈ ({ul.getD 0 0, ul.getD 1 0} : Set V3) := by
      rw [hstem]; simp
    have h2 : vl.getD 1 0 ∈ ({ul.getD 0 0, ul.getD 1 0} : Set V3) := by
      rw [hstem]; simp
    have h3 : ul.getD 0 0 ∈ ({vl.getD 0 0, vl.getD 1 0} : Set V3) := by
      rw [← hstem]; simp
    have h4m : ul.getD 1 0 ∈ ({vl.getD 0 0, vl.getD 1 0} : Set V3) := by
      rw [← hstem]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3 h4m
    rcases h1 with e01 | e02 <;> rcases h2 with e11 | e12
    · rcases h4m with hd1 | hd2
      · exact Or.inr ⟨hd1.symm, e11⟩
      · exact Or.inr ⟨e01.trans (e11.symm.trans hd2.symm), e11⟩
    · exact Or.inl ⟨e01, e12⟩
    · exact Or.inr ⟨e02, e11⟩
    · rcases h3 with gc1 | gc2
      · exact Or.inl ⟨gc1.symm, e12⟩
      · exact Or.inl ⟨e02.trans (e12.symm.trans gc2.symm), e12⟩
  rcases hpair with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
  · -- first branch: the stems agree coordinatewise
    have hsetB : setOfList [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, (ccUh V ul).getD 3 0]
        = setOfList [ul.getD 0 0, ul.getD 1 0, vl.getD 2 0, (ccUh V vl).getD 3 0] := by
      have h' := hset4
      rw [e0, e1, e2, f0, f1, f2, hv0, hv1] at h'
      rw [← sol4, ← sol4]
      exact h'
    obtain ⟨he1, he2⟩ | ⟨he1, he2⟩ := LENGTH4_SET2 hcard4 hsetB
    · -- matching third coordinates force the two leaves to coincide
      exact (hne (by rw [hul3, hvl3, hv0, hv1, he1])).elim
    · -- the crossed matching is the swap-23 rearrangement: the two positive
      -- `chi_msb` readings differ by a sign
      exfalso
      have hU := hU3
      rw [chi_msb_swap_23 (ul.getD 0 0) (ul.getD 1 0) (ul.getD 2 0)
        ((ccUh V ul).getD 3 0)] at hU
      have hV := hV3
      rw [hv0, hv1, he1, he2] at hV
      linarith
  · -- second branch: the stems are swapped
    have hsetB : setOfList [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, (ccUh V ul).getD 3 0]
        = setOfList [ul.getD 1 0, ul.getD 0 0, vl.getD 2 0, (ccUh V vl).getD 3 0] := by
      have h' := hset4
      rw [e0, e1, e2, f0, f1, f2, hv0, hv1] at h'
      rw [← sol4, ← sol4]
      exact h'
    obtain ⟨he1, he2⟩ | ⟨he1, he2⟩ := LENGTH4_SET2_SWAP01 hcard4 hsetB
    · -- the matching-order rearrangement is the swap-01 one: the two positive
      -- `chi_msb` readings differ by a sign
      exfalso
      have hU := hU3
      rw [chi_msb_swap_01 (ul.getD 0 0) (ul.getD 1 0) (ul.getD 2 0)
        ((ccUh V ul).getD 3 0)] at hU
      have hV := hV3
      rw [hv0, hv1, he1, he2] at hV
      linarith
    · -- the crossed rearrangement assembles the claimed list
      rw [LIST_OF_CC_UH hs hp hl2, f0.trans hv0, f1.trans hv1, f2.trans he1, he2, e1, e0, e2]

/-- HOL `MXI_NOT_IN_V` (leaf_cell.hl:2894-2948). -/
theorem MXI_NOT_IN_V {V : Set V3} {ul : List V3} (hs : saturated V) (hp : Packing V)
    (hl' : leaf V ul) (h3 : ccKe V ul = 3) : mxi V (ccUh V ul) ∉ V := by
-- NEEDS: leaf_cell.hl:2894-2948; needs the mxi sqrt-2 distance vs the
-- packing-ball separation kit.
  have hbar0 := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  have hbar : barV V 3 (ccUh V ul) := hbar0.1
  have htr : truncateSimplex 2 (ccUh V ul) = ul := hbar0.2.1
  have hle : Real.sqrt 2 ≤ hl (ccUh V ul) := by
    unfold ccKe at h3
    by_contra hcon
    rw [if_pos (lt_of_not_ge hcon)] at h3
    norm_num at h3
  have hlt : hl (truncateSimplex 2 (ccUh V ul)) < Real.sqrt 2 := by
    rw [htr]
    exact hl'.2
  have hdist : dist ((ccUh V ul).getD 0 0) (mxi V (ccUh V ul)) = Real.sqrt 2 :=
    (MXI_IN_VORONOI_LIST hp hs hbar hle hlt).2
  have hsubU : setOfList (ccUh V ul) ⊆ V := BARV_SUBSET V 3 (ccUh V ul) hbar
  have hdIn : (ccUh V ul).getD 0 0 ∈ V := by
    have hmem : (ccUh V ul).getD 0 0 ∈ setOfList (ccUh V ul) := by
      rw [SET_OF_LIST_CC_UH hs hp hl']
      simp
    exact hsubU hmem
  have hsq2pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hne : (ccUh V ul).getD 0 0 ≠ mxi V (ccUh V ul) := by
    intro he
    rw [he, dist_self] at hdist
    exact absurd hdist.symm (ne_of_gt hsq2pos)
  have hsq2 : Real.sqrt 2 < 2 :=
    (Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)).2 (by norm_num : (2:ℝ) < 2 ^ 2)
  intro hIn
  have h2le : (2:ℝ) ≤ dist ((ccUh V ul).getD 0 0) (mxi V (ccUh V ul)) :=
    Packing.dist_ge_two hp hdIn hIn hne
  rw [hdist] at h2le
  exact absurd h2le (not_le.2 hsq2)

/-- HOL `MCELL_V_INTER_EXTREME` (leaf_cell.hl:2949-2976). -/
theorem MCELL_V_INTER_EXTREME {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) (h3 : ccKe V ul = 3) :
    V ∩ {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
        mxi V (ccUh V ul)} = setOfList ul := by
-- NEEDS: leaf_cell.hl:2949-2976; waits on MXI_NOT_IN_V.
  have h3l : ul.length = 3 := hl'.1.1
  have hul3 : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := list3_eq ul h3l
  have hmem0 : ul.getD 0 0 ∈ setOfList ul := by rw [hul3]; simp [setOfList]
  have hmem1 : ul.getD 1 0 ∈ setOfList ul := by rw [hul3]; simp [setOfList]
  have hmem2 : ul.getD 2 0 ∈ setOfList ul := by rw [hul3]; simp [setOfList]
  have hsubV : setOfList ul ⊆ V := BARV_SUBSET V 2 ul hl'.1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl'
  ext q
  constructor
  · intro hq
    have hqV : q ∈ V := Set.mem_of_mem_inter_left hq
    have hqset : q ∈ {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
        (ccUh V ul).getD 2 0, mxi V (ccUh V ul)} := Set.mem_of_mem_inter_right hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqset
    rcases hqset with rfl | rfl | rfl | hqset
    · rw [f0]; exact hmem0
    · rw [f1]; exact hmem1
    · rw [f2]; exact hmem2
    · rw [hqset] at hqV
      exact absurd hqV (MXI_NOT_IN_V hs hp hl' h3)
  · intro hq
    refine Set.mem_inter (hsubV hq) ?_
    rw [f0, f1, f2]
    have hd : q = ul.getD 0 0 ∨ q = ul.getD 1 0 ∨ q = ul.getD 2 0 := by
      rw [hul3] at hq
      simp only [setOfList, Set.mem_setOf_eq] at hq
      simpa using hq
    rcases hd with h0 | h1 | h2
    · rw [h0]; simp
    · rw [h1]; simp
    · rw [h2]; simp

/-- HOL `MCELL_EXTREME_DIFF_V` (leaf_cell.hl:2977-3337). -/
theorem MCELL_EXTREME_DIFF_V {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) (h3 : ccKe V ul = 3) :
    ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
        mxi V (ccUh V ul)} : Set V3) \ V = {mxi V (ccUh V ul)} := by
-- NEEDS: leaf_cell.hl:2977-3000; waits on MXI_NOT_IN_V.
  have h3l : ul.length = 3 := hl'.1.1
  have hul3 : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := list3_eq ul h3l
  have hmem0 : ul.getD 0 0 ∈ setOfList ul := by rw [hul3]; simp [setOfList]
  have hmem1 : ul.getD 1 0 ∈ setOfList ul := by rw [hul3]; simp [setOfList]
  have hmem2 : ul.getD 2 0 ∈ setOfList ul := by rw [hul3]; simp [setOfList]
  have hsubV : setOfList ul ⊆ V := BARV_SUBSET V 2 ul hl'.1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl'
  ext q
  constructor
  · intro hq
    obtain ⟨hqset, hqV⟩ := (Set.mem_sdiff q).mp hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqset
    rcases hqset with rfl | rfl | rfl | hqset
    · rw [f0] at hqV
      exact absurd (hsubV hmem0) hqV
    · rw [f1] at hqV
      exact absurd (hsubV hmem1) hqV
    · rw [f2] at hqV
      exact absurd (hsubV hmem2) hqV
    · rw [hqset]
      simp
  · intro hq
    simp only [Set.mem_singleton_iff] at hq
    refine (Set.mem_sdiff q).mpr ⟨?_, ?_⟩
    · rw [hq]
      simp
    · rw [hq]
      exact MXI_NOT_IN_V hs hp hl' h3

/-- HOL `FUEIMOV_3` (leaf_cell.hl:2977-3337). -/
theorem FUEIMOV_3 {V : Set V3} {ul vl : List V3} (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V ul) (hl2 : leaf V vl) (h3 : ccKe V ul = 3)
    (hst : ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0} : Set V3)
        = {(ccUh V vl).getD 0 0, (ccUh V vl).getD 1 0})
    (heq : ccCell V ul = ccCell V vl) : ul = vl := by
-- leaf_cell.hl:3000-3114: peel the ke=3 apex through the MXI kit, then the
-- stem-pair dichotomy; the swap branch is killed by `chi_msb_swap_01`.
  have h3v : ccKe V vl = 3 := by
    rcases CC_KE_34 V vl with h | h
    · exact h
    · have hk := FUEIMOV_K hs hp hl2 hl1 heq.symm
      omega
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH hp hs hl2
  have hset4 : ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
      mxi V (ccUh V ul)} : Set V3) = {(ccUh V vl).getD 0 0, (ccUh V vl).getD 1 0,
      (ccUh V vl).getD 2 0, mxi V (ccUh V vl)} :=
    CC_CELL_CONVEX_HULL_INJ (V := V) (ul := ul) (vl := vl) (pu := mxi V (ccUh V ul))
      (pv := mxi V (ccUh V vl)) hp hs hl1 hl2 (by rw [if_pos h3]) (by rw [if_pos h3v]) heq
  have hdu := MCELL_EXTREME_DIFF_V (V := V) (ul := ul) hs hp hl1 h3
  have hdv := MCELL_EXTREME_DIFF_V (V := V) (ul := vl) hs hp hl2 h3v
  have hmdiff : ({mxi V (ccUh V ul)} : Set V3) = {mxi V (ccUh V vl)} := by
    rw [← hdu, ← hdv, hset4]
  have hmxi : mxi V (ccUh V ul) = mxi V (ccUh V vl) := by
    have hmx : mxi V (ccUh V ul) ∈ ({mxi V (ccUh V vl)} : Set V3) := by
      rw [← hmdiff]; simp
    exact Set.mem_singleton_iff.1 hmx
  have hiu := MCELL_V_INTER_EXTREME (V := V) (ul := ul) hs hp hl1 h3
  have hiv := MCELL_V_INTER_EXTREME (V := V) (ul := vl) hs hp hl2 h3v
  have hsl : setOfList ul = setOfList vl := by
    rw [← hiu, ← hiv, hset4]
  have hul3 : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := list3_eq ul hl1.1.1
  have hvl3 : vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] := list3_eq vl hl2.1.1
  have hsl3 : setOfList [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0]
      = setOfList [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] := by
    rw [hul3] at hsl
    rw [hvl3] at hsl
    exact hsl
  have sol3 : ∀ (a b c : V3), ({a, b, c} : Set V3) = setOfList [a, b, c] := by
    intro a b c
    apply Set.ext (fun t => ?_)
    simp [setOfList]
  have htri : ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0} : Set V3)
      = {vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} := by
    rw [sol3, sol3]
    exact hsl3
  have hcard : Nat.card ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0,
      mxi V (ccUh V ul)} : Set V3) = 4 := by
    rw [← e0, ← e1, ← e2]
    exact CC_CELL_EXTREME_CARD (V := V) (ul := ul) (pp := mxi V (ccUh V ul)) hp hs hl1
      (by rw [if_pos h3])
  obtain ⟨d01, d02, -, d12, -, -⟩ := CARD4_ALL_DISTINCT hcard
  have hstem : ({ul.getD 0 0, ul.getD 1 0} : Set V3) = {vl.getD 0 0, vl.getD 1 0} := by
    rw [← e0, ← e1, ← f0, ← f1]
    exact hst
  have hpair : (vl.getD 0 0 = ul.getD 0 0 ∧ vl.getD 1 0 = ul.getD 1 0)
      ∨ (vl.getD 0 0 = ul.getD 1 0 ∧ vl.getD 1 0 = ul.getD 0 0) := by
    have m1 : vl.getD 0 0 ∈ ({ul.getD 0 0, ul.getD 1 0} : Set V3) := by
      rw [hstem]; simp
    have m2 : vl.getD 1 0 ∈ ({ul.getD 0 0, ul.getD 1 0} : Set V3) := by
      rw [hstem]; simp
    have m3 : ul.getD 0 0 ∈ ({vl.getD 0 0, vl.getD 1 0} : Set V3) := by
      rw [← hstem]; simp
    have m4 : ul.getD 1 0 ∈ ({vl.getD 0 0, vl.getD 1 0} : Set V3) := by
      rw [← hstem]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m1 m2 m3 m4
    rcases m1 with e01 | e02 <;> rcases m2 with e11 | e12
    · rcases m4 with hd1 | hd2
      · exact Or.inr ⟨hd1.symm, e11⟩
      · exact Or.inr ⟨e01.trans (e11.symm.trans hd2.symm), e11⟩
    · exact Or.inl ⟨e01, e12⟩
    · exact Or.inr ⟨e02, e11⟩
    · rcases m3 with gc1 | gc2
      · exact Or.inl ⟨gc1.symm, e12⟩
      · exact Or.inl ⟨e02.trans (e12.symm.trans gc2.symm), e12⟩
  have hu2m : ul.getD 2 0 ∈ ({vl.getD 0 0, vl.getD 1 0, vl.getD 2 0} : Set V3) := by
    rw [← htri]; simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu2m
  have hchiU : 0 < chiMsb ul (mxi V (ccUh V ul)) := (CELL3_NONDEG hp hs hl1 h3).2
  have hchiV : 0 < chiMsb vl (mxi V (ccUh V vl)) := (CELL3_NONDEG hp hs hl2 h3v).2
  have hUstep : ∀ q : V3, chiMsb ul q
      = chiMsb [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] q := by
    intro q
    conv_lhs => rw [hul3]
  have hVstep : ∀ q : V3, chiMsb vl q
      = chiMsb [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0] q := by
    intro q
    conv_lhs => rw [hvl3]
  have hU3 : 0 < chiMsb [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0]
      (mxi V (ccUh V ul)) := by
    rw [← hUstep]
    exact hchiU
  have hV3 : 0 < chiMsb [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0]
      (mxi V (ccUh V vl)) := by
    rw [← hVstep]
    exact hchiV
  rcases hpair with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
  · -- first branch: the stems agree coordinatewise
    rw [hv0, hv1] at hu2m
    rcases hu2m with hc | hc | hc
    · exact absurd hc d02.symm
    · exact absurd hc d12.symm
    · rw [hul3, hvl3, hv0, hv1, hc.symm]
  · -- second branch: the stems are swapped; the two positive chi_msb readings
    -- differ by a sign
    rw [hv0, hv1] at hu2m
    rcases hu2m with hc | hc | hc
    · exact absurd hc d12.symm
    · exact absurd hc d02.symm
    · exfalso
      have hV := hV3
      rw [hv0, hv1, hc.symm] at hV
      rw [chi_msb_swap_01 (ul.getD 1 0) (ul.getD 0 0) (ul.getD 2 0)
        (mxi V (ccUh V vl))] at hV
      rw [← hmxi] at hV
      linarith


end

end Kepler.Text
