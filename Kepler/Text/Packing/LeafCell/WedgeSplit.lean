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
public import Kepler.Text.Packing.LeafCell.CellConvexity
public import Kepler.Text.Packing.LeafCell.Compatibility

@[expose] public section

/-!
# Leaf Cells: Azimuth Base-Shift and Wedge Decomposition

Flyspeck source: `packing/leaf_cell.hl` (lines 3529–3950).

Proves azimuth base-shift monotonicity (`AZIM_BASE_SHIFT_LE`), closed-wedge
splitting (`WEDGE_GE_SPLIT`), open-segment midpoint and affine-wedge inclusions
(`AFF_GT_0_2`, `MIDPOINT_IN_CONV0`, `WEDGE_INTER_AFF_GE`, `AFF_GE_SUBSET_WEDGE_GE`,
`BDXKHTW_PREP_LEMMA`, `WEDGE_SUBSET_WEDGE_GE`, `AFF_INTER_IMP_COPLANAR`, `ADD_NN_ZERO`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

/-- HOL `AZIM_BASE_SHIFT_LE` (leaf_cell.hl:3529-3547), via two applications of
fan.hl:1698 `sum4_azim_fan` (the three-point azimuth addition) and linear
arithmetic. -/
theorem AZIM_BASE_SHIFT_LE (x y b1 b2 w1 w2 : V3)
    (h1 : ¬Collinear3 x y b1) (h2 : ¬Collinear3 x y b2) (h3 : ¬Collinear3 x y w1)
    (h4 : ¬Collinear3 x y w2)
    (h5 : azim x y b1 b2 ≤ azim x y b1 w1) (h6 : azim x y b1 b2 ≤ azim x y b1 w2) :
    azim x y b1 w2 - azim x y b1 w1 = azim x y b2 w2 - azim x y b2 w1 := by
  have hyx : y ≠ x := fun he => h1 (collinear3_of_eq he)
  have e1 := sum4_azim_fan hyx h1 h2 h4 h6
  have e2 := sum4_azim_fan hyx h1 h2 h3 h5
  linarith

/-- HOL `WEDGE_GE_SPLIT` (leaf_cell.hl:3548-3611): inserting an interior ray
splits the closed wedge into two closed wedges (`AZIM_BASE_SHIFT_LE`). -/
theorem WEDGE_GE_SPLIT (u0 u1 u2 u3 w : V3)
    (h2 : ¬Collinear3 u0 u1 u2) (h3 : ¬Collinear3 u0 u1 u3)
    (hw : w ∈ wedge u0 u1 u2 u3) :
    ¬Collinear3 u0 u1 w ∧
      wedgeGe u0 u1 u2 u3 = wedgeGe u0 u1 u2 w ∪ wedgeGe u0 u1 w u3 := by
  rw [wedge, Set.mem_setOf_eq] at hw
  refine ⟨hw.1, ?_⟩
  refine Set.ext (fun x => ?_)
  by_cases hcol : Collinear3 u0 u1 x
  · have hx0 : azim u0 u1 u2 x = 0 := by rw [azim, if_pos (Or.inr hcol)]
    constructor
    · intro hx
      refine Set.mem_union_left _ ?_
      rw [wedgeGe, Set.mem_setOf_eq] at hx ⊢
      refine ⟨azim_nonneg u0 u1 u2 x, ?_⟩
      rw [hx0]
      exact le_of_lt hw.2.1
    · intro hx
      rw [Set.mem_union] at hx
      rw [wedgeGe, Set.mem_setOf_eq] at hx ⊢
      rcases hx with hx | hx
      · rw [hx0]
        exact ⟨le_refl 0, azim_nonneg u0 u1 u2 u3⟩
      · rw [hx0]
        exact ⟨le_refl 0, azim_nonneg u0 u1 u2 u3⟩
  · rcases le_or_gt (azim u0 u1 u2 x) (azim u0 u1 u2 w) with hle | hgt
    · constructor
      · intro hx
        refine Set.mem_union_left _ ?_
        rw [wedgeGe, Set.mem_setOf_eq] at hx ⊢
        exact ⟨azim_nonneg u0 u1 u2 x, hle⟩
      · intro hx
        rw [Set.mem_union] at hx
        rw [wedgeGe, Set.mem_setOf_eq] at hx ⊢
        rcases hx with hx | hx
        · exact ⟨hx.1, le_trans hx.2 (le_of_lt hw.right.right)⟩
        · exact ⟨azim_nonneg u0 u1 u2 x, le_trans hle (le_of_lt hw.right.right)⟩
    · have hshift := AZIM_BASE_SHIFT_LE u0 u1 u2 w x u3 h2 hw.1 hcol h3 (le_of_lt hgt)
        (le_of_lt hw.2.2)
      -- azim u2 u3 - azim u2 x = azim w u3 - azim w x
      constructor
      · intro hx
        refine Set.mem_union_right _ ?_
        rw [wedgeGe, Set.mem_setOf_eq] at hx ⊢
        refine ⟨azim_nonneg u0 u1 w x, ?_⟩
        linarith
      · intro hx
        rw [Set.mem_union] at hx
        rw [wedgeGe, Set.mem_setOf_eq] at hx ⊢
        rcases hx with hx | hx
        · exact ⟨hx.1, le_trans hx.2 (le_of_lt hw.right.right)⟩
        · rcases le_or_gt (azim u0 u1 u2 x) (azim u0 u1 u2 w) with hle'' | hgt''
          · exact ⟨azim_nonneg u0 u1 u2 x, le_trans hle'' (le_of_lt hw.2.2)⟩
          · have hshift' := AZIM_BASE_SHIFT_LE u0 u1 u2 w x u3 h2 hw.1 hcol h3
              (le_of_lt hgt'') (le_of_lt hw.2.2)
            rw [wedgeGe, Set.mem_setOf_eq] at hx
            refine ⟨azim_nonneg u0 u1 u2 x, ?_⟩
            linarith


/-- HOL `AFF_GT_0_2` (leaf_cell.hl:3589-3602, proved unconditionally by
`AFF_TAC`).  The earlier "FALSE as ported" verdict in this file's STATUS was a
mistake: HOL `affsign` sums over the *set* `s ∪ t` (so it already dedups at
`v = w`), and the Lean `Affsign` sums over `h.toFinset` with the same set
semantics.  At `v = w` both sides are `{v}` — the LHS forces `f v = 1`, the
RHS collapses `t2 • v + t3 • w` to `(t2 + t3) • v = v` — so the statement is
literally true and is proved outright, faithful to the HOL statement (which
carries no `v ≠ w` hypothesis). -/
theorem AFF_GT_0_2 (v w : V3) :
    conv0 {v, w} = {y | ∃ t2 t3 : ℝ, 0 < t2 ∧ 0 < t3 ∧ t2 + t3 = 1 ∧
      y = t2 • v + t3 • w} := by
  refine Set.ext (fun y => ?_)
  rw [conv0, affGt, Set.mem_setOf_eq, Set.mem_setOf_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hvec, hpos, hone⟩
    by_cases hvw : v = w
    · subst hvw
      have h1 : hfin.toFinset = ({v} : Finset V3) := by
        ext z
        simp [hfin.mem_toFinset]
      rw [h1, Finset.sum_singleton] at hvec hone
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        rw [hvec, hone]; module⟩
    · have h1 : hfin.toFinset = ({v, w} : Finset V3) := by
        ext z
        simp [hfin.mem_toFinset]
      rw [h1, Finset.sum_insert (show v ∉ ({w} : Finset V3) from by simp [hvw]),
        Finset.sum_singleton] at hvec hone
      exact ⟨f v, f w, hpos v (Set.mem_insert v ({w} : Set V3)),
        hpos w (Set.mem_insert_of_mem v (Set.mem_singleton w)), hone, hvec⟩
  · rintro ⟨t2, t3, h2, h3, h4, h5⟩
    have hfin : (∅ ∪ {v, w} : Set V3).Finite :=
      Set.Finite.union Set.finite_empty (Set.Finite.insert v (Set.finite_singleton w))
    by_cases hvw : v = w
    · subst hvw
      have h1 : hfin.toFinset = ({v} : Finset V3) := by
        ext z
        simp [hfin.mem_toFinset]
      refine ⟨fun _ => 1, hfin, ?_, ?_, ?_⟩
      · rw [h1, Finset.sum_singleton, h5]
        show t2 • v + t3 • v = (1 : ℝ) • v
        rw [← add_smul, h4]
      · intro z _
        exact zero_lt_one
      · rw [h1, Finset.sum_singleton]
    · have h1 : hfin.toFinset = ({v, w} : Finset V3) := by
        ext z
        simp [hfin.mem_toFinset]
      refine ⟨fun z => if z = v then t2 else if z = w then t3 else 0, hfin, ?_, ?_, ?_⟩
      · rw [h1, Finset.sum_insert (show v ∉ ({w} : Finset V3) from by simp [hvw]),
          Finset.sum_singleton, h5]
        show t2 • v + t3 • w
            = (if v = v then t2 else if v = w then t3 else 0) • v
              + (if w = v then t2 else if w = w then t3 else 0) • w
        rw [if_pos rfl, if_neg (Ne.symm hvw), if_pos rfl]
      · intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with hz1 | hz1
        · show 0 < (if z = v then t2 else if z = w then t3 else 0)
          rw [if_pos hz1]
          exact h2
        · show 0 < (if z = v then t2 else if z = w then t3 else 0)
          rw [if_neg (fun hc => hvw (hc.symm.trans hz1)), if_pos hz1]
          exact h3
      · rw [h1, Finset.sum_insert (show v ∉ ({w} : Finset V3) from by simp [hvw]),
          Finset.sum_singleton]
        show (if v = v then t2 else if v = w then t3 else 0)
            + (if w = v then t2 else if w = w then t3 else 0) = 1
        rw [if_pos rfl, if_neg (Ne.symm hvw), if_pos rfl]
        exact h4

/-- HOL `MIDPOINT_IN_CONV0` (leaf_cell.hl:3659-?).  When `p = q` the
`toFinset` in `Affsign` is a singleton, so the witness function is `1`. -/
theorem MIDPOINT_IN_CONV0 (p q : V3) :
    ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) ∈ conv0 {p, q} := by
  have hfin : (∅ ∪ {p, q} : Set V3).Finite :=
    Set.Finite.union Set.finite_empty (Set.Finite.insert p (Set.finite_singleton q))
  by_cases hpq : p = q
  · subst hpq
    rw [conv0, affGt, Set.mem_setOf_eq, Affsign]
    have h1 : hfin.toFinset = ({p} : Finset V3) := by
      ext w
      simp [hfin.mem_toFinset]
    refine ⟨fun _ => 1, hfin, ?_, ?_, ?_⟩
    · rw [h1, ← add_smul]
      norm_num
    · intro w hw
      have hw2 : w ∈ (∅ ∪ {p, p} : Set V3) := Set.mem_union_right _ hw
      have hw' := hfin.mem_toFinset.2 hw2
      rw [h1] at hw'
      simp at hw'
      simp [hw']
    · rw [h1]
      simp
  · rw [conv0, affGt, Set.mem_setOf_eq, Affsign]
    have h1f : hfin.toFinset = ({p, q} : Finset V3) := by
      ext w
      simp [hfin.mem_toFinset]
    have h1m : ∀ w : V3, w ∈ hfin.toFinset ↔ (w = p ∨ w = q) := by
      intro w
      rw [hfin.mem_toFinset]
      simp
    refine ⟨fun _ => 1 / 2, hfin, ?_, ?_, ?_⟩
    · rw [h1f]
      simp [hpq, add_comm]
    · intro w hw
      have hw2 : w ∈ (∅ ∪ {p, q} : Set V3) := Set.mem_union_right _ hw
      have hw' := hfin.mem_toFinset.2 hw2
      rw [h1m] at hw'
      rcases hw' with rfl | hw'
      · norm_num
      · norm_num
    · rw [h1f, Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
      norm_num

/-- HOL `WEDGE_INTER_AFF_GE` (leaf_cell.hl:3710-3743): the open wedge is
disjoint from both bounding half-planes of the axis. -/
theorem WEDGE_INTER_AFF_GE (u0 u1 v1 v2 : V3) :
    wedge u0 u1 v1 v2 ∩ affGe {u0, u1} {v1} = ∅ ∧
      wedge u0 u1 v1 v2 ∩ affGe {u0, u1} {v2} = ∅ := by
  constructor
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Set.mem_inter_iff, wedge, Set.mem_setOf_eq] at hx
    by_cases h1 : Collinear3 u0 u1 v1
    · rw [azim, if_pos (Or.inl h1)] at hx
      norm_num at hx
    · have h0 := (pa18_azim_zero_affGe h1).2 hx.2
      rw [h0] at hx
      norm_num at hx
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Set.mem_inter_iff, wedge, Set.mem_setOf_eq] at hx
    by_cases hcolx : Collinear3 u0 u1 x
    · rw [azim, if_pos (Or.inr hcolx)] at hx
      norm_num at hx
    · have hv2n : ¬Collinear3 u0 u1 v2 := by
        intro hc
        have h0 : azim u0 u1 v1 v2 = 0 := by
          rw [azim, if_pos (Or.inr hc)]
        linarith [hx.1.2.2, azim_nonneg u0 u1 v1 x]
      have hv1n : ¬Collinear3 u0 u1 v1 := by
        intro hc
        rw [azim, if_pos (Or.inl hc)] at hx
        norm_num at hx
      have hgt : x ∈ affGt ({u0, u1} : Set V3) ({v2} : Set V3) :=
        pa18_affGe_affGt_of_ncol hv2n hcolx hx.2
      have hiff := azim_eq_azim_iff hv1n hv2n hcolx
      rw [hiff.2 hgt] at hx
      norm_num at hx

/-- HOL `AFF_GE_SUBSET_WEDGE_GE` (leaf_cell.hl:3744-3766): each bounding
half-plane lies in the closed wedge. -/
theorem AFF_GE_SUBSET_WEDGE_GE (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1)
    (h2 : ¬Collinear3 u0 u1 v2) :
    affGe {u0, u1} {v1} ⊆ wedgeGe u0 u1 v1 v2 ∧ affGe {u0, u1} {v2} ⊆ wedgeGe u0 u1 v1 v2 := by
  constructor
  · intro x hx
    have h0 : azim u0 u1 v1 x = 0 := (pa18_azim_zero_affGe h1).2 hx
    rw [wedgeGe, Set.mem_setOf_eq]
    refine ⟨azim_nonneg u0 u1 v1 x, ?_⟩
    rw [h0]
    exact azim_nonneg u0 u1 v1 v2
  · intro x hx
    have h0 : azim u0 u1 v2 x = 0 := (pa18_azim_zero_affGe h2).2 hx
    rw [wedgeGe, Set.mem_setOf_eq]
    refine ⟨azim_nonneg u0 u1 v1 x, ?_⟩
    by_cases hcolx : Collinear3 u0 u1 x
    · rw [azim, if_pos (Or.inr hcolx)]
      exact azim_nonneg u0 u1 v1 v2
    · have hgt : x ∈ affGt ({u0, u1} : Set V3) ({v2} : Set V3) :=
        (azim_eq_zero_iff_alt h2 hcolx).1 h0
      have hiff := azim_eq_azim_iff h1 h2 hcolx
      rw [hiff.2 hgt]

/-- Local copies (`pa18w3_*`) of the micro-kit that lives at the end of this
file: `BDXKHTW_PREP_LEMMA` sits before that block and Lean forbids forward
references, so PREP carries full re-proofs here.  The file-end originals stay
canonical for later consumers. -/
private theorem pa18w3_ne {a b c : V3} (h : ¬Collinear3 a b c) :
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
      rw [← h0]
      tauto
    rw [hset]
    exact collinear_pair ℝ a b

private theorem pa18w3_affsign_mem_affSpan {s t : Set V3} {sgn : ℝ → Prop} {v : V3}
    (hv : Affsign sgn s t v) : v ∈ (affineSpan ℝ (s ∪ t) : Set V3) := by
  obtain ⟨f, hfin, hvec, -, hone⟩ := hv
  by_cases hF : hfin.toFinset = ∅
  · rw [hF, Finset.sum_empty] at hone
    norm_num at hone
  · obtain ⟨w₀, hw₀F⟩ := Finset.nonempty_iff_ne_empty.2 hF
    have hw₀S : w₀ ∈ (s ∪ t : Set V3) := (Set.Finite.mem_toFinset hfin).1 hw₀F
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

private theorem pa18w3_nullSet_affGe2 (u0 u1 v : V3) :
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
  exact pa18w3_affsign_mem_affSpan (s := ({u0, u1} : Set V3)) (t := ({v} : Set V3))
    (sgn := fun w => 0 ≤ w) hx'

private theorem pa18w3_nullSet_union {s t : Set V3} (hs : nullSet s) (ht : nullSet t) :
    nullSet (s ∪ t) := by
  show MeasureTheory.volume (s ∪ t) = 0
  have hs' : MeasureTheory.volume s = 0 := hs
  have ht' : MeasureTheory.volume t = 0 := ht
  have hle : MeasureTheory.volume (s ∪ t)
      ≤ MeasureTheory.volume s + MeasureTheory.volume t :=
    MeasureTheory.measure_union_le s t
  rw [hs', ht', zero_add] at hle
  exact le_antisymm hle zero_le

private theorem pa18w3_nullSet_subset {s t : Set V3} (hsub : t ⊆ s) (hs : nullSet s) :
    nullSet t := by
  show MeasureTheory.volume t = 0
  exact MeasureTheory.measure_mono_null hsub hs

/-- HOL `BDXKHTW_PREP_LEMMA` (leaf_cell.hl:3767-3903). -/
theorem BDXKHTW_PREP_LEMMA {V : Set V3} {X : Set V3} {u0 u1 v1 v2 : V3}
    (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2])
    (hX : X ∈ mcellSet V) (he : {u0, u1} ∈ edgeX V X)
    (haz : azim u0 u1 v1 v2 ≠ 0)
    (hy : ∃ y, y ∈ X ∩ wedge u0 u1 v1 v2)
    (hx : ∃ x, x ∈ X ∧ x ∉ wedgeGe u0 u1 v1 v2) :
    Convex ℝ X ∧ u0 ≠ u1 ∧ ¬Collinear3 u0 u1 v1 ∧ ¬Collinear3 u0 u1 v2 ∧
      ∃ p q, p ∈ X ∩ wedge u0 u1 v1 v2 ∧ q ∈ X \ wedgeGe u0 u1 v1 v2 ∧
        ¬Coplanar ({p, q, u0, u1} : Set V3) ∧
        p ∉ affGe {u0, u1} {v1} ∪ affGe {u0, u1} {v2} ∧
        q ∉ affGe {u0, u1} {v1} ∪ affGe {u0, u1} {v2} := by
  -- Steps 1-3 (HOL :3787-3803): `X` is a non-null `mcell k V ul` with `2 ≤ k`,
  -- hence convex.  Null cells have no edges (RIJRIED); an edge forces `2 ≤ k`
  -- (EDGE_IMP_K2); `MCELL_CONVEX` needs exactly `2 ≤ k`.
  simp only [mcellSet, Set.mem_setOf_eq] at hX
  obtain ⟨k, ul, hXk, hbar⟩ := hX
  have hnullX : ¬nullSet X := by
    intro hn
    rw [hXk] at hn he
    rw [BumpP4.RIJRIED V ul k hn] at he
    exact Set.notMem_empty _ he
  have hk2 : 2 ≤ k := by
    by_contra hc
    rw [hXk] at he
    rw [BumpP4.EDGE_IMP_K2 V ul k hs hp hbar (by omega)] at he
    exact Set.notMem_empty _ he
  have hconv : Convex ℝ X := by
    rw [hXk]
    exact MCELL_CONVEX hs hp hbar hk2
  -- Step 4 (HOL :3783-3786): both tips are noncollinear with the stem (GBEWYFX).
  have hn1 : ¬Collinear3 u0 u1 v1 := by
    have h := GBEWYFX hp hs hl1
    simpa using h
  have hn2 : ¬Collinear3 u0 u1 v2 := by
    have h := GBEWYFX hp hs hl2
    simpa using h
  have h01 : u0 ≠ u1 := (pa18w3_ne hn1).1
  obtain ⟨y, hy⟩ := hy
  obtain ⟨x, hx⟩ := hx
  -- Step 5 (HOL :3805-3809): the union `s` of the two bounding half-planes is
  -- Lebesgue-null (NEGLIGIBLE_AFF_GE_2_1, twice, and union closure).
  set s : Set V3 := affGe ({u0, u1} : Set V3) ({v1} : Set V3) ∪
    affGe ({u0, u1} : Set V3) ({v2} : Set V3) with hsdef
  have hmem : ∀ w : V3, w ∈ affGe ({u0, u1} : Set V3) ({v1} : Set V3) ∪
      affGe ({u0, u1} : Set V3) ({v2} : Set V3) → w ∈ s := fun _ h => h
  have hmem' : ∀ w : V3, w ∈ s → w ∈ affGe ({u0, u1} : Set V3) ({v1} : Set V3) ∪
      affGe ({u0, u1} : Set V3) ({v2} : Set V3) := fun _ h => h
  have hnulls : nullSet s :=
    pa18w3_nullSet_union (pa18w3_nullSet_affGe2 u0 u1 v1) (pa18w3_nullSet_affGe2 u0 u1 v2)
  have hWIA := WEDGE_INTER_AFF_GE u0 u1 v1 v2
  -- Steps 6-7 (HOL :3847-3866): `y` misses `s` (the open wedge is disjoint from
  -- both bounding half-planes) and `x` misses `s` (it misses the closed wedge,
  -- which contains `s`).
  have hys : y ∉ s := by
    intro hc
    rcases (Set.mem_union y (affGe ({u0, u1} : Set V3) ({v1} : Set V3))
      (affGe ({u0, u1} : Set V3) ({v2} : Set V3))).1 (hmem' y hc) with h | h
    · exact Set.notMem_empty y (by rw [← hWIA.1]; exact Set.mem_inter hy.2 h)
    · exact Set.notMem_empty y (by rw [← hWIA.2]; exact Set.mem_inter hy.2 h)
  have hxs : x ∉ s := by
    intro hc
    rcases (Set.mem_union x (affGe ({u0, u1} : Set V3) ({v1} : Set V3))
      (affGe ({u0, u1} : Set V3) ({v2} : Set V3))).1 (hmem' x hc) with h | h
    · exact hx.2 ((AFF_GE_SUBSET_WEDGE_GE u0 u1 v1 v2 hn1 hn2).1 h)
    · exact hx.2 ((AFF_GE_SUBSET_WEDGE_GE u0 u1 v1 v2 hn1 hn2).2 h)
  have hyX' : y ∈ (X \ s) ∩ wedge u0 u1 v1 v2 :=
    Set.mem_inter (Set.mem_sdiff_of_mem hy.1 hys) hy.2
  have hxX' : x ∈ (X \ s) \ wedgeGe u0 u1 v1 v2 :=
    Set.mem_sdiff_of_mem (Set.mem_sdiff_of_mem hx.1 hxs) hx.2
  -- Step 8 (HOL :3868-3887): a stem-collinear point of `X` lands in `s`, so
  -- every point of `X \ s` is stem-noncollinear.
  have hkey : ∀ z ∈ X, Collinear3 z u0 u1 → z ∈ s := by
    intro z hz hcol
    have hcolz : Collinear3 u0 u1 z := by
      show Collinear ℝ ({u0, u1, z} : Set V3)
      have hset : ({z, u0, u1} : Set V3) = ({u0, u1, z} : Set V3) := by
        ext w
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [← hset]
      exact hcol
    have haz0 : azim u0 u1 v1 z = 0 := by rw [azim, if_pos (Or.inr hcolz)]
    exact hmem z (Set.mem_union_left _ ((pa18_azim_zero_affGe hn1).1 haz0))
  -- Steps 9-10 (HOL :3810-3845): `X ⊆ X \ s ∪ s` with `s` null makes `X \ s`
  -- non-coplanar-carrying: the union `X'' = X' ∩ wedge ∪ X' \ wedgeGe ∪ {u0,u1}`
  -- absorbs `X \ s`, and if `X''` were coplanar, `X \ s` and then `X` itself
  -- would be null — contradiction.
  have hXsub : X ⊆ (X \ s) ∪ s := by
    intro z hz
    by_cases hzs : z ∈ s
    · exact Set.mem_union_right _ hzs
    · exact Set.mem_union_left _ (Set.mem_sdiff_of_mem hz hzs)
  have hsub : (X \ s) ⊆ ((X \ s) ∩ wedge u0 u1 v1 v2) ∪
      ((X \ s) \ wedgeGe u0 u1 v1 v2) ∪ ({u0, u1} : Set V3) := by
    intro z hz
    by_cases hzw : z ∈ wedge u0 u1 v1 v2
    · exact Set.mem_union_left ({u0, u1} : Set V3)
        (Set.mem_union_left ((X \ s) \ wedgeGe u0 u1 v1 v2) (Set.mem_inter hz hzw))
    · by_cases hzwg : z ∈ wedgeGe u0 u1 v1 v2
      · rcases (Set.mem_union z (wedge u0 u1 v1 v2 ∪
            affGe ({u0, u1} : Set V3) ({v1} : Set V3))
            (affGe ({u0, u1} : Set V3) ({v2} : Set V3))).1
            (WEDGE_WEDGE_GE u0 u1 v1 v2 hn1 hn2 hzwg) with h | h
        · rcases (Set.mem_union z (wedge u0 u1 v1 v2)
              (affGe ({u0, u1} : Set V3) ({v1} : Set V3))).1 h with h2 | h2
          · exact absurd h2 hzw
          · exact absurd (hmem z (Set.mem_union_left
                (affGe ({u0, u1} : Set V3) ({v2} : Set V3)) h2)) hz.2
        · exact absurd (hmem z (Set.mem_union_right
              (affGe ({u0, u1} : Set V3) ({v1} : Set V3)) h)) hz.2
      · exact Set.mem_union_left ({u0, u1} : Set V3)
          (Set.mem_union_right ((X \ s) ∩ wedge u0 u1 v1 v2) (Set.mem_sdiff_of_mem hz hzwg))
  have hncX'' : ¬Coplanar (((X \ s) ∩ wedge u0 u1 v1 v2) ∪
      ((X \ s) \ wedgeGe u0 u1 v1 v2) ∪ ({u0, u1} : Set V3)) := by
    intro hcop
    have hcX' : Coplanar (X \ s : Set V3) := Geom.Coplanar.subset hsub hcop
    have hns' : nullSet (X \ s : Set V3) :=
      pa18_coplanar_measure_null hcX' (Set.Subset.refl _)
    exact hnullX (pa18w3_nullSet_subset hXsub (pa18w3_nullSet_union hns' hnulls))
  -- Final conjunct (HOL :3888-3900): the witness pair exists by the
  -- contrapositive of COPLANAR_UNION against the non-coplanarity above.
  refine ⟨hconv, h01, hn1, hn2, ?_⟩
  by_contra hcon
  have hPne : ((X \ s) ∩ wedge u0 u1 v1 v2 : Set V3) ≠ ∅ := by
    intro h0
    rw [h0] at hyX'
    exact Set.notMem_empty _ hyX'
  have hQne : ((X \ s) \ wedgeGe u0 u1 v1 v2 : Set V3) ≠ ∅ := by
    intro h0
    rw [h0] at hxX'
    exact Set.notMem_empty _ hxX'
  have h1q : ∀ p ∈ ((X \ s) ∩ wedge u0 u1 v1 v2 : Set V3), ¬Collinear3 p u0 u1 := by
    intro p hp hcol
    exact hp.1.2 (hkey p hp.1.1 hcol)
  have h2q : ∀ q ∈ ((X \ s) \ wedgeGe u0 u1 v1 v2 : Set V3), ¬Collinear3 q u0 u1 := by
    intro q hq hcol
    exact hq.1.2 (hkey q hq.1.1 hcol)
  have h3 : ∀ p ∈ ((X \ s) ∩ wedge u0 u1 v1 v2 : Set V3),
      ∀ q ∈ ((X \ s) \ wedgeGe u0 u1 v1 v2 : Set V3),
      Coplanar ({p, q, u0, u1} : Set V3) := by
    intro p hp q hq
    by_contra hc
    exact hcon ⟨p, q, Set.mem_inter hp.1.1 hp.2, Set.mem_sdiff_of_mem hq.1.1 hq.2, hc,
      hp.1.2, hq.1.2⟩
  exact hncX'' (COPLANAR_UNION hPne hQne h1q h2q h3)

/-- HOL `WEDGE_SUBSET_WEDGE_GE` (leaf_cell.hl:3904-3912). -/
theorem WEDGE_SUBSET_WEDGE_GE (u0 u1 u2 u3 : V3) :
    wedge u0 u1 u2 u3 ⊆ wedgeGe u0 u1 u2 u3 := by
  intro y hy
  exact ⟨le_of_lt hy.2.1, le_of_lt hy.2.2⟩

/-- HOL `AFF_INTER_IMP_COPLANAR` (leaf_cell.hl:3913-3963). -/
theorem AFF_INTER_IMP_COPLANAR (a b c d : V3)
    (h : (affineSpan ℝ {a, b} : Set V3) ∩ (affineSpan ℝ {c, d} : Set V3) ≠ ∅) :
    Coplanar ({a, b, c, d} : Set V3) := by
  -- Dimension route: the four points lie in the translate of a 2-dimensional
  -- span (stem directions `b - a` and `d - c`), since the intersection point
  -- `x` puts `a, b` in the span of `b - a` and `c, d` in the span of `d - c`.
  obtain ⟨x, hx1, hx2⟩ := Set.nonempty_iff_ne_empty.2 h
  refine AFF_DIM_LE_2_IMP_COPLANAR _ ?_
  have hne : ({a, b, c, d} : Set V3) ≠ ∅ := by
    intro h0
    have ham : a ∈ ({a, b, c, d} : Set V3) := Set.mem_insert a ({b, c, d} : Set V3)
    rw [h0] at ham
    exact ham
  rw [affDim, if_neg hne]
  have hkey : vectorSpan ℝ ({a, b, c, d} : Set V3)
      ≤ Submodule.span ℝ ({b - a, d - c} : Set V3) := by
    -- direction of the stem line {a,b} sits in the span of its one vector
    -- (kept in `.direction` form: the direction↔vectorSpan conversion is only
    -- propositional and defeats `whnf` on this WithLp type)
    have hgen1 : (affineSpan ℝ ({a, b} : Set V3)).direction
        ≤ Submodule.span ℝ ({b - a} : Set V3) := by
      rw [direction_affineSpan,
        vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert a ({b} : Set V3)),
        Submodule.span_le]
      rintro z ⟨u, hu, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with hu | hu
      · rw [hu]
        show (a -ᵥ a : V3) ∈ Submodule.span ℝ ({b - a} : Set V3)
        rw [vsub_self]
        exact Submodule.zero_mem _
      · rw [hu]
        show (b -ᵥ a : V3) ∈ Submodule.span ℝ ({b - a} : Set V3)
        rw [vsub_eq_sub]
        exact Submodule.subset_span (Set.mem_singleton _)
    have hgen2 : (affineSpan ℝ ({c, d} : Set V3)).direction
        ≤ Submodule.span ℝ ({d - c} : Set V3) := by
      rw [direction_affineSpan,
        vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert c ({d} : Set V3)),
        Submodule.span_le]
      rintro z ⟨u, hu, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with hu | hu
      · rw [hu]
        show (c -ᵥ c : V3) ∈ Submodule.span ℝ ({d - c} : Set V3)
        rw [vsub_self]
        exact Submodule.zero_mem _
      · rw [hu]
        show (d -ᵥ c : V3) ∈ Submodule.span ℝ ({d - c} : Set V3)
        rw [vsub_eq_sub]
        exact Submodule.subset_span (Set.mem_singleton _)
    -- points of each stem line sit `x`-relatively in the one-vector span
    have hmem1 : ∀ p ∈ ({a, b} : Set V3),
        p - x ∈ Submodule.span ℝ ({b - a} : Set V3) := fun p hp =>
      hgen1 (AffineSubspace.vsub_mem_direction
        (SetLike.mem_coe.mp (subset_affineSpan ℝ ({a, b} : Set V3) hp))
        (SetLike.mem_coe.mp hx1))
    have hmem2 : ∀ p ∈ ({c, d} : Set V3),
        p - x ∈ Submodule.span ℝ ({d - c} : Set V3) := fun p hp =>
      hgen2 (AffineSubspace.vsub_mem_direction
        (SetLike.mem_coe.mp (subset_affineSpan ℝ ({c, d} : Set V3) hp))
        (SetLike.mem_coe.mp hx2))
    have hle1 : Submodule.span ℝ ({b - a} : Set V3)
        ≤ Submodule.span ℝ ({b - a, d - c} : Set V3) :=
      Submodule.span_mono (Set.singleton_subset_iff.2
        (Set.mem_insert (b - a) ({d - c} : Set V3)))
    have hle2 : Submodule.span ℝ ({d - c} : Set V3)
        ≤ Submodule.span ℝ ({b - a, d - c} : Set V3) :=
      Submodule.span_mono (Set.singleton_subset_iff.2
        (Set.mem_insert_of_mem (b - a) (Set.mem_singleton (d - c))))
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert a ({b, c, d} : Set V3)),
      Submodule.span_le]
    rintro z ⟨u, hu, rfl⟩
    have hmemu : u - x ∈ Submodule.span ℝ ({b - a, d - c} : Set V3) := by
      have hu' : u ∈ ({a, b} : Set V3) ∨ u ∈ ({c, d} : Set V3) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
        tauto
      rcases hu' with hu' | hu'
      · exact hle1 (hmem1 u hu')
      · exact hle2 (hmem2 u hu')
    have hmemx : a - x ∈ Submodule.span ℝ ({b - a, d - c} : Set V3) :=
      hle1 (hmem1 a (Set.mem_insert a ({b} : Set V3)))
    show (u -ᵥ a : V3) ∈ Submodule.span ℝ ({b - a, d - c} : Set V3)
    rw [vsub_eq_sub, show (u - a : V3) = (u - x) - (a - x) from by abel]
    exact Submodule.sub_mem _ hmemu hmemx
  have hfr1 : Module.finrank ℝ (vectorSpan ℝ ({a, b, c, d} : Set V3))
      ≤ Module.finrank ℝ (Submodule.span ℝ ({b - a, d - c} : Set V3)) :=
    Submodule.finrank_mono hkey
  have hfr2 : Module.finrank ℝ (Submodule.span ℝ ({b - a, d - c} : Set V3)) ≤ 2 := by
    refine le_trans (finrank_span_le_card (R := ℝ) (M := V3)
      (s := ({b - a, d - c} : Set V3))) ?_
    have hn1 : ({b - a, d - c} : Set V3).ncard ≤ ({d - c} : Set V3).ncard + 1 :=
      Set.ncard_insert_le (b - a) ({d - c} : Set V3)
    have hn2 : ({b - a, d - c} : Set V3).ncard = ({b - a, d - c} : Set V3).toFinset.card :=
      Set.ncard_eq_toFinset_card' _
    have hn3 : ({d - c} : Set V3).ncard = 1 := Set.ncard_singleton _
    omega
  exact_mod_cast le_trans hfr1 hfr2

/-- HOL `NOT_COLLINEAR_AFF_DIM2` is proved above; `ADD_NN_ZERO` here. -/
theorem ADD_NN_ZERO (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : a * x + b * y = 0) : x = 0 ∧ y = 0 := by
  have h5 : 0 ≤ a * x := mul_nonneg ha.le hx
  have h6 : 0 ≤ b * y := mul_nonneg hb.le hy
  have hax : a * x = 0 := by linarith
  have hby : b * y = 0 := by linarith
  exact ⟨by
    rcases mul_eq_zero.1 hax with h7 | h7
    · exact absurd h7 ha.ne'
    · exact h7,
    by
      rcases mul_eq_zero.1 hby with h7 | h7
      · exact absurd h7 hb.ne'
      · exact h7⟩


end

end Kepler.Text
