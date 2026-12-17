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

@[expose] public section

/-!
# Leaf Cells: Oriented Determinant (`chiMsb`) and `ccCell` Structure

Flyspeck source: `packing/leaf_cell.hl` (lines 424–1528).

Establishes permutation helpers (`Permutes`, `ZASUVOR`), half-plane distance
characterizations (`DIST_LE_HALF_PLANE`, `DIST_EQ_HALF_PLANE`), swap/additivity/convexity
laws for `chiMsb` (`CHI_MSB_*`, `JDHAWAY_*`, `JDWAWAY`), explicit 3- and 4-cell
descriptions (`CC_CELL3`, `CC_CELL4`, `CC_CELL34`, `CC_KE_34`, `U2_IN_CC_CELL`), and
`ccUh` list/apex properties (`BARV3_TRUNC2`, `EL_CC_UH`, `NUNRRDS_0`, `K4_CHI_MSB_POS`,
`MXI_BETWEEN`, `affine_invert`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

/-- HOL `permutes` (HOL Light sets.ml): `p` maps the set into itself, fixes
every point outside it, and is globally injective. -/
def Permutes (p : ℕ → ℕ) (s : Set ℕ) : Prop :=
  (∀ x ∈ s, p x ∈ s) ∧ (∀ x ∉ s, p x = x) ∧ ∀ x y : ℕ, p x = p y → x = y

/-- HOL `PERMUTES_a_PERMUTES_b` (leaf_cell.hl:424-462); HOL `0..a` is
`Finset.range (a+1)` as a set. -/
theorem PERMUTES_a_PERMUTES_b {p : ℕ → ℕ} {a b : ℕ} (hab : a ≤ b)
    (h : Permutes p ((Finset.range (a + 1) : Finset ℕ))) :
    Permutes p ((Finset.range (b + 1) : Finset ℕ)) := by
  have hmid : ∀ x ∉ ((Finset.range (b + 1) : Finset ℕ) : Set ℕ), p x = x := by
    intro x hx
    refine h.2.1 x ?_
    intro hmem
    rw [Finset.mem_coe, Finset.mem_range] at hmem
    have hx1 : x < b + 1 := by omega
    exact hx (by rw [Finset.mem_coe, Finset.mem_range]; exact hx1)
  refine ⟨?_, hmid, h.2.2⟩
  intro x hx
  rw [Finset.mem_coe, Finset.mem_range] at hx ⊢
  rcases le_or_gt x a with hle | hgt
  · have hx' : p x ∈ ((Finset.range (a + 1) : Finset ℕ) : Set ℕ) :=
      h.1 x (by rw [Finset.mem_coe]; exact Finset.mem_range.2 (by omega))
    rw [Finset.mem_coe, Finset.mem_range] at hx'
    omega
  · have hfx := h.2.1 x (by
      intro hmem
      rw [Finset.mem_coe, Finset.mem_range] at hmem
      omega)
    omega

private theorem pa18_initSublist_three {a b c : V3} {zl : List V3}
    (hini : initialSublist zl [a, b, c]) (hz : 0 < zl.length) :
    zl = [a, b, c] ∨ zl = [a, b] ∨ zl = [a] := by
  obtain ⟨yl, hyl0⟩ := hini
  have hlen0 : ([a, b, c] : List V3).length = zl.length + yl.length := by
    rw [hyl0, List.length_append]
  cases zl with
  | nil => exact absurd hz (by simp)
  | cons x t =>
    simp only [List.cons_append, List.nil_append] at hyl0
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hyl0
      cases yl with
      | nil =>
        injection hyl0 with e1 e2
        exact absurd e2 (List.cons_ne_nil b [c])
      | cons y tl =>
        cases tl with
        | nil =>
          injection hyl0 with e1 e2
          injection e2 with e3 e4
          exact absurd e4 (List.cons_ne_nil c [])
        | cons z tl2 =>
          cases tl2 with
          | nil =>
            injection hyl0 with e1 e2
            injection e2 with e3 e4
            injection e4 with e5 e6
            exact Or.inr (Or.inr (by rw [e1]))
          | cons w tl3 =>
            injection hyl0 with e1 e2
            injection e2 with e3 e4
            injection e4 with e5 e6
            exact absurd e6.symm (List.cons_ne_nil w tl3)
    | cons y t2 =>
      simp only [List.cons_append, List.nil_append] at hyl0
      cases t2 with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hyl0
        cases yl with
        | nil =>
          injection hyl0 with e1 e2
          injection e2 with e3 e4
          exact absurd e4 (List.cons_ne_nil c [])
        | cons z tl =>
          cases tl with
          | nil =>
            injection hyl0 with e1 e2
            injection e2 with e3 e4
            injection e4 with e5 e6
            exact Or.inr (Or.inl (by rw [e1, e3]))
          | cons w tl2 =>
            injection hyl0 with e1 e2
            injection e2 with e3 e4
            injection e4 with e5 e6
            exact absurd e6.symm (List.cons_ne_nil w tl2)
      | cons z t3 =>
        simp only [List.cons_append, List.nil_append] at hyl0
        cases t3 with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hyl0
          cases yl with
          | nil =>
            injection hyl0 with e1 e2
            injection e2 with e3 e4
            injection e4 with e5 e6
            exact Or.inl (by rw [e1, e3, e5])
          | cons w tl =>
            exfalso
            have h3' : ([a, b, c] : List V3).length = 3 := by simp
            have hzl' : ((x :: y :: z :: [] : List V3).length) = 3 := by simp
            have hyl1' : 1 ≤ (w :: tl).length := by simp
            omega
        | cons w t4 =>
          exfalso
          have h4 : 4 ≤ (x :: y :: z :: w :: t4).length := by simp
          have h3 : ([a, b, c] : List V3).length = 3 := by simp
          omega

theorem pa18_voronoiNondg_congr {V : Set V3} {a b : List V3}
    (hset : setOfList a = setOfList b) (hlen : a.length = b.length) :
    voronoiNondg V a ↔ voronoiNondg V b := by
  simp only [voronoiNondg, voronoiList, hset, hlen]

/-- HOL `ZASUVOR` (leaf_cell.hl:530-?). -/
theorem ZASUVOR {V : Set V3} {u0 u1 u2 : V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V [u0, u1, u2]) :
    leaf V [u1, u0, u2] ∧ stem [u0, u1, u2] = stem [u1, u0, u2] := by
  obtain ⟨hbar, hhl⟩ := hl'
  have hset : setOfList [u1, u0, u2] = setOfList [u0, u1, u2] := by
    ext x
    simp [setOfList]
    tauto
  have hsetp : setOfList [u1, u0] = setOfList [u0, u1] := by
    ext x
    simp [setOfList]
    tauto
  have hfull : voronoiNondg V [u0, u1, u2] :=
    hbar.2 [u0, u1, u2] ⟨⟨[], (List.append_nil _).symm⟩, by simp⟩
  have hu1V : u1 ∈ V := hfull.2.1 (by simp [setOfList])
  have hhl' : hl [u1, u0, u2] < Real.sqrt 2 := by
    unfold hl
    rw [hset]
    exact hhl
  have hbar' : barV V 2 [u1, u0, u2] := by
    refine ⟨rfl, fun vl hv => ?_⟩
    obtain ⟨hini, hpos⟩ := hv
    rcases pa18_initSublist_three hini hpos with rfl | rfl | rfl
    · exact (pa18_voronoiNondg_congr hset rfl).2 hfull
    · exact (pa18_voronoiNondg_congr hsetp rfl).2
        (hbar.2 [u0, u1] ⟨⟨[u2], rfl⟩, by simp⟩)
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact hu1V
        · exact absurd hx' (by simp)
      · show affDim (voronoiList V [u1]) + ((1 : ℕ) : ℤ) = 4
        rw [VORONOI_LIST_SING V u1, AFF_DIM_VORONOI_CLOSED V u1 hp]
        norm_num
  refine ⟨⟨hbar', hhl'⟩, ?_⟩
  · unfold stem
    rw [((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 1 [u0, u1] [u0, u1, u2]).2
      ⟨⟨[u2], rfl⟩, by simp⟩).1,
      ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 1 [u1, u0] [u1, u0, u2]).2
      ⟨⟨[u2], rfl⟩, by simp⟩).1]
    ext x
    simp [setOfList]
    tauto

/-- HOL `truncate_set_of_list` (leaf_cell.hl:530-554). -/
theorem truncate_set_of_list {vl : List V3} {k : ℕ}
    (hk : 0 < k) (hlen : vl.length = k + 1) :
    setOfList vl ⊆ setOfList (truncateSimplex (k - 1) vl) ∪ {vl.getD k 0} := by
  have hle : (k - 1) + 1 ≤ vl.length := by omega
  have hspec : ((truncateSimplex (k - 1) vl).length = (k - 1) + 1 ∧
      initialSublist (truncateSimplex (k - 1) vl) vl) :=
    Classical.epsilon_spec (p := fun xl : List V3 => xl.length = (k - 1) + 1 ∧ initialSublist xl vl)
      ⟨vl.take ((k - 1) + 1), List.length_take_of_le (by omega),
        ⟨vl.drop ((k - 1) + 1), (List.take_append_drop ((k - 1) + 1) vl).symm⟩⟩
  obtain ⟨yl, hyl⟩ := hspec.2
  have htrlen : (truncateSimplex (k - 1) vl).length = k := by omega
  have hyl1 : yl.length = 1 := by
    have hsum : vl.length = (truncateSimplex (k - 1) vl).length + yl.length := by
      conv_lhs => rw [hyl]
      rw [List.length_append]
    rw [htrlen, hlen] at hsum
    omega
  obtain ⟨y, hyy⟩ : ∃ y, yl = [y] := by
    cases yl with
    | nil => exact absurd hyl1 (by simp)
    | cons z t =>
      cases t with
      | nil => exact ⟨z, rfl⟩
      | cons z2 t2 => exact absurd hyl1 (by simp)
  have hyk : vl.getD k 0 = y := by
    rw [hyy] at hyl
    rw [hyl, List.getD_append_right _ _ _ _ (by rw [htrlen]), htrlen]
    simp
  intro x hx
  rw [hyl] at hx
  rcases List.mem_append.1 hx with hx' | hx'
  · exact Set.mem_union_left _ hx'
  · rw [Set.mem_union, Set.mem_singleton_iff, hyk]
    rw [hyy] at hx'
    simp at hx'
    exact Or.inr hx'

private theorem sub_dot18 (a b c : V3) : (a - b) ⬝ᵥ c = a ⬝ᵥ c - b ⬝ᵥ c :=
  sub_dotProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

theorem list3_eq (ul : List V3) (h : ul.length = 3) :
    ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := by
  cases ul with
  | nil => exact absurd h (by simp)
  | cons a t =>
    cases t with
    | nil => exact absurd h (by simp)
    | cons b t2 =>
      cases t2 with
      | nil => exact absurd h (by simp)
      | cons c t3 =>
        cases t3 with
        | nil => rfl
        | cons _ _ => exact absurd h (by simp)

private theorem dot_sub18 (a b c : V3) : a ⬝ᵥ (b - c) = a ⬝ᵥ b - a ⬝ᵥ c :=
  dotProduct_sub (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

private theorem dot_smul18 (t : ℝ) (a b : V3) : a ⬝ᵥ (t • b) = t * (a ⬝ᵥ b) :=
  dotProduct_smul t (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)

private theorem dot_comm18 (a b : V3) : a ⬝ᵥ b = b ⬝ᵥ a :=
  dotProduct_comm (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)

private theorem coe_smul18 (t : ℝ) (a : V3) :
    ((t • a : V3) : Fin 3 → ℝ) = t • (a : Fin 3 → ℝ) := rfl

theorem coe_sub18 (a b : V3) :
    ((a - b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) - (b : Fin 3 → ℝ) := rfl

/-- `chi_msb` on an explicit triple as a row determinant. -/
theorem chiMsb_det (a b c d : V3) :
    chiMsb [a, b, c] d
      = Matrix.det ![((d - a : V3) : Fin 3 → ℝ), ((b - a : V3) : Fin 3 → ℝ),
        ((c - a : V3) : Fin 3 → ℝ)] := by
  have h1 : chiMsb [a, b, c] d
      = ((d - a : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((b - a : V3) : Fin 3 → ℝ)
          ((c - a : V3) : Fin 3 → ℝ)) := by
    simp only [chiMsb, List.getElem!_cons_succ, List.getElem!_cons_zero, List.getD_cons_succ,
      List.getD_cons_zero]
    exact dotProduct_comm _ _
  rw [h1, triple_product_eq_det]

private theorem coe_add18 (a b : V3) :
    ((a + b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) + (b : Fin 3 → ℝ) := rfl

/-- norm-squares equal implies norms equal (helper for DIST_EQ_HALF_PLANE). -/
private theorem norm_eq_of_sq_eq {u v : V3} (h : ‖u‖ ^ 2 = ‖v‖ ^ 2) : ‖u‖ = ‖v‖ := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg (R := ℝ)).1 h with h1 | h1
  · exact h1
  · have hnu : (0:ℝ) ≤ ‖u‖ := norm_nonneg u
    have hnv : (0:ℝ) ≤ ‖v‖ := norm_nonneg v
    have hu : ‖u‖ = 0 := by linarith
    have hv : ‖v‖ = 0 := by linarith
    rw [norm_eq_zero.1 hu, norm_eq_zero.1 hv]

private theorem dist_sq_diff (x a b : V3) :
    (a - b) ⬝ᵥ (2 • x - (a + b)) = ‖x - b‖ ^ 2 - ‖x - a‖ ^ 2 := by
  rw [Kepler.Geom.norm_sq_eq_dot (x - b), Kepler.Geom.norm_sq_eq_dot (x - a)]
  simp only [coe_sub18, coe_add18, coe_smul18, dotProduct_sub, sub_dotProduct,
    dotProduct_sub, dotProduct_smul, dotProduct_add, dotProduct_comm]
  ring

/-- HOL `DIST_LE_HALF_PLANE` (leaf_cell.hl:555-573). -/
theorem DIST_LE_HALF_PLANE (x a b : V3) :
    dist x a ≤ dist x b ↔ 0 ≤ (a - b) ⬝ᵥ (2 • x - (a + b)) := by
  rw [dist_eq_norm, dist_eq_norm, dist_sq_diff]
  have h1 := norm_nonneg (x - a)
  have h2 := norm_nonneg (x - b)
  constructor <;> intro h <;> nlinarith

/-- HOL `DIST_EQ_HALF_PLANE` (leaf_cell.hl:574-780). -/
theorem DIST_EQ_HALF_PLANE (x a b : V3) :
    dist x a = dist x b ↔ (a - b) ⬝ᵥ (2 • x - (a + b)) = 0 := by
  rw [dist_eq_norm, dist_eq_norm, dist_sq_diff]
  constructor
  · intro h
    rw [h]
    linarith
  · intro h
    exact norm_eq_of_sq_eq (u := x - a) (v := x - b) (by linarith)

/-- Strict companion of `DIST_LE_HALF_PLANE` (HOL `DIST_LT_HALF_PLANE`). -/
private theorem pa18_dist_lt_half_plane (x a b : V3) :
    dist x a < dist x b ↔ 0 < (a - b) ⬝ᵥ (2 • x - (a + b)) := by
  constructor
  · intro h
    have h' : ¬ dist x b ≤ dist x a := not_le_of_gt h
    rw [DIST_LE_HALF_PLANE] at h'
    have hneg : (b - a) ⬝ᵥ (2 • x - (b + a)) < 0 := not_le.mp h'
    rw [add_comm b.ofLp a.ofLp] at hneg
    have heq : (a - b) ⬝ᵥ (2 • x - (a + b))
        = -((b - a) ⬝ᵥ (2 • x - (a + b))) := by
      rw [show a - b = -(b - a) by abel]
      simp only [WithLp.ofLp_neg, neg_dotProduct]
    rw [heq]
    linarith
  · intro h
    by_contra hcon
    push_neg at hcon
    have hnn : 0 ≤ (b - a) ⬝ᵥ (2 • x - (b + a)) := (DIST_LE_HALF_PLANE x b a).1 hcon
    rw [add_comm b.ofLp a.ofLp] at hnn
    have heq : (a - b) ⬝ᵥ (2 • x - (a + b))
        = -((b - a) ⬝ᵥ (2 • x - (a + b))) := by
      rw [show a - b = -(b - a) by abel]
      simp only [WithLp.ofLp_neg, neg_dotProduct]
    rw [heq] at h
    linarith

/-- HOL `FUZBZGI_0` (leaf_cell.hl:781-835). Discharged 2026-10-23: the
4-point witness from `NWVRFMF` puts a fourth point `elV vl 3` outside the
leaf; `XYOFCGX` (PackingAuto7, proved) gives a strict distance gap at the
stem point, `HL_PROPERTIES`/`DIST_EQ_HALF_PLANE` kill the `p1` coefficient
and `VORONOI_LIST_SUBSET_VORONOI_CLOSED`/`DIST_LE_HALF_PLANE` give
`d2 ≥ 0`; dot-linearity under `hc`/`hts` then forces `0 < t2`. -/
theorem FUZBZGI_0 {V : Set V3} {ul : List V3} {p1 p2 : V3} {t1 t2 : ℝ}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hv : voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3)) (hne : p1 ≠ p2)
    (hc : circumcenter (setOfList ul) = t1 • p1 + t2 • p2) (hts : t1 + t2 = 1)
    (hfac : ∀ f, FacetOf f (voronoiList V ul) → f = {p1} ∨ f = {p2}) :
    0 < t2 := by
  have hlen : ul.length = 3 := hl'.1.1
  have hbar : barV V 2 ul := hl'.1
  -- {p1} is a facet of the leaf cell (from the hull equation alone; the HOL
  -- `hfac` iff is not needed in this direction)
  have hfac1 : FacetOf {p1} (voronoiList V ul) := by
    rw [hv, convexHull_pair]
    exact FACET_OF_SEGMENT p1 p2 hne
  -- the 4-point witness `vl` above the leaf
  obtain ⟨vl, hbar3, htr, hom⟩ := NWVRFMF (V := V) (ul := ul) (p := p1) hp hs hl' hfac1
  have hvl4 : vl.length = 4 := hbar3.1
  have hsub : setOfList ul ⊆ setOfList vl := by
    rw [← htr]
    exact SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET vl 2 (by rw [hvl4]; norm_num)
  have hhdvmem : hdV vl ∈ setOfList vl := HD_IN_SET_OF_LIST vl (by rw [hvl4]; norm_num)
  have helV3mem : elV vl 3 ∈ setOfList vl := by
    have h3lt : 3 < vl.length := by rw [hvl4]; norm_num
    have h1 : elV vl 3 = vl[3] := List.getD_eq_getElem (l := vl) (0 : V3) h3lt
    rw [h1]
    exact List.getElem_mem h3lt
  have helV3V : elV vl 3 ∈ V := BARV_SUBSET V 3 vl hbar3 helV3mem
  -- the extra point is not one of the leaf's three points
  have helV3notin : elV vl 3 ∉ setOfList ul := by
    intro hmem
    have hsub' : setOfList vl ⊆ setOfList ul := by
      intro x hx
      have h := truncate_set_of_list (vl := vl) (k := 3) (by norm_num) hvl4 hx
      have h' : x ∈ setOfList (truncateSimplex 2 vl) ∪ ({vl.getD 3 0} : Set V3) := by
        simpa using h
      rcases h' with h' | h'
      · rw [htr] at h'
        exact h'
      · rw [Set.mem_singleton_iff] at h'
        rw [h']
        exact hmem
    have heq : setOfList vl = setOfList ul := Set.Subset.antisymm hsub' hsub
    have h1 := MHFTTZN1 V vl 3 hp hbar3
    have h2 := MHFTTZN1 V ul 2 hp hbar
    rw [heq] at h1
    omega
  -- `p1 = circumcenter (setOfList vl)` (the omega point of `vl`)
  have hcirc : circumcenter (setOfList vl) = p1 := by
    obtain ⟨a, hcell, hca, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V vl hp hs hbar3
    have hmem : omegaList V vl ∈ voronoiList V vl := by
      have h3 : omegaList V vl = omegaListN V vl 3 := by
        rw [omegaList, hvl4]
      rw [h3]
      have hmem0 := OMEGA_LIST_N_IN_VORONOI_LIST V vl 3 3 hbar3 (le_refl 3)
      have htr3 : truncateSimplex 3 vl = vl := TRUNCATE_SIMPLEX_REFL 3 vl hvl4
      rwa [htr3] at hmem0
    have homp : omegaList V vl = a := by
      rw [hcell] at hmem
      exact Set.mem_singleton_iff.1 hmem
    rw [← hca, ← homp, hom]
  -- distance equality at `p1` between the two stem points of `vl`
  have hdist : dist p1 (hdV ul) = dist p1 (elV vl 3) := by
    have hH1 := HL_PROPERTIES V vl 3 hp hbar3 (hdV vl) hhdvmem
    have hH2 := HL_PROPERTIES V vl 3 hp hbar3 (elV vl 3) helV3mem
    have hhdveq : hdV vl = hdV ul := by
      have h := HD_TRUNCATE_SIMPLEX vl 2 (by rw [hvl4]; norm_num)
      rw [htr] at h
      exact h.symm
    rw [← hcirc, ← hhdveq]
    exact hH1.trans hH2.symm
  have hd1 : (hdV ul - elV vl 3) ⬝ᵥ (2 • p1 - (hdV ul + elV vl 3)) = 0 :=
    (DIST_EQ_HALF_PLANE p1 (hdV ul) (elV vl 3)).1 hdist
  -- `p2` lies in the leaf cell, hence on the `p2` side of the bisector
  have hp2mem : p2 ∈ voronoiList V ul := by
    rw [hv]
    exact IN_SET_IMP_IN_CONVEX_HULL_SET p2 {p1, p2} (by simp)
  have hp2closed : p2 ∈ voronoiClosed V (hdV ul) :=
    VORONOI_LIST_SUBSET_VORONOI_CLOSED V ul (by rw [hlen]; norm_num) hp2mem
  have hle : dist p2 (hdV ul) ≤ dist p2 (elV vl 3) := hp2closed (elV vl 3) helV3V
  have hd2 : 0 ≤ (hdV ul - elV vl 3) ⬝ᵥ (2 • p2 - (hdV ul + elV vl 3)) :=
    (DIST_LE_HALF_PLANE p2 (hdV ul) (elV vl 3)).1 hle
  -- the XYOFCGX gap at the stem point `hdV ul`
  have hind : ¬affineDependent (setOfList ul) := BARV_AFFINE_INDEPENDENT V ul 2 hp hbar
  have hhdu : hdV ul ∈ setOfList ul := HD_IN_SET_OF_LIST ul (by rw [hlen]; norm_num)
  have hXY := XYOFCGX V (setOfList ul) (circumcenter (setOfList ul)) hp
    (BARV_SUBSET V 2 ul hbar) hind rfl hl'.2 (hdV ul) (elV vl 3) hhdu
    ⟨helV3V, helV3notin⟩
  have hlt : dist (circumcenter (setOfList ul)) (hdV ul)
      < dist (circumcenter (setOfList ul)) (elV vl 3) := by
    rw [dist_comm (circumcenter (setOfList ul)) (hdV ul),
      dist_comm (circumcenter (setOfList ul)) (elV vl 3)]
    exact hXY
  have hposdot := (pa18_dist_lt_half_plane (circumcenter (setOfList ul))
    (hdV ul) (elV vl 3)).1 hlt
  -- dot-linearity: the `p1` coefficient vanishes, leaving `t2 * d2 > 0`
  have hvec : 2 • circumcenter (setOfList ul) - (hdV ul + elV vl 3)
      = t1 • (2 • p1 - (hdV ul + elV vl 3))
        + t2 • (2 • p2 - (hdV ul + elV vl 3)) := by
    rw [hc]
    have hsum : t1 • (hdV ul + elV vl 3) + t2 • (hdV ul + elV vl 3)
        = hdV ul + elV vl 3 := by
      rw [← add_smul, hts, one_smul]
    calc
      2 • (t1 • p1 + t2 • p2) - (hdV ul + elV vl 3)
          = t1 • (2 • p1) + t2 • (2 • p2) - (hdV ul + elV vl 3) := by module
      _ = t1 • (2 • p1) + t2 • (2 • p2)
            - (t1 • (hdV ul + elV vl 3) + t2 • (hdV ul + elV vl 3)) := by rw [hsum]
      _ = t1 • (2 • p1 - (hdV ul + elV vl 3))
            + t2 • (2 • p2 - (hdV ul + elV vl 3)) := by module
  have hvecPi : (2 • (circumcenter (setOfList ul)).ofLp - ((hdV ul).ofLp + (elV vl 3).ofLp))
      = t1 • (2 • p1.ofLp - ((hdV ul).ofLp + (elV vl 3).ofLp))
        + t2 • (2 • p2.ofLp - ((hdV ul).ofLp + (elV vl 3).ofLp)) := by
    have h := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hvec
    simpa using h
  have hdot : (hdV ul - elV vl 3) ⬝ᵥ (2 • circumcenter (setOfList ul) - (hdV ul + elV vl 3))
      = t1 * ((hdV ul - elV vl 3) ⬝ᵥ (2 • p1 - (hdV ul + elV vl 3)))
        + t2 * ((hdV ul - elV vl 3) ⬝ᵥ (2 • p2 - (hdV ul + elV vl 3))) := by
    rw [hvecPi, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hpos : 0 < t2 * ((hdV ul - elV vl 3) ⬝ᵥ (2 • p2 - (hdV ul + elV vl 3))) := by
    have h := hposdot
    rw [hdot, hd1, mul_zero, zero_add] at h
    exact h
  have hd2_ne : ((hdV ul - elV vl 3) ⬝ᵥ (2 • p2 - (hdV ul + elV vl 3))) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hd2_pos : 0 < (hdV ul - elV vl 3) ⬝ᵥ (2 • p2 - (hdV ul + elV vl 3)) :=
    lt_of_le_of_ne hd2 (Ne.symm hd2_ne)
  rw [mul_comm t2 ((hdV ul - elV vl 3) ⬝ᵥ (2 • p2 - (hdV ul + elV vl 3)))] at hpos
  exact pos_of_mul_pos_right hpos (le_of_lt hd2_pos)

/-- HOL `FUZBZGI_1` (leaf_cell.hl:781-835). Discharged 2026-10-23: `YBZFUPO`
gives the two endpoints, `MHFTTZN3` pins the circumcenter onto their affine
span, and `FUZBZGI_0` applied in both endpoint orders forces both
coefficients positive. -/
theorem FUZBZGI_1 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    ∃ p1 p2 : V3, ∃ t1 t2 : ℝ, voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3) ∧
      p1 ≠ p2 ∧ circumcenter (setOfList ul) = t1 • p1 + t2 • p2 ∧ t1 + t2 = 1 ∧
      0 < t1 ∧ 0 < t2 := by
  obtain ⟨p1, p2, hv, hne, hfac⟩ := YBZFUPO hp hs hl'
  -- the circumcenter lies in the affine span of the leaf cell
  have hspan : (circumcenter (setOfList ul) : V3) ∈
      (affineSpan ℝ (voronoiList V ul) : Set V3) := by
    have h := MHFTTZN3 V ul 2 hp hl'.1
    have h0 : (circumcenter (setOfList ul) : V3) ∈
        ({circumcenter (setOfList ul)} : Set V3) :=
      Set.mem_singleton_iff.2 rfl
    rw [← h] at h0
    exact h0.1
  rw [hv, affineSpan_convexHull] at hspan
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hspan
  have hcc : (circumcenter (setOfList ul) : V3) = (1 - r) • p1 + r • p2 := by
    rw [← hr, AffineMap.lineMap_apply_module]
  have htsum : (1 - r) + r = 1 := by ring
  have hpos2 : 0 < r := FUZBZGI_0 hp hs hl' hv hne hcc htsum hfac
  -- the same argument with the endpoints swapped forces `0 < 1 - r`
  have hv' : voronoiList V ul = convexHull ℝ ({p2, p1} : Set V3) := by
    rw [hv, Set.pair_comm]
  have hfac' : ∀ f, FacetOf f (voronoiList V ul) → f = {p2} ∨ f = {p1} := by
    intro f hf
    rcases hfac f hf with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hcc' : (circumcenter (setOfList ul) : V3) = r • p2 + (1 - r) • p1 := by
    rw [hcc]
    abel
  have htsum' : r + (1 - r) = 1 := by ring
  have hpos1 : 0 < 1 - r :=
    FUZBZGI_0 hp hs hl' hv' (Ne.symm hne) hcc' htsum' hfac'
  exact ⟨p1, p2, 1 - r, r, hv, hne, hcc, htsum, hpos1, hpos2⟩

/-- HOL `chi_msb_swap_01` (leaf_cell.hl:803-835). -/
theorem chi_msb_swap_01 (a b c d : V3) :
    chiMsb [a, b, c] d = -chiMsb [b, a, c] d := by
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val',
    coe_sub18, Pi.sub_apply]
  ring

/-- HOL `chi_msb_swap_23` (leaf_cell.hl:803-835). -/
theorem chi_msb_swap_23 (a b c d : V3) :
    chiMsb [a, b, c] d = -chiMsb [a, b, d] c := by
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val',
    coe_sub18, Pi.sub_apply]
  ring

/-- HOL `chi_msb_swap_12` (leaf_cell.hl:803-835). -/
theorem chi_msb_swap_12 (a b c d : V3) :
    chiMsb [a, b, c] d = -chiMsb [a, c, b] d := by
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val',
    coe_sub18, Pi.sub_apply]
  ring

/-- HOL `chi_msb_additive_a` (leaf_cell.hl:836-861). -/
theorem chi_msb_additive_a (a b c d : V3) (t1 t2 t3 t4 : ℝ) (ht : t1 + t2 + t3 + t4 = 1) :
    chiMsb [t1 • a + t2 • b + t3 • c + t4 • d, b, c] d
      = t1 * chiMsb [a, b, c] d := by
  have ht4 : t4 = 1 - t1 - t2 - t3 := by linarith
  subst ht4
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val',
    coe_sub18, coe_smul18, coe_add18, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- HOL `chi_msb_additive_d` (leaf_cell.hl:862-878). -/
theorem chi_msb_additive_d (a b c d : V3) (t1 t2 t3 t4 : ℝ) (ht : t1 + t2 + t3 + t4 = 1) :
    chiMsb [a, b, c] (t1 • a + t2 • b + t3 • c + t4 • d)
      = t4 * chiMsb [a, b, c] d := by
  have ht4 : t4 = 1 - t1 - t2 - t3 := by linarith
  subst ht4
  rw [chiMsb_det, chiMsb_det]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val',
    coe_sub18, coe_smul18, coe_add18, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- HOL `CHI_MSB_ADDITIVE` (leaf_cell.hl:879-890). -/
theorem CHI_MSB_ADDITIVE (ul : List V3) (p1 p2 : V3) (t1 t2 : ℝ) (ht : t1 + t2 = 1) :
    chiMsb ul (t1 • p1 + t2 • p2)
      = t1 * chiMsb ul p1 + t2 * chiMsb ul p2 := by
  have key : ((t1 • p1 + t2 • p2 - ul[0]! : V3) : Fin 3 → ℝ)
      = t1 • ((p1 - ul[0]! : V3) : Fin 3 → ℝ)
        + t2 • ((p2 - ul[0]! : V3) : Fin 3 → ℝ) := by
    simp only [coe_sub18, coe_add18, coe_smul18]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination ((ul[0]! : Fin 3 → ℝ) i) * ht
  simp only [chiMsb]
  rw [key, dotProduct_add, dotProduct_smul, dotProduct_smul]
  ring

/-- HOL `CHI_MSB_CONVEX` (leaf_cell.hl:891-934). -/
theorem CHI_MSB_CONVEX (ul : List V3) :
    Convex ℝ {p | 0 ≤ chiMsb ul p} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq]
  rw [CHI_MSB_ADDITIVE ul x y a b hab]
  have h1 : 0 ≤ a * chiMsb ul x := mul_nonneg ha hx
  have h2 : 0 ≤ b * chiMsb ul y := mul_nonneg hb hy
  linarith

/-- HOL `AFFINE_IMP_CHI_MSB_0` (leaf_cell.hl:935-942): `chi_msb` is the signed
volume over the stem triple, so it vanishes on the triple's affine span
(linearity of the first determinant row + the two degenerate rows). -/
theorem AFFINE_IMP_CHI_MSB_0 (ul : List V3) (p : V3) (hlen : ul.length = 3)
    (hp : p ∈ affineSpan ℝ (setOfList ul)) : chiMsb ul p = 0 := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ul = [a, b, c] := ⟨_, _, _, list3_eq ul hlen⟩
  have hset : setOfList [a, b, c] = ({a, b, c} : Set V3) := by
    ext t
    simp [setOfList]
    all_goals tauto
  rw [hset] at hp
  have hdir : (p -ᵥ a : V3) ∈ (affineSpan ℝ ({a, b, c} : Set V3)).direction :=
    AffineSubspace.vsub_mem_direction hp
      (mem_affineSpan ℝ (Set.mem_insert a ({b, c} : Set V3)))
  rw [direction_affineSpan] at hdir
  have hsub : vectorSpan ℝ ({a, b, c} : Set V3) ≤
      Submodule.span ℝ ({a - b, a - c} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_left (k := ℝ) (Set.mem_insert a ({b, c} : Set V3)),
      Submodule.span_le]
    rintro d ⟨x, hx, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx1 | hx1 | hx1
    · rw [hx1]
      show (a -ᵥ a : V3) ∈ Submodule.span ℝ ({a - b, a - c} : Set V3)
      rw [vsub_self]
      exact Submodule.zero_mem _
    · rw [hx1]
      exact Submodule.subset_span (Set.mem_insert (a - b) ({a - c} : Set V3))
    · rw [hx1]
      exact Submodule.subset_span (Or.inr (Set.mem_singleton (a - c)))
  obtain ⟨r2, r3, hv2⟩ := Submodule.mem_span_pair.1 (hsub hdir)
  have hpa : (p - a : V3) = p -ᵥ a := rfl
  have hrow : ((p - a : V3) : Fin 3 → ℝ)
      = (-r2) • ((b - a : V3) : Fin 3 → ℝ) + (-r3) • ((c - a : V3) : Fin 3 → ℝ) := by
    rw [hpa, ← hv2, coe_add18, coe_smul18, coe_smul18, coe_sub18, coe_sub18]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, coe_sub18]
    ring
  rw [chiMsb_det, hrow]
  simp only [det3_of, Matrix.det_fin_three, Matrix.of_apply, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.cons_val',
    coe_sub18, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The cross of two vectors dotted against their own span is zero (helper for
`pa18_coplanar_chi_zero`). -/
private theorem pa18_span_cross_dot (P1 P2 : Fin 3 → ℝ) (s1 s2 : ℝ) :
    crossProduct P1 P2 ⬝ᵥ (s1 • P1 + s2 • P2) = 0 := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (crossProduct P1 P2) P1, dotProduct_comm (crossProduct P1 P2) P2,
    dot_self_cross, dot_cross_self, smul_zero, smul_zero, add_zero]

/-- Any four points inside `affineSpan {u, v, w}` have vanishing scalar triple
product: all pairwise differences live in the 2-dimensional direction
`span {v - u, w - u}`, where the cross degenerates (helper for
`POS_EQ_NOT_COPLANANR`). -/
theorem pa18_coplanar_chi_zero {x1 x2 x3 x4 u v w : V3}
    (hsub : ({x1, x2, x3, x4} : Set V3) ⊆ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) :
    crossProduct ((x2 - x1 : V3) : Fin 3 → ℝ) ((x3 - x1 : V3) : Fin 3 → ℝ) ⬝ᵥ
        ((x4 - x1 : V3) : Fin 3 → ℝ) = 0 := by
  have hdir : ∀ p ∈ ({x1, x2, x3, x4} : Set V3), ∀ q ∈ ({x1, x2, x3, x4} : Set V3),
      (p - q : V3) ∈ (affineSpan ℝ ({u, v, w} : Set V3)).direction := by
    intro p hp q hq
    exact AffineSubspace.vsub_mem_direction
      (SetLike.mem_coe.2 (hsub hp)) (SetLike.mem_coe.2 (hsub hq))
  have hspan : (affineSpan ℝ ({u, v, w} : Set V3)).direction
      ≤ Submodule.span ℝ ({v - u, w - u} : Set V3) := by
    rw [direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert u ({v, w} : Set V3)),
      Submodule.span_le]
    rintro d ⟨q, hq, rfl⟩
    rcases hq with rfl | rfl | rfl
    · simp
    · exact Submodule.subset_span (by left; rfl)
    · exact Submodule.subset_span (by right; rfl)
  obtain ⟨α1, α2, hA⟩ := Submodule.mem_span_pair.mp
    (hspan (hdir x2 (by simp) x1 (by simp)))
  obtain ⟨β1, β2, hB⟩ := Submodule.mem_span_pair.mp
    (hspan (hdir x3 (by simp) x1 (by simp)))
  obtain ⟨γ1, γ2, hC⟩ := Submodule.mem_span_pair.mp
    (hspan (hdir x4 (by simp) x1 (by simp)))
  have hA' : ((x2 - x1 : V3) : Fin 3 → ℝ) = α1 • ((v - u : V3) : Fin 3 → ℝ) +
      α2 • ((w - u : V3) : Fin 3 → ℝ) := by
    simpa only [coe_add18, coe_smul18] using
      (congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hA).symm
  have hB' : ((x3 - x1 : V3) : Fin 3 → ℝ) = β1 • ((v - u : V3) : Fin 3 → ℝ) +
      β2 • ((w - u : V3) : Fin 3 → ℝ) := by
    simpa only [coe_add18, coe_smul18] using
      (congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hB).symm
  have hC' : ((x4 - x1 : V3) : Fin 3 → ℝ) = γ1 • ((v - u : V3) : Fin 3 → ℝ) +
      γ2 • ((w - u : V3) : Fin 3 → ℝ) := by
    simpa only [coe_add18, coe_smul18] using
      (congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hC).symm
  rw [hA', hB', hC']
  have hlin : crossProduct (α1 • ((v - u : V3) : Fin 3 → ℝ) + α2 • ((w - u : V3) : Fin 3 → ℝ))
        (β1 • ((v - u : V3) : Fin 3 → ℝ) + β2 • ((w - u : V3) : Fin 3 → ℝ))
      = (α1 * β2 - α2 * β1) •
        crossProduct ((v - u : V3) : Fin 3 → ℝ) ((w - u : V3) : Fin 3 → ℝ) := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, cross_self,
      smul_zero, zero_add, add_zero, smul_smul]
    rw [(cross_anticomm ((v - u : V3) : Fin 3 → ℝ) ((w - u : V3) : Fin 3 → ℝ)).symm]
    module
  rw [hlin, smul_dotProduct, pa18_span_cross_dot ((v - u : V3) : Fin 3 → ℝ)
      ((w - u : V3) : Fin 3 → ℝ) γ1 γ2, smul_zero]

/-- `chi_msb` on a general list as the cross-dot of the `getD`-stem
(case analysis on the list length; the degenerate tails give the zero vector). -/
private theorem pa18_chiMsb_getD (ul : List V3) (p : V3) :
    chiMsb ul p = crossProduct ((ul.getD 1 0 - ul.getD 0 0 : V3) : Fin 3 → ℝ)
      ((ul.getD 2 0 - ul.getD 0 0 : V3) : Fin 3 → ℝ) ⬝ᵥ
      ((p - ul.getD 0 0 : V3) : Fin 3 → ℝ) := by
  cases ul with
  | nil => simp [chiMsb]
  | cons a tl =>
    cases tl with
    | nil => simp [chiMsb]
    | cons b tl2 =>
      cases tl2 with
      | nil =>
        have hd : (default : V3) = 0 := rfl
        simp [chiMsb, hd]
      | cons c _ => simp [chiMsb]

/-- HOL `CHI_MSB_IMP_COPLANAR` (leaf_cell.hl:935-942): contrapositive of
`coplanar_cross_dot` (PlanarityAuto12) at the stem triple. -/
theorem CHI_MSB_IMP_COPLANAR (ul : List V3) (p : V3) (h : chiMsb ul p = 0) :
    Coplanar ({ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, p} : Set V3) := by
  rw [pa18_chiMsb_getD] at h
  by_contra hnc
  exact (coplanar_cross_dot (ul.getD 0 0) (ul.getD 1 0) (ul.getD 2 0) p hnc) h

/-- HOL `CHI_MSB_COPLANAR` (leaf_cell.hl:943-1011): forward via
`pa18_coplanar_chi_zero` (the witness triple `a b c` itself), backward via the
contrapositive of `coplanar_cross_dot`. -/
theorem CHI_MSB_COPLANAR (a b c d : V3) :
    Coplanar ({a, b, c, d} : Set V3) ↔ chiMsb [a, b, c] d = 0 := by
  constructor
  · rintro ⟨u, v, w, hsub⟩
    simp only [chiMsb, List.getElem!_cons_succ, List.getElem!_cons_zero]
    exact pa18_coplanar_chi_zero hsub
  · intro h
    by_contra hnc
    exact (coplanar_cross_dot a b c d hnc) h

/-- HOL `JDHAWAY_0` (leaf_cell.hl:1012-1051). -/
theorem JDHAWAY_0 {V : Set V3} {ul : List V3} {p1 p2 : V3} {t1 t2 : ℝ}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hv : voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3)) (hne : p1 ≠ p2)
    (hc : circumcenter (setOfList ul) = t1 • p1 + t2 • p2) (hts : t1 + t2 = 1)
    (hpos : 0 < t1 ∧ 0 < t2) : chiMsb ul p1 ≠ 0 := by
  intro hchi
  have h3 : ul.length = 3 := hl'.1.1
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ul = [a, b, c] := ⟨_, _, _, list3_eq ul h3⟩
  have hD0 : [a, b, c].getD 0 0 = a := rfl
  have hD1 : [a, b, c].getD 1 0 = b := rfl
  have hD2 : [a, b, c].getD 2 0 = c := rfl
  have hins : insert p1 (setOfList [a, b, c])
      = ({[a, b, c].getD 0 0, [a, b, c].getD 1 0, [a, b, c].getD 2 0, p1} : Set V3) := by
    rw [hD0, hD1, hD2]
    ext t
    simp [setOfList]
    all_goals tauto
  have hcop : Coplanar (insert p1 (setOfList [a, b, c])) := by
    rw [hins]
    exact CHI_MSB_IMP_COPLANAR [a, b, c] p1 hchi
  have haff : p1 ∈ (affineSpan ℝ (setOfList [a, b, c]) : Set V3) :=
    COPLANAR_INSERT p1 (MHFTTZN1 V [a, b, c] 2 hp hl'.1) hcop
  have hv2 : p1 ∈ (affineSpan ℝ (voronoiList V [a, b, c]) : Set V3) := by
    rw [hv, affineSpan_convexHull]
    exact mem_affineSpan ℝ (Set.mem_insert p1 ({p2} : Set V3))
  have hmem : p1 ∈ (affineSpan ℝ (voronoiList V [a, b, c]) : Set V3) ∩
      (affineSpan ℝ (setOfList [a, b, c]) : Set V3) := ⟨hv2, haff⟩
  rw [MHFTTZN3 V [a, b, c] 2 hp hl'.1] at hmem
  have hp1c : p1 = circumcenter (setOfList [a, b, c]) := Set.mem_singleton_iff.1 hmem
  have hcp1 : p1 = t1 • p1 + t2 • p2 := hp1c.trans hc
  have hprod : t1 • p1 + t2 • p2 = (t1 + t2) • p1 := by
    calc t1 • p1 + t2 • p2 = p1 := hcp1.symm
      _ = (t1 + t2) • p1 := by rw [hts, one_smul]
  have hcancel : t1 • p1 + t2 • p1 = t1 • p1 + t2 • p2 := by
    rw [← add_smul, hprod]
  have hz2 : t2 • p1 = t2 • p2 := by
    have h := congrArg (fun w : V3 => w - t1 • p1) hcancel
    simpa using h
  exact hne (smul_right_injective V3 (ne_of_gt hpos.2) hz2)

/-- HOL `JDHAWAY_1` (leaf_cell.hl:1012-1051): the circumcenter of the stem
lies in the stem's affine span, where `chi_msb` vanishes. -/
theorem JDHAWAY_1 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    chiMsb ul (circumcenter (setOfList ul)) = 0 := by
  have h3 : ul.length = 3 := hl'.1.1
  have hmem : circumcenter (setOfList ul) ∈ (affineSpan ℝ (setOfList ul) : Set V3) :=
    BARV_CIRCUMCENTER_EXISTS V ul 2 hp hl'.1
  exact AFFINE_IMP_CHI_MSB_0 ul (circumcenter (setOfList ul)) h3 hmem

/-- HOL `JDWAWAY` (leaf_cell.hl:1012-1051). -/
theorem JDWAWAY {V : Set V3} {ul : List V3} {p1 p2 : V3} {t1 t2 : ℝ}
    (hp : Packing V) (hs : saturated V) (hl' : leaf V ul)
    (hv : voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3)) (hne : p1 ≠ p2)
    (hc : circumcenter (setOfList ul) = t1 • p1 + t2 • p2) (hts : t1 + t2 = 1)
    (hpos : 0 < t1 ∧ 0 < t2) :
    chiMsb ul p1 ≠ 0 ∧ chiMsb ul p2 ≠ 0 ∧ (chiMsb ul p1 < 0 ↔ 0 < chiMsb ul p2) := by
  have h1 := JDHAWAY_0 hp hs hl' hv hne hc hts hpos
  -- the same argument with the endpoints swapped forces `chiMsb ul p2 ≠ 0`
  have hv' : voronoiList V ul = convexHull ℝ ({p2, p1} : Set V3) := by
    rw [hv, Set.pair_comm]
  have hcc' : circumcenter (setOfList ul) = t2 • p2 + t1 • p1 := by
    rw [hc]; abel
  have hts' : t2 + t1 = 1 := by linarith
  have h2 := JDHAWAY_0 hp hs hl' hv' (Ne.symm hne) hcc' hts' ⟨hpos.2, hpos.1⟩
  -- the circumcenter sits between the endpoints, so the signed volume vanishes
  have hz : chiMsb ul (circumcenter (setOfList ul)) = 0 := JDHAWAY_1 hp hs hl'
  have hadd : chiMsb ul (t1 • p1 + t2 • p2) = t1 * chiMsb ul p1 + t2 * chiMsb ul p2 :=
    CHI_MSB_ADDITIVE ul p1 p2 t1 t2 hts
  rw [← hc, hz] at hadd
  refine ⟨h1, h2, ?_⟩
  constructor
  · intro hlt
    have ha : t1 * chiMsb ul p1 < 0 := mul_neg_of_pos_of_neg hpos.1 hlt
    have hb : 0 < t2 * chiMsb ul p2 := by linarith
    rcases mul_pos_iff.1 hb with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h'
    · linarith
  · intro hp2
    have hb : 0 < t2 * chiMsb ul p2 := mul_pos hpos.2 hp2
    have ha : t1 * chiMsb ul p1 < 0 := by linarith
    rcases mul_neg_iff.1 ha with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h'
    · linarith

/-- HOL `CC_CELL4` (leaf_cell.hl:1143-?): the 4-case Marchal cell is the
Delaunay tetrahedron over `cc_uh`. -/
theorem CC_CELL4 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h4 : ccKe V ul = 4) :
    ccCell V ul = convexHull ℝ (setOfList (ccUh V ul)) := by
  unfold ccCell ccKe at *
  rw [h4]
  have hif : hl (ccUh V ul) < Real.sqrt 2 := by
    by_contra hc
    rw [if_neg hc] at h4
    exact absurd h4 (by norm_num)
  have hd : mcell 4 V (ccUh V ul) = mcell4 V (ccUh V ul) := by
    rw [mcell]; simp
  rw [hd, mcell4, if_pos hif]

/-- HOL `CC_KE_34` (leaf_cell.hl:1245-?): the dispatch value is 3 or 4. -/
theorem CC_KE_34 (V : Set V3) (ul : List V3) : ccKe V ul = 3 ∨ ccKe V ul = 4 := by
  unfold ccKe
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem pa18_trunc2_setOfList {L : List V3} (h4 : L.length = 4) :
    setOfList (truncateSimplex 2 L)
      = ({L.getD 0 0, L.getD 1 0, L.getD 2 0} : Set V3) := by
  obtain ⟨a, b, c, d, hL⟩ : ∃ a b c d, L = [a, b, c, d] := by
    cases L with
    | nil => exact absurd h4 (by simp)
    | cons x t =>
      cases t with
      | nil => exact absurd h4 (by simp)
      | cons y t2 =>
        cases t2 with
        | nil => exact absurd h4 (by simp)
        | cons z t3 =>
          cases t3 with
          | nil => exact absurd h4 (by simp)
          | cons w t4 =>
            cases t4 with
            | nil => exact ⟨x, y, z, w, rfl⟩
            | cons _ _ => exact absurd h4 (by simp)
  subst hL
  have hinit : initialSublist [a, b, c] [a, b, c, d] := ⟨[d], rfl⟩
  have htr : truncateSimplex 2 [a, b, c, d] = [a, b, c] :=
    ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 2 _ _).2 ⟨hinit, by simp⟩).1
  rw [htr]
  ext t
  simp [setOfList]

private theorem pa18_list4_setOfList {L : List V3} (h4 : L.length = 4) :
    setOfList L = ({L.getD 0 0, L.getD 1 0, L.getD 2 0, L.getD 3 0} : Set V3) := by
  obtain ⟨a, b, c, d, hL⟩ : ∃ a b c d, L = [a, b, c, d] := by
    cases L with
    | nil => exact absurd h4 (by simp)
    | cons x t =>
      cases t with
      | nil => exact absurd h4 (by simp)
      | cons y t2 =>
        cases t2 with
        | nil => exact absurd h4 (by simp)
        | cons z t3 =>
          cases t3 with
          | nil => exact absurd h4 (by simp)
          | cons w t4 =>
            cases t4 with
            | nil => exact ⟨x, y, z, w, rfl⟩
            | cons _ _ => exact absurd h4 (by simp)
  subst hL
  ext t
  simp [setOfList]

/-- HOL `CC_CELL3` (leaf_cell.hl:1180-1210): the dispatch value 3 selects
`mcell3`, whose defining condition holds for a leaf stem (`hl` bounds from
`leaf` and from `ccKe = 3`). -/
theorem CC_CELL3 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h3 : ccKe V ul = 3) :
    ccCell V ul = convexHull ℝ (setOfList (truncateSimplex 2 (ccUh V ul)) ∪
      {mxi V (ccUh V ul)}) := by
  have hbar := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  have htrunc : truncateSimplex 2 (ccUh V ul) = ul := hbar.2.1
  unfold ccCell ccKe at *
  rw [h3]
  have hif : ¬(hl (ccUh V ul) < Real.sqrt 2) := by
    intro hc
    rw [if_pos hc] at h3
    exact absurd h3 (by norm_num)
  have hle : Real.sqrt 2 ≤ hl (ccUh V ul) := le_of_not_gt hif
  have hlt : hl (truncateSimplex 2 (ccUh V ul)) < Real.sqrt 2 := by
    rw [htrunc]
    exact hl'.2
  have hd : mcell 3 V (ccUh V ul) = mcell3 V (ccUh V ul) := by
    rw [mcell]
    simp
  rw [hd, mcell3, if_pos ⟨hlt, hle⟩]

/-- HOL `CC_CELL34` (leaf_cell.hl:1210-1244): case split on the dispatch value,
then reduce both hulls to the four extreme points. -/
theorem CC_CELL34 {V : Set V3} {ul : List V3} {pp : V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul)
    (hpp : pp = if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0) :
    ccCell V ul = convexHull ℝ ({(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, pp} : Set V3) := by
  have hbar := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  by_cases h3 : ccKe V ul = 3
  · have hpp' : pp = mxi V (ccUh V ul) := by rw [hpp, if_pos h3]
    have hlen : (ccUh V ul).length = 4 := hbar.1.1
    rw [CC_CELL3 hp hs hl' h3, hpp', pa18_trunc2_setOfList hlen]
    congr 1
    ext t
    simp
    tauto
  · have h4 : ccKe V ul = 4 := by
      rcases CC_KE_34 V ul with h | h
      · exact absurd h h3
      · exact h
    have hpp' : pp = (ccUh V ul).getD 3 0 := by rw [hpp, if_neg h3]
    have hlen : (ccUh V ul).length = 4 := hbar.1.1
    rw [CC_CELL4 hp hs hl' h4, pa18_list4_setOfList hlen, hpp']

/-- HOL `U2_IN_CC_CELL` (leaf_cell.hl:1245-?): the third stem point is an
extreme point of the cc cell. -/
theorem U2_IN_CC_CELL {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    (ccUh V ul).getD 2 0 ∈ ccCell V ul := by
  have h34 := CC_CELL34 (V := V) (ul := ul)
    (pp := if ccKe V ul = 3 then mxi V (ccUh V ul) else (ccUh V ul).getD 3 0)
    hp hs hl' rfl
  rw [h34]
  exact subset_convexHull ℝ _ (by simp)

/-- HOL `U2_IN_AFF_GT` (leaf_cell.hl:1250-1276): a point is trivially a
positive combination of itself (the indicator function of the singleton). -/
theorem U2_IN_AFF_GT {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    (ccUh V ul).getD 2 0 ∈ affGt {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0}
      {(ccUh V ul).getD 2 0} := by
  set a := (ccUh V ul).getD 0 0 with ha
  set b := (ccUh V ul).getD 1 0 with hb
  set c := (ccUh V ul).getD 2 0 with hc
  rw [affGt, Set.mem_setOf_eq, Affsign]
  have hfin : ({a, b} ∪ {c} : Set V3).Finite :=
    Set.Finite.union (Set.Finite.insert a (Set.finite_singleton b)) (Set.finite_singleton c)
  refine ⟨fun w => if w = c then (1 : ℝ) else 0, hfin, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single c]
    · simp
    · intro w _ hw
      simp [hw]
    · intro hcon
      exact absurd (hfin.mem_toFinset.2 (Set.mem_union_right _ (Set.mem_singleton c))) hcon
  · intro w hw
    rw [Set.mem_singleton_iff.1 hw]
    simp
  · rw [Finset.sum_eq_single c]
    · simp
    · intro w _ hw
      simp [hw]
    · intro hcon
      exact absurd (hfin.mem_toFinset.2 (Set.mem_union_right _ (Set.mem_singleton c))) hcon


theorem list4_eq (ul : List V3) (h : ul.length = 4) :
    ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, ul.getD 3 0] := by
  cases ul with
  | nil => exact absurd h (by simp)
  | cons a t =>
    cases t with
    | nil => exact absurd h (by simp)
    | cons b t2 =>
      cases t2 with
      | nil => exact absurd h (by simp)
      | cons c t3 =>
        cases t3 with
        | nil => exact absurd h (by simp)
        | cons d t4 =>
          cases t4 with
          | nil => rfl
          | cons _ _ => exact absurd h (by simp)

/-- HOL `BARV3_TRUNC2` (leaf_cell.hl:3375-?). -/
theorem BARV3_TRUNC2 {V : Set V3} {ul : List V3} (hb : barV V 3 ul) :
    truncateSimplex 2 ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := by
  have h4 := hb.1
  rw [list4_eq ul h4]
  have hinit : initialSublist [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0]
      [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, ul.getD 3 0] := ⟨[ul.getD 3 0], rfl⟩
  exact ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST 2 _ _).2 ⟨hinit, by simp⟩).1

/-- HOL `EL_CC_UH` (leaf_cell.hl:1277-1313): the first three entries of
`cc_uh` agree with `ul`. -/
theorem EL_CC_UH {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    (ccUh V ul).getD 0 0 = ul.getD 0 0 ∧ (ccUh V ul).getD 1 0 = ul.getD 1 0 ∧
      (ccUh V ul).getD 2 0 = ul.getD 2 0 := by
  have hb := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  have h3 : ul.length = 3 := hl'.1.1
  have hbar : barV V 3 (ccUh V ul) := hb.1
  have htrunc : truncateSimplex 2 (ccUh V ul) = ul := hb.2.1
  rw [BARV3_TRUNC2 hbar] at htrunc
  injection htrunc.trans (list3_eq ul h3) with h1 ht1
  injection ht1 with h2 ht2
  injection ht2 with h3' _
  exact ⟨h1, h2, h3'⟩

/-- HOL `NUNRRDS_0` (leaf_cell.hl:1314-?): `cc_A0` meets `cc_cell` because the
third stem point lies in both. -/
theorem NUNRRDS_0 {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) :
    ccA0 ul ∩ ccCell V ul ≠ ∅ := by
  have hA := U2_IN_AFF_GT (V := V) (ul := ul) hp hs hl'
  have hC := U2_IN_CC_CELL (V := V) (ul := ul) hp hs hl'
  have hE := EL_CC_UH (V := V) (ul := ul) hp hs hl'
  have h3 : ul.length = 3 := hl'.1.1
  have hget : ul[0]! = ul.getD 0 0 ∧ ul[1]! = ul.getD 1 0 ∧ ul[2]! = ul.getD 2 0 := by
    cases ul with
    | nil => exact absurd h3 (by simp)
    | cons x t =>
      cases t with
      | nil => exact absurd h3 (by simp)
      | cons y t2 =>
        cases t2 with
        | nil => exact absurd h3 (by simp)
        | cons z t3 =>
          cases t3 with
          | nil => simp
          | cons _ _ => exact absurd h3 (by simp)
  obtain ⟨g0, g1, g2⟩ := hget
  have hmem : (ccUh V ul).getD 2 0 ∈ ccA0 ul := by
    unfold ccA0
    rw [g0, g1, g2, ← hE.1, ← hE.2.1, ← hE.2.2]
    exact hA
  have hmemC : (ccUh V ul).getD 2 0 ∈ ccA0 ul ∩ ccCell V ul := Set.mem_inter hmem hC
  intro hcon
  rw [hcon] at hmemC
  exact hmemC

/-- HOL `AFF_GE_MONO_TRANS_pa18` (leaf_cell.hl:1314-1390). -/
theorem AFF_GE_MONO_TRANS_pa18 {X Y S : Set V3} (h : S ⊆ X) :
    affGe (X \ S) (Y ∪ S) ⊆ affGe X Y := by
  intro v hv
  simp only [affGe, Affsign, Set.mem_setOf_eq] at hv
  obtain ⟨f, hfin, hvsum, hsgn, hone⟩ := hv
  set E : Set V3 := (X \ S) ∪ (Y ∪ S) with hE
  have hEsub : X ∪ Y ⊆ E := by
    intro w hw
    rcases (Set.mem_union w X Y).1 hw with hw' | hw'
    · by_cases hwS : w ∈ S
      · exact Set.mem_union_right _ (Set.mem_union_right Y hwS)
      · exact Set.mem_union_left _ ((Set.mem_sdiff w).2 ⟨hw', hwS⟩)
    · exact Set.mem_union_right _ (Set.mem_union_left _ hw')
  have hfinXY : (X ∪ Y).Finite := hfin.subset hEsub
  set g : V3 → ℝ := fun w => if w ∈ E then f w else 0 with hg
  have hgg : ∀ w ∈ E, g w = f w := by intro w hw; simp only [hg, if_pos hw]
  have hsub2 : hfin.toFinset ⊆ hfinXY.toFinset := by
    intro w hw
    refine hfinXY.mem_toFinset.2 ?_
    rcases (Set.mem_union w _ _).1 (hfin.mem_toFinset.1 hw) with hw' | hw'
    · exact Set.mem_union_left _ ((Set.mem_sdiff w).1 hw').1
    · rcases (Set.mem_union w Y S).1 hw' with hw'' | hw''
      · exact Set.mem_union_right X hw''
      · exact Set.mem_union_left Y (h hw'')
  have hsumE : ∑ w ∈ hfin.toFinset, g w • w = v := by
    rw [hvsum]
    exact Finset.sum_congr rfl fun w hw => by rw [hgg w (hfin.mem_toFinset.1 hw)]
  have h1 : ∑ w ∈ hfin.toFinset, g w • w = ∑ w ∈ hfinXY.toFinset, g w • w := by
    refine Finset.sum_subset hsub2 ?_
    intro w _ hw
    simp only [hg, if_neg (hfin.mem_toFinset.not.1 hw), zero_smul]
  have hsumV : v = ∑ w ∈ hfinXY.toFinset, g w • w := (h1.symm.trans hsumE).symm
  have hsgnY : ∀ w ∈ Y, 0 ≤ g w := by
    intro w hw
    have hwE : w ∈ E := Set.mem_union_right _ (Set.mem_union_left _ hw)
    rw [hgg w hwE]
    exact hsgn w (Set.mem_union_left _ hw)
  have honeE : ∑ w ∈ hfin.toFinset, g w = 1 := by
    rw [← hone]
    exact Finset.sum_congr rfl fun w hw => by rw [hgg w (hfin.mem_toFinset.1 hw)]
  have h2 : ∑ w ∈ hfin.toFinset, g w = ∑ w ∈ hfinXY.toFinset, g w := by
    refine Finset.sum_subset hsub2 ?_
    intro w _ hw
    simp only [hg, if_neg (hfin.mem_toFinset.not.1 hw)]
  have honeG : ∑ w ∈ hfinXY.toFinset, g w = 1 := h2.symm.trans honeE
  exact ⟨g, hfinXY, hsumV, hsgnY, honeG⟩

/-- HOL `LIST_OF_CC_UH` (leaf_cell.hl:2750-2764). -/
theorem LIST_OF_CC_UH {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) :
    ccUh V ul = [(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0, (ccUh V ul).getD 2 0,
      (ccUh V ul).getD 3 0] := by
  have hb := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  exact list4_eq _ hb.1.1

/-- HOL `SET_OF_LIST_CC_UH` (leaf_cell.hl:2765-2792). -/
theorem SET_OF_LIST_CC_UH {V : Set V3} {ul : List V3} (hs : saturated V)
    (hp : Packing V) (hl' : leaf V ul) :
    setOfList (ccUh V ul) = {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0,
      (ccUh V ul).getD 2 0, (ccUh V ul).getD 3 0} := by
  rw [LIST_OF_CC_UH hs hp hl']
  ext t
  simp [setOfList]
  all_goals tauto

/-- HOL `K4_CHI_MSB_EQVL` (leaf_cell.hl:1391-?): the fourth `cc_uh` point is
a positive-scaled image of `cc_pe1` under the row-`d` linearity of
`chi_msb` (via `XNHPWAB2` on the `cc_uh` list). -/
theorem K4_CHI_MSB_EQVL {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h4 : ccKe V ul = 4) :
    reEqvl (chiMsb ul ((ccUh V ul).getD 3 0)) (chiMsb ul (ccPe1 V ul)) := by
  have hbar := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  have hQ := Classical.choose_spec (Classical.choose_spec (cc_pe_exists V ul)) hp hs hl'
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl'
  have hhl4 : hl (ccUh V ul) < Real.sqrt 2 := by
    unfold ccKe at h4
    by_contra hcon
    rw [if_neg hcon] at h4
    norm_num at h4
  have hb : barV V 3 (ccUh V ul) := hbar.1
  have hom : omegaList V (ccUh V ul) = ccPe1 V ul := hbar.2.2
  have hmem : omegaList V (ccUh V ul) ∈ convexHull ℝ (setOfList (ccUh V ul)) :=
    XNHPWAB2 V (ccUh V ul) 3 hp hb hhl4
  rw [SET_OF_LIST_CC_UH hs hp hl', hom] at hmem
  rw [CONVEX_HULL_4] at hmem
  simp only [Set.mem_setOf_eq] at hmem
  obtain ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, hsum, hccPe⟩ := hmem
  have hul3 : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := list3_eq ul hl'.1.1
  have key : chiMsb ul (ccPe1 V ul) = t4 * chiMsb ul ((ccUh V ul).getD 3 0) := by
    have hstep : ∀ q : V3, chiMsb ul q
        = chiMsb [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] q := by
      intro q
      conv_lhs => rw [hul3]
    rw [hstep (ccPe1 V ul), hstep ((ccUh V ul).getD 3 0), ← e0, ← e1, ← e2, hccPe,
      chi_msb_additive_d _ _ _ _ _ _ _ _ hsum]
  have ht4ne : t4 ≠ 0 := by
    intro h0
    rw [h0] at key
    simp at key
    exact absurd key (ne_of_gt hQ.2.2)
  have ht4pos : 0 < t4 := lt_of_le_of_ne ht4 (Ne.symm ht4ne)
  refine ⟨t4⁻¹, inv_pos.2 ht4pos, ?_⟩
  rw [key]
  field_simp

/-- HOL `K4_CHI_MSB_POS` (leaf_cell.hl:1391-?): the fourth point has strictly
positive `chi_msb` because `cc_pe1` does (`cc_pe_exists`). -/
theorem K4_CHI_MSB_POS {V : Set V3} {ul : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h4 : ccKe V ul = 4) :
    0 < chiMsb ul ((ccUh V ul).getD 3 0) := by
  have hQ := Classical.choose_spec (Classical.choose_spec (cc_pe_exists V ul)) hp hs hl'
  obtain ⟨t, ht0, heq⟩ := K4_CHI_MSB_EQVL hp hs hl' h4
  rw [heq]
  exact mul_pos ht0 hQ.2.2

/-- HOL `MXI_BETWEEN` (leaf_cell.hl:1391-1421): `MXI_EXPLICIT` on the
`cc_uh` list reads off both the betweenness and the `sqrt 2` distance. -/
theorem MXI_BETWEEN {V : Set V3} {ul vl : List V3} (hp : Packing V)
    (hs : saturated V) (hl' : leaf V ul) (h3 : ccKe V ul = 3)
    (hv : ccUh V ul = vl) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      mxi V vl = (1 - t) • omegaListN V vl 2 + t • omegaListN V vl 3) ∧
      dist (vl.getD 0 0) (mxi V vl) = Real.sqrt 2 := by
  subst hv
  have hbar := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  have hb : barV V 3 (ccUh V ul) := hbar.1
  have hle : Real.sqrt 2 ≤ hl (ccUh V ul) := by
    unfold ccKe at h3
    by_contra hcon
    rw [if_pos (lt_of_not_ge hcon)] at h3
    norm_num at h3
  have hul3 : ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0] := list3_eq ul hl'.1.1
  obtain ⟨e0, e1, e2⟩ := EL_CC_UH hp hs hl'
  have h2 : hl (truncateSimplex 2 (ccUh V ul)) < Real.sqrt 2 := by
    rw [BARV3_TRUNC2 hb, e0, e1, e2, ← hul3]
    exact hl'.2
  obtain ⟨s, hseg, hdist, hmxi⟩ :=
    MXI_EXPLICIT V (ccUh V ul) _ _ _ _ hs hp hb (LIST_OF_CC_UH hs hp hl') h2 hle
  obtain ⟨u, w, hu, hw, hsum, hpt⟩ := hseg
  have hw' : 1 - w = u := by linarith [hsum]
  refine ⟨⟨w, hw, by linarith [hsum], ?_⟩, ?_⟩
  · rw [hw', ← hmxi, ← hpt]
  · rw [← hmxi, show (ccUh V ul).getD 0 0 = hdV (ccUh V ul) from by
      cases ccUh V ul <;> simp [hdV]]
    exact hdist

set_option maxHeartbeats 12000000 in
/-- HOL `affine_invert` (leaf_cell.hl:1422-1528). -/
theorem affine_invert {u : ℝ} {p q : V3} {s : Set V3} (hu : u ≠ 0)
    (haff : affineSpan ℝ s = s)
    (hm : (1 - u) • p + u • q ∈ s) (hp : p ∈ s) : q ∈ s := by
  have hr : (1 - u) • p + u • q ∈ (affineSpan ℝ s : Set V3) := by
    rw [haff]; exact hm
  have hps : p ∈ (affineSpan ℝ s : Set V3) := by
    rw [haff]; exact hp
  have hdir : (((1 - u) • p + u • q) -ᵥ p : V3) ∈ (affineSpan ℝ s).direction :=
    AffineSubspace.vsub_mem_direction hr hps
  have hscale : (q -ᵥ p : V3) = (u⁻¹ : ℝ) • (((1 - u) • p + u • q) -ᵥ p) := by
    rw [vsub_eq_sub, vsub_eq_sub, smul_sub, smul_add, smul_smul, smul_smul,
      show u⁻¹ * (1 - u) = u⁻¹ - 1 from by
        rw [mul_sub, mul_one, inv_mul_cancel₀ hu], sub_smul, one_smul,
      inv_mul_cancel₀ hu, one_smul]
    abel
  have hq : (q -ᵥ p : V3) ∈ (affineSpan ℝ s).direction := by
    rw [hscale]
    exact Submodule.smul_mem _ _ hdir
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hq hps
  rw [vsub_vadd] at hmem
  have hmem2 : q ∈ (affineSpan ℝ s : Set V3) := hmem
  rwa [haff] at hmem2


end

end Kepler.Text
