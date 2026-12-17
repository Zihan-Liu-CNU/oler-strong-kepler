/-
Cohesive submodule `Kepler.Text.Packing.PA21.ConvexBisector` (split from `PackingAuto21`).
-/
module

public import Kepler.Text.Packing.PA21.EulerGamma3
public import Kepler.Text.Packing.MarchalCells.BetaBump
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
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Packing.LeafCell.ChiMsbCell
public import Kepler.Text.Packing.LeafCell.WedgeSplit
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Packing.ConicCapVolume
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

/-! ## Dot-algebra bridges (V3 = WithLp 2 (Fin 3 → ℝ)) -/

theorem p21_smul_dot (t : ℝ) (a b : V3) : (t • a) ⬝ᵥ b = t * (a ⬝ᵥ b) :=
  smul_dotProduct t (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)

theorem p21_dot_smul (a b : V3) (t : ℝ) : a ⬝ᵥ (t • b) = t * (a ⬝ᵥ b) :=
  dotProduct_smul t (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)

theorem p21_dot_comm (a b : V3) : a ⬝ᵥ b = b ⬝ᵥ a :=
  dotProduct_comm (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)

/-- `‖w‖^2 = w ⬝ᵥ w` on `V3`. -/
theorem p21_norm_sq (w : V3) : ‖w‖ ^ 2 = w ⬝ᵥ w := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Coordinate expansion of the dot product on `V3`. -/
theorem p21_dot_apply (a b : V3) :
    a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [dotProduct, Fin.sum_univ_three]

theorem p21_apply_sub (v w : V3) (i : Fin 3) : (v - w) i = v i - w i := rfl

theorem p21_dotPi_sub_l (a b c : Fin 3 → ℝ) :
    dotProduct (a - b) c = dotProduct a c - dotProduct b c := sub_dotProduct a b c

theorem p21_dotPi_sub_r (a b c : Fin 3 → ℝ) :
    dotProduct a (b - c) = dotProduct a b - dotProduct a c := dotProduct_sub a b c

theorem p21_dotPi_comm (a b : Fin 3 → ℝ) :
    dotProduct a b = dotProduct b a := dotProduct_comm a b

/-- The two-argument subtraction split, in the mixed coercion form the
`\u2b1d\u1d65`-notation produces for `(x - y) \u2b1dᵥ (z - w)`. -/
private theorem p21_split_pushed (x y z w : V3) :
    (x - y) ⬝ᵥ (z - w) = (x - y) ⬝ᵥ z - (x - y) ⬝ᵥ w := by
  show dotProduct (WithLp.ofLp (x - y)) (WithLp.ofLp z - WithLp.ofLp w)
      = dotProduct (WithLp.ofLp (x - y)) (WithLp.ofLp z)
        - dotProduct (WithLp.ofLp (x - y)) (WithLp.ofLp w)
  rw [WithLp.ofLp_sub]
  exact p21_dotPi_sub_r _ _ _

private theorem p21_split_r_atom (x y z : V3) :
    x ⬝ᵥ (y - z) = x ⬝ᵥ y - x ⬝ᵥ z := by
  show dotProduct (WithLp.ofLp x) (WithLp.ofLp y - WithLp.ofLp z)
      = dotProduct (WithLp.ofLp x) (WithLp.ofLp y)
        - dotProduct (WithLp.ofLp x) (WithLp.ofLp z)
  exact p21_dotPi_sub_r _ _ _

private theorem p21_add_dot_whole (a b c : V3) : (a + b) ⬝ᵥ c = a ⬝ᵥ c + b ⬝ᵥ c :=
  add_dotProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

theorem p21_dot_add_whole (a b c : V3) : a ⬝ᵥ (b + c) = a ⬝ᵥ b + a ⬝ᵥ c :=
  dotProduct_add (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

theorem p21_dot_sub_whole (a b c : V3) : a ⬝ᵥ (b - c) = a ⬝ᵥ b - a ⬝ᵥ c :=
  dotProduct_sub (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

theorem p21_sub_dot_whole (a b c : V3) : (a - b) ⬝ᵥ c = a ⬝ᵥ c - b ⬝ᵥ c :=
  sub_dotProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

/-! ## TSKAJXY3.hl: the remaining cases (in source order) -/

private theorem p21_dot_add (a b c : V3) : a ⬝ᵥ (b + c) = a ⬝ᵥ b + a ⬝ᵥ c :=
  dotProduct_add (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

private theorem p21_add_dot (a b c : V3) : (a + b) ⬝ᵥ c = a ⬝ᵥ c + b ⬝ᵥ c :=
  add_dotProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) (c : Fin 3 → ℝ)

/-- `‖x - a‖^2 = x⬝x - 2 x⬝a + a⬝a`. -/
private theorem p21_sq_sub (x a : V3) : ‖x - a‖ ^ 2 = x ⬝ᵥ x - 2 * (x ⬝ᵥ a) + a ⬝ᵥ a := by
  rw [p21_norm_sq]
  simp only [p21_dot_apply, p21_apply_sub]
  ring

/-- The half-plane characterization of the (closed) bisector sector,
in the form used by BALL_DIFF_RCONE_GT_BISECTOR (HOL
`Leaf_cell.DIST_LE_HALF_PLANE`). -/
theorem p21_dist_le_half2 (x a b : V3) :
    dist x a ≤ dist x b ↔ (x - a) ⬝ᵥ (b - a) ≤ ‖b - a‖ ^ 2 / 2 := by
  have key : ‖x - b‖ ^ 2 - ‖x - a‖ ^ 2 =
      -2 * ((x - a) ⬝ᵥ (b - a)) + ‖b - a‖ ^ 2 := by
    have h1 : ‖x - b‖ ^ 2 = x ⬝ᵥ x - 2 * (x ⬝ᵥ b) + b ⬝ᵥ b := p21_sq_sub x b
    have h2 : ‖x - a‖ ^ 2 = x ⬝ᵥ x - 2 * (x ⬝ᵥ a) + a ⬝ᵥ a := p21_sq_sub x a
    have h3 : ‖b - a‖ ^ 2 = (b - a) ⬝ᵥ (b - a) := p21_norm_sq _
    have h4 : (b - a) ⬝ᵥ (b - a) =
        (b - a) 0 * (b - a) 0 + (b - a) 1 * (b - a) 1 + (b - a) 2 * (b - a) 2 :=
      p21_dot_apply _ _
    have h5 : (x - a) ⬝ᵥ (b - a) =
        (x - a) 0 * (b - a) 0 + (x - a) 1 * (b - a) 1 + (x - a) 2 * (b - a) 2 :=
      p21_dot_apply _ _
    have h6 : ∀ i : Fin 3, (b - a) i = b i - a i := p21_apply_sub b a
    have h7 : ∀ i : Fin 3, (x - a) i = x i - a i := p21_apply_sub x a
    rw [h1, h2, h3, h4, h5]
    simp only [p21_dot_apply, h6, h7]
    ring
  constructor
  · intro h
    rw [dist_eq_norm, dist_eq_norm] at h
    have hsq : ‖x - a‖ ^ 2 ≤ ‖x - b‖ ^ 2 := by
      nlinarith [h, norm_nonneg (x - a : V3), norm_nonneg (x - b : V3)]
    have hnn : 0 ≤ ‖b - a‖ ^ 2 := sq_nonneg _
    linarith
  · intro h
    rw [dist_eq_norm, dist_eq_norm]
    have hnn : 0 ≤ -2 * ((x - a) ⬝ᵥ (b - a)) + ‖b - a‖ ^ 2 := by linarith
    have hd : 0 ≤ ‖x - b‖ ^ 2 - ‖x - a‖ ^ 2 := by rw [key]; linarith
    have habs : ‖x - a‖ ≤ ‖x - b‖ := by
      by_contra hcon
      push_neg at hcon
      nlinarith [hd, hcon, norm_nonneg (x - a : V3), norm_nonneg (x - b : V3)]
    exact habs

/-- HOL `GAMMAX_NULLSET` (TSKAJXY3.hl:23). -/
theorem GAMMAX_NULLSET (V : Set V3) (f : ℝ → ℝ) (X : Set V3) (ul : List V3) (k : ℕ)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) (_hX : X = mcell k V ul)
    (hnull : nullSet X) : gammaX V X f = 0 := by
  have hVX : VX V X = ∅ := by rw [VX, if_pos hnull]
  have hEdge : edgeX V X = ∅ := by
    ext e
    simp only [edgeX, hVX]
    simp
  have hTS : totalSolid V X = 0 := by
    rw [totalSolid, hVX]
    simp [setSum]
  have hvol : volume.real X = 0 := by
    rw [Measure.real_def, hnull]
    simp
  rw [gammaX, hvol, hTS, hEdge]
  simp [setSum]

/-- HOL `GAMMAX_MCELL1` (TSKAJXY3.hl:48; proved 2026-09-29 wave A2: non-null
forces `sqrt 2 ≤ hl ul`, `EDGE_IMP_K2` kills the edge term, and
`HDTFNFZ_ALT`+`V_CELL1_SINGLE`+`HD_IN_MCELL` pin `VX V X = {EL 0 ul}` so the
total solid collapses to the single vertex term). -/
theorem GAMMAX_MCELL1 (V X : Set V3) (ul : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) (_hX : X = mcell1 V ul)
    (_hn : ¬nullSet X) :
    gammaX V X lmfun =
      volume.real X - (2 * mm1 / Real.pi) * sol (elV ul 0) X := by
  have hs : saturated V := _hs
  have hp : Packing V := _hp
  have hb : barV V 3 ul := _hb
  have hX : X = mcell1 V ul := _hX
  have hn : ¬nullSet X := _hn
  have hneX : X ≠ ∅ := fun he => hn (by rw [he]; exact measure_empty)
  -- non-nullness forces the `sqrt 2` branch of `mcell1`
  have hcond : Real.sqrt 2 ≤ hl ul := by
    by_contra hle
    refine hn ?_
    rw [hX]
    unfold mcell1
    rw [if_neg (by omega)]
    exact measure_empty
  -- no edges for a 1-cell
  have hedge : edgeX V X = ∅ := by
    rw [hX, BumpP4.MCELL1]
    exact BumpP4.EDGE_IMP_K2 V ul 1 hs hp hb (by omega)
  -- the vertex set is the singleton of the head
  have hvx : VX V X = {elV ul 0} := by
    refine Set.Subset.antisymm ?_ ?_
    · rw [BumpP4.HDTFNFZ_ALT V ul 1 X hs hp hb (by rw [hX, BumpP4.MCELL1]) hn, hX]
      refine Set.Subset.trans (BumpP4.V_CELL1_SINGLE V ul hs hp hb) ?_
      rw [show hdV ul = elV ul 0 from by
        cases ul with
        | nil => rfl
        | cons a t => rfl]
    · rw [BumpP4.HDTFNFZ_ALT V ul 1 X hs hp hb (by rw [hX, BumpP4.MCELL1]) hn]
      intro hz hmem0
      have hz0 : hz = elV ul 0 := Set.mem_singleton_iff.mp hmem0
      subst hz0
      refine Set.mem_inter ?_ ?_
      · have hnv := hb.2 ul
          (And.intro (⟨[], (List.append_nil ul).symm⟩ :
            ∃ yl : List V3, ul = ul ++ yl)
            (by rw [hb.1]; omega))
        have h0 : elV ul 0 ∈ setOfList ul := by
          cases ul with
          | nil => exact absurd _hb.1 (by simp)
          | cons a t => simp [setOfList, elV]
        exact hnv.2.1 h0
      · have hdin := HD_IN_MCELL V ul 1 X hp hs hb (by rw [hX, BumpP4.MCELL1]) hneX
          (by omega)
        rwa [show hdV ul = elV ul 0 from by
          cases ul with
          | nil => rfl
          | cons a t => rfl] at hdin
  -- the total solid collapses to the single vertex term
  have hTS : totalSolid V X = sol (elV ul 0) X := by
    rw [totalSolid, hvx, setSum]
    have hfin : ({elV ul 0} : Set V3).Finite := by simp
    rw [dif_pos hfin]
    have hts : hfin.toFinset = ({elV ul 0} : Finset V3) := by
      ext z
      simp
    rw [hts, Finset.sum_singleton]
  rw [gammaX, hedge, hTS]
  simp [setSum]

/-- The degenerate `mcell2` null lemma (the "u = v" backstop): if the edge
endpoints coincide, the cell sits in `u + span {mxi - u, omega3 - u}`, a
translate of a ≤2-dimensional subspace, hence null. -/
theorem p21_mcell2_uv_null (V : Set V3) (ul : List V3)
    (huv : elV ul 0 = elV ul 1) : nullSet (mcell2 V ul) := by
  by_cases hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
  · have hcent : hdV ul = elV ul 0 ∧ hdV ul.tail = elV ul 1 := by
      cases ul with
      | nil => exact ⟨rfl, rfl⟩
      | cons a t =>
        cases t with
        | nil => exact ⟨rfl, rfl⟩
        | cons b t => exact ⟨rfl, rfl⟩
    have hWne : (Submodule.span ℝ
        ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3)) ≠ ⊤ := by
      intro htop
      have h3 : Module.finrank ℝ
          (Submodule.span ℝ ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3)) = 3 := by
        rw [htop]; simp
      have hfr : Module.finrank ℝ
          (Submodule.span ℝ ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3)) ≤ 2 := by
        refine le_trans (finrank_span_le_card (R := ℝ) (M := V3)
          (s := ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3))) ?_
        have h4 : ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3).toFinset.card ≤ 2 := by
          have h5 := Set.ncard_insert_le (mxi V ul - elV ul 0)
            ({omegaListN V ul 3 - elV ul 0} : Set V3)
          have h6 : ({omegaListN V ul 3 - elV ul 0} : Set V3).ncard = 1 :=
            Set.ncard_singleton _
          have h7 : ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3).ncard
              = ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3).toFinset.card :=
            Set.ncard_eq_toFinset_card' _
          omega
        exact h4
      omega
    have hAffNe : ((AffineSubspace.mk' (elV ul 0)
          (Submodule.span ℝ ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3))
          : AffineSubspace ℝ V3)) ≠ ⊤ := by
      intro htop
      refine hWne ?_
      have h5 : ((AffineSubspace.mk' (elV ul 0)
          (Submodule.span ℝ ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3))
          : AffineSubspace ℝ V3)).direction
        = Submodule.span ℝ ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3) :=
        AffineSubspace.direction_mk' _ _
      rw [htop, AffineSubspace.direction_top] at h5
      exact h5.symm
    have hsub : mcell2 V ul ⊆
        ((AffineSubspace.mk' (elV ul 0)
            (Submodule.span ℝ ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3))
            : AffineSubspace ℝ V3) : Set V3) := by
      intro x hx
      rw [mcell2, if_pos hcond] at hx
      obtain ⟨_, hx2⟩ := hx
      simp only [affGe, Affsign, Set.mem_setOf_eq] at hx2
      obtain ⟨f, hfin, hxv, _, hsum⟩ := hx2
      have hmem : ∀ w ∈ hfin.toFinset, w = elV ul 0 ∨ w = mxi V ul ∨ w = omegaListN V ul 3 := by
        intro w hw
        have hw' : w ∈ (({hdV ul, hdV ul.tail} : Set V3) ∪ {mxi V ul, omegaListN V ul 3} : Set V3) := by
          simpa [Set.Finite.mem_toFinset] using hw
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
          hcent.1, hcent.2.trans huv.symm] at hw'
        tauto
      have hkey : x - elV ul 0 = ∑ w ∈ hfin.toFinset, f w • (w - elV ul 0) := by
        have h1 : ∑ w ∈ hfin.toFinset, f w • (w - elV ul 0)
            = (∑ w ∈ hfin.toFinset, f w • w)
              - (∑ w ∈ hfin.toFinset, f w) • elV ul 0 := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun w _ => by rw [smul_sub]
        rw [h1, hxv, hsum]
        simp
      have hin : x - elV ul 0 ∈ Submodule.span ℝ
          ({mxi V ul - elV ul 0, omegaListN V ul 3 - elV ul 0} : Set V3) := by
        rw [hkey]
        refine Submodule.sum_mem _ fun w hw => ?_
        rcases hmem w hw with rfl | rfl | rfl
        · rw [sub_self, smul_zero]
          exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert (mxi V ul - elV ul 0)
              ({omegaListN V ul 3 - elV ul 0} : Set V3)))
        · exact Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_singleton (omegaListN V ul 3 - elV ul 0))))
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
      exact hin
    refine measure_mono_null hsub (MeasureTheory.Measure.addHaar_affineSubspace volume _ hAffNe)
  · rw [mcell2, if_neg hcond]
    exact measure_empty

/-- HOL `MCELL2_VX_PROPS` (TSKAJXY3.hl:89; proved 2026-09-29 wave B1:
`HDTFNFZ_ALT` + `LEPJBDJ` (k = 2) + `SET_OF_LIST_TRUNCATE_1` for the vertex
set, the u = v null backstop for distinctness, and direct `edgeX` algebra). -/
theorem MCELL2_VX_PROPS (V X : Set V3) (ul : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) (_hX : X = mcell2 V ul)
    (_hn : ¬nullSet X) :
    VX V X = {elV ul 0, elV ul 1} ∧ elV ul 0 ≠ elV ul 1 ∧
      edgeX V X = {{elV ul 0, elV ul 1}} := by
  have hs : saturated V := _hs
  have hp : Packing V := _hp
  have hb : barV V 3 ul := _hb
  have hX : X = mcell2 V ul := _hX
  have hn : ¬nullSet X := _hn
  have huv : elV ul 0 ≠ elV ul 1 := fun heq =>
    hn (by rw [hX]; exact p21_mcell2_uv_null V ul heq)
  have hne : mcell2 V ul ≠ ∅ := fun he => hn (by
    rw [hX, he]; exact measure_empty)
  have hvx : VX V X = {elV ul 0, elV ul 1} := by
    rw [BumpP4.HDTFNFZ_ALT V ul 2 X hs hp hb hX hn, hX, BumpP4.MCELL2,
      LEPJBDJ V ul 2 hs hp hb (by norm_num) (by norm_num) hne,
      BumpP4.SET_OF_LIST_TRUNCATE_1 ul (by have := hb.1; omega)]
  have hmem : ∀ z : V3, z ∈ VX V X ↔ z = elV ul 0 ∨ z = elV ul 1 := by
    intro z
    rw [hvx]
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hedg : edgeX V X = {{elV ul 0, elV ul 1}} := by
    refine Set.Subset.antisymm ?_ ?_
    · intro e he
      simp only [edgeX, Set.mem_setOf_eq] at he
      obtain ⟨a, b, rfl, ha, hb', hab⟩ := he
      have ha' : a = elV ul 0 ∨ a = elV ul 1 := (hmem a).mp ha
      have hb'' : b = elV ul 0 ∨ b = elV ul 1 := (hmem b).mp hb'
      rcases ha' with rfl | rfl
      · rcases hb'' with rfl | rfl
        · exact absurd rfl hab
        · rfl
      · rcases hb'' with rfl | rfl
        · rw [Set.pair_comm]
          rfl
        · exact absurd rfl hab
    · intro e he
      simp only [Set.mem_singleton_iff] at he
      subst he
      exact ⟨elV ul 0, elV ul 1, rfl, (hmem _).mpr (Or.inl rfl),
        (hmem _).mpr (Or.inr rfl), huv⟩
  exact ⟨hvx, huv, hedg⟩

/-- HOL `GAMMAX_MCELL2` (TSKAJXY3.hl:138; proved 2026-09-30 wave B3:
`MCELL2_VX_PROPS` pins the two vertices and the single edge, `totalSolid`
collapses to the two vertex sols, and the edge sum is the epsilon-beta pair
evaluation closed by `DIHX_SYM`/`HL_2` on the swapped branch). -/
theorem GAMMAX_MCELL2 (V X : Set V3) (ul : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) (_hX : X = mcell2 V ul)
    (_hn : ¬nullSet X) :
    gammaX V X lmfun =
      volume.real X - (2 * mm1 / Real.pi) * (sol (elV ul 0) X + sol (elV ul 1) X) +
        (8 * mm2 / Real.pi) * lmfun (hl [elV ul 0, elV ul 1]) *
          dihX V X (elV ul 0, elV ul 1) := by
  have hs : saturated V := _hs
  have hp : Packing V := _hp
  have hb : barV V 3 ul := _hb
  have hX : X = mcell2 V ul := _hX
  have hn : ¬nullSet X := _hn
  obtain ⟨hvx, huv, hedg⟩ := MCELL2_VX_PROPS V X ul hs hp hb hX hn
  -- the total solid over the two-vertex set
  have hTS : totalSolid V X = sol (elV ul 0) X + sol (elV ul 1) X := by
    rw [totalSolid, hvx, setSum]
    have hfin : ({elV ul 0, elV ul 1} : Set V3).Finite := by simp
    rw [dif_pos hfin]
    have hts : hfin.toFinset = ({elV ul 0, elV ul 1} : Finset V3) := by
      ext z
      simp
    rw [hts, Finset.sum_insert
      (show elV ul 0 ∉ ({elV ul 1} : Finset V3) from
        fun hc => huv (Finset.mem_singleton.mp hc)),
      Finset.sum_singleton]
  -- the single-edge sum: the epsilon picks the pair up to swap; the swapped
  -- branch closes by DIHX_SYM (edge membership) and HL_2/dist_comm
  have hms : X ∈ mcellSet V := ⟨2, ul, by rw [hX]; exact BumpP4.MCELL2 V ul, hb⟩
  have hedg_in : ({elV ul 0, elV ul 1} : Set V3) ∈ edgeX V X := by rw [hedg]; simp
  have heps := Classical.epsilon_spec
    (p := fun r : V3 × V3 => ({elV ul 0, elV ul 1} : Set V3) = {r.1, r.2})
    (⟨(elV ul 0, elV ul 1), rfl⟩ : ∃ y, ({elV ul 0, elV ul 1} : Set V3) = {y.1, y.2})
  have hEdge : (setSum (edgeX V X) fun e =>
      if e ∈ edgeX V X then
        let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
        dihX V X (q.1, q.2) * lmfun (hl [q.1, q.2])
      else 0)
      = dihX V X (elV ul 0, elV ul 1) * lmfun (hl [elV ul 0, elV ul 1]) := by
    rw [setSum]
    have hfin : (edgeX V X : Set (Set V3)).Finite := by rw [hedg]; simp
    rw [dif_pos hfin]
    have hts : hfin.toFinset = {{elV ul 0, elV ul 1}} := by
      ext e
      simp [hedg]
    rw [hts]
    simp only [Finset.sum_singleton]
    split
    · next hmem =>
      rcases Set.pair_eq_pair_iff.mp heps with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
      · rw [← h1, ← h2, ← DIHX_SYM V X (elV ul 0) (elV ul 1) hp hs hms hedg_in,
          HL_2, HL_2, dist_comm]
    · next hnot => exact absurd hedg_in hnot
  rw [gammaX, hTS, hEdge]
  ring

/-- HOL `BALL_DIFF_RCONE_GT` (TSKAJXY3.hl:176; proved: pure inner-product
algebra on the definitions of `ball`/`rcone_gt`). -/
theorem BALL_DIFF_RCONE_GT (u0 u1 p : V3) (a r : ℝ)
    (hp : p ∈ Metric.ball u0 r \ rconeGt u0 u1 a) (ha : 0 ≤ a) :
    p ⬝ᵥ (u1 - u0) ≤ u0 ⬝ᵥ (u1 - u0) + r * a * dist u1 u0 := by
  obtain ⟨hball, hcone⟩ := hp
  have hd : dist p u0 < r := hball
  have hle : (p - u0) ⬝ᵥ (u1 - u0) ≤ dist p u0 * dist u1 u0 * a := by
    have hnot : ¬((p - u0) ⬝ᵥ (u1 - u0) > dist p u0 * dist u1 u0 * a) := by
      intro hgt
      exact hcone (by
        unfold rconeGt
        simpa [Set.mem_setOf_eq] using hgt)
    have := le_of_not_gt hnot
    simpa [rconeGt, Set.mem_setOf_eq] using this
  have hsplit : p ⬝ᵥ (u1 - u0) = (p - u0) ⬝ᵥ (u1 - u0) + u0 ⬝ᵥ (u1 - u0) := by
    show dotProduct (WithLp.ofLp p) (WithLp.ofLp u1 - WithLp.ofLp u0)
        = dotProduct (WithLp.ofLp (p - u0)) (WithLp.ofLp u1 - WithLp.ofLp u0)
          + dotProduct (WithLp.ofLp u0) (WithLp.ofLp u1 - WithLp.ofLp u0)
    rw [WithLp.ofLp_sub 2 p u0, p21_dotPi_sub_r, p21_dotPi_sub_l, p21_dotPi_sub_r]
    ring
  have hprod : dist p u0 * dist u1 u0 * a ≤ r * a * dist u1 u0 := by
    have h1 : dist p u0 * (dist u1 u0 * a) ≤ r * (dist u1 u0 * a) :=
      mul_le_mul_of_nonneg_right (le_of_lt hd) (mul_nonneg dist_nonneg ha)
    nlinarith [h1]
  rw [hsplit]
  linarith

/-- HOL `BALL_DIFF_RCONE_GT_BISECTOR` (TSKAJXY3.hl:201; proved from
BALL_DIFF_RCONE_GT + the half-plane form of the closed bisector). -/
theorem BALL_DIFF_RCONE_GT_BISECTOR (u0 u1 p : V3) (r h : ℝ)
    (hp : p ∈ Metric.ball u0 r \ rconeGt u0 u1 (h / r))
    (hdist : 2 * h = dist u1 u0) (hr : 0 < r) :
    dist p u0 ≤ dist p u1 := by
  have h0 : 0 ≤ dist u1 u0 := dist_nonneg
  have hh : 0 ≤ h := by linarith
  have hkey := BALL_DIFF_RCONE_GT u0 u1 p (h / r) r hp (by
    have : 0 ≤ h / r := div_nonneg hh (le_of_lt hr)
    linarith)
  have hmul : r * (h / r) * dist u1 u0 = 2 * h * h := by
    have hdiv : r * (h / r) = h := by field_simp
    rw [hdiv, hdist, mul_comm]
  have hsplit : (p - u0) ⬝ᵥ (u1 - u0) = p ⬝ᵥ (u1 - u0) - u0 ⬝ᵥ (u1 - u0) := by
    show dotProduct (WithLp.ofLp (p - u0)) (WithLp.ofLp u1 - WithLp.ofLp u0)
        = dotProduct (WithLp.ofLp p) (WithLp.ofLp u1 - WithLp.ofLp u0)
          - dotProduct (WithLp.ofLp u0) (WithLp.ofLp u1 - WithLp.ofLp u0)
    rw [WithLp.ofLp_sub 2 p u0, p21_dotPi_sub_l, p21_dotPi_sub_r]
  have hkey' : p ⬝ᵥ (u1 - u0) ≤ u0 ⬝ᵥ (u1 - u0) + 2 * h * h := by
    rw [hmul] at hkey
    linarith
  have hnorm : ‖u1 - u0‖ ^ 2 / 2 = 2 * h * h := by
    have hd2 : ‖u1 - u0‖ = 2 * h := by
      have hdn : ‖u1 - u0‖ = dist u1 u0 := dist_eq_norm u1 u0
      rw [hdn]
      exact hdist.symm
    rw [hd2]
    ring
  exact (p21_dist_le_half2 p u0 u1).2 (by linarith)

/-- HOL `MCELL1_EXPLICIT` (TSKAJXY3.hl:226; proved from the `mcell1`/`MCELL1`
definitions plus non-nullness forcing the `if`-condition). -/
theorem MCELL1_EXPLICIT (V X : Set V3) (ul : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) (hX : X = mcell1 V ul)
    (hn : ¬nullSet X) :
    X = (rogers V ul ∩ Metric.closedBall (hdV ul) (Real.sqrt 2)) \
      rconeGt (hdV ul) (hdV ul.tail) (hl (truncateSimplex 1 ul) / Real.sqrt 2) := by
  by_cases hcond : Real.sqrt 2 ≤ hl ul
  · rw [hX]
    unfold mcell1
    rw [if_pos hcond]
  · exfalso
    apply hn
    rw [hX]
    unfold mcell1
    rw [if_neg hcond]
    unfold nullSet
    simp

/-- HOL `NULLSET_MCELL1` (TSKAJXY3.hl:405; proved from MCELL1_EXPLICIT +
monotonicity of measure). -/
theorem NULLSET_MCELL1 (V : Set V3) (ul : List V3) (_hp : Packing V)
    (_hs : saturated V) (_hb : barV V 3 ul) (h1 : ¬nullSet (mcell1 V ul)) :
    ¬nullSet (rogers V ul) := by
  intro hnull
  apply h1
  have hsub : mcell1 V ul ⊆ rogers V ul := by
    rw [MCELL1_EXPLICIT V (mcell1 V ul) ul _hs _hp _hb rfl h1]
    intro x hx
    exact hx.1.1
  have hle : volume (mcell1 V ul) ≤ volume (rogers V ul) := measure_mono hsub
  rw [hnull] at hle
  exact le_antisymm hle (by simp)

/-- HOL `MCELL1_VOL_RESTRICT` (TSKAJXY3.hl:244; proved: the `sqrt 2`-sphere
sliver of `mcell1` is null, so the ball-restriction preserves volume). -/
theorem MCELL1_VOL_RESTRICT (V X : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell1 V ul)
    (hn : ¬nullSet X) :
    volume.real X = volume.real (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) := by
  have hmeas : MeasurableSet X := by
    rw [hX]; exact MEASURABLE_MCELL V ul 1 hs hp hb
  have hmeas2 : MeasurableSet (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) :=
    hmeas.inter Metric.isOpen_ball.measurableSet
  have hcent : hdV ul = elV ul 0 := by
    cases ul with
    | nil => rfl
    | cons a t => rfl
  have hsub : X \ (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) ⊆
      Metric.sphere (elV ul 0) (Real.sqrt 2) := by
    intro x hx
    have hxX : x ∈ X := hx.1
    have hxnb : x ∉ Metric.ball (elV ul 0) (Real.sqrt 2) := fun h => hx.2 ⟨hxX, h⟩
    rw [MCELL1_EXPLICIT V X ul hs hp hb hX hn] at hxX
    have hcb : x ∈ Metric.closedBall (hdV ul) (Real.sqrt 2) := hxX.1.2
    rw [hcent] at hcb
    rw [Metric.mem_ball] at hxnb
    rw [Metric.mem_closedBall] at hcb
    exact Metric.mem_sphere.2 (le_antisymm hcb (not_lt.mp hxnb))
  have hsphere : volume (Metric.sphere (elV ul 0) (Real.sqrt 2)) = 0 :=
    Measure.addHaar_sphere volume (elV ul 0) (Real.sqrt 2)
  have hvol0 : volume (X \ (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2))) = 0 :=
    measure_mono_null hsub hsphere
  have h1 : volume X ≤ volume (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) := by
    have hU : (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) ∪
        (X \ (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2))) = X := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_diff]
      tauto
    have hsplit : volume ((X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) ∪
        (X \ (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)))) ≤
        volume (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) +
        volume (X \ (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2))) :=
      measure_union_le _ _
    rw [hU, hvol0, add_zero] at hsplit
    exact hsplit
  have h2 : volume (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) ≤ volume X :=
    measure_mono Set.inter_subset_left
  have hEQ : volume X = volume (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) :=
    le_antisymm h1 h2
  rw [Measure.real_def, Measure.real_def, hEQ]

/-! ## Wave-A1 private kit: 4-point convex hull vs `affGe` (2026-09-29)

The HOL proofs of CONVEX_HULL_4_AFF_GE / CONVEX_HULL_SCALE go through the
explicit weight characterisations `Cfyxfty.AFF_GE_3_1` / `Planarity.AFF_GE_1_3`
plus the coefficient-uniqueness of a non-coplanar quadruple.  Ported here as
private kit (`p21_*`); copies of the PA12 vertex/convexity helpers, which are
private there. -/

/-- A finite set's `toFinset` is determined by its elements (copy of
PackingAuto12 `p12_finite_toFinset_eq`, private there). -/
private theorem p21_finite_toFinset_eq {S : Set V3} {hS : S.Finite} {T : Finset V3}
    (h : S = (T : Set V3)) : hS.toFinset = T :=
  Finset.coe_inj.1 (by rw [hS.coe_toFinset, h])

/-- A vertex of `s` lies in `affGe s t` (finite `s ∪ t`; copy of PA12
`p12_mem_affGe_vertex`). -/
private theorem p21_mem_affGe_vertex {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
    (hv : v ∈ s) : v ∈ affGe s t := by
  have hvF : v ∈ hfin.toFinset := by
    simpa [Set.Finite.mem_toFinset] using Set.mem_union_left _ hv
  refine ⟨fun p => if p = v then 1 else 0, hfin, ?_, ?_, ?_⟩
  · show v = ∑ p ∈ hfin.toFinset, (if p = v then (1:ℝ) else 0) • p
    have heq : ∀ p ∈ hfin.toFinset, p ≠ v → (if p = v then (1:ℝ) else 0) • p = 0 := by
      intro p _ hpv
      simp [hpv]
    rw [Finset.sum_eq_single v heq (fun h => absurd hvF h)]
    simp
  · intro p hp
    by_cases hpv : p = v <;> simp [hpv]
  · show (∑ p ∈ hfin.toFinset, (if p = v then (1:ℝ) else 0)) = 1
    have heq : ∀ p ∈ hfin.toFinset, p ≠ v → (if p = v then (1:ℝ) else 0) = 0 := by
      intro p _ hpv
      simp [hpv]
    rw [Finset.sum_eq_single v heq (fun h => absurd hvF h)]
    simp

/-- A vertex of `t` lies in `affGe s t` (finite `s ∪ t`; copy of PA12
`p12_mem_affGe_vertex_t`). -/
private theorem p21_mem_affGe_vertex_t {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
    (hv : v ∈ t) : v ∈ affGe s t := by
  have hvF : v ∈ hfin.toFinset := by
    simpa [Set.Finite.mem_toFinset] using Set.mem_union_right _ hv
  refine ⟨fun p => if p = v then 1 else 0, hfin, ?_, ?_, ?_⟩
  · show v = ∑ p ∈ hfin.toFinset, (if p = v then (1:ℝ) else 0) • p
    have heq : ∀ p ∈ hfin.toFinset, p ≠ v → (if p = v then (1:ℝ) else 0) • p = 0 := by
      intro p _ hpv
      simp [hpv]
    rw [Finset.sum_eq_single v heq (fun h => absurd hvF h)]
    simp
  · intro p hp
    by_cases hpv : p = v <;> simp [hpv]
  · show (∑ p ∈ hfin.toFinset, (if p = v then (1:ℝ) else 0)) = 1
    have heq : ∀ p ∈ hfin.toFinset, p ≠ v → (if p = v then (1:ℝ) else 0) = 0 := by
      intro p _ hpv
      simp [hpv]
    rw [Finset.sum_eq_single v heq (fun h => absurd hvF h)]
    simp

/-- `affGe s t` is convex for finite `s ∪ t` (copy of PA12
`p12_convex_affGe`). -/
private theorem p21_convex_affGe {s t : Set V3} (hfin : (s ∪ t).Finite) :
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

/-- A set that collapses to three points is coplanar (it sits in the
affine span of those three). -/
private theorem p21_coplanar_of_pair_eq (S : Set V3) {x y p q : V3} (hxy : x = y)
    (hS : S ⊆ ({x, y, p, q} : Set V3)) : Coplanar S := by
  subst hxy
  refine ⟨x, p, q, fun z hz => ?_⟩
  rcases hS hz with he | he | he | he <;> rw [he] <;>
    exact SetLike.mem_coe.2 (mem_affineSpan ℝ (by simp))

/-- A non-coplanar quadruple is pairwise distinct. -/
private theorem p21_ne_of_notCoplanar {w0 w1 w2 w3 : V3}
    (hcp : ¬Coplanar ({w0, w1, w2, w3} : Set V3)) :
    w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 := by
  refine ⟨fun h => hcp (p21_coplanar_of_pair_eq _ h (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)),
    fun h => hcp (p21_coplanar_of_pair_eq _ h (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)),
    fun h => hcp (p21_coplanar_of_pair_eq _ h (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)),
    fun h => hcp (p21_coplanar_of_pair_eq _ h (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)),
    fun h => hcp (p21_coplanar_of_pair_eq _ h (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)),
    fun h => hcp (p21_coplanar_of_pair_eq _ h (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto))⟩

/-- An affine combination with weights summing to 1 of three points lies in
their affine span (via the `vectorSpan` characterisation
`mem_affineSpan_iff_exists`). -/
theorem p21_mem_affineSpan_of_sum {p0 p1 p2 x : V3} {c0 c1 c2 : ℝ}
    (hsum : c0 + c1 + c2 = 1) (hx : x = c0 • p0 + c1 • p1 + c2 • p2) :
    x ∈ (affineSpan ℝ ({p0, p1, p2} : Set V3) : Set V3) := by
  refine (mem_affineSpan_iff_exists (k := ℝ)).mpr
    ⟨p2, Set.mem_insert_of_mem p0 (Set.mem_insert_of_mem p1 (Set.mem_singleton p2)),
      x - p2, ?_, by simp⟩
  rw [vectorSpan_def]
  have hexp : x - p2 = c0 • (p0 - p2) + c1 • (p1 - p2) := by
    rw [hx]
    have h1 : (c0 + c1 + c2) • p2 = p2 := by rw [hsum]; simp
    calc (c0 • p0 + c1 • p1 + c2 • p2) - p2
        = (c0 • p0 + c1 • p1 + c2 • p2) - (c0 + c1 + c2) • p2 := by rw [h1]
      _ = c0 • (p0 - p2) + c1 • (p1 - p2) := by module
  rw [hexp]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨p0, Set.mem_insert p0 {p1, p2}, p2,
        Set.mem_insert_of_mem p0 (Set.mem_insert_of_mem p1 (Set.mem_singleton p2)), rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨p1, Set.mem_insert_of_mem p0 (Set.mem_insert p1 {p2}), p2,
        Set.mem_insert_of_mem p0 (Set.mem_insert_of_mem p1 (Set.mem_singleton p2)), rfl⟩)

/-- Coefficient uniqueness for a non-coplanar quadruple: two affine
representations with weights summing to 1 coincide. -/
private theorem p21_coeff_unique {w0 w1 w2 w3 : V3}
    (hcp : ¬Coplanar ({w0, w1, w2, w3} : Set V3)) {t0 t1 t2 t3 s0 s1 s2 s3 : ℝ}
    (htsum : t0 + t1 + t2 + t3 = 1) (hssum : s0 + s1 + s2 + s3 = 1)
    (hy : t0 • w0 + t1 • w1 + t2 • w2 + t3 • w3 = s0 • w0 + s1 • w1 + s2 • w2 + s3 • w3) :
    t0 = s0 ∧ t1 = s1 ∧ t2 = s2 ∧ t3 = s3 := by
  have hsum : t0 - s0 + (t1 - s1) + (t2 - s2) + (t3 - s3) = 0 := by linarith
  have hvec : (t0 - s0) • w0 + (t1 - s1) • w1 + (t2 - s2) • w2 + (t3 - s3) • w3 = 0 := by
    have hsub : (t0 • w0 + t1 • w1 + t2 • w2 + t3 • w3)
        - (s0 • w0 + s1 • w1 + s2 • w2 + s3 • w3) = 0 := by
      rw [sub_eq_zero]
      exact hy
    calc (t0 - s0) • w0 + (t1 - s1) • w1 + (t2 - s2) • w2 + (t3 - s3) • w3
        = (t0 • w0 + t1 • w1 + t2 • w2 + t3 • w3)
          - (s0 • w0 + s1 • w1 + s2 • w2 + s3 • w3) := by module
      _ = 0 := hsub
  -- the key: a nonzero coefficient puts the corresponding point in the span
  -- of the other three, which makes any superset coplanar
  have key : ∀ (S : Set V3) (e a b c : V3) (de da db dc : ℝ), de ≠ 0 →
      da + db + dc + de = 0 → da • a + db • b + dc • c + de • e = 0 →
      S ⊆ ({e, a, b, c} : Set V3) → Coplanar S := by
    intro S e a b c de da db dc hde hsum hvec hS
    refine ⟨a, b, c, fun z hz => ?_⟩
    have hzin : z = e ∨ z = a ∨ z = b ∨ z = c := by
      have := hS hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      tauto
    have hcop : e ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := by
      refine p21_mem_affineSpan_of_sum (c0 := -da / de) (c1 := -db / de)
        (c2 := -dc / de) ?_ ?_
      · show (-da / de) + (-db / de) + (-dc / de) = 1
        field_simp
        linarith
      · show e = (-da / de) • a + (-db / de) • b + (-dc / de) • c
        have h1 : (da • a + db • b + dc • c) + de • e = 0 := hvec
        have hscal : de • e = (-da) • a + (-db) • b + (-dc) • c := by
          have h2 : de • e + (da • a + db • b + dc • c) = 0 := by
            rw [add_comm]
            exact h1
          first
            | linear_combination (norm := module) h2
            | linear_combination (norm := module) -h2
        calc e = (de⁻¹) • (de • e) := by
              rw [smul_smul, inv_mul_cancel₀ hde, one_smul]
          _ = (de⁻¹) • ((-da) • a + (-db) • b + (-dc) • c) := by rw [hscal]
          _ = (-da / de) • a + (-db / de) • b + (-dc / de) • c := by module
    rcases hzin with he | he | he | he
    · rw [he]
      exact hcop
    · rw [he]
      exact SetLike.mem_coe.2 (mem_affineSpan ℝ (by simp))
    · rw [he]
      exact SetLike.mem_coe.2 (mem_affineSpan ℝ (by simp))
    · rw [he]
      exact SetLike.mem_coe.2 (mem_affineSpan ℝ (by simp))
  have hsub4 : ({w0, w1, w2, w3} : Set V3) ⊆ ({w3, w0, w1, w2} : Set V3) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    tauto
  have hsub2 : ({w0, w1, w2, w3} : Set V3) ⊆ ({w2, w0, w1, w3} : Set V3) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    tauto
  have hsub1 : ({w0, w1, w2, w3} : Set V3) ⊆ ({w1, w0, w2, w3} : Set V3) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    tauto
  rcases eq_or_ne (t0 - s0) 0 with h0 | h0
  · rcases eq_or_ne (t1 - s1) 0 with h1 | h1
    · rcases eq_or_ne (t2 - s2) 0 with h2 | h2
      · rcases eq_or_ne (t3 - s3) 0 with h3 | h3
        · exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2, sub_eq_zero.mp h3⟩
        · exact absurd (key ({w0, w1, w2, w3} : Set V3) w3 w0 w1 w2 (t3 - s3) (t0 - s0)
            (t1 - s1) (t2 - s2) h3 (by linarith) hvec hsub4) hcp
      · exact absurd (key ({w0, w1, w2, w3} : Set V3) w2 w0 w1 w3 (t2 - s2) (t0 - s0)
          (t1 - s1) (t3 - s3) h2 (by linarith)
          (by first
            | linear_combination (norm := module) hvec
            | linear_combination (norm := module) -hvec) hsub2) hcp
    · exact absurd (key ({w0, w1, w2, w3} : Set V3) w1 w0 w2 w3 (t1 - s1) (t0 - s0)
        (t2 - s2) (t3 - s3) h1 (by linarith)
        (by first
          | linear_combination (norm := module) hvec
          | linear_combination (norm := module) -hvec) hsub1) hcp
  · exact absurd (key ({w0, w1, w2, w3} : Set V3) w0 w1 w2 w3 (t0 - s0) (t1 - s1)
      (t2 - s2) (t3 - s3) h0 (by linarith)
      (by first
        | linear_combination (norm := module) hvec
        | linear_combination (norm := module) -hvec) (Subset.refl _)) hcp

/-- Explicit weight characterisation of `affGe {p} {q1, q2, q3}` for a
pairwise-distinct quadruple (the 4-distinct branch of HOL `AFF_GE_1_3`,
Cfyxfty.hl). -/
private theorem p21_affGe_1_3_char {p q1 q2 q3 : V3}
    (hd : p ≠ q1 ∧ p ≠ q2 ∧ p ≠ q3 ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3) (y : V3) :
    y ∈ affGe ({p} : Set V3) ({q1, q2, q3} : Set V3) ↔
      ∃ t0 t1 t2 t3 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧
        t0 + t1 + t2 + t3 = 1 ∧ y = t0 • p + t1 • q1 + t2 • q2 + t3 • q3 := by
  have hfin : ((({p} : Set V3) ∪ {q1, q2, q3}) : Set V3).Finite := by simp
  have hF : hfin.toFinset = insert p (insert q1 (insert q2 {q3})) := by
    refine p21_finite_toFinset_eq ?_
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    all_goals tauto
  have hp' : p ∉ (insert q1 (insert q2 {q3}) : Finset V3) := by
    simp [hd.1, hd.2.1, hd.2.2.1]
  have hq' : q1 ∉ (insert q2 {q3} : Finset V3) := by
    simp [hd.2.2.2.1, hd.2.2.2.2.1]
  have hr' : q2 ∉ ({q3} : Finset V3) := by simp [hd.2.2.2.2.2]
  constructor
  · rintro ⟨f, _, hy, hpos, hsum⟩
    have hy' : y = f p • p + f q1 • q1 + f q2 • q2 + f q3 • q3 := by
      have h2 := hy
      rw [hF, Finset.sum_insert hp', Finset.sum_insert hq', Finset.sum_insert hr',
        Finset.sum_singleton] at h2
      have h3 : f p • p + (f q1 • q1 + (f q2 • q2 + f q3 • q3))
          = f p • p + f q1 • q1 + f q2 • q2 + f q3 • q3 := by module
      rw [← h3]
      exact h2
    have hsum' : f p + f q1 + f q2 + f q3 = 1 := by
      have h2 := hsum
      rw [hF, Finset.sum_insert hp', Finset.sum_insert hq', Finset.sum_insert hr',
        Finset.sum_singleton] at h2
      linarith
    refine ⟨f p, f q1, f q2, f q3,
      hpos q1 (by simp), hpos q2 (by simp), hpos q3 (by simp), hsum', hy'⟩
  · rintro ⟨t0, t1, t2, t3, ht1, ht2, ht3, htsum, hty⟩
    refine ⟨fun w => if w = p then t0 else if w = q1 then t1 else if w = q2 then t2 else t3,
      hfin, ?_, ?_, ?_⟩
    · rw [hF, Finset.sum_insert hp', Finset.sum_insert hq', Finset.sum_insert hr',
        Finset.sum_singleton]
      simp [Ne.symm hd.1, Ne.symm hd.2.1, Ne.symm hd.2.2.1, Ne.symm hd.2.2.2.1,
        Ne.symm hd.2.2.2.2.1, Ne.symm hd.2.2.2.2.2]
      rw [hty]
      module
    · intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · simp [hd.1, Ne.symm hd.1, ht1]
      · simp [hd.2.1, Ne.symm hd.2.1, hd.2.2.2.1, Ne.symm hd.2.2.2.1, ht2]
      · simp [hd.2.2.1, Ne.symm hd.2.2.1, hd.2.2.2.2.1, Ne.symm hd.2.2.2.2.1,
          hd.2.2.2.2.2, Ne.symm hd.2.2.2.2.2, ht3]
    · rw [hF, Finset.sum_insert hp', Finset.sum_insert hq', Finset.sum_insert hr',
        Finset.sum_singleton]
      simp [Ne.symm hd.1, Ne.symm hd.2.1, Ne.symm hd.2.2.1, Ne.symm hd.2.2.2.1,
        Ne.symm hd.2.2.2.2.1, Ne.symm hd.2.2.2.2.2]
      linarith

/-- Explicit weight characterisation of `affGe {q1, q2, q3} {p}` for a
pairwise-distinct quadruple (the 4-distinct branch of HOL `AFF_GE_3_1`,
Cfyxfty.hl). -/
private theorem p21_affGe_3_1_char {p q1 q2 q3 : V3}
    (hd : p ≠ q1 ∧ p ≠ q2 ∧ p ≠ q3 ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3) (y : V3) :
    y ∈ affGe ({q1, q2, q3} : Set V3) ({p} : Set V3) ↔
      ∃ s0 s1 s2 s3 : ℝ, 0 ≤ s0 ∧ s0 + s1 + s2 + s3 = 1 ∧
        y = s0 • p + s1 • q1 + s2 • q2 + s3 • q3 := by
  have hfin : ((({q1, q2, q3} : Set V3) ∪ {p}) : Set V3).Finite := by simp
  have hF : hfin.toFinset = insert q1 (insert q2 (insert q3 {p})) := by
    refine p21_finite_toFinset_eq ?_
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    all_goals tauto
  have hq1' : q1 ∉ (insert q2 (insert q3 {p}) : Finset V3) := by
    simp [hd.1, Ne.symm hd.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]
  have hq2' : q2 ∉ (insert q3 {p} : Finset V3) := by
    simp [hd.2.1, Ne.symm hd.2.1, hd.2.2.2.2.2, Ne.symm hd.2.2.2.1]
  have hq3' : q3 ∉ ({p} : Finset V3) := by simp [hd.2.2.1, Ne.symm hd.2.2.1]
  constructor
  · rintro ⟨f, _, hy, hpos, hsum⟩
    have hy' : y = f p • p + f q1 • q1 + f q2 • q2 + f q3 • q3 := by
      have h2 := hy
      rw [hF, Finset.sum_insert hq1', Finset.sum_insert hq2', Finset.sum_insert hq3',
        Finset.sum_singleton] at h2
      have h3 : f q1 • q1 + (f q2 • q2 + (f q3 • q3 + f p • p))
          = f p • p + f q1 • q1 + f q2 • q2 + f q3 • q3 := by module
      rw [← h3]
      exact h2
    have hsum' : f p + f q1 + f q2 + f q3 = 1 := by
      have h2 := hsum
      rw [hF, Finset.sum_insert hq1', Finset.sum_insert hq2', Finset.sum_insert hq3',
        Finset.sum_singleton] at h2
      linarith
    exact ⟨f p, f q1, f q2, f q3, hpos p (Set.mem_singleton p), hsum', hy'⟩
  · rintro ⟨s0, s1, s2, s3, hs0, hssum, hsy⟩
    refine ⟨fun w => if w = p then s0 else if w = q1 then s1 else if w = q2 then s2 else s3,
      hfin, ?_, ?_, ?_⟩
    · rw [hF, Finset.sum_insert hq1', Finset.sum_insert hq2', Finset.sum_insert hq3',
        Finset.sum_singleton]
      simp [Ne.symm hd.1, Ne.symm hd.2.1, Ne.symm hd.2.2.1, Ne.symm hd.2.2.2.1,
        Ne.symm hd.2.2.2.2.1, Ne.symm hd.2.2.2.2.2]
      rw [hsy]
      module
    · intro w hw
      simp only [Set.mem_singleton_iff] at hw
      subst hw
      simp [hd.1, hd.2.1, hd.2.2.1, hs0]
    · rw [hF, Finset.sum_insert hq1', Finset.sum_insert hq2', Finset.sum_insert hq3',
        Finset.sum_singleton]
      simp [Ne.symm hd.1, Ne.symm hd.2.1, Ne.symm hd.2.2.1, Ne.symm hd.2.2.2.1,
        Ne.symm hd.2.2.2.2.1, Ne.symm hd.2.2.2.2.2]
      linarith

/-- Membership in the hull of four points from nonnegative weights summing
to 1 (via `mem_convexHull_of_exists_fintype` at `ι = Fin 4`). -/
private theorem p21_mem_hull4 {w0 w1 w2 w3 y : V3} {c0 c1 c2 c3 : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hcsum : c0 + c1 + c2 + c3 = 1)
    (hy : y = c0 • w0 + c1 • w1 + c2 • w2 + c3 • w3) :
    y ∈ convexHull ℝ ({w0, w1, w2, w3} : Set V3) := by
  refine mem_convexHull_of_exists_fintype ![c0, c1, c2, c3] ![w0, w1, w2, w3] ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [hc0, hc1, hc2, hc3]
  · rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    exact hcsum
  · intro i
    fin_cases i <;> simp
  · rw [Fin.sum_univ_four, hy]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    simp

/-- HOL `CONVEX_HULL_4_AFF_GE` (TSKAJXY3.hl:336; proved 2026-09-29 wave A1:
both containments from the explicit weight characterisations of the two
`affGe`s, the coefficient uniqueness closing the reverse one). -/
theorem CONVEX_HULL_4_AFF_GE (w0 w1 w2 w3 : V3) (hcp : ¬Coplanar ({w0, w1, w2, w3} : Set V3)) :
    convexHull ℝ ({w0, w1, w2, w3} : Set V3) =
      affGe ({w0} : Set V3) {w1, w2, w3} ∩
        affGe ({w1, w2, w3} : Set V3) ({w0} : Set V3) := by
  have hd := p21_ne_of_notCoplanar hcp
  have hfin1 : ((({w0} : Set V3) ∪ {w1, w2, w3}) : Set V3).Finite := by simp
  have hfin2 : ((({w1, w2, w3} : Set V3) ∪ {w0}) : Set V3).Finite := by simp
  have hconv : Convex ℝ (affGe ({w0} : Set V3) {w1, w2, w3} ∩
      affGe ({w1, w2, w3} : Set V3) ({w0} : Set V3)) :=
    (p21_convex_affGe hfin1).inter (p21_convex_affGe hfin2)
  have hsub : ({w0, w1, w2, w3} : Set V3) ⊆ affGe ({w0} : Set V3) {w1, w2, w3} ∩
      affGe ({w1, w2, w3} : Set V3) ({w0} : Set V3) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with he | he | he | he
    · rw [he]
      exact ⟨p21_mem_affGe_vertex hfin1 (Set.mem_singleton w0),
        p21_mem_affGe_vertex_t hfin2 (Set.mem_singleton w0)⟩
    · rw [he]
      exact ⟨p21_mem_affGe_vertex_t hfin1 (Set.mem_insert w1 {w2, w3}),
        p21_mem_affGe_vertex hfin2 (Set.mem_insert w1 {w2, w3})⟩
    · rw [he]
      exact ⟨p21_mem_affGe_vertex_t hfin1 (Set.mem_insert_of_mem _ (Set.mem_insert w2 {w3})),
        p21_mem_affGe_vertex hfin2 (Set.mem_insert_of_mem _ (Set.mem_insert w2 {w3}))⟩
    · rw [he]
      exact ⟨p21_mem_affGe_vertex_t hfin1
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton w3))),
        p21_mem_affGe_vertex hfin2
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton w3)))⟩
  refine Set.Subset.antisymm (convexHull_min hsub hconv) ?_
  intro y hy
  obtain ⟨t0, t1, t2, t3, ht1, ht2, ht3, htsum, hty⟩ :=
    (p21_affGe_1_3_char hd y).mp hy.1
  obtain ⟨s0, s1, s2, s3, hs0, hssum, hsy⟩ :=
    (p21_affGe_3_1_char hd y).mp hy.2
  have heq : t0 • w0 + t1 • w1 + t2 • w2 + t3 • w3 = s0 • w0 + s1 • w1 + s2 • w2 + s3 • w3 :=
    hty.symm.trans hsy
  obtain ⟨rfl, rfl, rfl, rfl⟩ := p21_coeff_unique hcp htsum hssum heq
  exact p21_mem_hull4 hs0 ht1 ht2 ht3 htsum hty

/-- HOL `CONVEX_HULL_SCALE` (TSKAJXY3.hl:363; proved 2026-09-29 wave A1:
coefficient comparison against the `affGe {w1,w2,w3} {w0}` witness via the
non-coplanar coefficient uniqueness). -/
theorem CONVEX_HULL_SCALE (w0 w1 w2 w3 w : V3) (t : ℝ)
    (hcp : ¬Coplanar ({w0, w1, w2, w3} : Set V3)) (hw : w ∈ convexHull ℝ ({w0, w1, w2, w3} : Set V3))
    (ht : 0 ≤ t)
    (hmem : w0 + t • (w - w0) ∈ affGe ({w1, w2, w3} : Set V3) ({w0} : Set V3)) :
    w0 + t • (w - w0) ∈ convexHull ℝ ({w0, w1, w2, w3} : Set V3) := by
  have hd := p21_ne_of_notCoplanar hcp
  rw [CONVEX_HULL_4_AFF_GE w0 w1 w2 w3 hcp] at hw
  obtain ⟨u0, u1, u2, u3, hu1, hu2, hu3, husum, huw⟩ :=
    (p21_affGe_1_3_char hd w).mp hw.1
  obtain ⟨s0, s1, s2, s3, hs0, hssum, hsy⟩ :=
    (p21_affGe_3_1_char hd (w0 + t • (w - w0))).mp hmem
  have hc0 : 1 - t + t * u0 + t * u1 + t * u2 + t * u3 = 1 := by
    have hkey : 1 - t + t * u0 + t * u1 + t * u2 + t * u3
        = 1 + t * (u0 + u1 + u2 + u3 - 1) := by ring
    rw [hkey, husum]
    ring
  have hvec : w0 + t • (w - w0)
      = (1 - t + t * u0) • w0 + (t * u1) • w1 + (t * u2) • w2 + (t * u3) • w3 := by
    rw [huw]
    module
  have hEq : (1 - t + t * u0) • w0 + (t * u1) • w1 + (t * u2) • w2 + (t * u3) • w3
      = s0 • w0 + s1 • w1 + s2 • w2 + s3 • w3 := by
    rw [← hvec, ← hsy]
  obtain ⟨hc0eq, hc1eq, hc2eq, hc3eq⟩ := p21_coeff_unique hcp hc0 hssum hEq
  refine p21_mem_hull4 ?_ ?_ ?_ ?_ hc0 hvec
  · linarith
  · exact mul_nonneg ht hu1
  · exact mul_nonneg ht hu2
  · exact mul_nonneg ht hu3

/-- HOL `IMAGE_4_EXPLICIT` (TSKAJXY3.hl:394). -/
theorem IMAGE_4_EXPLICIT {B : Type*} (f : ℕ → B) :
    {f i | i ≤ 3} = {f 0, f 1, f 2, f 3} := by
  ext y
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, by norm_num, rfl⟩

/-- HOL `NULLSET_MCELL1` applied form `NOT_COPLANAR_OMEGA_LIST_N`
(TSKAJXY3.hl:422; proved 2026-09-29 wave A1: the Rogers simplex is the hull
of the four omega points, a coplanar hull dies inside the null span of a
three-point affine hull, and `mcell1 ⊆ rogers`). -/
theorem NOT_COPLANAR_OMEGA_LIST_N (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (h1 : ¬nullSet (mcell1 V ul)) :
    ¬Coplanar {omegaListN V ul i | i ≤ 3} := by
  intro hcp
  obtain ⟨p, q, r, hsub⟩ := hcp
  have hlen : ul.length = 4 := hb.1
  have himg : ∀ j : ℕ, j < ul.length →
      omegaListN V ul j ∈ {omegaListN V ul i | i ≤ 3} := by
    intro j hj
    exact ⟨j, by omega, rfl⟩
  have hspan : rogers V ul ⊆ (affineSpan ℝ ({p, q, r} : Set V3) : Set V3) := by
    have hstep1 : rogers V ul ⊆
        (affineSpan ℝ (omegaListN V ul '' {j : ℕ | j < ul.length}) : Set V3) := by
      rw [rogers]
      exact convexHull_subset_affineSpan _
    have hstep2 : affineSpan ℝ (omegaListN V ul '' {j : ℕ | j < ul.length})
        ≤ affineSpan ℝ ({p, q, r} : Set V3) := by
      refine affineSpan_le.2 ?_
      rintro x ⟨j, hj, rfl⟩
      simp only [Set.mem_image, Set.mem_setOf_eq] at hj
      exact hsub (himg j hj)
    intro x hx
    exact SetLike.mem_coe.2 (hstep2 (hstep1 hx))
  have hsub1 : mcell1 V ul ⊆ rogers V ul := by
    rw [mcell1]
    by_cases hcond : Real.sqrt 2 ≤ hl ul
    · rw [if_pos hcond]
      exact Set.diff_subset.trans Set.inter_subset_left
    · rw [if_neg hcond]
      exact Set.empty_subset _
  have hne : (affineSpan ℝ ({p, q, r} : Set V3) : AffineSubspace ℝ V3) ≠ ⊤ := by
    have hle2 : Module.finrank ℝ (vectorSpan ℝ ({p, q, r} : Set V3)) ≤ 2 := by
      have hvs : vectorSpan ℝ ({p, q, r} : Set V3)
          ≤ Submodule.span ℝ ({q - p, r - p} : Set V3) := by
        rw [vectorSpan_eq_span_vsub_set_left (k := ℝ)
          (Set.mem_insert p ({q, r} : Set V3)), Submodule.span_le]
        rintro z ⟨x, hx, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with he | he | he
        · rw [he]; simp
        · rw [he]
          simp only [vsub_eq_sub]
          have hneg : (p - q : V3) = -(q - p) := by rw [neg_sub]
          rw [hneg]
          exact Submodule.neg_mem _ (Submodule.subset_span
            (Set.mem_insert (q - p) ({r - p} : Set V3)))
        · rw [he]
          simp only [vsub_eq_sub]
          have hneg : (p - r : V3) = -(r - p) := by rw [neg_sub]
          rw [hneg]
          exact Submodule.neg_mem _ (Submodule.subset_span
            (Set.mem_insert_of_mem (q - p) (Set.mem_singleton (r - p))))
      refine le_trans (Submodule.finrank_mono hvs) ?_
      refine le_trans (finrank_span_le_card (R := ℝ) (M := V3)
        (s := ({q - p, r - p} : Set V3))) ?_
      have hncard : ({q - p, r - p} : Set V3).toFinset.card ≤ 2 := by
        have h1 : ({q - p, r - p} : Set V3).ncard
            ≤ ({r - p} : Set V3).ncard + 1 := Set.ncard_insert_le _ _
        have h2 : ({r - p} : Set V3).ncard = 1 := Set.ncard_singleton _
        have h3 : ({q - p, r - p} : Set V3).ncard
            = ({q - p, r - p} : Set V3).toFinset.card := Set.ncard_eq_toFinset_card' _
        omega
      exact hncard
    intro htop
    have hvec : vectorSpan ℝ ({p, q, r} : Set V3) = ⊤ := by
      rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
    have hfr : Module.finrank ℝ (vectorSpan ℝ ({p, q, r} : Set V3)) = 3 := by
      rw [hvec]
      simp
    omega
  have hnull : volume ((affineSpan ℝ ({p, q, r} : Set V3) : Set V3)) = 0 :=
    MeasureTheory.Measure.addHaar_affineSubspace volume _ hne
  have h0 : volume (mcell1 V ul) = 0 :=
    measure_mono_null hsub1 (measure_mono_null hspan hnull)
  exact h1 h0

/-- HOL `NOT_COPLANAR_R3` (TSKAJXY3.hl:452; proved 2026-09-29 wave A1:
`affDim s = 3` via the contrapositive of `AFF_DIM_LE_2_IMP_COPLANAR`
(PA6) and the `finrank`-characterisation of `affineSpan = ⊤`. -/
theorem NOT_COPLANAR_R3 (s : Set V3) (h : ¬Coplanar s) :
    (affineSpan ℝ s : Set V3) = Set.univ := by
  have hne : s ≠ ∅ := fun he => h (by rw [he]; exact coplanar_empty)
  have h3 : 3 ≤ affDim s := by
    by_contra hle
    exact h (AFF_DIM_LE_2_IMP_COPLANAR s (by
      simpa using show (affDim s : ℤ) ≤ 2 from by omega))
  have hle3 : affDim s ≤ 3 := by
    simp only [affDim, if_neg (nonempty_iff_ne_empty.1 (Set.nonempty_iff_ne_empty.2 hne))]
    have h1 : Module.finrank ℝ (vectorSpan ℝ s) ≤ 3 := by
      have h2 : Module.finrank ℝ (vectorSpan ℝ s)
          ≤ Module.finrank ℝ (⊤ : Submodule ℝ V3) := Submodule.finrank_mono le_top
      have h3 : Module.finrank ℝ (⊤ : Submodule ℝ V3) = Module.finrank ℝ V3 :=
        finrank_top ℝ V3
      have h4 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
      omega
    exact Nat.cast_le.2 h1
  have hfin3 : affDim s = 3 := le_antisymm hle3 h3
  have hdir : (affineSpan ℝ s : AffineSubspace ℝ V3).direction = ⊤ := by
    rw [direction_affineSpan]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hfr : Module.finrank ℝ (vectorSpan ℝ s) = 3 := by
      have h4 := hfin3
      simp only [affDim, if_neg (nonempty_iff_ne_empty.1 (Set.nonempty_iff_ne_empty.2 hne))] at h4
      omega
    rw [hfr]
    exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have htop : (affineSpan ℝ s : AffineSubspace ℝ V3) = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty
      (⟨x, SetLike.mem_coe.2 (mem_affineSpan ℝ hx)⟩ :
        ((affineSpan ℝ s : AffineSubspace ℝ V3) : Set V3).Nonempty)).mp hdir
  rw [htop]
  rfl

/-- BARV-level distinctness of the first two entries (the
`voronoi_nondg` length bookkeeping: `[u0, u1]` and `[u0]` would force
`affDim (voronoiList V ·)` to be both `2` and `3`). -/
private theorem p21_el01_ne_of_barV {k : ℕ} (V : Set V3) (ul : List V3) (hb : barV V k ul)
    (hlen : ul.length = 2) : elV ul 0 ≠ elV ul 1 := by
  rcases ul with _ | ⟨a, t⟩
  · simp at hlen
  rcases t with _ | ⟨b, t⟩
  · simp at hlen
  have ht : t = [] := by
    simpa [List.length_cons] using hlen
  subst ht
  have hv1 : voronoiNondg V [a, b] := hb.2 [a, b] ⟨⟨[], rfl⟩, by simp⟩
  have hv0 : voronoiNondg V [a] := hb.2 [a] ⟨⟨[b], rfl⟩, by simp⟩
  have h1 : affDim (voronoiList V [a, b]) + (2 : ℤ) = 4 := by simpa using hv1.2.2
  have h2 : affDim (voronoiList V [a]) + (1 : ℤ) = 4 := by simpa using hv0.2.2
  intro heq
  have hset : setOfList [a, b] = setOfList [a] := by
    ext x
    simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h => h.elim (fun h1 => h1) (fun h' => by rw [h']; exact heq.symm),
      fun h => Or.inl h⟩
  have hveq : voronoiList V [a, b] = voronoiList V [a] := by
    rw [voronoiList, voronoiList, hset]
  rw [hveq] at h1
  omega

/-- HOL `BARV_DISTINCT` (TSKAJXY3.hl:464; proved 2026-09-29 wave A1). -/
theorem BARV_DISTINCT (V : Set V3) (ul : List V3) (hp : Packing V) (hs : saturated V)
    (hb : barV V 1 ul) : elV ul 0 ≠ elV ul 1 :=
  p21_el01_ne_of_barV V ul hb (by simpa using hb.1)

/-! ## Wave-A2 private kit: the omega tower in the pair Voronoi cell
(2026-09-29)

`OMEGA_LIST_BISECTOR` needs the three distance equalities
`dist (omegaListN V ul i) (EL 0 ul) = dist (omegaListN V ul i) (EL 1 ul)` for
`i = 1,2,3`.  HOL gets them from `Rogers.OMEGA_LIST_N_IN_VORONOI_LIST_GEN`
(the omega-tower projection kit, sorry-tainted at PA5/PA6).  We route around
it: each truncated `barV` list carries its own `voronoi_nondg` (hence a
NONEMPTY cell), so `closest_point` lands in the truncated cell by the epsilon
specification, and `VORONOI_SET_SUBSET` shrinks the larger truncated cells
down to the pair cell. -/

private theorem p21_vndg_trunc (V : Set V3) (ul : List V3) (hb : barV V 3 ul)
    (j : ℕ) (hj : j ≤ 3) : voronoiNondg V (truncateSimplex j ul) := by
  have hbar := TRUNCATE_SIMPLEX_BARV V j 3 ul hb hj
  exact hbar.2 (truncateSimplex j ul)
    (And.intro
      (⟨[], (List.append_nil (truncateSimplex j ul)).symm⟩ :
        ∃ yl : List V3, truncateSimplex j ul = truncateSimplex j ul ++ yl)
      (by rw [hbar.1]; omega))

private theorem p21_omega_in_voronoi_pair (V : Set V3) (ul : List V3)
    (hb : barV V 3 ul) (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    omegaListN V ul j ∈ voronoiList V (truncateSimplex 1 ul) := by
  have hnd := p21_vndg_trunc V ul hb j hj3
  have hlen : (truncateSimplex j ul : List V3).length = j + 1 :=
    LENGTH_TRUNCATE_SIMPLEX j ul (by have := hb.1; omega)
  have hne : voronoiList V (truncateSimplex j ul) ≠ ∅ := by
    intro he
    rw [voronoiNondg, he, hlen] at hnd
    have hneg : (affDim (∅ : Set V3) : ℤ) = -1 := by simp [affDim]
    rw [hneg] at hnd
    omega
  -- the cell is complete and convex, so the distance to it attains its infimum
  have hconv : Convex ℝ (voronoiList V (truncateSimplex j ul)) := by
    simp only [voronoiList, voronoiSet]
    refine convex_sInter ?_
    rintro S ⟨v, _, rfl⟩
    exact CONVEX_VORONOI_CLOSED V v
  have hcomp : IsComplete (voronoiList V (truncateSimplex j ul)) :=
    (CLOSED_VORONOI_LIST V (truncateSimplex j ul)).isComplete
  have hneS : (voronoiList V (truncateSimplex j ul) : Set V3).Nonempty :=
    Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨y, hyK, hymin⟩ := exists_norm_eq_iInf_of_complete_convex hneS hcomp hconv
    (omegaListN V ul (j - 1))
  have hex : ∃ y : V3, y ∈ voronoiList V (truncateSimplex j ul) ∧
      ∀ z ∈ voronoiList V (truncateSimplex j ul),
        dist (omegaListN V ul (j - 1)) y ≤ dist (omegaListN V ul (j - 1)) z := by
    refine ⟨y, hyK, ?_⟩
    intro z hz
    have hbb : BddBelow (Set.range fun w : ({y | y ∈ voronoiList V (truncateSimplex j ul)} : Set V3) =>
        ‖omegaListN V ul (j - 1) - (w : V3)‖) :=
      ⟨0, by rintro w ⟨v, rfl⟩; exact norm_nonneg _⟩
    have hle := ciInf_le hbb
      (⟨z, hz⟩ : ({y | y ∈ voronoiList V (truncateSimplex j ul)} : Set V3))
    rw [dist_eq_norm, dist_eq_norm, hymin]
    exact hle
  have hrw : omegaListN V ul j
      = closestPoint (voronoiList V (truncateSimplex j ul))
          (omegaListN V ul (j - 1)) := by
    have hj : j = (j - 1) + 1 := by omega
    rw [hj]
    rfl
  have hmem : omegaListN V ul j ∈ voronoiList V (truncateSimplex j ul) := by
    rw [hrw]
    exact (Classical.epsilon_spec hex).1
  exact VORONOI_SET_SUBSET V (setOfList (truncateSimplex 1 ul))
    (setOfList (truncateSimplex j ul))
    (TRUNCATE_SIMPLEX_SUBSET ul j 1 hj1 (by have := hb.1; omega)) hmem

/-- The four omega points, as an explicit quadruple with the head first, are
not coplanar (repackaging of `NOT_COPLANAR_OMEGA_LIST_N`). -/
private theorem p21_omega4_ncp (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (h1 : ¬nullSet (mcell1 V ul)) :
    ¬Coplanar ({hdV ul, omegaListN V ul 1, omegaListN V ul 2, omegaListN V ul 3} : Set V3) := by
  have h := NOT_COPLANAR_OMEGA_LIST_N V ul hp hs hb h1
  refine fun hc => h ?_
  rw [IMAGE_4_EXPLICIT]
  exact hc

/-- A non-coplanar quadruple `p, q1, q2, q3` has its vertex differences
spanning the whole space (the affine hull is everything, and the direction of
the affine hull is dominated by the three differences). -/
private theorem p21_span3_top {p q1 q2 q3 : V3}
    (hcp : ¬Coplanar ({p, q1, q2, q3} : Set V3)) :
    Submodule.span ℝ ({q1 - p, q2 - p, q3 - p} : Set V3) = ⊤ := by
  have huniv : (affineSpan ℝ ({p, q1, q2, q3} : Set V3) : Set V3) = Set.univ :=
    NOT_COPLANAR_R3 _ hcp
  have htopA : (affineSpan ℝ ({p, q1, q2, q3} : Set V3) : AffineSubspace ℝ V3) = ⊤ := by
    rw [AffineSubspace.ext_iff, AffineSubspace.top_coe]
    exact huniv
  have hdir : (affineSpan ℝ ({p, q1, q2, q3} : Set V3) : AffineSubspace ℝ V3).direction = ⊤ := by
    rw [htopA, AffineSubspace.direction_top]
  have hle : vectorSpan ℝ ({p, q1, q2, q3} : Set V3)
      ≤ Submodule.span ℝ ({q1 - p, q2 - p, q3 - p} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_left (k := ℝ)
      (Set.mem_insert p ({q1, q2, q3} : Set V3)), Submodule.span_le]
    have himg : ∀ x ∈ ({p, q1, q2, q3} : Set V3),
        (p - x : V3) ∈ Submodule.span ℝ ({q1 - p, q2 - p, q3 - p} : Set V3) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx1 | hx1 | hx1 | hx1
      · rw [hx1]
        simp
      · rw [hx1]
        have hneg : p - q1 = -(q1 - p) := by abel
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      · rw [hx1]
        have hneg : p - q2 = -(q2 - p) := by abel
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · rw [hx1]
        have hmem : (q3 - p : V3) ∈ Submodule.span ℝ ({q1 - p, q2 - p, q3 - p} : Set V3) :=
          Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_singleton _)))
        have hneg : p - q3 = -(q3 - p) := by abel
        rw [hneg]
        exact Submodule.neg_mem _ hmem
    rintro z ⟨x, hx, rfl⟩
    exact himg x hx
  have htop : (⊤ : Submodule ℝ V3)
      ≤ Submodule.span ℝ ({q1 - p, q2 - p, q3 - p} : Set V3) := by
    rw [← hdir, direction_affineSpan]
    exact hle
  exact le_antisymm le_top htop

/-- The double-subtraction dot split (ofLp-robust form used by the wave-A2
dot bookkeeping; `show` normalizes the `⬝ᵥ`-elaboration first). -/
private theorem p21e_split_both (a b c d : V3) :
    (a - b) ⬝ᵥ (c - d) = a ⬝ᵥ c - a ⬝ᵥ d - (b ⬝ᵥ c - b ⬝ᵥ d) := by
  show dotProduct (WithLp.ofLp (a - b)) (WithLp.ofLp (c - d))
      = dotProduct (WithLp.ofLp a) (WithLp.ofLp c)
        - dotProduct (WithLp.ofLp a) (WithLp.ofLp d)
        - (dotProduct (WithLp.ofLp b) (WithLp.ofLp c)
          - dotProduct (WithLp.ofLp b) (WithLp.ofLp d))
  rw [WithLp.ofLp_sub, WithLp.ofLp_sub, p21_dotPi_sub_l, p21_dotPi_sub_r,
    p21_dotPi_sub_r]

/-- Squares agree iff values agree, for nonneg reals (early copy of the
private `p21_sq_eq`, which sits later in this file). -/
private theorem p21e_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = b ↔ a ^ 2 = b ^ 2 := by
  constructor
  · intro h; rw [h]
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith [h, hlt, ha]
    · nlinarith [h, hgt, hb]

/-- The tower points `ω1, ω2, ω3` are equidistant from the first two list
entries (pair-Voronoi membership from `p21_omega_in_voronoi_pair`). -/
private theorem p21_omega_dist_eq (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    dist (omegaListN V ul j) (elV ul 0) = dist (omegaListN V ul j) (elV ul 1) := by
  have htr1 : truncateSimplex 1 ul = [elV ul 0, elV ul 1] := by
    obtain ⟨a, b, c, d, rfl⟩ := BARV_3_EXPLICIT V ul hb
    exact (TRUNCATE_SIMPLEX_EXPLICIT_1 a b c d).2.2
  have hmem := p21_omega_in_voronoi_pair V ul hb j hj1 hj3
  rw [htr1] at hmem
  have hset : setOfList [elV ul 0, elV ul 1] = ({elV ul 0, elV ul 1} : Set V3) := by
    ext z
    simp [setOfList]
  simp only [voronoiList, voronoiSet, Set.mem_sInter] at hmem
  rw [hset] at hmem
  have hsub : ({elV ul 0, elV ul 1} : Set V3) ⊆ V := by
    have hnd := p21_vndg_trunc V ul hb 1 (by omega)
    rw [htr1] at hnd
    rw [voronoiNondg, hset] at hnd
    exact hnd.2.1
  have h0 := hmem (voronoiClosed V (elV ul 0)) ⟨elV ul 0, by simp, rfl⟩
  have h1 := hmem (voronoiClosed V (elV ul 1)) ⟨elV ul 1, by simp, rfl⟩
  simp only [voronoiClosed, Set.mem_setOf_eq] at h0 h1
  exact le_antisymm (h0 (elV ul 1) (hsub (by simp))) (h1 (elV ul 0) (hsub (by simp)))

/-- HOL `OMEGA_LIST_BISECTOR` (TSKAJXY3.hl:495; proved 2026-09-29 wave A2:
the face `{ω1,ω2,ω3}` spans the bisector half-space — distance equalities
from the pair-Voronoi kit `p21_omega_dist_eq`, the half-space pivoting on
`p21_dist_le_half2`, and the affine decomposition of an arbitrary point from
the span lemma `p21_span3_top`). -/
theorem OMEGA_LIST_BISECTOR (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (h1 : ¬nullSet (mcell1 V ul)) :
    affGe {omegaListN V ul 1, omegaListN V ul 2, omegaListN V ul 3} ({elV ul 0} : Set V3)
      = bisLe (elV ul 0) (elV ul 1) := by
  classical
  obtain ⟨u0, u1, u2, u3, rflu⟩ := BARV_3_EXPLICIT V ul hb
  subst rflu
  have hdV0 : hdV ([u0, u1, u2, u3] : List V3) = u0 := rfl
  have hncp := p21_omega4_ncp V [u0, u1, u2, u3] hp hs hb h1
  rw [hdV0] at hncp
  have hd := p21_ne_of_notCoplanar hncp
  have hbar1 : barV V 1 [u0, u1] := by
    rw [← (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2]
    exact TRUNCATE_SIMPLEX_BARV V 1 3 [u0, u1, u2, u3] hb (by omega)
  have hd01 : u0 ≠ u1 := BARV_DISTINCT V [u0, u1] hp hs hbar1
  have hdeq := p21_omega_dist_eq V [u0, u1, u2, u3] hp hs hb
  -- each tower point sits at half the axis-squared distance from `u0`
  have hdot : ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
      (omegaListN V [u0, u1, u2, u3] i - u0) ⬝ᵥ (u1 - u0) = ‖u1 - u0‖ ^ 2 / 2 := by
    intro i hi1 hi3
    have hdi := hdeq i hi1 hi3
    have hsq : ‖omegaListN V [u0, u1, u2, u3] i - u1‖ ^ 2
        = ‖omegaListN V [u0, u1, u2, u3] i - u0‖ ^ 2 := by
      rw [← p21e_sq_eq (norm_nonneg _) (norm_nonneg _), ← dist_eq_norm, ← dist_eq_norm]
      exact hdi.symm
    have e0 := p21_sq_sub (omegaListN V [u0, u1, u2, u3] i) u0
    have e1 := p21_sq_sub (omegaListN V [u0, u1, u2, u3] i) u1
    have h2 : 2 * (omegaListN V [u0, u1, u2, u3] i ⬝ᵥ u1
        - omegaListN V [u0, u1, u2, u3] i ⬝ᵥ u0) = u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0 := by
      rw [e0, e1] at hsq
      linarith
    have dn0 := p21_sq_sub u1 u0
    have dnc : u1 ⬝ᵥ u0 = u0 ⬝ᵥ u1 := p21_dot_comm u1 u0
    rw [dnc] at dn0
    have hexp : (omegaListN V [u0, u1, u2, u3] i - u0) ⬝ᵥ (u1 - u0)
        = omegaListN V [u0, u1, u2, u3] i ⬝ᵥ u1 - omegaListN V [u0, u1, u2, u3] i ⬝ᵥ u0
          - (u0 ⬝ᵥ u1 - u0 ⬝ᵥ u0) := by
      rw [p21e_split_both]
    rw [hexp]
    linarith
  -- the half-plane pivoting: the `u0`-weight is nonnegative iff the point is
  -- on the `u0` side of the bisector
  have hhalf : ∀ (x : V3) (t1 t2 t3 t4 : ℝ), t1 + t2 + t3 + t4 = 1 →
      x = t4 • u0 + t1 • omegaListN V [u0, u1, u2, u3] 1
        + t2 • omegaListN V [u0, u1, u2, u3] 2
        + t3 • omegaListN V [u0, u1, u2, u3] 3 →
      (0 ≤ t4 ↔ dist x u0 ≤ dist x u1) := by
    intro x t1 t2 t3 t4 hsum hxy
    have h1' : t1 + t2 + t3 = 1 - t4 := by linarith
    have hk : (0:ℝ) < ‖u1 - u0‖ ^ 2 / 2 := by
      have h1 : (0:ℝ) < ‖u1 - u0‖ := by
        rw [← dist_eq_norm]
        exact dist_pos.2 (Ne.symm hd01)
      exact div_pos (sq_pos_of_ne_zero (ne_of_gt h1)) (by norm_num)
    have hxd : x - u0
        = t1 • (omegaListN V [u0, u1, u2, u3] 1 - u0)
          + t2 • (omegaListN V [u0, u1, u2, u3] 2 - u0)
          + t3 • (omegaListN V [u0, u1, u2, u3] 3 - u0) := by
      rw [hxy, show t4 = 1 - t1 - t2 - t3 from by linarith]
      module
    have hdotx : (x - u0) ⬝ᵥ (u1 - u0) = (1 - t4) * (‖u1 - u0‖ ^ 2 / 2) := by
      rw [hxd, p21_add_dot_whole, p21_add_dot_whole, p21_smul_dot, p21_smul_dot,
        p21_smul_dot, hdot 1 (by omega) (by omega), hdot 2 (by omega) (by omega),
        hdot 3 (by omega) (by omega)]
      have hswap : (t1 + t2 + t3) * (‖u1 - u0‖ ^ 2 / 2)
          = t1 * (‖u1 - u0‖ ^ 2 / 2) + t2 * (‖u1 - u0‖ ^ 2 / 2)
            + t3 * (‖u1 - u0‖ ^ 2 / 2) := by
        ring
      rw [← hswap, h1']
    constructor
    · -- `0 ≤ t4` forces the half-plane side, hence the bisector inequality
      intro hle
      refine (p21_dist_le_half2 x u0 u1).2 ?_
      rw [hdotx, show (1 - t4) * (‖u1 - u0‖ ^ 2 / 2)
          = ‖u1 - u0‖ ^ 2 / 2 - t4 * (‖u1 - u0‖ ^ 2 / 2) from by ring]
      have hprod : 0 ≤ t4 * (‖u1 - u0‖ ^ 2 / 2) := by nlinarith
      linarith
    · -- the bisector inequality forces `0 ≤ t4`
      intro h4
      have h2 := (p21_dist_le_half2 x u0 u1).1 h4
      rw [hdotx, show (1 - t4) * (‖u1 - u0‖ ^ 2 / 2)
          = ‖u1 - u0‖ ^ 2 / 2 - t4 * (‖u1 - u0‖ ^ 2 / 2) from by ring] at h2
      have hprod : 0 ≤ t4 * (‖u1 - u0‖ ^ 2 / 2) := by linarith
      by_cases h : 0 ≤ t4
      · exact h
      · exact absurd (by nlinarith : t4 * (‖u1 - u0‖ ^ 2 / 2) < 0) (by linarith)
  ext x
  constructor
  · intro hx
    obtain ⟨s0, s1, s2, s3, hs0, hssum, hsy⟩ := (p21_affGe_3_1_char hd x).mp hx
    have hssum' : s1 + s2 + s3 + s0 = 1 := by linarith
    exact (hhalf x s1 s2 s3 s0 hssum' hsy).1 hs0
  · intro hx
    have hrange : Set.range (![omegaListN V [u0, u1, u2, u3] 1 - u0,
        omegaListN V [u0, u1, u2, u3] 2 - u0, omegaListN V [u0, u1, u2, u3] 3 - u0] : Fin 3 → V3)
        = ({omegaListN V [u0, u1, u2, u3] 1 - u0, omegaListN V [u0, u1, u2, u3] 2 - u0,
          omegaListN V [u0, u1, u2, u3] 3 - u0} : Set V3) := by
      ext y
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hx' : x - u0
        ∈ Submodule.span ℝ ({omegaListN V [u0, u1, u2, u3] 1 - u0,
          omegaListN V [u0, u1, u2, u3] 2 - u0, omegaListN V [u0, u1, u2, u3] 3 - u0} : Set V3) := by
      rw [p21_span3_top hncp]
      exact Submodule.mem_top
    rw [← hrange] at hx'
    obtain ⟨t, ht⟩ :=
      (Submodule.mem_span_range_iff_exists_fun (R := ℝ) (x := x - u0)).1 hx'
    have ht' : x - u0 = t 0 • (omegaListN V [u0, u1, u2, u3] 1 - u0)
        + t 1 • (omegaListN V [u0, u1, u2, u3] 2 - u0)
        + t 2 • (omegaListN V [u0, u1, u2, u3] 3 - u0) := by
      simpa [Fin.sum_univ_three] using ht.symm
    have hxy2 : x = (1 - (t 0 + t 1 + t 2)) • u0
        + t 0 • omegaListN V [u0, u1, u2, u3] 1
        + t 1 • omegaListN V [u0, u1, u2, u3] 2
        + t 2 • omegaListN V [u0, u1, u2, u3] 3 := by
      calc x = u0 + (x - u0) := by abel
        _ = u0 + (t 0 • (omegaListN V [u0, u1, u2, u3] 1 - u0)
            + t 1 • (omegaListN V [u0, u1, u2, u3] 2 - u0)
            + t 2 • (omegaListN V [u0, u1, u2, u3] 3 - u0)) := by rw [ht']
        _ = (1 - (t 0 + t 1 + t 2)) • u0 + t 0 • omegaListN V [u0, u1, u2, u3] 1
            + t 1 • omegaListN V [u0, u1, u2, u3] 2
            + t 2 • omegaListN V [u0, u1, u2, u3] 3 := by
            module
    have hsum2 : t 0 + t 1 + t 2 + (1 - (t 0 + t 1 + t 2)) = 1 := by ring
    have hsum3 : (1 - (t 0 + t 1 + t 2)) + t 0 + t 1 + t 2 = 1 := by ring
    have h4 := (hhalf x (t 0) (t 1) (t 2) (1 - (t 0 + t 1 + t 2)) hsum2 hxy2).2 hx
    exact (p21_affGe_3_1_char hd x).mpr
      ⟨1 - (t 0 + t 1 + t 2), t 0, t 1, t 2, h4, hsum3, hxy2⟩

/-- HOL `DIFF_INTER` (TSKAJXY3.hl:589). -/
theorem DIFF_INTER (X Y Z : Set V3) : (X \ Y) ∩ Z = (X ∩ Z) \ Y := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_diff]
  tauto

/-- HOL `BARV3_TRUNC1` (TSKAJXY3.hl:612). -/
theorem BARV3_TRUNC1 (V : Set V3) (ul : List V3) (hb : barV V 3 ul) :
    truncateSimplex 1 ul = [elV ul 0, elV ul 1] := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  exact (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2


/-- Pushed-coercion smul-dot identity (copy of the private
`p21_smul_dotP`, which is defined later in this file). -/
private theorem p21e_smul_dotP (t : ℝ) (a b c : V3) :
    (t • a).ofLp ⬝ᵥ (b.ofLp - c.ofLp)
      = t * ((a.ofLp ⬝ᵥ b.ofLp) - (a.ofLp ⬝ᵥ c.ofLp)) := by
  rw [show WithLp.ofLp b - WithLp.ofLp c = WithLp.ofLp (b - c) from
    (WithLp.ofLp_sub 2 b c).symm, p21_smul_dot t a (b - c), WithLp.ofLp_sub 2 b c,
    p21_dot_sub_whole a b c]

/-- Copy of `RCONE_GT_SCALE` (which sits later in this file): strict-cone
membership is positively homogeneous along rays from the apex. -/
private theorem p21e_rcone_gt_scale (u0 u1 u : V3) (a t : ℝ) (ht : 0 < t)
    (h : u0 + u ∈ rconeGt u0 u1 a) : u0 + t • u ∈ rconeGt u0 u1 a := by
  have hmem := h
  unfold rconeGt at hmem
  rw [Set.mem_setOf_eq] at hmem
  rw [show u0 + u - u0 = u from by abel, dist_eq_norm,
    show u0 + u - u0 = u from by abel] at hmem
  unfold rconeGt
  rw [Set.mem_setOf_eq]
  rw [show u0 + t • u - u0 = t • u from by abel, p21e_smul_dotP t u u1 u0,
    dist_eq_norm, show u0 + t • u - u0 = t • u from by abel, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht]
  have hdot := p21_dot_sub_whole u u1 u0
  rw [← hdot, gt_iff_lt]
  have h2 : t * ‖u‖ * dist u1 u0 * a < t * (u.ofLp ⬝ᵥ (u1.ofLp - u0.ofLp)) := by
    have hh := mul_lt_mul_of_pos_left hmem ht
    have hEq : t * (‖u‖ * dist u1 u0 * a) = t * ‖u‖ * dist u1 u0 * a := by ring
    linarith
  exact h2

/-- HOL `MCELL1_RADIAL` (TSKAJXY3.hl:624; proved 2026-09-29 wave A2: the
radial ray from `u0` through a point of `mcell1` stays in `rogers` by
`CONVEX_HULL_SCALE`, whose `affGe` side-condition is `OMEGA_LIST_BISECTOR`
plus `BALL_DIFF_RCONE_GT_BISECTOR`; the cone part dies by the contrapositive
of `RCONE_GT_SCALE`). -/
theorem MCELL1_RADIAL (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell1 V ul) (hn : ¬nullSet X) :
    radialNorm (Real.sqrt 2) (elV ul 0) (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) := by
  classical
  obtain ⟨u0, u1, u2, u3, rflu⟩ := BARV_3_EXPLICIT V ul hb
  subst rflu
  have h1 : ¬nullSet (mcell1 V [u0, u1, u2, u3]) := by rw [← hX]; exact hn
  have hncp := p21_omega4_ncp V [u0, u1, u2, u3] hp hs hb h1
  refine ⟨Set.inter_subset_right, ?_⟩
  intro u hu t ht htn
  obtain ⟨hx, _⟩ := hu
  have hballmem : u0 + t • u ∈ Metric.ball u0 (Real.sqrt 2) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    exact htn
  rw [hX, MCELL1_EXPLICIT V (mcell1 V [u0, u1, u2, u3]) [u0, u1, u2, u3] hs hp hb rfl
    (by rw [← hX]; exact hn)] at hx
  rw [show hdV ([u0, u1, u2, u3] : List V3) = u0 from rfl,
    show hdV ([u0, u1, u2, u3].tail : List V3) = u1 from rfl,
    show elV [u0, u1, u2, u3] 0 = u0 from rfl] at hx
  obtain ⟨⟨hR, hcb⟩, hcon⟩ := hx
  -- the ray-homogeneity contrapositive: a scaled ray point in the cone pulls
  -- the original point back into the cone
  have hconeBack : u0 + t • u
      ∈ rconeGt u0 u1 (hl (truncateSimplex 1 [u0, u1, u2, u3]) / Real.sqrt 2) →
      u0 + u ∈ rconeGt u0 u1 (hl (truncateSimplex 1 [u0, u1, u2, u3]) / Real.sqrt 2) := by
    intro hmem
    have hsc := p21e_rcone_gt_scale u0 u1 (t • u)
      (hl (truncateSimplex 1 [u0, u1, u2, u3]) / Real.sqrt 2) (1 / t)
      (div_pos (by norm_num : (0:ℝ) < 1) ht) hmem
    rwa [smul_smul, show (1:ℝ) / t * t = 1 from by field_simp, one_smul] at hsc
  rw [hX, MCELL1_EXPLICIT V (mcell1 V [u0, u1, u2, u3]) [u0, u1, u2, u3] hs hp hb rfl
    (by rw [← hX]; exact hn)]
  rw [show hdV ([u0, u1, u2, u3] : List V3) = u0 from rfl,
    show hdV ([u0, u1, u2, u3].tail : List V3) = u1 from rfl,
    show elV [u0, u1, u2, u3] 0 = u0 from rfl]
  -- the Rogers simplex is the hull of the four omega points
  have h4 : ([u0, u1, u2, u3] : List V3).length = 4 := rfl
  have himg4 : omegaListN V [u0, u1, u2, u3] '' {j : ℕ | j < ([u0, u1, u2, u3] : List V3).length}
      ⊆ ({u0, omegaListN V [u0, u1, u2, u3] 1, omegaListN V [u0, u1, u2, u3] 2,
        omegaListN V [u0, u1, u2, u3] 3} : Set V3) := by
    rintro y ⟨j, hj, rfl⟩
    have hj4 : j < 4 := by simpa [h4] using hj
    interval_cases j
    · exact Or.inl rfl
    · exact Set.mem_insert_of_mem _ (Or.inl rfl)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl rfl))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hsub4 : ({u0, omegaListN V [u0, u1, u2, u3] 1, omegaListN V [u0, u1, u2, u3] 2,
      omegaListN V [u0, u1, u2, u3] 3} : Set V3)
      ⊆ omegaListN V [u0, u1, u2, u3] '' {j : ℕ | j < ([u0, u1, u2, u3] : List V3).length} := by
    rintro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨1, by norm_num, rfl⟩
    · exact ⟨2, by norm_num, rfl⟩
    · exact ⟨3, by norm_num, rfl⟩
  have hreq : rogers V [u0, u1, u2, u3]
      = convexHull ℝ ({u0, omegaListN V [u0, u1, u2, u3] 1,
        omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3} : Set V3) := by
    rw [rogers]
    exact congrArg (convexHull ℝ) (Set.Subset.antisymm himg4 hsub4)
  rw [hreq, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_inter_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- the Rogers-simplex part, via CONVEX_HULL_SCALE + OMEGA_LIST_BISECTOR
    rw [show u = u0 + u - u0 from (by abel : u0 + u - u0 = u).symm]
    rw [hreq] at hR
    refine CONVEX_HULL_SCALE u0 (omegaListN V [u0, u1, u2, u3] 1)
      (omegaListN V [u0, u1, u2, u3] 2) (omegaListN V [u0, u1, u2, u3] 3) (u0 + u) t hncp hR
      (le_of_lt ht) ?_
    rw [show u0 + u - u0 = u from by abel]
    have hvel : elV [u0, u1, u2, u3] 0 = u0 := rfl
    have homega := OMEGA_LIST_BISECTOR V [u0, u1, u2, u3] hp hs hb h1
    rw [hvel] at homega
    rw [homega]
    show dist (u0 + t • u) u0 ≤ dist (u0 + t • u) u1
    refine BALL_DIFF_RCONE_GT_BISECTOR u0 u1 (u0 + t • u) (Real.sqrt 2)
      (hl (truncateSimplex 1 [u0, u1, u2, u3])) ⟨hballmem, ?_⟩ ?_
      (Real.sqrt_pos.2 (by norm_num))
    · intro hmem
      exact hcon (hconeBack hmem)
    · rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, HL_2 u0 u1, dist_comm u0 u1]
      ring
  · -- the closed-ball part
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    exact htn.le
  · -- the strict-cone part dies by ray homogeneity
    intro hmem
    exact hcon (hconeBack hmem)
  · -- the open-ball part of the intersection
    exact hballmem

/-- HOL `MCELL1_SOL_RESTRICT` (TSKAJXY3.hl:285; proved 2026-09-30: both `sol`
values are evaluated at the common radius `sqrt 2` via `sol_spec` — the
`MCELL1_RADIAL` kit (whose file-order blockage is closed by hoisting the
wave-A1/A2 kit ahead of this theorem) makes both instances of `sol_spec`
evaluate on the very same restricted set). -/
theorem MCELL1_SOL_RESTRICT (V X : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hX : X = mcell1 V ul)
    (hn : ¬nullSet X) :
    sol (elV ul 0) X =
      sol (elV ul 0) (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) := by
  have hmeas : MeasurableSet X := by
    rw [hX]; exact MEASURABLE_MCELL V ul 1 hs hp hb
  have hmeas2 : MeasurableSet (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) :=
    hmeas.inter Metric.isOpen_ball.measurableSet
  have hrad := MCELL1_RADIAL V X ul hs hp hb hX hn
  -- the restricted set is radial in its own right (double ball collapses)
  have hbb : (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) ∩
      Metric.ball (elV ul 0) (Real.sqrt 2)
      = X ∩ Metric.ball (elV ul 0) (Real.sqrt 2) := by
    rw [Set.inter_assoc, Set.inter_self]
  have h1 := sol_spec (x := elV ul 0) (C := X) (r := Real.sqrt 2)
    (Real.sqrt_pos.2 (by norm_num)) hmeas2 hrad
  have h2 := sol_spec (x := elV ul 0)
    (C := X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) (r := Real.sqrt 2)
    (Real.sqrt_pos.2 (by norm_num)) (by rw [hbb]; exact hmeas2)
    (by rw [hbb]; exact hrad)
  rw [h1, h2, hbb]

/-- HOL `CONV_CONVEX_HULL` (TSKAJXY3.hl:328). -/
theorem CONV_CONVEX_HULL (s : Set V3) : Convex ℝ s ↔ (convexHull ℝ s : Set V3) = s := by
  constructor
  · intro h
    exact Subset.antisymm (convexHull_min le_rfl h) (subset_convexHull ℝ s)
  · intro h
    rw [← h]
    exact convex_convexHull ℝ s

/-- HOL `MCELL1_VOL` (TSKAJXY3.hl:731; proved 2026-09-29 wave A2: both `sol`
values are evaluated at the common radius `sqrt 2` via `sol_spec`, using
`MCELL1_VOL_RESTRICT` and `MCELL1_RADIAL`). -/
theorem MCELL1_VOL (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell1 V ul) (hn : ¬nullSet X) :
    volume.real X = Real.sqrt 2 ^ 3 / 3 * sol (elV ul 0) X := by
  have hres := MCELL1_VOL_RESTRICT V X ul hs hp hb hX hn
  have hrad := MCELL1_RADIAL V X ul hs hp hb hX hn
  have hmeas : MeasurableSet (X ∩ Metric.ball (elV ul 0) (Real.sqrt 2)) := by
    rw [hX]
    exact (MEASURABLE_MCELL V ul 1 hs hp hb).inter Metric.isOpen_ball.measurableSet
  have hsol := sol_spec (x := elV ul 0) (C := X) (r := Real.sqrt 2)
    (Real.sqrt_pos.2 (by norm_num)) hmeas hrad
  rw [hres, hsol]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp

-- atn2-merge: `HJKDESR1a_1cell` (TSKAJXY3.hl:766 = TSKAJXY1.hl:5652) is
-- byte-identical to PackingAuto20.lean's declaration; with the hub now
-- imported above, its copy serves both files (plan §5.3).

/-- HOL `TSKAJXY_1` (TSKAJXY3.hl:780; proved 2026-09-29 wave A2: `GAMMAX_MCELL1`
+ `MCELL1_VOL` factor `gammaX = sol · (sqrt2^3/3 - 2·mm1/π)`, the bracket
positive by the PA20 numeric seed `HJKDESR1a_1cell`). -/
theorem TSKAJXY_1 (V : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) : gammaX V (mcell1 V ul) lmfun ≥ 0 := by
  by_cases hnull : nullSet (mcell1 V ul)
  · rw [GAMMAX_NULLSET V lmfun (mcell1 V ul) ul 1 hs hp hb (BumpP4.MCELL1 V ul) hnull]
  · have hv := GAMMAX_MCELL1 V (mcell1 V ul) ul hs hp hb rfl hnull
    have hv1 := MCELL1_VOL V (mcell1 V ul) ul hs hp hb rfl hnull
    -- the solid angle is nonnegative (three times a volume over a positive cube)
    have hsolnn : 0 ≤ sol (elV ul 0) (mcell1 V ul) := by
      have hvolnn : 0 ≤ volume.real (mcell1 V ul) := by
        rw [Measure.real_def]
        exact ENNReal.toReal_nonneg
      have hpos : (0:ℝ) < Real.sqrt 2 ^ 3 / 3 := by positivity
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      have hform : sol (elV ul 0) (mcell1 V ul)
          = volume.real (mcell1 V ul) / (Real.sqrt 2 ^ 3 / 3) := by
        rw [hv1]
        field_simp
      rw [hform]
      exact div_nonneg hvolnn (le_of_lt hpos)
    have h8 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
      have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
        Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      rw [show (3:ℕ) = 2 + 1 from rfl, pow_add, pow_two, pow_one, h2sq]
    have hmm : mm1 < Real.pi * Real.sqrt 2 / 3 := by
      have hH := HJKDESR1a_1cell
      linarith
    have hdiff : 0 < Real.sqrt 2 ^ 3 / 3 - 2 * mm1 / Real.pi := by
      rw [h8]
      have h2' : (3:ℝ) * mm1 < Real.pi * Real.sqrt 2 := by linarith
      have hdiv : 2 * mm1 / Real.pi < 2 * Real.sqrt 2 / 3 := by
        refine div_lt_iff₀ Real.pi_pos |>.2 ?_
        nlinarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
      linarith
    have hkey : sol (elV ul 0) (mcell1 V ul)
        * (Real.sqrt 2 ^ 3 / 3 - 2 * mm1 / Real.pi)
        = Real.sqrt 2 ^ 3 / 3 * sol (elV ul 0) (mcell1 V ul)
          - 2 * mm1 / Real.pi * sol (elV ul 0) (mcell1 V ul) := by ring
    rw [ge_iff_le, hv, hv1, ← hkey]
    exact mul_nonneg hsolnn hdiff.le

end Kepler.Text
