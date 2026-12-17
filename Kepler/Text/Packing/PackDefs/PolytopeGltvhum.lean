module

public import Kepler.Text.Packing.PackDefs.VoronoiHalfspace
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Packing.PackingJGXZYGW
public import Kepler.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Compact Polyhedra, Rogers Covering (`GLTVHUM_concl`), and `ODIGPXU`

Compact polyhedra are polytopes (`POLYTOPE_VORONOI_LIST`), the Rogers covering
theorem `GLTVHUM_concl` (`Rogers.hl:1152`), and the `ODIGPXU` / `AFF_DIM_FINITE_UNION_LE`
dimension kit supporting `DUUNHOR_concl`.
-/

set_option maxHeartbeats 5000000

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

private def bis (u v : V3) : Set V3 := {x | dist x u = dist x v}

/-! ### §4.5 Polytope kit: compact polyhedra are polytopes (`polytope.ml:531`) -/

/-- The supremum of a nonempty bounded-above closed set of reals belongs to the set. -/
private theorem p2g_sSup_mem_closed (I : Set ℝ) (hne : I.Nonempty) (hbdd : BddAbove I)
    (hcl : IsClosed I) : sSup I ∈ I := by
  by_contra hnot
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl (sSup I) (by
    simpa using hnot)
  have hbound : ∀ x ∈ I, x ≤ sSup I - ε := by
    intro x hx
    have hxle : x ≤ sSup I := le_csSup hbdd hx
    have hlt : x < sSup I := by
      rcases eq_or_lt_of_le hxle with he | hl
      · exact absurd (he ▸ hx) hnot
      · exact hl
    have hballmem : x ∉ Metric.ball (sSup I) ε := fun hm => hball hm hx
    have hdist : ε ≤ dist x (sSup I) :=
      le_of_not_gt fun hlt' => hballmem (Metric.mem_ball.2 hlt')
    rw [Real.dist_eq, abs_of_neg (by linarith)] at hdist
    linarith
  have hsup := csSup_le hne hbound
  linarith

/-- Every point of a compact polyhedron lies in `convexHull ℝ ({p0} ∪ f)` for some facet `f` (or equals `p0`). -/
private theorem p2g_mem_hull_insert_facet (s : Set V3) (p0 v : V3)
    (hsp : polyhedron s) (hcomp : _root_.IsCompact s) (hp0 : p0 ∈ s) (hv : v ∈ s) :
    v = p0 ∨ ∃ f : Set V3, FacetOf f s ∧ v ∈ convexHull ℝ (insert p0 f) := by
  classical
  by_cases hv0 : v = p0
  · exact Or.inl hv0
  · right
    have hdnz : v - p0 ≠ 0 := sub_ne_zero.2 hv0
    have hnormpos : (0 : ℝ) < ‖v - p0‖ := norm_pos_iff.2 hdnz
    have hcont : Continuous fun t : ℝ => p0 + t • (v - p0) := by fun_prop
    have hIcl : IsClosed {t : ℝ | p0 + t • (v - p0) ∈ s} :=
      (IsCompact.isClosed hcomp).preimage hcont
    have hone : (1 : ℝ) ∈ {t : ℝ | p0 + t • (v - p0) ∈ s} := by
      simp only [Set.mem_setOf_eq, one_smul, add_sub_cancel]
      exact hv
    have hzero : (0 : ℝ) ∈ {t : ℝ | p0 + t • (v - p0) ∈ s} := by
      simp only [Set.mem_setOf_eq, zero_smul, add_zero]
      exact hp0
    have hbdd : BddAbove {t : ℝ | p0 + t • (v - p0) ∈ s} := by
      obtain ⟨C, hC⟩ := IsCompact.exists_isMaxOn hcomp ⟨p0, hp0⟩
        (f := fun x : V3 => ‖x‖) (by fun_prop)
      refine ⟨(2 * ‖C‖) / ‖v - p0‖, ?_⟩
      intro t ht
      have hC0 : ‖p0‖ ≤ ‖C‖ := hC.2 hp0
      have h1 : ‖t • (v - p0)‖ ≤ ‖C‖ + ‖p0‖ := by
        have h2 : ‖t • (v - p0)‖ = ‖(p0 + t • (v - p0)) - p0‖ := by
          rw [add_sub_cancel_left]
        rw [h2]
        calc ‖(p0 + t • (v - p0)) - p0‖ ≤ ‖p0 + t • (v - p0)‖ + ‖p0‖ := norm_sub_le _ _
          _ ≤ ‖C‖ + ‖p0‖ := by
              exact add_le_add (hC.2 ht) (le_refl _)
      have h3 : |t| * ‖v - p0‖ ≤ ‖C‖ + ‖p0‖ := by
        rw [norm_smul, Real.norm_eq_abs] at h1
        exact h1
      have h4 : t * ‖v - p0‖ ≤ ‖C‖ + ‖p0‖ := by
        rcases abs_choice t with hc | hc
        · rw [← hc]
          exact h3
        · have ht0 : t ≤ 0 := by
            have habs : 0 ≤ |t| := abs_nonneg t
            linarith
          have hd0 : 0 ≤ ‖v - p0‖ := norm_nonneg _
          have hS0 : 0 ≤ ‖C‖ + ‖p0‖ := by
            have h1' : 0 ≤ ‖C‖ := norm_nonneg _
            have h2' : 0 ≤ ‖p0‖ := norm_nonneg _
            linarith
          nlinarith
      exact (le_div_iff₀ hnormpos).2 (by linarith)
    set T := sSup {t : ℝ | p0 + t • (v - p0) ∈ s} with hTdef
    have hTmem : p0 + T • (v - p0) ∈ s :=
      hTdef ▸ p2g_sSup_mem_closed _ ⟨0, hzero⟩ hbdd hIcl
    have hT1 : (1 : ℝ) ≤ T := le_csSup hbdd hone
    -- the farthest point of the polytope on the ray is not in the relative interior
    have haff : ∀ r : ℝ, p0 + r • (v - p0) ∈ (affineSpan ℝ s : Set V3) := by
      intro r
      have hA0 : p0 ∈ (affineSpan ℝ s : Set V3) := subset_affineSpan ℝ s hp0
      have hdir : (v - p0 : V3) ∈ (affineSpan ℝ s).direction := by
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hv hp0
      have hv2 := AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ r hdir) hA0
      rw [vadd_eq_add, add_comm] at hv2
      exact hv2
    have hwint : p0 + T • (v - p0) ∉ intrinsicInterior ℝ s := by
      intro hm
      obtain ⟨-, ε, hε, hball⟩ := mem_rint_iff.1 hm
      have hpos : 0 < ε / (2 * ‖v - p0‖) := by
        apply div_pos hε
        linarith
      have hd : dist (p0 + (T + ε / (2 * ‖v - p0‖)) • (v - p0))
          (p0 + T • (v - p0)) < ε := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
        field_simp
        linarith
      have hmem : (T + ε / (2 * ‖v - p0‖)) ∈
          {t : ℝ | p0 + t • (v - p0) ∈ s} :=
        Set.mem_setOf.2 (hball ⟨hd, haff _⟩)
      have hle := le_csSup hbdd hmem
      linarith
    rw [RELATIVE_INTERIOR_OF_POLYHEDRON hsp] at hwint
    have hU : p0 + T • (v - p0) ∈ ⋃₀ {f : Set V3 | FacetOf f s} := by
      by_contra hcon
      exact hwint ((Set.mem_sdiff _).2 ⟨hTmem, hcon⟩)
    obtain ⟨f, hf, hwf⟩ := Set.mem_sUnion.1 hU
    refine ⟨f, hf, ?_⟩
    have hTpos : (0 : ℝ) < T := by linarith
    have hseg : v ∈ convexHull ℝ {p0, p0 + T • (v - p0)} := by
      rw [convexHull_pair, segment_eq_image' ℝ p0 (p0 + T • (v - p0))]
      have hθ1 : (0:ℝ) ≤ 1 / T := div_nonneg (by norm_num) hTpos.le
      have hθ2 : 1 / T ≤ 1 := (div_le_one hTpos).2 hT1
      refine ⟨1 / T, ⟨hθ1, hθ2⟩, ?_⟩
      show p0 + (1 / T) • ((p0 + T • (v - p0)) - p0) = v
      rw [add_sub_cancel_left, smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hTpos),
        one_smul, add_sub_cancel]
    refine convexHull_mono ?_ hseg
    intro z hz
    rcases Set.mem_insert_iff.1 hz with hz | hz
    · subst hz
      exact Set.mem_insert z f
    · subst hz
      exact Set.mem_insert_of_mem _ hwf

/-- `convexHull ℝ (A ∪ convexHull ℝ B) = convexHull ℝ (A ∪ B)`. -/
private theorem p2g_convexHull_union_hull (A B : Set V3) :
    convexHull ℝ (A ∪ convexHull ℝ B) = convexHull ℝ (A ∪ B) := by
  refine subset_antisymm ?_ ?_
  · refine convexHull_min ?_ (convex_convexHull ℝ (A ∪ B))
    intro z hz
    simp only [Set.mem_union] at hz
    rcases hz with hz | hz
    · exact subset_convexHull ℝ (A ∪ B) (Set.mem_union_left _ hz)
    · exact (convexHull_mono (Set.subset_union_right : B ⊆ A ∪ B)) hz
  · refine convexHull_min ?_ (convex_convexHull ℝ (A ∪ convexHull ℝ B))
    intro z hz
    simp only [Set.mem_union] at hz
    rcases hz with hz | hz
    · exact subset_convexHull ℝ (A ∪ convexHull ℝ B) (Set.mem_union_left _ hz)
    · exact subset_convexHull ℝ (A ∪ convexHull ℝ B)
        (Set.mem_union_right _ (subset_convexHull ℝ B hz))

/-- Every nonempty set has `0 ≤ affDim s`. -/
private theorem p2g_affDim_of_nonempty {s : Set V3} (hs : s ≠ ∅) : 0 ≤ affDim s := by
  by_cases h0 : s = ∅
  · exact absurd h0 hs
  · rw [affDim, if_neg h0]
    exact Nat.cast_nonneg _

/-- Compact polyhedra are polytopes, proved by strong induction on `affDim`. -/
private theorem p2g_polytope_of_compact_polyhedron_aux :
    ∀ (d : ℕ) (s : Set V3), polyhedron s → _root_.IsCompact s → affDim s ≤ (d : ℤ) →
      polytope s := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro s hsp hcomp hle
    classical
    by_cases hs0 : s = ∅
    · rw [hs0]
      exact ⟨∅, Set.finite_empty, by rw [convexHull_empty]⟩
    obtain ⟨p₀, hp₀s⟩ := Set.nonempty_iff_ne_empty.2 hs0
    have hconv : Convex ℝ s := POLYHEDRON_IMP_CONVEX hsp
    by_cases hsingle : ∀ v ∈ s, v = p₀
    · refine ⟨{p₀}, Set.finite_singleton _, ?_⟩
      rw [convexHull_singleton]
      exact (Set.eq_singleton_iff_unique_mem.2 ⟨hp₀s, hsingle⟩).symm
    · have hfacetsfin : {f : Set V3 | FacetOf f s}.Finite :=
        Set.Finite.subset (FINITE_POLYHEDRON_FACES hsp) fun f hf => hf.1
      have hfacpoly : ∀ f ∈ {f : Set V3 | FacetOf f s}, polytope f := by
        intro f hf
        have hfne : f ≠ ∅ := hf.2.1
        have hfp : polyhedron f := FACE_OF_POLYHEDRON_POLYHEDRON hsp hf.1
        have hfc : _root_.IsCompact f :=
          Metric.isCompact_of_isClosed_isBounded (POLYHEDRON_IMP_CLOSED hfp)
            (hcomp.isBounded.subset hf.1.1)
        have hf0 : 0 ≤ affDim f := p2g_affDim_of_nonempty hfne
        have hfd : affDim f = affDim s - 1 := hf.2.2
        have hfl : affDim f ≤ ((d - 1 : ℕ) : ℤ) := by
          have h3 : affDim s ≤ (d : ℤ) := hle
          omega
        exact ih (d - 1) (by omega) f hfp hfc hfl
      obtain ⟨Gfam, hG1, hG2⟩ : ∃ Gfam : Set V3 → Set V3,
          (∀ f : Set V3, f ∈ {f : Set V3 | FacetOf f s} → (Gfam f).Finite) ∧
          (∀ f : Set V3, f ∈ {f : Set V3 | FacetOf f s} → convexHull ℝ (Gfam f) = f) := by
        refine ⟨fun f => if hf : f ∈ {f : Set V3 | FacetOf f s} then (hfacpoly f hf).choose
          else ∅, ?_, ?_⟩
        · intro f hf
          show (if hf : f ∈ {f : Set V3 | FacetOf f s} then (hfacpoly f hf).choose else ∅).Finite
          rw [dif_pos hf]
          exact (hfacpoly f hf).choose_spec.1
        · intro f hf
          show (convexHull ℝ (if hf : f ∈ {f : Set V3 | FacetOf f s} then (hfacpoly f hf).choose
            else ∅) = f)
          rw [dif_pos hf]
          exact (hfacpoly f hf).choose_spec.2
      set Fam : Set (Set V3) := Gfam '' {f : Set V3 | FacetOf f s} with hFamdef
      have hFamfin : Fam.Finite := hfacetsfin.image Gfam
      have hFamsubfin : ∀ T ∈ Fam, T.Finite := by
        rintro T ⟨f, hf, rfl⟩
        exact hG1 f hf
      have hGfin : (insert p₀ (⋃₀ Fam)).Finite :=
        Set.Finite.insert p₀ (hFamfin.sUnion hFamsubfin)
      refine ⟨insert p₀ (⋃₀ Fam), hGfin, ?_⟩
      refine subset_antisymm (convexHull_min ?_ hconv) ?_
      · intro z hz
        rcases Set.mem_insert_iff.1 hz with rfl | hz
        · exact hp₀s
        · obtain ⟨T, ⟨f, hf, rfl⟩, hzT⟩ := Set.mem_sUnion.1 hz
          have hz2 : z ∈ convexHull ℝ (Gfam f) := subset_convexHull ℝ (Gfam f) hzT
          rw [hG2 f hf] at hz2
          exact hf.1.1 hz2
      · intro v hv
        by_cases hv0 : v = p₀
        · rw [hv0]
          exact subset_convexHull ℝ _ (Set.mem_insert p₀ _)
        · obtain ⟨f, hf, hvf⟩ :=
            (p2g_mem_hull_insert_facet s p₀ v hsp hcomp hp₀s hv).resolve_left hv0
          have hfF : convexHull ℝ (insert p₀ f) =
              convexHull ℝ (insert p₀ (Gfam f)) := by
            conv_lhs => rw [← hG2 f hf]
            rw [Set.insert_eq, p2g_convexHull_union_hull, ← Set.insert_eq]
          refine convexHull_mono ?_ (hfF ▸ hvf)
          intro z hz
          rcases Set.mem_insert_iff.1 hz with rfl | hz
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _
              (Set.mem_sUnion.2 ⟨Gfam f, ⟨f, hf, rfl⟩, hz⟩)

/-- Every compact polyhedron is a polytope (`polytope.ml:531`). -/
private theorem p2g_polytope_of_compact_polyhedron {s : Set V3} (hsp : polyhedron s)
    (hcomp : _root_.IsCompact s) : polytope s := by
  by_cases hs0 : s = ∅
  · rw [hs0]
    exact ⟨∅, Set.finite_empty, by rw [convexHull_empty]⟩
  · have hd0 : 0 ≤ affDim s := p2g_affDim_of_nonempty hs0
    have hdm : affDim s = ((affDim s).toNat : ℤ) := (Int.toNat_of_nonneg hd0).symm
    exact p2g_polytope_of_compact_polyhedron_aux (affDim s).toNat s hsp hcomp (le_of_eq hdm)

/-- pack3.hl:1274 `HD_IN_SET_OF_LIST`. -/
theorem p2g_HD_IN_SET_OF_LIST (ul : List V3) (h : 1 ≤ ul.length) :
    hdV ul ∈ setOfList ul := by
  cases ul with
  | nil => simp at h
  | cons a t => simp [setOfList, hdV]

/-- Closedness of `voronoiList V ul` for `1 ≤ ul.length`. -/
private theorem p2g_isClosed_voronoiList (V : Set V3) (ul : List V3) :
    IsClosed (voronoiList V ul) := by
  rw [voronoiList, voronoiSet]
  refine isClosed_sInter ?_
  rintro t ⟨w, -, rfl⟩
  exact p2g_CLOSED_VORONOI_CLOSED V w

/-- Boundedness of `voronoiList V ul` under saturation and `1 ≤ ul.length`. -/
private theorem p2g_bounded_voronoiList_of_len (V : Set V3) (ul : List V3) (hs : saturated V)
    (hlen : 1 ≤ ul.length) : Bornology.IsBounded (voronoiList V ul) := by
  refine (Metric.isBounded_ball (x := hdV ul) (r := (2 : ℕ))).subset fun x hx => ?_
  have hmem := hx (voronoiClosed V (hdV ul)) ⟨hdV ul, p2g_HD_IN_SET_OF_LIST ul hlen, rfl⟩
  exact Metric.mem_ball.2 (p2g_VORONOI_BALL2 V (hdV ul) hs hmem)

/-- pack3.hl:80 `LENGTH_IMP_CONS`. -/
private theorem p2g_LENGTH_IMP_CONS (l : List V3) (h : 1 ≤ l.length) :
    ∃ (hd : V3) (tl : List V3), l = hd :: tl := by
  cases l with
  | nil => simp at h
  | cons a t => exact ⟨a, t, rfl⟩

/-- HOL `POLYTOPE_VORONOI_LIST` (`pack3.hl:2355`). -/
private theorem p2g_POLYTOPE_VORONOI_LIST (V : Set V3) (ul : List V3) (hV : Packing V)
    (hs : saturated V) (hsub : setOfList ul ⊆ V) (hne : ul ≠ []) :
    polytope (voronoiList V ul) := by
  obtain ⟨h, t, hcons⟩ := p2g_LENGTH_IMP_CONS ul (by
    cases ul with
    | nil => exact absurd rfl hne
    | cons a t => simp)
  subst hcons
  have hVh : h ∈ V := hsub (by simp [setOfList])
  have hsp : polyhedron (voronoiList V (h :: t)) :=
    p2g_POLYHEDRON_VORONOI_LIST V (h :: t) hV hs hsub
  have hcl : IsClosed (voronoiList V (h :: t)) := p2g_isClosed_voronoiList V (h :: t)
  have hbdd : Bornology.IsBounded (voronoiList V (h :: t)) :=
    p2g_bounded_voronoiList_of_len V (h :: t) hs (by simp)
  have hcomp : _root_.IsCompact (voronoiList V (h :: t)) :=
    Metric.isCompact_of_isClosed_isBounded hcl hbdd
  exact p2g_polytope_of_compact_polyhedron hsp hcomp

/-- pack3.hl:2355 `POLYTOPE_VORONOI_LIST_BARV`.Self-contained copy. -/
private theorem p2g_POLYTOPE_VORONOI_LIST_BARV (V : Set V3) (ul : List V3) (k : ℕ)
    (hV : Packing V) (hs : saturated V) (hbar : barV V k ul) :
    polytope (voronoiList V ul) := by
  have hbl := hbar.1
  exact p2g_POLYTOPE_VORONOI_LIST V ul hV hs (p2g_BARV_SUBSET V k ul hbar) (by
    intro h0
    simp [h0] at hbl)

/-- Any set with `0 < affDim s` contains two distinct points. -/
private theorem p2g_two_distinct_of_affDim_pos {s : Set V3} (hsne : s.Nonempty)
    (hdim : 0 < affDim s) : ∃ x ∈ s, ∃ y ∈ s, x ≠ y := by
  by_contra hall
  push_neg at hall
  obtain ⟨x₀, hx₀⟩ := hsne
  have hseq : s = {x₀} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hx₀, fun z hz => hall z hz x₀ hx₀⟩
  rw [hseq, affDim_singleton] at hdim
  omega

/-- A compact polyhedron of positive dimension equals the union of `convexHull ℝ ({p} ∪ f)` over its facets `f`. -/
private theorem p2g_union_convex_hull_facets (s : Set V3) (p : V3) (hsp : polyhedron s)
    (hcomp : _root_.IsCompact s) (hdim : 0 < affDim s) (hp : p ∈ s) :
    s = ⋃₀ {convexHull ℝ (insert p f) | f ∈ {f : Set V3 | FacetOf f s}} := by
  classical
  have hsne : s.Nonempty := ⟨p, hp⟩
  have hconv : Convex ℝ s := POLYHEDRON_IMP_CONVEX hsp
  obtain ⟨x, hx, y, hy, hxy⟩ := p2g_two_distinct_of_affDim_pos hsne hdim
  have hfacet : ∃ f : Set V3, FacetOf f s := by
    rcases eq_or_ne x p with hx0 | hx0
    · obtain ⟨f, hf, -⟩ := (p2g_mem_hull_insert_facet s p y hsp hcomp hp hy).resolve_left
        (fun heq => hxy (by rw [hx0]; exact heq.symm))
      exact ⟨f, hf⟩
    · obtain ⟨f, hf, -⟩ := (p2g_mem_hull_insert_facet s p x hsp hcomp hp hx).resolve_left hx0
      exact ⟨f, hf⟩
  ext v
  constructor
  · intro hv
    by_cases hv0 : v = p
    · obtain ⟨f, hf⟩ := hfacet
      rw [hv0]
      exact Set.mem_sUnion.2 ⟨convexHull ℝ (insert p f), ⟨f, hf, rfl⟩,
        subset_convexHull ℝ _ (Set.mem_insert p f)⟩
    · obtain ⟨f, hf, hvm⟩ :=
        (p2g_mem_hull_insert_facet s p v hsp hcomp hp hv).resolve_left hv0
      exact Set.mem_sUnion.2 ⟨convexHull ℝ (insert p f), ⟨f, hf, rfl⟩, hvm⟩
  · rintro ⟨T, ⟨f, hf, rfl⟩, hvT⟩
    have hsub : insert p f ⊆ s := by
      intro z hz
      rcases Set.mem_insert_iff.1 hz with hz | hz
      · rw [hz]; exact hp
      · exact hf.1.1 hz
    exact convexHull_min hsub hconv hvT

/-- HOL `VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS` (`Rogers.hl:694`). -/
private theorem p2g_VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS (V : Set V3) (ul : List V3)
    (k : ℕ) (p : V3) (hP : Packing V) (hs : saturated V) (hbar : barV V k ul) (hk3 : k < 3)
    (hp : p ∈ voronoiList V ul) :
    voronoiList V ul =
      ⋃₀ {convexHull ℝ (insert p (voronoiList V vl)) | vl ∈ {vl : List V3 |
        barV V (k + 1) vl ∧ truncateSimplex k vl = ul}} := by
  classical
  have hcomp : _root_.IsCompact (voronoiList V ul) :=
    POLYTOPE_IMP_COMPACT (p2g_POLYTOPE_VORONOI_LIST_BARV V ul k hP hs hbar)
  have hsp : polyhedron (voronoiList V ul) :=
    p2g_POLYHEDRON_VORONOI_LIST V ul hP hs (p2g_BARV_SUBSET V k ul hbar)
  have hdim : 0 < affDim (voronoiList V ul) := by
    rw [p2g_AFF_DIM_VORONOI_LIST V ul k hbar]
    omega
  have hmain := p2g_union_convex_hull_facets (voronoiList V ul) p hsp hcomp hdim hp
  have hfam : {convexHull ℝ (insert p f) | f ∈ {f : Set V3 |
      FacetOf f (voronoiList V ul)}} =
      {convexHull ℝ (insert p (voronoiList V vl)) | vl ∈ {vl : List V3 |
        barV V (k + 1) vl ∧ truncateSimplex k vl = ul}} := by
    ext T
    constructor
    · rintro ⟨f, hf, hTeq⟩
      obtain ⟨vl, hvl1, hvl2, hvl3⟩ := (p2g_IDBEZAL V ul k f hs hP hbar hk3).mp hf
      exact ⟨vl, ⟨hvl2, hvl3⟩, by rw [← hTeq, hvl1]⟩
    · rintro ⟨vl, hmem, hTeq⟩
      obtain ⟨hvl2, hvl3⟩ := hmem
      have hf : FacetOf (voronoiList V vl) (voronoiList V ul) :=
        (p2g_IDBEZAL V ul k (voronoiList V vl) hs hP hbar hk3).mpr ⟨vl, rfl, hvl2, hvl3⟩
      exact ⟨voronoiList V vl, hf, by rw [hTeq]⟩
  rw [hmain, hfam]

/-! ### §5 `sUnion` bookkeeping and `GLTVHUM_lemma1` (`Rogers.hl:826`) -/

/-- Congruence for `sUnion` over an imaged family. -/
private theorem p2g_sUnion_image_congr {α : Type*} {F : Set α} {f g : α → Set V3}
    (h : ∀ x ∈ F, f x = g x) : ⋃₀ {f x | x ∈ F} = ⋃₀ {g x | x ∈ F} := by
  ext z
  simp only [Set.mem_sUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨T, hT, hz⟩
    obtain ⟨x, hx, rfl⟩ := hT
    exact ⟨g x, ⟨x, hx, rfl⟩, h x hx ▸ hz⟩
  · rintro ⟨T, hT, hz⟩
    obtain ⟨x, hx, rfl⟩ := hT
    exact ⟨f x, ⟨x, hx, rfl⟩, (h x hx).symm ▸ hz⟩

/-- Star lemma (`convex1.ml:2999`): `convexHull` distributes over a convex `sUnion`. -/
private theorem p2g_convexHull_sUnion_left (S : Set V3) (𝒞 : Set (Set V3))
    (hne : 𝒞.Nonempty) (hconv : Convex ℝ (⋃₀ 𝒞)) :
    convexHull ℝ (S ∪ ⋃₀ 𝒞) = ⋃₀ {convexHull ℝ (S ∪ c) | c ∈ 𝒞} := by
  classical
  obtain ⟨c₀, hc₀⟩ := hne
  refine subset_antisymm ?_ ?_
  · -- the hull is inside the union of the pairwise hulls
    intro x hx
    by_cases hSe : S.Nonempty
    · by_cases hUe : (⋃₀ 𝒞).Nonempty
      · have hxj : x ∈ convexJoin ℝ (convexHull ℝ S) (convexHull ℝ (⋃₀ 𝒞)) := by
          rw [← convexHull_union hSe hUe]
          exact hx
        obtain ⟨p, hp, q, hq, hseg⟩ := mem_convexJoin.1 hxj
        have hqU : q ∈ ⋃₀ 𝒞 := hconv.convexHull_eq ▸ hq
        obtain ⟨c₁, hc₁, hqc₁⟩ := Set.mem_sUnion.1 hqU
        refine ⟨convexHull ℝ (S ∪ c₁), ⟨c₁, hc₁, rfl⟩, ?_⟩
        obtain ⟨θ, ϑ, hθ0, hϑ0, hsum, hxq⟩ := hseg
        refine (convex_iff_segment_subset.1 (convex_convexHull ℝ (S ∪ c₁))
          ((convexHull_mono (Set.subset_union_left : S ⊆ S ∪ c₁)) hp)
          (subset_convexHull ℝ _ (Set.mem_union_right _ hqc₁))) ?_
        rw [segment_eq_image]
        refine (Set.mem_image _ _ _).2 ⟨ϑ, ⟨hϑ0, by linarith⟩, ?_⟩
        show (1 - ϑ) • p + ϑ • q = x
        rw [show 1 - ϑ = θ from by linarith]
        exact hxq
      · have hU0 : ⋃₀ 𝒞 = ∅ := Set.not_nonempty_iff_eq_empty.1 hUe
        rw [hU0, Set.union_empty] at hx
        exact ⟨convexHull ℝ (S ∪ c₀), ⟨c₀, hc₀, rfl⟩,
          (convexHull_mono (Set.subset_union_left : S ⊆ S ∪ c₀)) hx⟩
    · have hSe0 : S = ∅ := Set.not_nonempty_iff_eq_empty.1 hSe
      have hx2 : x ∈ convexHull ℝ (⋃₀ 𝒞) := by
        rw [hSe0, Set.empty_union] at hx
        exact hx
      have hx3 : x ∈ ⋃₀ 𝒞 := hconv.convexHull_eq ▸ hx2
      obtain ⟨c₁, hc₁, xc₁⟩ := Set.mem_sUnion.1 hx3
      exact ⟨convexHull ℝ (S ∪ c₁), ⟨c₁, hc₁, rfl⟩, by
        rw [hSe0, Set.empty_union]
        exact subset_convexHull ℝ c₁ xc₁⟩
  · -- each member hull (S ∪ c) is inside the hull
    rintro x ⟨T, hT, hx⟩
    obtain ⟨c, hc, rfl⟩ := hT
    exact (convexHull_mono (Set.union_subset_union (Subset.refl _)
      (Set.subset_sUnion_of_mem hc))) hx

/-- Step lemma (C) of `GLTVHUM_lemma1`. -/
private theorem p2g_gltvhum_union_g (V : Set V3) (wl : List V3) (k : ℕ) (hP : Packing V)
    (hs : saturated V) (hk3 : k < 3) (hbar : barV V k wl) :
    ⋃₀ {convexHull ℝ (insert (omegaListN V vl k) (voronoiList V vl)) | vl ∈
      {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} =
    voronoiList V wl := by
  have hp : omegaListN V wl k ∈ voronoiList V wl := by
    have h1 := p2g_OMEGA_LIST_N_IN_VORONOI_LIST V wl k k hbar (le_refl k)
    rwa [p2g_TRUNCATE_SIMPLEX_REFL k wl hbar.1] at h1
  rw [p2g_VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS V wl k (omegaListN V wl k) hP hs hbar
    hk3 hp]
  ext T
  simp only [Set.mem_sUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, hT, hx⟩
    obtain ⟨vl, hbarvl, hts, rfl⟩ := hT
    obtain ⟨hbarvl, hts⟩ := hbarvl
    have homega : omegaListN V vl k = omegaListN V wl k := by
      have hlen : vl.length = k + 2 := hbarvl.1
      have h5 := p2g_OMEGA_LIST_N_LEMMA V vl k 0 (by omega)
      rw [Nat.add_zero, hts] at h5
      exact h5
    rw [homega] at hx
    refine ⟨convexHull ℝ (insert (omegaListN V wl k) (voronoiList V vl)),
      Set.mem_setOf.2 ⟨vl, ⟨hbarvl, hts⟩, rfl⟩, hx⟩
  · rintro ⟨t, hT, hx⟩
    obtain ⟨vl, hbarvl, hts, rfl⟩ := hT
    obtain ⟨hbarvl, hts⟩ := hbarvl
    have homega : omegaListN V vl k = omegaListN V wl k := by
      have hlen : vl.length = k + 2 := hbarvl.1
      have h5 := p2g_OMEGA_LIST_N_LEMMA V vl k 0 (by omega)
      rw [Nat.add_zero, hts] at h5
      exact h5
    rw [← homega] at hx
    refine ⟨convexHull ℝ (insert (omegaListN V vl k) (voronoiList V vl)),
      Set.mem_setOf.2 ⟨vl, ⟨hbarvl, hts⟩, rfl⟩, hx⟩

/-- Splitting the `j..k+1` omega-window image. -/
private theorem p2g_image_Icc_succ (f : ℕ → V3) (j k : ℕ) (hjk : j ≤ k) :
    {f i | i ∈ Finset.Icc j (k - 1)} ∪ {f k} = {f i | i ∈ Finset.Icc j k} := by
  ext x
  simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, Finset.mem_Icc]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨k, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rcases eq_or_ne i k with rfl | hik
    · exact Or.inr rfl
    · exact Or.inl ⟨i, by omega, rfl⟩

/-- Reindexing an iterated `sUnion` via `image`. -/
private theorem p2g_sUnion_image_image {α β : Type*} {F : Set α} (g : α → β)
    (h : β → Set V3) :
    ⋃₀ {h (g x) | x ∈ F} = ⋃₀ {h y | y ∈ {g x | x ∈ F}} := by
  ext z
  simp only [Set.mem_sUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨T, ⟨x, hxF, rfl⟩, hzT⟩
    exact ⟨h (g x), ⟨g x, ⟨x, hxF, rfl⟩, rfl⟩, hzT⟩
  · rintro ⟨T, ⟨y, ⟨x, hxF, rfl⟩, rfl⟩, hzT⟩
    exact ⟨h (g x), ⟨x, hxF, rfl⟩, hzT⟩

/-- Collapsing `sUnion` over a singleton index set. -/
private theorem p2g_sUnion_singleton_image {α : Type*} (q : α → Set V3) (a : α) :
    ⋃₀ {q v | v ∈ ({a} : Set α)} = q a := by
  ext z
  simp only [Set.mem_sUnion, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨T, ⟨v, rfl, rfl⟩, hzT⟩
    exact hzT
  · intro hz
    exact ⟨q a, ⟨a, rfl, rfl⟩, hz⟩

/-- Step lemma (A) of `GLTVHUM_lemma1` (`Rogers.hl:905-942`). -/
private theorem p2g_union_split (V : Set V3) (ul : List V3) (j k : ℕ) (hjk : j ≤ k)
    (Q : List V3 → Set V3) :
    ⋃₀ {Q vl | vl ∈ {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex j vl = ul}} =
    ⋃₀ {⋃₀ {Q vl | vl ∈ {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} |
      wl ∈ {wl : List V3 | barV V k wl ∧ truncateSimplex j wl = ul}} := by
  classical
  ext z
  simp only [Set.mem_sUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨T, ⟨vl, ⟨hb, ht⟩, rfl⟩, hzT⟩
    have hlen : vl.length = k + 2 := hb.1
    have hbart : barV V k (truncateSimplex k vl) :=
      p2g_TRUNCATE_SIMPLEX_BARV V k (k + 1) vl hb (by omega)
    have htwl : truncateSimplex j (truncateSimplex k vl) = ul := by
      rw [p2g_TRUNCATE_TRUNCATE_SIMPLEX vl j k hjk (by omega)]
      exact ht
    refine ⟨⋃₀ {Q v | v ∈ {v : List V3 | barV V (k + 1) v ∧
      truncateSimplex k v = truncateSimplex k vl}},
      ⟨truncateSimplex k vl, ⟨hbart, htwl⟩, rfl⟩, ?_⟩
    exact ⟨Q vl, ⟨vl, ⟨hb, rfl⟩, rfl⟩, hzT⟩
  · rintro ⟨W, ⟨wl, ⟨hbw, htw⟩, rfl⟩, hzW⟩
    obtain ⟨T, ⟨v, ⟨hb, hvw⟩, rfl⟩, hzT⟩ := hzW
    have hlen : v.length = k + 2 := hb.1
    have htv : truncateSimplex j (truncateSimplex k v) = ul := by
      rw [hvw]
      exact htw
    exact ⟨Q v, ⟨v, ⟨hb,
      (p2g_TRUNCATE_TRUNCATE_SIMPLEX v j k hjk (by omega)).symm.trans htv⟩, rfl⟩, hzT⟩

/-- Rogers.hl:754 `NUMSEG_SUBSET_INDUCT`.Self-contained copy. -/
private theorem p2g_NUMSEG_SUBSET_INDUCT (s : Set ℕ) (a b : ℕ) (ha : a ∈ s)
    (hstep : ∀ k, a ≤ k → k + 1 ≤ b → k ∈ s → k + 1 ∈ s) :
    Set.Icc a b ⊆ s := by
  intro m hm
  have key : ∀ n : ℕ, a ≤ n → n ≤ b → n ∈ s := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h1 h2
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · subst heq
        exact ha
      · have h5 : n - 1 ∈ s := ih (n - 1) (by omega) (by omega) (by omega)
        have h6 : n - 1 + 1 = n := by omega
        rw [← h6]
        exact hstep (n - 1) (by omega) (by omega) h5
  exact key m hm.1 hm.2

/-- HOL `BARV_EXISTS` (`Rogers.hl:778`): every `barV V k ul` with `k < 3` extends to `k + 1`. -/
private theorem p2g_BARV_EXISTS (V : Set V3) (wl : List V3) (k : ℕ) (hP : Packing V)
    (hs : saturated V) (hk3 : k < 3) (hbar : barV V k wl) :
    ∃ vl : List V3, barV V (k + 1) vl ∧ truncateSimplex k vl = wl := by
  have hdim : 0 < affDim (voronoiList V wl) := by
    rw [p2g_AFF_DIM_VORONOI_LIST V wl k hbar]
    omega
  have hne : (voronoiList V wl).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [h0, affDim_empty] at hdim
    omega
  obtain ⟨p, hp⟩ := hne
  have hpmem : p ∈ ⋃₀ {convexHull ℝ (insert p (voronoiList V vl)) |
      vl ∈ {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} := by
    rw [← p2g_VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS V wl k p hP hs hbar hk3 hp]
    exact hp
  obtain ⟨T, hT, -⟩ := Set.mem_sUnion.1 hpmem
  obtain ⟨vl, hv, rfl⟩ := hT
  exact ⟨vl, hv.1, hv.2⟩


/-- HOL `GLTVHUM_lemma1` (`Rogers.hl:826`): inductive covering of `voronoiList V ul` by truncated cells. -/
private theorem p2g_GLTVHUM_lemma1 (V : Set V3) (ul : List V3) (j : ℕ) (hP : Packing V)
    (hs : saturated V) (hj : j < 3) (hbar : barV V j ul) :
    {k : ℕ | k ∈ (Finset.Icc j 3 : Set ℕ) ∧ voronoiList V ul =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (k - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 |
        barV V k vl ∧ truncateSimplex j vl = ul}}} = (Finset.Icc j 3 : Set ℕ) := by
  -- Induction on `k` via `NUMSEG_SUBSET_INDUCT`; at `k = j` the family is `{ul}`.
  -- (TRUNCATE_SIMPLEX_INITIAL_SUBLIST + TRUNCATE_SIMPLEX_REFL).
  have hclaim : ∀ vl : List V3, barV V j vl ∧ truncateSimplex j vl = ul ↔ vl = ul := by
    intro vl
    constructor
    · rintro ⟨hbarvl, hts⟩
      have h1 := (p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST j vl vl).2
        ⟨p2g_INITIAL_SUBLIST_REFL vl, hbarvl.1⟩
      exact (hts.symm.trans h1.1).symm
    · rintro rfl
      exact ⟨hbar, p2g_TRUNCATE_SIMPLEX_REFL _ _ hbar.1⟩
  -- Base case `k = j`: the family is `{ul}`.
  have hbase : voronoiList V ul =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (j - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 |
        barV V j vl ∧ truncateSimplex j vl = ul}} := by
    have hsingleton : {vl : List V3 | barV V j vl ∧ truncateSimplex j vl = ul} = {ul} := by
      ext v
      simpa only [Set.mem_setOf_eq, Set.mem_singleton_iff] using hclaim v
    rw [hsingleton, p2g_sUnion_singleton_image]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 (show ul.length = 1 from hbar.1)
      rw [p2g_VORONOI_LIST_SING, show (0 : ℕ) - 1 = 0 from by omega]
      have h0 : {omegaListN V [y] i | i ∈ Finset.Icc 0 0} = {y} := by
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Finset.mem_Icc]
        constructor
        · rintro ⟨i, hi1, hi2, rfl⟩
          rw [show i = 0 from by omega]
          rfl
        · rintro rfl
          exact ⟨0, by omega, rfl⟩
      rw [h0, Set.singleton_union,
        Set.insert_eq_of_mem (p2g_CENTER_IN_VORONOI_CELL V y).1,
        (p2g_CONVEX_VORONOI_CLOSED V y).convexHull_eq]
    · have hempty : Finset.Icc j (j - 1) = ∅ := Finset.Icc_eq_empty_iff.2 (by omega)
      have himge : {omegaListN V ul i | i ∈ Finset.Icc j (j - 1)} = (∅ : Set V3) := by
        rw [hempty]
        ext z
        simp
      rw [himge, Set.empty_union, (p2g_CONVEX_VORONOI_LIST V ul).convexHull_eq]
  -- Inductive step `k -> k + 1`: split, rearrange hulls/windows, apply star lemma, and close by IH.
  have hstep : ∀ k : ℕ, j ≤ k → k + 1 ≤ 3 →
      (voronoiList V ul =
        ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (k - 1)} ∪
          voronoiList V vl) | vl ∈ {vl : List V3 |
          barV V k vl ∧ truncateSimplex j vl = ul}}) →
      (voronoiList V ul =
        ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j k} ∪
          voronoiList V vl) | vl ∈ {vl : List V3 |
          barV V (k + 1) vl ∧ truncateSimplex j vl = ul}}) := by
    intro k hjk hk2 ih
    have hk3 : k < 3 := by omega
    -- (B) `hull (window ∪ cell) = hull (window' ∪ hull (ω_k insert cell))`
    have stepB : ∀ v : List V3,
        convexHull ℝ ({omegaListN V v i | i ∈ Finset.Icc j k} ∪ voronoiList V v) =
        convexHull ℝ ({omegaListN V v i | i ∈ Finset.Icc j (k - 1)} ∪
          convexHull ℝ (insert (omegaListN V v k) (voronoiList V v))) := by
      intro v
      rw [p2g_convexHull_union_hull, Set.insert_eq, ← Set.union_assoc,
        ← p2g_image_Icc_succ (omegaListN V v) j k hjk]
    -- Inner step (C)+(D): for fixed `wl` in `barV V k`, the union over `vl` equals `convexHull ℝ S_wl`.
    have wl2 : ∀ wl : List V3, barV V k wl →
        ⋃₀ {convexHull ℝ ({omegaListN V v i | i ∈ Finset.Icc j k} ∪ voronoiList V v) |
            v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}} =
        convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪
          voronoiList V wl) := by
      intro wl hbw
      have hkC := p2g_gltvhum_union_g V wl k hP hs hk3 hbw
      obtain ⟨v0, hv0, hv0t⟩ := p2g_BARV_EXISTS V wl k hP hs hk3 hbw
      have hne : ({convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)) |
          v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}} :
            Set (Set V3)).Nonempty :=
        ⟨convexHull ℝ (insert (omegaListN V v0 k) (voronoiList V v0)),
          ⟨v0, ⟨hv0, hv0t⟩, rfl⟩⟩
      have hconv : Convex ℝ (⋃₀ {convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)) |
          v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}}) := by
        rw [hkC]
        exact p2g_CONVEX_VORONOI_LIST V wl
      have hstar := p2g_convexHull_sUnion_left
        {omegaListN V wl i | i ∈ Finset.Icc j (k - 1)}
        {convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)) |
          v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}}
        hne hconv
      have hpt : ∀ v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl},
          convexHull ℝ ({omegaListN V v i | i ∈ Finset.Icc j k} ∪ voronoiList V v) =
          convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪
            convexHull ℝ (insert (omegaListN V v k) (voronoiList V v))) := by
        intro v hv
        obtain ⟨hb, htk⟩ := hv
        have hlen : v.length = k + 2 := hb.1
        rw [stepB v]
        have hom : ∀ i, j ≤ i → i ≤ k - 1 → omegaListN V v i = omegaListN V wl i := by
          intro i hi1 hi2
          have h5 := p2g_OMEGA_LIST_N_LEMMA V v i (k - i) (by omega)
          rw [show i + (k - i) = k from by omega] at h5
          rw [htk] at h5
          exact h5
        have himg : {omegaListN V v i | i ∈ Finset.Icc j (k - 1)} =
            {omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} := by
          ext z
          simp only [Set.mem_setOf_eq, Finset.mem_Icc]
          constructor
          · rintro ⟨i, hi, rfl⟩
            refine ⟨i, hi, ?_⟩
            rw [hom i hi.1 hi.2]
          · rintro ⟨i, hi, rfl⟩
            refine ⟨i, hi, ?_⟩
            rw [hom i hi.1 hi.2]
        rw [himg]
      exact (p2g_sUnion_image_congr hpt).trans
        ((p2g_sUnion_image_image
            (F := {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl})
            (fun v => convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)))
            (fun c => convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪ c))).trans
          (hstar.symm.trans (by rw [hkC])))
    -- Split by (A) and apply the inner step per `wl` to recover the IH.
    rw [p2g_union_split V ul j k hjk
      (fun vl => convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j k} ∪
        voronoiList V vl))]
    refine ih.trans (p2g_sUnion_image_congr ?_).symm
    intro wl hwl
    obtain ⟨hbw, -⟩ := hwl
    exact wl2 wl hbw
  ext k
  constructor
  · rintro ⟨hk, -⟩
    exact hk
  · intro hk
    have hkle : j ≤ k ∧ k ≤ 3 := Finset.mem_Icc.1 (Finset.mem_coe.1 hk)
    exact p2g_NUMSEG_SUBSET_INDUCT
      (setOf (fun k : ℕ => k ∈ (Finset.Icc j 3 : Set ℕ) ∧
        voronoiList V ul =
          ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (k - 1)} ∪
            voronoiList V vl) | vl ∈ {vl : List V3 |
            barV V k vl ∧ truncateSimplex j vl = ul}}))
      j 3
      ⟨Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨le_refl j, Nat.le_of_lt hj⟩), hbase⟩
      (fun k hk1 hk2 hmem =>
        ⟨Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Nat.le_succ_of_le hk1, hk2⟩),
          hstep k hk1 hk2 hmem.2⟩)
      (Set.mem_Icc.2 hkle)

/-! ### §6 Rogers window lemma and dimension helpers -/

/-- HOL `BARV_0` (`pack3.hl:1727`): `[u0]` belongs to `barV V 0` for `u0 ∈ V`. -/
private theorem p2g_barV_0 (V : Set V3) (hP : Packing V) (v : V3) (hv : v ∈ V) :
    barV V 0 [v] := by
  refine ⟨by simp, ?_⟩
  rintro wl ⟨⟨yl, heq⟩, hpos⟩
  have hlen : wl.length + yl.length = 1 := by
    rw [← List.length_append, ← heq]; simp
  have hylen : yl.length = 0 := by omega
  have hyl : yl = [] := List.length_eq_zero_iff.mp hylen
  rw [hyl, List.append_nil] at heq
  subst heq
  refine ⟨by simp, ?_, ?_⟩
  · intro z hz
    have hz' : z = v := by simpa [setOfList] using hz
    rw [hz']
    exact hv
  · rw [p2g_VORONOI_LIST_SING]
    have hd3 := p2g_AFF_DIM_VORONOI_CLOSED V v hP
    simp only [List.length_cons, List.length_nil]
    omega

/-- A nonempty set of `affDim = 0` is a singleton (`AFF_DIM_EQ_0`). -/
private theorem p2g_affDim_eq_zero_singleton {s : Set V3} (hs : affDim s = 0)
    (hne : s.Nonempty) : ∃ a : V3, s = {a} := by
  have hne' : s ≠ ∅ := Set.nonempty_iff_ne_empty.mp hne
  obtain ⟨a, ha⟩ := hne
  have hfr : (Module.finrank ℝ (vectorSpan ℝ s) : ℤ) = 0 := by
    rw [affDim, if_neg hne'] at hs
    omega
  have hbot : vectorSpan ℝ s = ⊥ := by
    have h0 : (Module.finrank ℝ (vectorSpan ℝ s) : ℕ) = 0 := by omega
    haveI hsub : Subsingleton (vectorSpan ℝ s) := Module.finrank_zero_iff.1 h0
    refine Submodule.eq_bot_iff _ |>.2 fun z hz => ?_
    exact congrArg Subtype.val (Subsingleton.elim (α := vectorSpan ℝ s) ⟨z, hz⟩ 0)
  have hsub : ∀ z ∈ s, z - a = (0 : V3) := by
    intro z hz
    have hgen : z - a ∈ (vectorSpan ℝ s : Submodule ℝ V3) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ ha]
      exact Submodule.subset_span ⟨z, hz, rfl⟩
    rw [hbot] at hgen
    exact (Submodule.mem_bot ℝ).1 hgen
  refine ⟨a, ?_⟩
  ext z
  constructor
  · intro hz
    have h0 := hsub z hz
    simpa using sub_eq_zero.1 h0
  · intro hz
    rw [Set.mem_singleton_iff.1 hz]
    exact ha

/-- Rogers window lemma (`Rogers.hl:1170-1225`): for `barV V 3 vl`, the cell has `affDim = 0`, so it equals `{ω 3}` (
`TRUNCATE_SIMPLEX_REFL`). -/
private theorem p2g_rogers_window (V : Set V3) (vl : List V3) (hbar : barV V 3 vl) :
    convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc 0 2} ∪ voronoiList V vl) =
      rogers V vl := by
  have hlen : vl.length = 4 := hbar.1
  have hdim : affDim (voronoiList V vl) = 0 := by
    rw [p2g_AFF_DIM_VORONOI_LIST V vl 3 hbar]
    omega
  have hcell : voronoiList V vl = {omegaListN V vl 3} := by
    obtain ⟨a, ha⟩ := p2g_affDim_eq_zero_singleton hdim
      (by
        have hne := p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY V vl 3 hbar
        exact Set.nonempty_iff_ne_empty.mpr hne)
    have h3 : omegaListN V vl 3 ∈ voronoiList V vl := by
      have h1 := p2g_OMEGA_LIST_N_IN_VORONOI_LIST V vl 3 3 hbar (le_refl 3)
      rwa [p2g_TRUNCATE_SIMPLEX_REFL 3 vl hbar.1] at h1
    rw [ha] at h3
    rw [ha, Set.mem_singleton_iff.1 h3]
  have himg : ({omegaListN V vl i | i ∈ Finset.Icc 0 2} ∪ {omegaListN V vl 3} : Set V3) =
      omegaListN V vl '' {j : ℕ | j < 4} := by
    ext z
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_image,
      Set.mem_setOf_eq]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by have h := Finset.mem_Icc.1 hi; omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases eq_or_ne x 3 with rfl | hx3
      · exact Or.inr rfl
      · exact Or.inl ⟨x, Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
  rw [hcell, himg]
  rw [rogers, hlen]

/-! ### §6.6 `DUUNHOR` dimension and convex-hull kit -/

-- `affDim s ≤ 2` implies Mathlib `Coplanar ℝ s`.

-- convexHull Finset kit
theorem p2g_mem_convexHull_finset {s : Finset V3} {x : V3} :
    x ∈ convexHull ℝ (s : Set V3) ↔
      ∃ w : V3 → ℝ, (∀ y ∈ s, 0 ≤ w y) ∧ (∑ y ∈ s, w y = 1) ∧ (∑ y ∈ s, w y • y = x) := by
  rw [Finset.convexHull_eq]
  constructor
  · rintro ⟨w, h0, h1, hcm⟩
    refine ⟨w, h0, h1, ?_⟩
    rw [← hcm, Finset.centerMass, h1, inv_one, one_smul]
    rfl
  · rintro ⟨w, h0, h1, hsum⟩
    refine ⟨w, h0, h1, ?_⟩
    rw [Finset.centerMass, h1, inv_one, one_smul]
    exact hsum

-- membership transport along direction inclusion
private theorem p2g_affineSpan_subset {s t : Set V3} {p : V3} (hps : p ∈ s) (hpt : p ∈ t)
    (hdir : vectorSpan ℝ s ≤ vectorSpan ℝ t) : s ⊆ (affineSpan ℝ t : Set V3) := by
  intro x hx
  have hdir2 : (x -ᵥ p : V3) ∈ (affineSpan ℝ t).direction := by
    rw [direction_affineSpan]
    exact hdir (vsub_mem_vectorSpan ℝ hx hps)
  have h0 : p ∈ (affineSpan ℝ t : Set V3) := SetLike.mem_coe.mpr (mem_affineSpan ℝ hpt)
  have hv := AffineSubspace.vadd_mem_of_mem_direction hdir2 h0
  rw [vadd_eq_add] at hv
  have hx2 : (x -ᵥ p) + p = x := by rw [← vadd_eq_add, vsub_vadd]
  rwa [hx2] at hv

-- generic: finrank of a 2-way sup ≤ sum
private theorem p2g_finrank_sup_le (M N : Submodule ℝ V3) :
    Module.finrank ℝ ↥(M ⊔ N) ≤ Module.finrank ℝ ↥M + Module.finrank ℝ ↥N := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq M N
  have h0 : (0 : ℕ) ≤ Module.finrank ℝ ↥(M ⊓ N) := Nat.zero_le _
  have h1 : (0 : ℕ) ≤ Module.finrank ℝ ↥(M ⊔ N) := Nat.zero_le _
  omega

/-- The core extraction: a submodule of finrank ≤ 2 is contained in the span of two vectors. -/
private theorem p2g_span_two_of_finrank {W : Submodule ℝ V3}
    (hfr : Module.finrank ℝ ↥W ≤ 2) :
    ∃ d : Fin 2 → V3, ↑W ≤ Submodule.span ℝ (Set.range d) := by
  classical
  set B := Module.finBasis ℝ ↥W with hBdef
  set n := Module.finrank ℝ ↥W with hn
  set g : Fin n → V3 := fun j => ((B j : ↥W) : V3) with hg
  set d : Fin 2 → V3 := fun i => if h : (i : ℕ) < n then g ⟨i, h⟩ else 0 with hddef
  refine ⟨d, ?_⟩
  have hspan : ↑W = Submodule.span ℝ (Set.range g) := by
    conv_lhs => rw [← Submodule.map_subtype_top W]
    rw [← B.span_eq, LinearMap.map_span]
    have himg : W.subtype '' Set.range B = Set.range g := by
      ext z
      simp only [Set.mem_image, Set.mem_range, SetLike.mem_coe]
      constructor
      · rintro ⟨y, ⟨j, hj⟩, rfl⟩
        exact ⟨j, by show (B j : V3) = (y : V3); rw [hj]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨B j, ⟨j, rfl⟩, rfl⟩
    rw [himg]
  have hsub : Set.range g ⊆ Set.range d := by
    rintro z ⟨i, rfl⟩
    have hlt : (↑i : ℕ) < 2 := lt_of_lt_of_le i.isLt hfr
    exact ⟨⟨i, hlt⟩, by simp only [hddef, dif_pos i.isLt]⟩
  rw [hspan]
  exact Submodule.span_mono hsub

-- (1) AFF_DIM_LE_2_IMP_COPLANAR
theorem p2g_AFF_DIM_LE_2_IMP_COPLANAR (s : Set V3) (h : affDim s ≤ 2) : Coplanar s := by
  classical
  rcases Set.eq_empty_or_nonempty s with hs0 | hsne
  · subst hs0
    exact ⟨0, 0, 0, Set.empty_subset _⟩
  · obtain ⟨p0, hp0s⟩ := hsne
    have hsne : s ≠ ∅ := nonempty_iff_ne_empty.1 ⟨p0, hp0s⟩
    rw [affDim, if_neg hsne] at h
    obtain ⟨d, hd⟩ := p2g_span_two_of_finrank (Int.ofNat_le.mp h)
    refine ⟨p0, p0 + d 0, p0 + d 1, ?_⟩
    refine p2g_affineSpan_subset hp0s (by simp) ?_
    refine le_trans hd ?_
    rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp :
      p0 ∈ ({p0, p0 + d 0, p0 + d 1} : Set V3))]
    refine Submodule.span_mono ?_
    intro z hz
    obtain ⟨i, rfl⟩ := hz
    refine ⟨p0 + d i, ?_, by simp [vsub_eq_sub, add_sub_cancel]⟩
    fin_cases i <;> simp


-- For a finite set `u`, the span of its `vsub`-image has `finrank ≤ Nat.card u`.
private theorem p2g_span_image_le_ncard (u : Set V3) (hu : u.Finite) (p : V3) :
    Module.finrank ℝ ↥(Submodule.span ℝ ((fun x : V3 => x -ᵥ p) '' u)) ≤ Nat.card ↥u := by
  obtain ⟨F, hF⟩ := hu.exists_finset_coe
  have hstep1 : Module.finrank ℝ ↥(Submodule.span ℝ ((fun x : V3 => x -ᵥ p) '' u))
      ≤ Module.finrank ℝ ↥(Submodule.span ℝ
          ((F.image (fun x : V3 => x -ᵥ p) : Finset V3) : Set V3)) :=
    Submodule.finrank_mono (Submodule.span_mono (by
      rw [← hF, Finset.coe_image]))
  have hstep2 : Module.finrank ℝ ↥(Submodule.span ℝ
      ((F.image (fun x : V3 => x -ᵥ p) : Finset V3) : Set V3))
      ≤ (F.image (fun x : V3 => x -ᵥ p)).card := by
    have h2 := finrank_span_le_card (R := ℝ) (M := V3)
      ((F.image (fun x : V3 => x -ᵥ p) : Finset V3) : Set V3)
    simpa using h2
  have h3 : (F.image (fun x : V3 => x -ᵥ p)).card ≤ F.card := Finset.card_image_le
  have h4 : F.card = Nat.card u := by
    rw [Nat.card_coe_set_eq, ← hF]
    exact (Set.ncard_coe_finset F).symm
  exact le_trans (le_trans hstep1 hstep2) (le_trans h3 (le_of_eq h4))

/-- `convexHull ℝ` preserves `affDim`. -/
theorem p2g_affDim_convexHull (s : Set V3) :
    affDim (convexHull ℝ s) = affDim s := by
  by_cases hs : s = ∅
  · rw [hs, convexHull_empty, affDim_empty]
  · have hsne : (convexHull ℝ s) ≠ ∅ := by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hs
      intro hcon
      exact Set.notMem_empty x (hcon ▸ subset_convexHull ℝ s hx)
    have hs' : s.Nonempty := Set.nonempty_iff_ne_empty.2 hs
    refine le_antisymm ?_ ?_
    · have hmono : vectorSpan ℝ ↑(convexHull ℝ s) ≤ vectorSpan ℝ s := by
        have hstep : vectorSpan ℝ ↑(convexHull ℝ s) ≤
            vectorSpan ℝ ↑(affineSpan ℝ s) :=
          vectorSpan_mono ℝ (convexHull_subset_affineSpan s)
        rw [← AffineSubspace.direction_eq_vectorSpan (affineSpan ℝ s), direction_affineSpan] at hstep
        exact hstep
      rw [affDim, if_neg hsne, affDim, if_neg (nonempty_iff_ne_empty.mp hs')]
      exact Nat.cast_le.2 (Submodule.finrank_mono hmono)
    · rw [affDim, if_neg (nonempty_iff_ne_empty.mp hs'), affDim, if_neg hsne]
      exact Nat.cast_le.2
        (Submodule.finrank_mono (vectorSpan_mono ℝ (subset_convexHull ℝ s)))

/-! ### §6.5 `DUUNHOR` Rogers-simplex and `ODIGPXU` kit -/

/-- HOL `LENGTH_TRUNCATE_SIMPLEX` (`pack3.hl:1807`). -/
private theorem p2g_LENGTH_TRUNCATE_SIMPLEX (k : ℕ) (ul : List V3) (h : k + 1 ≤ ul.length) :
    (truncateSimplex k ul).length = k + 1 :=
  ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST k (truncateSimplex k ul) ul).1 ⟨rfl, h⟩).2

/-- HOL `INTER_VORONOI_SUBSET_BISECTOR` (`pack2.hl:337`): intersection of two closed Voronoi cells lies in their bisector. -/
theorem p2g_INTER_VORONOI_SUBSET_BISECTOR (V : Set V3) (u v : V3) (hu : u ∈ V)
    (hv : v ∈ V) :
    voronoiClosed V u ∩ voronoiClosed V v ⊆
      {x : V3 | ((2 : ℝ) • (u - v)) ⬝ᵥ x = ‖u‖ ^ 2 - ‖v‖ ^ 2} := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have huv : dist x v = dist x u := le_antisymm (h2 u hu) (h1 v hv)
  have hmem : x ∈ bis v u := by
    simp only [bis, Set.mem_setOf_eq]
    exact huv
  have hdot := (p2g_bis_mem_eq v u x).1 hmem
  have hnorm : ∀ w : V3, ‖w‖ ^ 2 = w ⬝ᵥ w := fun w => by
    rw [← inner_eq_dot w w, real_inner_self_eq_norm_sq]
  refine Set.mem_setOf.2 ?_
  simp only [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, hnorm]
  exact hdot

/-- Rogers.hl:1256 `VORONOI_CLOSED_EQ_LEMMA`. -/
theorem p2g_VORONOI_CLOSED_EQ_LEMMA (V : Set V3) (u v : V3) (hP : Packing V) (hu : u ∈ V)
    (hv : v ∈ V) (h : voronoiClosed V u = voronoiClosed V v) : u = v := by
  have h1 := (p2g_CENTER_IN_VORONOI_CELL V u).1
  rw [h] at h1
  have h3 := h1 u hu
  have h4 : dist u v ≤ 0 := by simpa using h3
  exact dist_le_zero.mp h4

/-- `closestPoint K x = x` whenever `x ∈ K`. -/
theorem p2g_CLOSEST_POINT_MEM (K : Set V3) (x : V3) (hx : x ∈ K) : closestPoint K x = x := by
  have h := Classical.epsilon_spec
    (p := fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z)
    ⟨x, hx, by intro z _; rw [dist_self x]; exact dist_nonneg⟩
  have h2 : dist x (closestPoint K x) ≤ 0 :=
    (h.2 x hx).trans (by rw [dist_self x])
  exact (dist_le_zero.mp h2).symm

/-- Rogers.hl:1342 `OMEGA_LIST_N_EQ`. -/
theorem p2g_OMEGA_LIST_N_EQ (V : Set V3) (ul : List V3) (i : ℕ)
    (h : omegaListN V ul i ∈ voronoiList V (truncateSimplex (i + 1) ul)) :
    omegaListN V ul (i + 1) = omegaListN V ul i := by
  show closestPoint (voronoiList V (truncateSimplex (i + 1) ul))
    (omegaListN V ul i) = omegaListN V ul i
  exact p2g_CLOSEST_POINT_MEM _ _ h

/-- Rogers.hl:1267 `ODIGPXU_lemma`. -/
theorem p2g_ODIGPXU_lemma (P f f' : Set V3) (p0 p q : V3) (t s : ℝ) (hP : polyhedron P)
    (hp0 : p0 ∈ P) (hf : p0 ∉ f ∪ f') (h1 : FacetOf f P) (h2 : FacetOf f' P)
    (hp : p ∈ f) (hq : q ∈ f') (ht : 0 < t) (hs : 0 < s)
    (heq : (1 - t) • p0 + t • p = (1 - s) • p0 + s • q) : s ≤ t := by
  by_contra hcon
  have hst : t < s := lt_of_not_ge hcon
  have hsnz : s ≠ 0 := ne_of_gt hs
  -- rewrite the ray equality as `q = p0 + (t/s) • (p - p0)`
  have hq2 : q = (1 - t / s) • p0 + (t / s) • p := by
    have h1 : s • q = (s - t) • p0 + t • p := by
      have e1 : s • q + (1 - s) • p0 = (1 - t) • p0 + t • p := by
        rw [heq]; abel
      linear_combination (norm := module) e1
    have h2 : s • q = s • ((1 - t / s) • p0 + (t / s) • p) := by
      rw [h1, smul_add, smul_smul, smul_smul]
      have hA : s * (1 - t / s) = s - t := by field_simp
      have hB : s * (t / s) = t := by field_simp
      rw [hA, hB]
    exact smul_right_injective V3 hsnz h2
  have hseg : q ∈ openSegment ℝ p0 p := by
    rw [hq2]
    simp only [openSegment, Set.mem_setOf_eq]
    refine ⟨1 - t / s, t / s, ?_, div_pos ht hs, by ring, rfl⟩
    rw [sub_pos, div_lt_one hs]
    exact hst
  obtain ⟨h2fo, -, -⟩ := h2
  obtain ⟨h1fo, -, -⟩ := h1
  have hpP : p ∈ P := h1fo.1 hp
  obtain ⟨ha, -⟩ := h2fo.2.2 p0 p q hp0 hpP hq hseg
  exact hf (Or.inr ha)

/-- Rogers.hl:1321 `ODIGPXU`. -/
theorem p2g_ODIGPXU (P f f' : Set V3) (p0 p q : V3) (t s : ℝ) (hP : polyhedron P)
    (hp0 : p0 ∈ P) (hf : p0 ∉ f ∪ f') (h1 : FacetOf f P) (h2 : FacetOf f' P)
    (hp : p ∈ f) (hq : q ∈ f') (ht : 0 < t) (hs : 0 < s)
    (heq : (1 - t) • p0 + t • p = (1 - s) • p0 + s • q) : s = t :=
  le_antisymm (p2g_ODIGPXU_lemma P f f' p0 p q t s hP hp0 hf h1 h2 hp hq ht hs heq)
    (p2g_ODIGPXU_lemma P f' f p0 q p s t hP hp0 (by rw [Set.union_comm]; exact hf) h2 h1
      hq hp hs ht heq.symm)

/-- Rogers.hl:1462 `VORONOI_SET_SUBSET`. -/
private theorem p2g_VORONOI_SET_SUBSET (V : Set V3) (s t : Set V3) (h : s ⊆ t) :
    voronoiSet V t ⊆ voronoiSet V s := by
  intro x hx
  simp only [voronoiSet, Set.mem_sInter] at hx ⊢
  intro A hA
  obtain ⟨v, hv, rfl⟩ := hA
  exact hx _ ⟨v, h hv, rfl⟩

/-- Prefix monotonicity of `truncateSimplex`. -/
private theorem p2g_initialSublist_truncate_truncate (ul : List V3) {i j : ℕ} (hij : i ≤ j)
    (hj : j + 1 ≤ ul.length) :
    initialSublist (truncateSimplex i ul) (truncateSimplex j ul) := by
  rw [← p2g_TRUNCATE_TRUNCATE_SIMPLEX ul i j hij hj]
  exact ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST i (truncateSimplex i (truncateSimplex j ul))
    (truncateSimplex j ul)).mp ⟨rfl, by
      rw [p2g_LENGTH_TRUNCATE_SIMPLEX j ul hj]; omega⟩).1

/-- Antitonicity of `voronoiList` under `truncateSimplex`. -/
private theorem p2g_voronoiList_initialSublist_mono (V : Set V3) (t u : List V3)
    (h : initialSublist t u) : voronoiList V u ⊆ voronoiList V t :=
  p2g_VORONOI_SET_SUBSET V (setOfList t) (setOfList u)
    (p2g_SET_OF_LIST_INITIAL_SUBLIST_SUBSET h)

/-- Rogers.hl:1360 `OMEGA_LIST_N_IN_FACET`. -/
theorem p2g_OMEGA_LIST_N_IN_FACET (V : Set V3) (ul : List V3) (k i : ℕ) (hP : Packing V)
    (hs : saturated V) (hbar : barV V k ul) (hik : i < k) :
    ∃ F : Set V3, FacetOf F (voronoiList V (truncateSimplex i ul)) ∧
      voronoiList V (truncateSimplex (i + 1) ul) = F ∧
      ∀ j, i < j → j ≤ k → omegaListN V ul j ∈ F := by
  have hkle : k ≤ 3 := p2g_BARV_IMP_K_LE_3 V ul k hbar
  have hilt : i < 3 := by omega
  have hbi : barV V i (truncateSimplex i ul) :=
    p2g_TRUNCATE_SIMPLEX_BARV V i k ul hbar (by omega)
  refine ⟨voronoiList V (truncateSimplex (i + 1) ul), ?_, rfl, ?_⟩
  · rw [p2g_IDBEZAL V (truncateSimplex i ul) i
      (voronoiList V (truncateSimplex (i + 1) ul)) hs hP hbi hilt]
    refine ⟨truncateSimplex (i + 1) ul, rfl,
      p2g_TRUNCATE_SIMPLEX_BARV V (i + 1) k ul hbar (by omega), ?_⟩
    exact p2g_TRUNCATE_TRUNCATE_SIMPLEX ul i (i + 1) (by omega)
      (by have := hbar.1; omega)
  · intro j hj hjk
    exact p2g_voronoiList_initialSublist_mono V (truncateSimplex (i + 1) ul)
      (truncateSimplex j ul)
      (p2g_initialSublist_truncate_truncate ul (by omega) (by have := hbar.1; omega))
      (p2g_OMEGA_LIST_N_IN_VORONOI_LIST V ul k j hbar hjk)

/-- Rogers.hl:1433 `OMEGA_LIST_N_IN_VORONOI_LIST_GEN`. -/
theorem p2g_OMEGA_LIST_N_IN_VORONOI_LIST_GEN (V : Set V3) (ul : List V3) (k i j : ℕ)
    (hP : Packing V) (hs : saturated V) (hbar : barV V k ul) (hij : i ≤ j) (hjk : j ≤ k) :
    omegaListN V ul j ∈ voronoiList V (truncateSimplex i ul) :=
  p2g_voronoiList_initialSublist_mono V (truncateSimplex i ul) (truncateSimplex j ul)
    (p2g_initialSublist_truncate_truncate ul hij (by have := hbar.1; omega))
    (p2g_OMEGA_LIST_N_IN_VORONOI_LIST V ul k j hbar hjk)

/-- Rogers.hl:1484 `OMEGA_LIST_N_EQ_GEN`. -/
theorem p2g_OMEGA_LIST_N_EQ_GEN (V : Set V3) (ul : List V3) (k i j : ℕ) (hP : Packing V)
    (hs : saturated V) (hbar : barV V k ul) (hij : i < j) (hjk : j ≤ k)
    (hmem : omegaListN V ul i ∈ voronoiList V (truncateSimplex j ul)) :
    omegaListN V ul (i + 1) = omegaListN V ul i := by
  refine p2g_OMEGA_LIST_N_EQ V ul i ?_
  exact p2g_voronoiList_initialSublist_mono V (truncateSimplex (i + 1) ul)
    (truncateSimplex j ul)
    (p2g_initialSublist_truncate_truncate ul (by omega) (by have := hbar.1; omega)) hmem

/-- Rogers.hl:1551 `SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET`. -/
theorem p2g_SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET (ul : List V3) (k : ℕ)
    (h : k + 1 ≤ ul.length) : setOfList (truncateSimplex k ul) ⊆ setOfList ul :=
  p2g_SET_OF_LIST_INITIAL_SUBLIST_SUBSET
    ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST k (truncateSimplex k ul) ul).mp ⟨rfl, h⟩).1

/-- Rogers.hl:1559 `ROGERS_AFF_DIM_FULL`. -/
theorem p2g_ROGERS_AFF_DIM_FULL (V : Set V3) (ul : List V3) (hbar : barV V 3 ul)
    (hdim : affDim (rogers V ul) = 3) :
    ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → omegaListN V ul i ≠ omegaListN V ul j := by
  classical
  have h4len : ul.length = 4 := by simp [hbar.1]
  intro i j hi4 hj4 hij hcol
  set u : V3 := omegaListN V ul i with hudef
  -- the Rogers simplex is the hull of the (at most) four omega points
  set S : Set V3 := omegaListN V ul '' {k : ℕ | k < 4} with hSdef
  have hrogers : rogers V ul = convexHull ℝ S := by
    rw [rogers, h4len]
  have hSne : S.Nonempty := ⟨u, ⟨i, hi4, rfl⟩⟩
  -- the two indices other than `i` and `j` span everything once omega i = omega j
  set TT : Finset ℕ := ((Finset.range 4).erase i).erase j with hTTdef
  have hTTcard : TT.card = 2 := by
    rw [Finset.card_erase_of_mem
      (Finset.mem_erase.2 ⟨fun h => hij h.symm, Finset.mem_range.2 hj4⟩),
      Finset.card_erase_of_mem (Finset.mem_range.2 hi4)]
    simp
  have h2 : vectorSpan ℝ S ≤
      Submodule.span ℝ ↑(TT.image (fun k : ℕ => omegaListN V ul k -ᵥ u)) := by
    have huS : u ∈ S := ⟨i, hi4, rfl⟩
    rw [vectorSpan_eq_span_vsub_set_right_ne ℝ huS]
    refine Submodule.span_mono ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨hxS, hxne⟩ := (Set.mem_sdiff x).mp hx
    obtain ⟨m, hm4, rfl⟩ := hxS
    have hmi : m ≠ i := by
      intro hcon
      apply hxne
      rw [hcon]
      exact Set.mem_singleton_iff.2 hudef.symm
    have hmj : m ≠ j := by
      intro hcon
      apply hxne
      rw [hcon]
      exact Set.mem_singleton_iff.2 hcol.symm
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨m, ?_, rfl⟩)
    exact Finset.mem_erase.2 ⟨hmj, Finset.mem_erase.2 ⟨hmi, Finset.mem_range.2 hm4⟩⟩
  -- hence the vector span of the hull of S has dimension at most 2
  have hmono : vectorSpan ℝ ↑(convexHull ℝ S) ≤ vectorSpan ℝ S := by
    have hstep : vectorSpan ℝ ↑(convexHull ℝ S) ≤
        vectorSpan ℝ ↑(affineSpan ℝ S) :=
      vectorSpan_mono ℝ (convexHull_subset_affineSpan S)
    rw [← AffineSubspace.direction_eq_vectorSpan (affineSpan ℝ S),
      direction_affineSpan] at hstep
    exact hstep
  have h3 : Module.finrank ℝ (vectorSpan ℝ ↑(convexHull ℝ S)) ≤ 2 := by
    refine le_trans (Submodule.finrank_mono hmono) ?_
    set F : Finset V3 := TT.image (fun k : ℕ => omegaListN V ul k -ᵥ u) with hFdef
    calc Module.finrank ℝ (vectorSpan ℝ S)
        ≤ Module.finrank ℝ (Submodule.span ℝ (↑F : Set V3)) := Submodule.finrank_mono h2
      _ ≤ F.card :=
          le_trans (finrank_span_le_card (↑F : Set V3)) (by simp)
      _ ≤ TT.card := Finset.card_image_le
      _ = 2 := hTTcard
  -- but the hull of S is the Rogers simplex of dimension 3
  have hcne : (convexHull ℝ S) ≠ ∅ := by
    intro hcon
    obtain ⟨x, hx⟩ := hSne
    have hx' : x ∈ convexHull ℝ S := subset_convexHull ℝ S hx
    rw [hcon] at hx'
    exact hx'
  have hbound : affDim (convexHull ℝ S) ≤ 2 := by
    rw [affDim, if_neg hcne]
    exact Nat.cast_le.2 h3
  have hdimhull : affDim (convexHull ℝ S) = 3 := by
    rw [← hrogers]
    exact hdim
  linarith

/-- HOL `AFF_DIM_FINITE_UNION_LE` (`Rogers.hl:1657`): `affDim (s ∪ t) ≤ affDim t + s.ncard` for finite `s`. -/
theorem p2g_AFF_DIM_FINITE_UNION_LE (s t : Set V3) (hs : s.Finite) :
    affDim (s ∪ t) ≤ (Nat.card s : ℤ) + affDim t := by
  have hneg1 : ∀ u : Set V3, -1 ≤ affDim u := by
    intro u
    by_cases hu : u = ∅
    · rw [hu, affDim_empty]
    · simp only [affDim, if_neg hu]
      have h2 : (0 : ℤ) ≤ (Module.finrank ℝ (vectorSpan ℝ u) : ℤ) := Int.ofNat_nonneg _
      linarith
  by_cases hA : s ∪ t = ∅
  · rw [hA, affDim_empty]
    by_cases ht : t = ∅
    · rw [ht, affDim_empty]
      have h0 : (0 : ℤ) ≤ (Nat.card s : ℤ) := Nat.cast_nonneg _
      omega
    · linarith [hneg1 t]
  · obtain ⟨p0, hp0A⟩ := Set.nonempty_iff_ne_empty.2 hA
    have hvs : vectorSpan ℝ (s ∪ t)
        = Submodule.span ℝ ((fun x : V3 => x -ᵥ p0) '' ((s ∪ t) \ {p0})) :=
      vectorSpan_eq_span_vsub_set_right_ne ℝ hp0A
    by_cases hp0t : p0 ∈ t
    · -- Case 1: `p0 ∈ t`, so `t`-differences span `vectorSpan ℝ t`.
      haveI hsd : Set.Finite (s \ Set.singleton p0) := hs.sdiff
      have hcardle : Nat.card ↥(s \ Set.singleton p0) ≤ Nat.card ↥s := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard Set.sdiff_subset hs
      have hb : Nat.card ↥(s \ Set.singleton p0)
          = (s \ Set.singleton p0).ncard := Nat.card_coe_set_eq _
      have htne : t ≠ ∅ := nonempty_iff_ne_empty.1 ⟨p0, hp0t⟩
      have hvt : vectorSpan ℝ t
          = Submodule.span ℝ ((fun x : V3 => x -ᵥ p0) '' (t \ {p0})) :=
        vectorSpan_eq_span_vsub_set_right_ne ℝ hp0t
      have hchain : Module.finrank ℝ (vectorSpan ℝ (s ∪ t))
          ≤ (Nat.card s : ℕ) + Module.finrank ℝ (vectorSpan ℝ t) := by
        calc Module.finrank ℝ (vectorSpan ℝ (s ∪ t))
            = Module.finrank ℝ ↥(Submodule.span ℝ
                ((fun x : V3 => x -ᵥ p0) '' ((s ∪ t) \ {p0}))) := by rw [hvs]
          _ ≤ Module.finrank ℝ ↥(Submodule.span ℝ ((fun x : V3 => x -ᵥ p0) '' (s \ {p0})) ⊔
              Submodule.span ℝ ((fun x : V3 => x -ᵥ p0) '' (t \ {p0}))) :=
            Submodule.finrank_mono (by
              rw [Submodule.span_le]
              have hd : (s ∪ t) \ {p0} = (s \ {p0}) ∪ (t \ {p0}) := by
                ext z
                simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
                tauto
              rw [hd, Set.image_union]
              rintro z (hz | hz)
              · exact Submodule.mem_sup_left (Submodule.subset_span hz)
              · exact Submodule.mem_sup_right (Submodule.subset_span hz))
          _ ≤ Module.finrank ℝ ↥(Submodule.span ℝ ((fun x : V3 => x -ᵥ p0) '' (s \ {p0})))
                + Module.finrank ℝ ↥(Submodule.span ℝ ((fun x : V3 => x -ᵥ p0) '' (t \ {p0}))) :=
            p2g_finrank_sup_le _ _
          _ ≤ Nat.card ↥(s \ Set.singleton p0) + Module.finrank ℝ (vectorSpan ℝ t) :=
            Nat.add_le_add (p2g_span_image_le_ncard (s \ Set.singleton p0) hsd p0) (by rw [hvt])
          _ ≤ (Nat.card s : ℕ) + Module.finrank ℝ (vectorSpan ℝ t) := by
            have h1 := hcardle
            have h2 := hb
            omega
      rw [affDim, if_neg hA]
      refine le_trans (Nat.cast_le.2 hchain) ?_
      rw [affDim, if_neg htne, hvt]
      omega
    · -- Case 2: `p0 ∉ t` (hence `p0 ∈ s`).
      have hp0s : p0 ∈ s := by
        rcases (Set.mem_union _ _ _).mp hp0A with h | h
        · exact h
        · exact absurd h hp0t
      haveI hsf : Set.Finite (Set.singleton p0) := Set.finite_singleton p0
      haveI hsd : Set.Finite (s \ Set.singleton p0) := hs.sdiff
      have hb : Nat.card ↥(s \ Set.singleton p0)
          = (s \ Set.singleton p0).ncard := Nat.card_coe_set_eq _
      have hmem' : p0 ∉ (s \ Set.singleton p0) := by
        intro hcon
        exact ((Set.mem_sdiff p0).1 hcon).2 rfl
      have hcnt_gen : ∀ (A : Set V3), A.Finite → p0 ∉ A →
          s = insert p0 A → Nat.card ↥A + 1 = Nat.card ↥s := by
        intro A hAfin hmem hAB
        have hbA : Nat.card ↥A = A.ncard := Nat.card_coe_set_eq A
        have hb' : Nat.card ↥(insert p0 A)
            = (insert p0 A).ncard := Nat.card_coe_set_eq _
        rw [hAB, hb', Set.ncard_insert_of_notMem (hs := hAfin) (s := A) hmem, hbA]
      have hcardle : Nat.card ↥(s \ Set.singleton p0) ≤ Nat.card ↥s := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard Set.sdiff_subset hs
      have hcnt : Nat.card ↥(s \ Set.singleton p0) + 1 = Nat.card s := by
        have h1 : s = insert p0 (s \ {p0}) := by
          ext z
          by_cases h : z = p0
          · simp [h]
            exact hp0s
          · simp [h]
        exact hcnt_gen (s \ {p0}) hsd hmem' h1
      rcases Set.eq_empty_or_nonempty t with hte | htne
      · -- Subcase `t = ∅`: `s ∪ t = s`, excluding the base point gives `-1` slack.
        have hsne : s ≠ ∅ := by
          intro hcon
          rw [hcon] at hp0s
          exact Set.notMem_empty p0 hp0s
        have hvs2 : vectorSpan ℝ s
            = Submodule.span ℝ ((fun x : V3 => x -ᵥ p0) '' (s \ Set.singleton p0)) :=
          vectorSpan_eq_span_vsub_set_right_ne ℝ hp0s
        rw [hte, Set.union_empty, affDim, affDim_empty, if_neg hsne, hvs2]
        -- Convert bounds to `ncard` before casting so `omega` closes without `CharZero` metavariables.
        have hle0 := p2g_span_image_le_ncard (s \ Set.singleton p0) hsd p0
        rw [hb] at hle0
        have hb2 := Nat.card_coe_set_eq s
        have hcard2 : (s \ Set.singleton p0).ncard ≤ s.ncard :=
          Set.ncard_le_ncard Set.sdiff_subset hs
        omega
      · -- Subcase `t ≠ ∅` and `p0 ∉ t`: external basepoint contributes `+1`.
        obtain ⟨p1, hp1⟩ := htne
        have hvt2 : vectorSpan ℝ t
            = Submodule.span ℝ ((fun x : V3 => x -ᵥ p1) '' (t \ {p1})) :=
          vectorSpan_eq_span_vsub_set_right_ne ℝ hp1
        have hsubUt : ((fun x : V3 => x -ᵥ p0) '' (t \ {p0}) : Set V3) ⊆
            Submodule.span ℝ (((fun x : V3 => x -ᵥ p1) '' (t \ {p1})) ∪ {p1 -ᵥ p0}) := by
          rintro z ⟨x, hx, rfl⟩
          show (x -ᵥ p0 : V3) ∈ Submodule.span ℝ _
          by_cases hxp1 : x = p1
          · rw [hxp1]
            exact Submodule.subset_span
              (Set.mem_union_right _ (Set.mem_singleton _))
          · have hx' : x ∈ t \ {p1} := (Set.mem_sdiff x).mpr ⟨hx.1, hxp1⟩
            have hzs : ((x -ᵥ p0 : V3)) = (x -ᵥ p1) + (p1 -ᵥ p0) := by
              rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub]; abel
            rw [hzs]
            exact Submodule.add_mem _
              (Submodule.subset_span (Set.mem_union_left _ ⟨x, hx', rfl⟩))
              (Submodule.subset_span (Set.mem_union_right _ (Set.mem_singleton _)))
        have hchain : Module.finrank ℝ (vectorSpan ℝ (s ∪ t))
            ≤ (Nat.card ↥(s \ Set.singleton p0) : ℕ)
              + (Module.finrank ℝ (vectorSpan ℝ t) + 1) := by
          calc Module.finrank ℝ (vectorSpan ℝ (s ∪ t))
              = Module.finrank ℝ ↥(Submodule.span ℝ
                  ((fun x : V3 => x -ᵥ p0) '' ((s ∪ t) \ {p0}))) := by rw [hvs]
            _ ≤ Module.finrank ℝ ↥(Submodule.span ℝ ((fun x : V3 => x -ᵥ p0) '' (s \ {p0})) ⊔
                Submodule.span ℝ ((fun x : V3 => x -ᵥ p0) '' (t \ {p0}))) :=
              Submodule.finrank_mono (by
                rw [Submodule.span_le]
                have hd : (s ∪ t) \ {p0} = (s \ {p0}) ∪ (t \ {p0}) := by
                  ext z
                  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
                  tauto
                rw [hd, Set.image_union]
                rintro z (hz | hz)
                · exact Submodule.mem_sup_left (Submodule.subset_span hz)
                · exact Submodule.mem_sup_right (Submodule.subset_span hz))
            _ ≤ Module.finrank ℝ ↥(Submodule.span ℝ ((fun x : V3 => x -ᵥ p0) '' (s \ {p0})))
                  + Module.finrank ℝ ↥(Submodule.span ℝ
                      ((fun x : V3 => x -ᵥ p0) '' (t \ {p0}))) :=
              p2g_finrank_sup_le _ _
            _ ≤ (Nat.card ↥(s \ Set.singleton p0) : ℕ) + Module.finrank ℝ ↥(Submodule.span ℝ
                    (((fun x : V3 => x -ᵥ p1) '' (t \ {p1})) ∪ {p1 -ᵥ p0})) :=
              Nat.add_le_add (p2g_span_image_le_ncard (s \ Set.singleton p0) hsd p0)
                (Submodule.finrank_mono (Submodule.span_le.2 hsubUt))
            _ ≤ (Nat.card ↥(s \ Set.singleton p0) : ℕ)
                  + (Module.finrank ℝ ↥(Submodule.span ℝ
                      ((fun x : V3 => x -ᵥ p1) '' (t \ {p1}))) + 1) := by
                refine Nat.add_le_add (le_refl _) ?_
                have hspU : Submodule.span ℝ
                    (((fun x : V3 => x -ᵥ p1) '' (t \ {p1})) ∪ {p1 -ᵥ p0})
                    = Submodule.span ℝ ((fun x : V3 => x -ᵥ p1) '' (t \ {p1})) ⊔
                      Submodule.span ℝ {p1 -ᵥ p0} := Submodule.span_union _ _
                rw [hspU]
                refine le_trans (p2g_finrank_sup_le _ _) ?_
                by_cases hc0 : p1 -ᵥ p0 = (0 : V3)
                · rw [Submodule.span_singleton_eq_bot.2 hc0]
                  have hfb : Module.finrank ℝ ↥((⊥ : Submodule ℝ V3)) = 0 := by simp
                  rw [hfb]
                  omega
                · rw [finrank_span_singleton hc0]
                  -- Closed directly by `rw`.
            _ = (Nat.card ↥(s \ Set.singleton p0) : ℕ)
                  + (Module.finrank ℝ (vectorSpan ℝ t) + 1) := by rw [hvt2]
        rw [affDim, if_neg hA]
        refine le_trans (Nat.cast_le.2 hchain) ?_
        rw [affDim, if_neg (nonempty_iff_ne_empty.mp ⟨p1, hp1⟩), hvt2]
        -- Close linear integer inequality via `omega`.
        omega

/-- HOL `GLTVHUM_concl` (pack_concl.hl:17-19): the closed Voronoi cell of
`u0` is covered by the Rogers simplices rooted at `u0`. -/
theorem GLTVHUM_concl : ∀ (V : Set V3) (u0 p : V3), Packing V ∧ saturated V → u0 ∈ V →
    (p ∈ voronoiClosed V u0 ↔
      ∃ vl : List V3, barV V 3 vl ∧ p ∈ rogers V vl ∧ truncateSimplex 0 vl = [u0]) := by
  -- Proof following HOL `Rogers.hl:1152`: apply `p2g_GLTVHUM_lemma1` at `(V, [u0], 0)`
  -- for `k = 3`, then replace each cell with its Rogers simplex via `p2g_rogers_window`.
  rintro V u0 p ⟨hP, hs⟩ hu0
  have hbar : barV V 0 [u0] := p2g_barV_0 V hP u0 hu0
  have hlem := p2g_GLTVHUM_lemma1 V [u0] 0 hP hs (by omega) hbar
  -- Extract the `k = 3` component.
  have hmem : (3 : ℕ) ∈ (Finset.Icc 0 3 : Set ℕ) :=
    Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  rw [← hlem] at hmem
  obtain ⟨_, hset⟩ := hmem
  rw [show (3 : ℕ) - 1 = 2 from by omega] at hset
  -- Re-express `voronoiList V [u0]` as the union of Rogers simplices via `p2g_rogers_window`.
  rw [← p2g_VORONOI_LIST_SING V u0, hset]
  constructor
  · rintro ⟨T, hT, hpT⟩
    obtain ⟨vl, hvl, rfl⟩ := hT
    rw [p2g_rogers_window V vl hvl.1] at hpT
    exact ⟨vl, hvl.1, hpT, hvl.2⟩
  · rintro ⟨vl, hbar3, hp, hts⟩
    refine ⟨convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc 0 2} ∪
      voronoiList V vl),
      Set.mem_image_of_mem
        (fun vl : List V3 => convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc 0 2} ∪
          voronoiList V vl)) ⟨hbar3, hts⟩, ?_⟩
    rw [p2g_rogers_window V vl hbar3]
    exact hp

end Kepler.Text
