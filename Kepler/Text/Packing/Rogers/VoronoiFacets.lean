module

public import Kepler.Text.Packing.PackDefs.PolytopeGltvhum
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Fan.Polytope
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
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
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Rogers Simplices: Bisector Faces, Voronoi Facets, and `GLTVHUM` (`Rogers.hl`, Part 1A)

Port of Flyspeck `packing/Rogers.hl` (lines 35–1255):
* Bisector halfspace faces and hyperplane equality (`BIS_FACE_OF_BIS_LE`,
  `KHEJKCI_GEN`, `KHEJKCI`, `HALFSPACE_EQ`, `FACET_OF_POLYHEDRON_EXPLICIT_BIS`).
* Facets of Voronoi lists and existence of `barV` extensions (`IDBEZAL`,
  `VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS`, `BARV_EXISTS`, `BARV_EXISTS_ALT`).
* Rogers simplex covering of closed Voronoi cells (`GLTVHUM_lemma1`, `GLTVHUM`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical EuclideanGeometry

/-! ## Rogers.hl:35-521 — faces of the bisector halfspace -/

/-- Rogers.hl:35 `BIS_FACE_OF_BIS_LE`: `A(u,v)` is a face of `A+(u,v)`. -/
theorem BIS_FACE_OF_BIS_LE (u v : V3) : FaceOf (bis u v) (bisLe u v) := by
  refine ⟨fun x hx => by simpa only [bisLe, Set.mem_setOf_eq] using le_of_eq hx,
    CONVEX_BIS u v, ?_⟩
  intro a b x ha hb hx hseg
  rw [BIS_EQ_HYPERPLANE] at hx ⊢
  simp only [Set.mem_setOf_eq] at hx ⊢
  rw [BIS_LE_EQ_HALFSPACE] at ha hb
  simp only [Set.mem_setOf_eq] at ha hb
  simp only [openSegment, Set.mem_setOf_eq] at hseg
  obtain ⟨t1, t2, ht1, ht2, ht12, hxt⟩ := hseg
  -- linearity of `z ↦ (v - u) ⬝ᵥ z` along the segment
  have hsmul : ∀ (r : ℝ) (y : V3), (v - u) ⬝ᵥ (r • y) = r * ((v - u) ⬝ᵥ y) :=
    fun r y => dotProduct_smul r ((v - u : V3) : Fin 3 → ℝ) (y : Fin 3 → ℝ)
  have hadd : ∀ (y z : V3), (v - u) ⬝ᵥ (y + z) =
      (v - u) ⬝ᵥ y + (v - u) ⬝ᵥ z :=
    fun y z => dotProduct_add ((v - u : V3) : Fin 3 → ℝ) (y : Fin 3 → ℝ)
      (z : Fin 3 → ℝ)
  set A := 2 * ((v - u) ⬝ᵥ a) with hAdef
  set B := 2 * ((v - u) ⬝ᵥ b) with hBdef
  set C := v ⬝ᵥ v - u ⬝ᵥ u with hCdef
  have h1 : t1 * A + t2 * B = C := by
    rw [← hx, ← hxt, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
      hadd, hsmul, hsmul]
    ring
  have h2 : t1 * C + t2 * C = C := by rw [← add_mul, ht12, one_mul]
  have hz1 : t1 * (C - A) + t2 * (C - B) = 0 := by nlinarith
  have hz2 : t1 * (C - A) = 0 := by
    have hnn1 : 0 ≤ t1 * (C - A) := mul_nonneg ht1.le (sub_nonneg.2 ha)
    have hnn2 : 0 ≤ t2 * (C - B) := mul_nonneg ht2.le (sub_nonneg.2 hb)
    nlinarith
  have hz3 : t2 * (C - B) = 0 := by
    have hnn1 : 0 ≤ t1 * (C - A) := mul_nonneg ht1.le (sub_nonneg.2 ha)
    have hnn2 : 0 ≤ t2 * (C - B) := mul_nonneg ht2.le (sub_nonneg.2 hb)
    nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Honest bootstrapping: a single packing point forms a `barV V 0` list
(the only initial sublist is the list itself; the cell is full-dimensional
by `AFF_DIM_VORONOI_CLOSED`). -/
private theorem p6_barV_0 (V : Set V3) (hP : Packing V) (v : V3) (hv : v ∈ V) :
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
  · rw [VORONOI_LIST_SING]
    have hd3 := AFF_DIM_VORONOI_CLOSED V v hP
    simp only [List.length_cons, List.length_nil]
    omega

/-- Bridge (copy of the self-contained core of PackingAuto7's
`VORONOI_LIST_EQ_INTERS_BIS`, needed here before that file can be
imported): the Voronoi list is the closed cell of the head cut by the
bisectors against the remaining list points. -/
private theorem p6_voronoi_list_eq_inters_bis (V : Set V3) (ul : List V3)
    (hsub : setOfList ul ⊆ V) (h1 : 1 ≤ ul.length) :
    voronoiList V ul =
      voronoiClosed V (hdV ul) ∩ ⋂₀ {bis (hdV ul) u | u ∈ setOfList ul} := by
  have hhd_mem : hdV ul ∈ setOfList ul := by
    cases ul with
    | nil => exact absurd h1 (by simp)
    | cons a t => simp [setOfList, hdV]
  ext x
  constructor
  · intro hx
    have hx2 : x ∈ ⋂₀ {voronoiClosed V v | v ∈ setOfList ul} := hx
    rw [Set.mem_sInter] at hx2
    have hx' : ∀ w ∈ setOfList ul, ∀ w' ∈ V, dist x w ≤ dist x w' := by
      intro w hw w' hw'
      have hzw : x ∈ voronoiClosed V w := hx2 _ (by simpa using ⟨w, hw, rfl⟩)
      exact hzw w' hw'
    have hA : ∀ w ∈ V, dist x (hdV ul) ≤ dist x w := hx' (hdV ul) hhd_mem
    have hB : ∀ w ∈ setOfList ul, dist x (hdV ul) = dist x w := by
      intro w hw
      exact le_antisymm (hA w (hsub hw)) (hx' w hw (hdV ul) (hsub hhd_mem))
    refine ⟨hA, ?_⟩
    rw [Set.mem_sInter]
    intro T hT
    obtain ⟨u, hu, rfl⟩ := by simpa using hT
    exact hB u hu
  · intro hx
    have hx1 : ∀ w' ∈ V, dist x (hdV ul) ≤ dist x w' := hx.1
    have hxI : ∀ T ∈ {bis (hdV ul) u | u ∈ setOfList ul}, x ∈ T := hx.2
    show x ∈ ⋂₀ {voronoiClosed V v | v ∈ setOfList ul}
    rw [Set.mem_sInter]
    intro U hU
    obtain ⟨u, hu, rfl⟩ := by simpa using hU
    intro w hw
    have hC : dist x (hdV ul) = dist x u := hxI _ (by simpa using ⟨u, hu, rfl⟩)
    rw [← hC]
    exact hx1 w hw

/-- Rogers.hl:52 `KHEJKCI_GEN`: nested Voronoi lists are nested faces. -/
theorem KHEJKCI_GEN (V : Set V3) (k r : ℕ) (ul vl : List V3)
    (hs : saturated V) (hP : Packing V) (hk : barV V k ul) (hr : barV V r vl)
    (hinit : initialSublist ul vl) :
    FaceOf (voronoiList V vl) (voronoiList V ul) := by
  obtain ⟨h, t, hcons, -⟩ := BARV_CONS V k ul hk
  obtain ⟨yl, hvle⟩ := hinit
  have hvcons : vl = h :: (t ++ yl) := by rw [hvle, hcons]; rfl
  have hsubU : setOfList (h :: t) ⊆ V := by rw [← hcons]; exact BARV_SUBSET V k ul hk
  have hsubV : setOfList (h :: (t ++ yl)) ⊆ V := by
    rw [← hvcons]; exact BARV_SUBSET V r vl hr
  rw [hcons, hvcons,
    p6_voronoi_list_eq_inters_bis V (h :: t) hsubU (by simp),
    p6_voronoi_list_eq_inters_bis V (h :: (t ++ yl)) hsubV (by simp)]
  have hsubTT : setOfList (h :: t) ⊆ setOfList (h :: (t ++ yl)) := by
    intro u hu
    simp only [setOfList, List.mem_cons] at hu ⊢
    rcases hu with rfl | hut
    · exact Or.inl rfl
    · exact Or.inr (List.mem_append_left _ hut)
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hx1, hx2⟩
    refine ⟨hx1, ?_⟩
    rw [Set.mem_sInter]
    rintro T ⟨u, hu, rfl⟩
    exact hx2 _ (by simpa using ⟨u, hsubTT hu, rfl⟩)
  · exact Convex.inter (CONVEX_VORONOI_CLOSED V (hdV (h :: (t ++ yl))))
      (convex_sInter fun T hT => by
        obtain ⟨u, -, rfl⟩ := by simpa using hT
        exact CONVEX_BIS _ _)
  · intro a b x ha hb hx hseg
    obtain ⟨ha1, -⟩ := ha
    obtain ⟨hb1, -⟩ := hb
    obtain ⟨hx1, hx2⟩ := hx
    have hstep : ∀ u ∈ setOfList (h :: (t ++ yl)), a ∈ bis h u ∧ b ∈ bis h u := by
      intro u hu
      have huV : u ∈ V := hsubV hu
      have hxT : x ∈ bis h u := hx2 _ (by simpa using ⟨u, hu, rfl⟩)
      exact (BIS_FACE_OF_BIS_LE h u).2.2 a b x (ha1 u huV) (hb1 u huV) hxT hseg
    refine ⟨⟨ha1, ?_⟩, ⟨hb1, ?_⟩⟩
    · rw [Set.mem_sInter]
      rintro T ⟨u, hu, rfl⟩
      exact (hstep u hu).1
    · rw [Set.mem_sInter]
      rintro T ⟨u, hu, rfl⟩
      exact (hstep u hu).2

/-- Rogers.hl:142 `KHEJKCI`: the Voronoi list is a face of the closed
Voronoi cell of its head. -/
theorem KHEJKCI (V : Set V3) (k : ℕ) (ul : List V3) (hs : saturated V)
    (hP : Packing V) (hk : barV V k ul) :
    FaceOf (voronoiList V ul) (voronoiClosed V (hdV ul)) := by
  obtain ⟨h, t, hcons, -⟩ := BARV_CONS V k ul hk
  have hsub : setOfList ul ⊆ V := BARV_SUBSET V k ul hk
  have h0V : h ∈ V := hsub (by rw [hcons]; simp [setOfList])
  -- honest bootstrapping of `barV V 0 [h]`
  have h0 : barV V 0 [h] := p6_barV_0 V hP h h0V
  rw [hcons] at hk ⊢
  have hface := KHEJKCI_GEN V 0 k [h] (h :: t) hs hP h0 hk ⟨t, rfl⟩
  rw [VORONOI_LIST_SING] at hface
  exact hface

/-- Rogers.hl:172 `VORONOI_BARV_CANONICAL`: canonical halfspace
representation of the Voronoi list of a `barV` list. -/
theorem VORONOI_BARV_CANONICAL (V : Set V3) (k : ℕ) (ul : List V3)
    (hP : Packing V) (hs : saturated V) (hk : barV V k ul) :
    ∃ K : Set (Set V3), K.Finite ∧
      voronoiList V ul = (affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K ∧
      (∀ a ∈ K, ∃ v ∈ V, v ≠ hdV ul ∧ (a = bisLe v (hdV ul) ∨ a = bisLe (hdV ul) v)) ∧
      ∀ K' ⊂ K, voronoiList V ul ⊂
        (affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K' := by
  obtain ⟨h, t, hcons, -⟩ := BARV_CONS V k ul hk
  have hhdev : hdV (h :: t) = h := rfl
  rw [hcons, hhdev]
  exact VORONOI_LIST_CANONICAL V (h :: t) h t hP hs
    (by rw [← hcons]; exact BARV_SUBSET V k ul hk) rfl

/-- Rogers.hl:192 `REAL_LINE_BOUNDED`. -/
theorem REAL_LINE_BOUNDED (a b : ℝ) (h : ∀ t : ℝ, t * a ≤ b) : a = 0 := by
  by_contra hne
  have h1 : (b + 1) / a * a = b + 1 := by field_simp
  linarith [h ((b + 1) / a), h1]

/-- Rogers.hl:202 `REAL_NEG_LE_RMUL`. -/
theorem REAL_NEG_LE_RMUL (x y z : ℝ) (hz : z < 0) : x ≤ y ↔ y * z ≤ x * z := by
  constructor
  · intro h
    exact mul_le_mul_of_nonpos_right h hz.le
  · intro h
    by_contra hxy
    exact absurd (mul_lt_mul_of_neg_right (not_le.mp hxy) hz) (not_lt.2 h)

/-- Rogers.hl:212 `HALFSPACE_EQ`: equality of linear halfspaces. -/
theorem HALFSPACE_EQ (a : V3) (b : ℝ) (c : V3) (d : ℝ) :
    {x : V3 | a ⬝ᵥ x ≤ b} = {x : V3 | c ⬝ᵥ x ≤ d} ↔
      (∃ t : ℝ, c = t • a ∧ d = t * b ∧ 0 < t) ∨
        (a = 0 ∧ c = 0 ∧ ((0 ≤ b ∧ 0 ≤ d) ∨ (b < 0 ∧ d < 0))) := by
  -- V3 dot product is the `Fin 3 → ℝ` dot product after `ofLp`
  have hpi : ∀ (y z : V3), y ⬝ᵥ z = ((y : Fin 3 → ℝ) ⬝ᵥ (z : Fin 3 → ℝ)) :=
    fun y z => rfl
  have haddV : ∀ (y z : V3), ((y + z : V3) : Fin 3 → ℝ)
      = (y : Fin 3 → ℝ) + (z : Fin 3 → ℝ) := fun y z => rfl
  have hsmulV : ∀ (r : ℝ) (y : V3), ((r • y : V3) : Fin 3 → ℝ)
      = r • (y : Fin 3 → ℝ) := fun r y => rfl
  have hzdot : ∀ x : V3, (0 : V3) ⬝ᵥ x = 0 := by
    intro x
    have h0 : ((0 : V3) : Fin 3 → ℝ) = 0 := rfl
    rw [hpi, h0]
    exact zero_dotProduct ((x : Fin 3 → ℝ))
  have hdotself : ∀ y : V3, y ⬝ᵥ y = 0 → y = 0 := by
    intro y h
    apply WithLp.ofLp_injective
    have h' : ((y : Fin 3 → ℝ)) ⬝ᵥ ((y : Fin 3 → ℝ)) = 0 := by
      rw [← hpi y y]
      exact h
    simpa using dotProduct_self_eq_zero.mp h'
  have hsmul : ∀ (r : ℝ) (y z : V3), y ⬝ᵥ (r • z) = r * (y ⬝ᵥ z) :=
    fun r y z => dotProduct_smul r (y : Fin 3 → ℝ) (z : Fin 3 → ℝ)
  have hsmulL : ∀ (r : ℝ) (y z : V3), (r • y) ⬝ᵥ z = r * (y ⬝ᵥ z) :=
    fun r y z => smul_dotProduct r (y : Fin 3 → ℝ) (z : Fin 3 → ℝ)
  have hadd : ∀ (y z w : V3), y ⬝ᵥ (z + w) = y ⬝ᵥ z + y ⬝ᵥ w :=
    fun y z w => dotProduct_add (y : Fin 3 → ℝ) (z : Fin 3 → ℝ) (w : Fin 3 → ℝ)
  have hcomm : ∀ (y z : V3), y ⬝ᵥ z = z ⬝ᵥ y :=
    fun y z => dotProduct_comm (y : Fin 3 → ℝ) (z : Fin 3 → ℝ)
  have hexp : ∀ (y z : V3) (r : ℝ),
      (y - r • z) ⬝ᵥ (y - r • z) =
        y ⬝ᵥ y - 2 * r * (y ⬝ᵥ z) + r * r * (z ⬝ᵥ z) := by
    intro y z r
    rw [hpi y y, hpi y z, hpi z z, hpi]
    rw [show ((y - r • z : V3) : Fin 3 → ℝ) = (y : Fin 3 → ℝ) - r • (z : Fin 3 → ℝ) from rfl]
    simp only [dotProduct_sub, dotProduct_smul, dotProduct_comm]
    ring
  constructor
  · intro heq
    have hiff : ∀ x : V3, (a ⬝ᵥ x ≤ b ↔ c ⬝ᵥ x ≤ d) := by
      intro x
      have h : x ∈ {x : V3 | a ⬝ᵥ x ≤ b} ↔ x ∈ {x : V3 | c ⬝ᵥ x ≤ d} := by
        rw [heq]
      simpa only [Set.mem_setOf_eq] using h
    by_cases ha : a = 0
    · subst ha
      have hiff0 : ∀ x : V3, (0 ≤ b ↔ c ⬝ᵥ x ≤ d) := by
        intro x
        have h := hiff x
        rw [hzdot x] at h
        exact h
      by_cases hc : c = 0
      · subst hc
        refine Or.inr ⟨rfl, rfl, ?_⟩
        have hz : (0 ≤ b ↔ 0 ≤ d) := by
          have h1 := hiff0 0
          rw [hzdot (0 : V3)] at h1
          exact h1
        by_cases hb : 0 ≤ b
        · exact Or.inl ⟨hb, hz.1 hb⟩
        · have hd : ¬ 0 ≤ d := fun hd0 => hb (hz.2 hd0)
          exact Or.inr ⟨lt_of_not_ge hb, lt_of_not_ge hd⟩
      · exfalso
        have hcc : c ⬝ᵥ c ≠ 0 := by
          intro h0
          exact hc (hdotself c h0)
        by_cases hb : 0 ≤ b
        · -- the left side is the whole space; then c · x ≤ d for all x,
          -- contradicting x = ((d + 1) / (c ⬝ᵥ c)) • c
          have hx : c ⬝ᵥ (((d + 1) / (c ⬝ᵥ c)) • c) = d + 1 := by
            rw [hsmul]
            field_simp [hcc]
          have hxle : c ⬝ᵥ (((d + 1) / (c ⬝ᵥ c)) • c) ≤ d :=
            (hiff0 (((d + 1) / (c ⬝ᵥ c)) • c)).1 hb
          rw [hx] at hxle
          linarith
        · -- the left side is empty; but x = (d / (c ⬝ᵥ c)) • c lies in the right
          have hb' : b < 0 := lt_of_not_ge hb
          have hx : c ⬝ᵥ ((d / (c ⬝ᵥ c)) • c) = d := by
            rw [hsmul]
            field_simp [hcc]
          have hxle : c ⬝ᵥ ((d / (c ⬝ᵥ c)) • c) ≤ d := by rw [hx]
          exact absurd ((hiff0 ((d / (c ⬝ᵥ c)) • c)).2 hxle) (not_le.2 hb')
    · -- a ≠ 0
      have haa : a ⬝ᵥ a ≠ 0 := by
        intro h0
        exact ha (hdotself a h0)
      have hge0 : 0 ≤ a ⬝ᵥ a := by
        have h0 : a ⬝ᵥ a = ∑ i : Fin 3, (a : Fin 3 → ℝ) i * (a : Fin 3 → ℝ) i := rfl
        rw [h0]
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      -- the key quadratic inequality (Rogers.hl:254, subgoal "A")
      have key : ∀ u : ℝ, u * ((a ⬝ᵥ a) * (c ⬝ᵥ c) - (a ⬝ᵥ c) * (a ⬝ᵥ c))
          ≤ d * (a ⬝ᵥ a) - b * (a ⬝ᵥ c) := by
        intro u
        set w := (b - u * (a ⬝ᵥ c)) / (a ⬝ᵥ a) with hwdef
        have hwaa : w * (a ⬝ᵥ a) = b - u * (a ⬝ᵥ c) := by
          rw [hwdef]
          field_simp [haa]
        have hax : a ⬝ᵥ (w • a + u • c) = b := by
          rw [hadd, hsmul, hsmul, hwaa]
          ring
        have hcx : c ⬝ᵥ (w • a + u • c) ≤ d := by
          have h := hiff (w • a + u • c)
          rw [haddV, hsmulV, hsmulV] at h
          rw [hax] at h
          exact h.1 (le_refl b)
        have hcxv : c ⬝ᵥ (w • a + u • c) = w * (a ⬝ᵥ c) + u * (c ⬝ᵥ c) := by
          rw [hadd, hsmul, hsmul, hcomm]
        have h3 := mul_le_mul_of_nonneg_right hcx hge0
        rw [hcxv] at h3
        have e1 : (w * (a ⬝ᵥ c)) * (a ⬝ᵥ a) = (b - u * (a ⬝ᵥ c)) * (a ⬝ᵥ c) := by
          rw [← hwaa]
          ring
        nlinarith [e1, h3]
      -- the equality case of Cauchy–Schwarz: c lies on the line spanned by a
      have hCauchy : (a ⬝ᵥ a) * (c ⬝ᵥ c) = (a ⬝ᵥ c) * (a ⬝ᵥ c) := by
        have h := REAL_LINE_BOUNDED ((a ⬝ᵥ a) * (c ⬝ᵥ c) - (a ⬝ᵥ c) * (a ⬝ᵥ c))
          (d * (a ⬝ᵥ a) - b * (a ⬝ᵥ c)) key
        linarith
      set s : ℝ := (a ⬝ᵥ c) / (a ⬝ᵥ a) with hsdef
      have hSab : s * (a ⬝ᵥ a) = a ⬝ᵥ c := by
        rw [hsdef]
        exact div_mul_cancel₀ _ haa
      have h2 : s * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (a ⬝ᵥ c) * (a ⬝ᵥ c) := by
        rw [hsdef]
        field_simp [haa]
      have hcc' : c ⬝ᵥ c = s * (a ⬝ᵥ c) := by
        have hprod : s * (a ⬝ᵥ c) * (a ⬝ᵥ a) = (c ⬝ᵥ c) * (a ⬝ᵥ a) := by
          nlinarith [h2, hCauchy]
        exact (mul_right_cancel₀ haa hprod).symm
      have h3saa : s * s * (a ⬝ᵥ a) = s * (a ⬝ᵥ c) := by
        rw [← hSab]
        ring
      have hceq : c = s • a := by
        have hcoll : (c - s • a) ⬝ᵥ (c - s • a) = 0 := by
          rw [hexp, hcc', h3saa, hcomm c a]
          ring
        exact sub_eq_zero.mp (hdotself _ hcoll)
      -- s ≠ 0, otherwise the right side is degenerate while the left is not
      have hs0 : s ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hceq
        have hz : ∀ x : V3, (a ⬝ᵥ x ≤ b ↔ 0 ≤ d) := by
          intro x
          have h := hiff x
          rw [hceq, hzdot x] at h
          exact h
        have hx2 : a ⬝ᵥ (((b + 1) / (a ⬝ᵥ a)) • a) = b + 1 := by
          rw [hsmul]
          field_simp [haa]
        have hx3 : a ⬝ᵥ (((b - 1) / (a ⬝ᵥ a)) • a) = b - 1 := by
          rw [hsmul]
          field_simp [haa]
        have hnot : ¬ 0 ≤ d := fun hd0 => by
          have h9 := (hz (((b + 1) / (a ⬝ᵥ a)) • a)).2 hd0
          rw [hsmulV, hx2] at h9
          linarith
        exact hnot ((hz (((b - 1) / (a ⬝ᵥ a)) • a)).1
          (by rw [hsmulV, hx3]; linarith))
      -- the two sample points pin `d = s * b` once `s > 0`
      have hx1 : a ⬝ᵥ ((b / (a ⬝ᵥ a)) • a) = b := by
        rw [hsmul]
        field_simp [haa]
      have h1 : s * b ≤ d := by
        have hmem := (hiff ((b / (a ⬝ᵥ a)) • a)).1 (by rw [hsmulV, hx1])
        have hc1 : c ⬝ᵥ ((b / (a ⬝ᵥ a)) • a) = s * b := by
          rw [hceq, hsmulL, hx1]
        rw [hsmulV, hc1] at hmem
        exact hmem
      have h4 : d / s ≤ b := by
        have hx0 : c ⬝ᵥ (((d / s) / (a ⬝ᵥ a)) • a) = d := by
          rw [hceq, hsmulL, hsmul]
          field_simp [haa, hs0]
        have h4a : a ⬝ᵥ (((d / s) / (a ⬝ᵥ a)) • a) = d / s := by
          rw [hsmul]
          field_simp [haa]
        have hmem := (hiff (((d / s) / (a ⬝ᵥ a)) • a)).2 (by rw [hsmulV, hx0])
        rw [hsmulV, h4a] at hmem
        exact hmem
      by_cases hsneg : s < 0
      · -- s < 0 is incompatible with the equality of the two halfspaces
        exfalso
        have hx4 : a ⬝ᵥ (((b + 1) / (a ⬝ᵥ a)) • a) = b + 1 := by
          rw [hsmul]
          field_simp [haa]
        have hx4' : c ⬝ᵥ (((b + 1) / (a ⬝ᵥ a)) • a) = s * (b + 1) := by
          rw [hceq, hsmulL, hx4]
        have hnotmem : ¬ (a ⬝ᵥ (((b + 1) / (a ⬝ᵥ a)) • a) ≤ b) := by
          intro hcon
          rw [hx4] at hcon
          linarith
        have hgt : ¬ (c ⬝ᵥ (((b + 1) / (a ⬝ᵥ a)) • a) ≤ d) :=
          fun hcon => hnotmem ((hiff (((b + 1) / (a ⬝ᵥ a)) • a)).2 hcon)
        rw [hx4'] at hgt
        have hgt' : d < s * (b + 1) := not_le.mp hgt
        have hexp4 : s * (b + 1) = s * b + s := by ring
        rw [hexp4] at hgt'
        linarith
      · -- 0 < s
        have hpos : 0 < s := lt_of_le_of_ne (le_of_not_gt hsneg) (Ne.symm hs0)
        have hq : d / s * s = d := div_mul_cancel₀ d hs0
        have h5 : d ≤ s * b := by
          have h5a : d / s * s ≤ b * s := mul_le_mul_of_nonneg_right h4
            (le_of_not_gt hsneg)
          rw [hq, mul_comm] at h5a
          exact h5a
        exact Or.inl ⟨s, hceq, le_antisymm h5 h1, hpos⟩
  · rintro (⟨t, rfl, rfl, ht⟩ | ⟨rfl, rfl, hsign⟩)
    · ext x
      simp only [Set.mem_setOf_eq, hsmulL]
      exact (mul_le_mul_iff_of_pos_left ht).symm
    · ext x
      have hz : (0 : V3) ⬝ᵥ x = 0 := hzdot x
      simp only [Set.mem_setOf_eq, hz]
      rcases hsign with ⟨hb, hd⟩ | ⟨hb, hd⟩
      · exact ⟨fun _ => hd, fun _ => hb⟩
      · exact iff_of_false (not_le.2 hb) (not_le.2 hd)

/-- Rogers.hl:397 `HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS`. -/
theorem HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a v w : V3) (b : ℝ) (ha : a ≠ 0)
    (h : {x : V3 | a ⬝ᵥ x ≤ b} = bisLe v w) :
    {x : V3 | a ⬝ᵥ x = b} = bis v w := by
  have e0 : ∀ y : V3, ((2 : ℝ) • (w - v)) ⬝ᵥ y = 2 * ((w - v) ⬝ᵥ y) :=
    fun y => smul_dotProduct 2 ((w - v : V3) : Fin 3 → ℝ) (y : Fin 3 → ℝ)
  have h2 : {x : V3 | a ⬝ᵥ x ≤ b} =
    {y : V3 | ((2 : ℝ) • (w - v)) ⬝ᵥ y ≤ w ⬝ᵥ w - v ⬝ᵥ v} := by
    rw [h, BIS_LE_EQ_HALFSPACE]
    ext y
    simp only [Set.mem_setOf_eq, e0]
  rcases (HALFSPACE_EQ a b ((2 : ℝ) • (w - v)) (w ⬝ᵥ w - v ⬝ᵥ v)).1 h2 with
    hcase | hcase
  · obtain ⟨t, ht1, ht2, ht3⟩ := hcase
    have e1 : ∀ y : V3, 2 * ((w - v) ⬝ᵥ y) = t * (a ⬝ᵥ y) := by
      intro y
      have e11 : ((2 : ℝ) • (w - v)) ⬝ᵥ y =
          t * ((a : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ)) := by
        rw [ht1]
        exact smul_dotProduct t _ _
      rw [← e11, e0]
    have e2 : t * b = w ⬝ᵥ w - v ⬝ᵥ v := ht2.symm
    rw [BIS_EQ_HYPERPLANE v w]
    ext y
    simp only [Set.mem_setOf_eq, e1, ← e2]
    constructor
    · intro hh
      rw [hh]
    · intro hh
      exact mul_left_cancel₀ (ne_of_gt ht3) hh
  · exact absurd hcase.1 ha

/-- Rogers.hl:417 `FACET_OF_POLYHEDRON_EXPLICIT_BIS`. -/
theorem FACET_OF_POLYHEDRON_EXPLICIT_BIS (V : Set V3) (K : Set (Set V3)) (s : Set V3)
    (u : V3) (h1 : K.Finite) (h2 : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ K)
    (h3 : ∀ a ∈ K, ∃ v ∈ V, v ≠ u ∧ (a = bisLe v u ∨ a = bisLe u v))
    (h4 : ∀ K' ⊂ K, s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ K') :
    ∀ c : Set V3, FacetOf c s ↔
      ∃ v ∈ V, (bisLe v u ∈ K ∨ bisLe u v ∈ K) ∧ c = s ∩ bis u v := by
  classical
  intro c
  -- every bisector constraint is a nonzero linear halfspace (Rogers.hl:417,
  -- the Skolem step `bis_le v u = {x | 2 % (u - v) dot x ≤ u dot u - v dot v}`)
  obtain ⟨a, b, hab⟩ : ∃ a : Set V3 → V3, ∃ b : Set V3 → ℝ,
      ∀ h ∈ K, a h ≠ 0 ∧ h = {x : V3 | a h ⬝ᵥ x ≤ b h} := by
    have hsk : ∀ h : Set V3, ∃ a : V3, ∃ b : ℝ,
        h ∈ K → (a ≠ 0 ∧ h = {x : V3 | a ⬝ᵥ x ≤ b}) := by
      intro h
      by_cases hK : h ∈ K
      · obtain ⟨v, hvV, hvu, hcase⟩ := h3 h hK
        rcases hcase with heq | heq
        · refine ⟨(2 : ℝ) • (u - v), u ⬝ᵥ u - v ⬝ᵥ v, ?_⟩
          intro _
          refine ⟨?_, ?_⟩
          · intro hcon
            exact hvu (sub_eq_zero.mp
              ((smul_eq_zero.mp hcon).resolve_left (by norm_num))).symm
          · rw [heq, BIS_LE_EQ_HALFSPACE]
            ext x
            simp only [Set.mem_setOf_eq, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
        · refine ⟨(2 : ℝ) • (v - u), v ⬝ᵥ v - u ⬝ᵥ u, ?_⟩
          intro _
          refine ⟨?_, ?_⟩
          · intro hcon
            exact hvu (sub_eq_zero.mp
              ((smul_eq_zero.mp hcon).resolve_left (by norm_num)))
          · rw [heq, BIS_LE_EQ_HALFSPACE]
            ext x
            simp only [Set.mem_setOf_eq, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
      · exact ⟨0, 0, fun hm => absurd hm hK⟩
    choose a b hab using hsk
    exact ⟨a, b, fun h hK => hab h hK⟩
  have hmain := FACET_OF_POLYHEDRON_EXPLICIT (s := s) (F := K) a b h1 h2 hab h4 c
  rw [hmain]
  constructor
  · rintro ⟨h, hK, rfl⟩
    obtain ⟨v, hvV, hvu, hcase⟩ := h3 h hK
    rcases hcase with heq | heq
    · have hplane := HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a h) v u (b h)
        (hab h hK).1 ((hab h hK).2.symm.trans heq)
      exact ⟨v, hvV, Or.inl (by rw [← heq]; exact hK), by rw [hplane, BIS_SYM]⟩
    · have hplane := HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a h) u v (b h)
        (hab h hK).1 ((hab h hK).2.symm.trans heq)
      exact ⟨v, hvV, Or.inr (by rw [← heq]; exact hK), by rw [hplane]⟩
  · rintro ⟨v, hvV, hKmem, rfl⟩
    rcases hKmem with hKmem | hKmem
    · have hplane := HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a (bisLe v u))
        v u (b (bisLe v u)) (hab _ hKmem).1 (hab _ hKmem).2.symm
      exact ⟨bisLe v u, hKmem, by rw [hplane, BIS_SYM]⟩
    · have hplane := HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a (bisLe u v))
        u v (b (bisLe u v)) (hab _ hKmem).1 (hab _ hKmem).2.symm
      exact ⟨bisLe u v, hKmem, by rw [hplane]⟩

/-! ## Rogers.hl:523-825 — facets of Voronoi lists, existence of barV lists -/

/-- Prefix criterion: if `w` and `u` are both initial sublists of a common
list, `w` is an initial sublist of `u`. -/
private theorem p6_initial_sublist_prefix {w u z : List V3}
    (h1 : initialSublist w z) (h2 : initialSublist u z) (hlen : w.length ≤ u.length) :
    initialSublist w u := by
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  have heq : w ++ t1 = u ++ t2 := by rw [← ht1, ← ht2]
  rcases List.append_eq_append_iff.mp heq with hcase | hcase
  · obtain ⟨t, hw, -⟩ := hcase
    exact ⟨t, hw⟩
  · obtain ⟨t, hu, -⟩ := hcase
    rw [hu, List.length_append] at hlen
    have ht0 : t = [] := List.length_eq_zero_iff.mp (by omega)
    rw [ht0, List.append_nil] at hu
    exact ⟨[], by rw [hu, List.append_nil]⟩

/-- Rogers.hl:523 `IDBEZAL`: facets of a Voronoi list of dimension `< 3`. -/
theorem IDBEZAL (V : Set V3) (ul : List V3) (k : ℕ) (F : Set V3) (hs : saturated V)
    (hP : Packing V) (hbar : barV V k ul) (h3 : k < 3) :
    FacetOf F (voronoiList V ul) ↔
      ∃ vl : List V3, F = voronoiList V vl ∧ barV V (k + 1) vl ∧
        truncateSimplex k vl = ul := by
  constructor
  · intro hF
    obtain ⟨h, t, hcons, hhd⟩ := BARV_CONS V k ul hbar
    have hcons' : ul = hdV ul :: t := hcons.trans (by rw [← hhd])
    have hsub : setOfList ul ⊆ V := BARV_SUBSET V k ul hbar
    obtain ⟨K, hKfin, hKeq, hKprop, hKmin⟩ := VORONOI_BARV_CANONICAL V k ul hP hs hbar
    obtain ⟨v, hvV, hKin, hFv⟩ :=
      (FACET_OF_POLYHEDRON_EXPLICIT_BIS V K (voronoiList V ul) (hdV ul) hKfin hKeq
        hKprop hKmin F).mp hF
    have hts : truncateSimplex k (ul ++ [v]) = ul :=
      ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul (ul ++ [v])).2
        ⟨INITIAL_SUBLIST_APPEND ul [v], hbar.1⟩).1
    have hFext : voronoiList V (ul ++ [v]) = F := by
      rw [← VORONOI_LIST_INTER_BIS V ul v (hdV ul) t hsub hvV hcons', hFv]
    have hbarext : barV V (k + 1) (ul ++ [v]) := by
      refine ⟨by rw [List.length_append, List.length_singleton, hbar.1], ?_⟩
      rintro w ⟨hwinit, hwpos⟩
      by_cases hlen : w.length ≤ k + 1
      · have hwinit' : initialSublist w ul :=
          p6_initial_sublist_prefix hwinit (INITIAL_SUBLIST_APPEND ul [v])
            (by rw [hbar.1]; exact hlen)
        exact hbar.2 w ⟨hwinit', hwpos⟩
      · have hlenEq : w.length = (ul ++ [v]).length := by
          have hwle := INITIAL_SUBLIST_LENGTH_LE hwinit
          rw [List.length_append, List.length_singleton, hbar.1] at hwle ⊢
          omega
        have hwEq : w = ul ++ [v] :=
          INITIAL_SUBLIST_UNIQUE hwinit (INITIAL_SUBLIST_REFL (ul ++ [v])) hlenEq rfl
        subst hwEq
        have hlen4 : (ul ++ [v]).length = k + 2 := by
          rw [List.length_append, List.length_singleton, hbar.1]
        refine ⟨by rw [hlen4]; omega, ?_, ?_⟩
        · intro z hz
          rcases List.mem_append.1 hz with hz | hz
          · exact hsub hz
          · rw [List.mem_singleton] at hz
            rw [hz]
            exact hvV
        · rw [hFext, hlen4]
          have h1 := hF.2.2
          rw [AFF_DIM_VORONOI_LIST V ul k hbar] at h1
          omega
    exact ⟨ul ++ [v], hFext.symm, hbarext, hts⟩
  · rintro ⟨vl, hFvl, hbarvl, hts⟩
    obtain ⟨hinit, hlenul⟩ := (TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul vl).1 ⟨hts, by
      have := hbarvl.1
      omega⟩
    rw [hFvl]
    refine ⟨KHEJKCI_GEN V k (k + 1) ul vl hs hP hbar hbarvl hinit, ?_, ?_⟩
    · exact BARV_IMP_VORONOI_LIST_NOT_EMPTY V vl (k + 1) hbarvl
    · rw [AFF_DIM_VORONOI_LIST V vl (k + 1) hbarvl, AFF_DIM_VORONOI_LIST V ul k hbar]
      omega

/-- The supremum of a nonempty, bounded-above, closed set of reals belongs
to the set. -/
private theorem p6_sSup_mem_closed (I : Set ℝ) (hne : I.Nonempty) (hbdd : BddAbove I)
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

/-- A compact convex set of positive affine dimension has two distinct
points. -/
private theorem p6_two_distinct_of_affDim_pos {s : Set V3} (hsne : s.Nonempty)
    (hdim : 0 < affDim s) : ∃ x ∈ s, ∃ y ∈ s, x ≠ y := by
  by_contra hall
  push_neg at hall
  obtain ⟨x₀, hx₀⟩ := hsne
  have hseq : s = {x₀} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hx₀, fun z hz => hall z hz x₀ hx₀⟩
  rw [hseq, affDim_singleton] at hdim
  omega

/-- Boundary-point lemma behind Rogers.hl:694: a point of a compact
polyhedron lies in the convex hull of `p0` and a facet (or is `p0`
itself). -/
private theorem p6_mem_hull_insert_facet (s : Set V3) (p0 v : V3)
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
      hTdef ▸ p6_sSup_mem_closed _ ⟨0, hzero⟩ hbdd hIcl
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

/-- Specialization of HOL `POLYTOPE_UNION_CONVEX_HULL_FACETS` (polytope.ml)
to a compact polyhedron of positive dimension. -/
private theorem p6_union_convex_hull_facets (s : Set V3) (p : V3) (hsp : polyhedron s)
    (hcomp : _root_.IsCompact s) (hdim : 0 < affDim s) (hp : p ∈ s) :
    s = ⋃₀ {convexHull ℝ (insert p f) | f ∈ {f : Set V3 | FacetOf f s}} := by
  classical
  have hsne : s.Nonempty := ⟨p, hp⟩
  have hconv : Convex ℝ s := POLYHEDRON_IMP_CONVEX hsp
  obtain ⟨x, hx, y, hy, hxy⟩ := p6_two_distinct_of_affDim_pos hsne hdim
  have hfacet : ∃ f : Set V3, FacetOf f s := by
    rcases eq_or_ne x p with hx0 | hx0
    · obtain ⟨f, hf, -⟩ := (p6_mem_hull_insert_facet s p y hsp hcomp hp hy).resolve_left
        (fun heq => hxy (by rw [hx0]; exact heq.symm))
      exact ⟨f, hf⟩
    · obtain ⟨f, hf, -⟩ := (p6_mem_hull_insert_facet s p x hsp hcomp hp hx).resolve_left hx0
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
        (p6_mem_hull_insert_facet s p v hsp hcomp hp hv).resolve_left hv0
      exact Set.mem_sUnion.2 ⟨convexHull ℝ (insert p f), ⟨f, hf, rfl⟩, hvm⟩
  · rintro ⟨T, ⟨f, hf, rfl⟩, hvT⟩
    have hsub : insert p f ⊆ s := by
      intro z hz
      rcases Set.mem_insert_iff.1 hz with hz | hz
      · rw [hz]; exact hp
      · exact hf.1.1 hz
    exact convexHull_min hsub hconv hvT

/-- Monotonicity of Voronoi lists under initial sublists. -/
private theorem p6_voronoi_list_mono_init (V : Set V3) (t u : List V3)
    (h : initialSublist t u) : voronoiList V u ⊆ voronoiList V t := by
  intro x hx
  simp only [voronoiList, voronoiSet, Set.mem_sInter] at hx ⊢
  intro A hA
  obtain ⟨v, hv, rfl⟩ := hA
  exact hx _ ⟨v, SET_OF_LIST_INITIAL_SUBLIST_SUBSET h hv, rfl⟩

/-- Rogers.hl:694 `VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS`. -/
theorem VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS (V : Set V3) (ul : List V3) (k : ℕ)
    (p : V3) (hP : Packing V) (hs : saturated V) (hbar : barV V k ul) (hk3 : k < 3)
    (hp : p ∈ voronoiList V ul) :
    voronoiList V ul =
      ⋃₀ {convexHull ℝ (insert p (voronoiList V vl)) | vl ∈ {vl : List V3 |
        barV V (k + 1) vl ∧ truncateSimplex k vl = ul}} := by
  classical
  have hcomp : _root_.IsCompact (voronoiList V ul) :=
    POLYTOPE_IMP_COMPACT (POLYTOPE_VORONOI_LIST_BARV V ul k hP hs hbar)
  have hsp : polyhedron (voronoiList V ul) :=
    POLYHEDRON_VORONOI_LIST V ul hP hs (BARV_SUBSET V k ul hbar)
  have hdim : 0 < affDim (voronoiList V ul) := by
    rw [AFF_DIM_VORONOI_LIST V ul k hbar]
    omega
  have hmain := p6_union_convex_hull_facets (voronoiList V ul) p hsp hcomp hdim hp
  have hfam : {convexHull ℝ (insert p f) | f ∈ {f : Set V3 |
      FacetOf f (voronoiList V ul)}} =
      {convexHull ℝ (insert p (voronoiList V vl)) | vl ∈ {vl : List V3 |
        barV V (k + 1) vl ∧ truncateSimplex k vl = ul}} := by
    ext T
    constructor
    · rintro ⟨f, hf, hTeq⟩
      obtain ⟨vl, hvl1, hvl2, hvl3⟩ := (IDBEZAL V ul k f hs hP hbar hk3).mp hf
      exact ⟨vl, ⟨hvl2, hvl3⟩, by rw [← hTeq, hvl1]⟩
    · rintro ⟨vl, hmem, hTeq⟩
      obtain ⟨hvl2, hvl3⟩ := hmem
      have hf : FacetOf (voronoiList V vl) (voronoiList V ul) :=
        (IDBEZAL V ul k (voronoiList V vl) hs hP hbar hk3).mpr ⟨vl, rfl, hvl2, hvl3⟩
      exact ⟨voronoiList V vl, hf, by rw [hTeq]⟩
  rw [hmain, hfam]

/-- Rogers.hl:754 `NUMSEG_SUBSET_INDUCT`. -/
theorem NUMSEG_SUBSET_INDUCT (s : Set ℕ) (a b : ℕ) (ha : a ∈ s)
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

/-- Rogers.hl:778 `BARV_EXISTS`: a `barV V k` list extends to `barV V (k+1)`.
The cell `voronoi_list V wl` is nonempty (dimension `3 - k > 0`, so not the
empty set of dimension `-1`), hence the union decomposition of
`VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS` (Rogers.hl:694) has a nonempty
index family, which is exactly an extension `vl` with
`barV V (k + 1) vl` and `truncateSimplex k vl = wl`. -/
-- Follows from POLYHEDRON_VORONOI_LIST, POLYTOPE_VORONOI_LIST,
-- AFF_DIM_VORONOI_LIST, and VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS.
theorem BARV_EXISTS (V : Set V3) (wl : List V3) (k : ℕ) (hP : Packing V)
    (hs : saturated V) (hk3 : k < 3) (hbar : barV V k wl) :
    ∃ vl : List V3, barV V (k + 1) vl ∧ truncateSimplex k vl = wl := by
  have hdim : 0 < affDim (voronoiList V wl) := by
    rw [AFF_DIM_VORONOI_LIST V wl k hbar]
    omega
  have hne : (voronoiList V wl).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [h0, affDim_empty] at hdim
    omega
  obtain ⟨p, hp⟩ := hne
  have hpmem : p ∈ ⋃₀ {convexHull ℝ (insert p (voronoiList V vl)) |
      vl ∈ {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} := by
    rw [← VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS V wl k p hP hs hbar hk3 hp]
    exact hp
  obtain ⟨T, hT, -⟩ := Set.mem_sUnion.1 hpmem
  obtain ⟨vl, hv, rfl⟩ := hT
  exact ⟨vl, hv.1, hv.2⟩

/-- Rogers.hl:803 `BARV_EXISTS_ALT`. -/
theorem BARV_EXISTS_ALT (V : Set V3) (k : ℕ) (hP : Packing V) (hs : saturated V)
    (hk3 : k ≤ 3) : ∃ ul : List V3, barV V k ul := by
  induction k with
  | zero =>
    obtain ⟨v, hv, -⟩ := TIWWFYQ V 0 hP hs
    exact ⟨[v], p6_barV_0 V hP v hv⟩
  | succ k ih =>
    obtain ⟨ul, hul⟩ := ih (by omega)
    obtain ⟨vl, hv2, -⟩ := BARV_EXISTS V ul k hP hs (by omega) hul
    exact ⟨vl, hv2⟩

/-! ## Rogers.hl:826-1255 — GLTVHUM (Rogers simplex covering) -/

/-- `hull (A ∪ hull B) = hull (A ∪ B)` (pack3.hl:144 `CONV_UNION_lemma`). -/
private theorem p6_convexHull_union_hull (A B : Set V3) :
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

/-- Image-congruent families have equal unions. -/
private theorem p6_sUnion_image_congr {α : Type*} {F : Set α} {f g : α → Set V3}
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

/-- Star lemma (HOL convex1.ml:2999 `CONVEX_HULL_UNION_UNIONS`): for a
nonempty family with convex union, the hull of `S ∪ ⋃₀ 𝒞` is the union of
the hulls of `S ∪ c`. -/
private theorem p6_convexHull_sUnion_left (S : Set V3) (𝒞 : Set (Set V3))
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

/-- Step lemma (C) of `GLTVHUM_lemma1`: the union of the "one-point
extension" hulls around a Voronoi list is the list itself (this is
`VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS` at the point `omega_list_n wl k`). -/
private theorem p6_gltvhum_union_g (V : Set V3) (wl : List V3) (k : ℕ) (hP : Packing V)
    (hs : saturated V) (hk3 : k < 3) (hbar : barV V k wl) :
    ⋃₀ {convexHull ℝ (insert (omegaListN V vl k) (voronoiList V vl)) | vl ∈
      {vl : List V3 | barV V (k + 1) vl ∧ truncateSimplex k vl = wl}} =
    voronoiList V wl := by
  have hp : omegaListN V wl k ∈ voronoiList V wl := by
    have h1 := OMEGA_LIST_N_IN_VORONOI_LIST V wl k k hbar (le_refl k)
    rwa [TRUNCATE_SIMPLEX_REFL k wl hbar.1] at h1
  rw [VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS V wl k (omegaListN V wl k) hP hs hbar
    hk3 hp]
  ext T
  simp only [Set.mem_sUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, hT, hx⟩
    obtain ⟨vl, hbarvl, hts, rfl⟩ := hT
    obtain ⟨hbarvl, hts⟩ := hbarvl
    have homega : omegaListN V vl k = omegaListN V wl k := by
      have hlen : vl.length = k + 2 := hbarvl.1
      have h5 := OMEGA_LIST_N_LEMMA V vl k 0 (by omega)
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
      have h5 := OMEGA_LIST_N_LEMMA V vl k 0 (by omega)
      rw [Nat.add_zero, hts] at h5
      exact h5
    rw [← homega] at hx
    refine ⟨convexHull ℝ (insert (omegaListN V vl k) (voronoiList V vl)),
      Set.mem_setOf.2 ⟨vl, ⟨hbarvl, hts⟩, rfl⟩, hx⟩

/-- The `j..k` omega-window splits into the `j..k-1` window plus the top
point (HOL Rogers.hl:944-964). -/
private theorem p6_image_Icc_succ (f : ℕ → V3) (j k : ℕ) (hjk : j ≤ k) :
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

/-- Re-indexing a family union through the family image (the ∃-setOf
bookkeeping between the star lemma's `c ∈ 𝒞` form and the `vl`-indexed
form). -/
private theorem p6_sUnion_image_image {α β : Type*} {F : Set α} (g : α → β)
    (h : β → Set V3) :
    ⋃₀ {h (g x) | x ∈ F} = ⋃₀ {h y | y ∈ {g x | x ∈ F}} := by
  ext z
  simp only [Set.mem_sUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨T, ⟨x, hxF, rfl⟩, hzT⟩
    exact ⟨h (g x), ⟨g x, ⟨x, hxF, rfl⟩, rfl⟩, hzT⟩
  · rintro ⟨T, ⟨y, ⟨x, hxF, rfl⟩, rfl⟩, hzT⟩
    exact ⟨h (g x), ⟨x, hxF, rfl⟩, hzT⟩

/-- A singleton-indexed family union collapses to the member. -/
private theorem p6_sUnion_singleton_image {α : Type*} (q : α → Set V3) (a : α) :
    ⋃₀ {q v | v ∈ ({a} : Set α)} = q a := by
  ext z
  simp only [Set.mem_sUnion, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨T, ⟨v, rfl, rfl⟩, hzT⟩
    exact hzT
  · intro hz
    exact ⟨q a, ⟨a, rfl, rfl⟩, hz⟩

/-- Step lemma (A) of `GLTVHUM_lemma1` (HOL Rogers.hl:905-942): split the
`(k+1)`-family through the truncation at level `k`. -/
private theorem p6_union_split (V : Set V3) (ul : List V3) (j k : ℕ) (hjk : j ≤ k)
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
      TRUNCATE_SIMPLEX_BARV V k (k + 1) vl hb (by omega)
    have htwl : truncateSimplex j (truncateSimplex k vl) = ul := by
      rw [TRUNCATE_TRUNCATE_SIMPLEX vl j k hjk (by omega)]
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
      (TRUNCATE_TRUNCATE_SIMPLEX v j k hjk (by omega)).symm.trans htv⟩, rfl⟩, hzT⟩

/-- Rogers.hl:826 `GLTVHUM_lemma1`. -/
theorem GLTVHUM_lemma1 (V : Set V3) (ul : List V3) (j : ℕ) (hP : Packing V)
    (hs : saturated V) (hj : j < 3) (hbar : barV V j ul) :
    {k : ℕ | k ∈ (Finset.Icc j 3 : Set ℕ) ∧ voronoiList V ul =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (k - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 |
        barV V k vl ∧ truncateSimplex j vl = ul}}} = (Finset.Icc j 3 : Set ℕ) := by
  -- Induction on k (NUMSEG_SUBSET_INDUCT). The `barV V j` family is `{ul}`
  -- (TRUNCATE_SIMPLEX_INITIAL_SUBLIST + TRUNCATE_SIMPLEX_REFL).
  have hclaim : ∀ vl : List V3, barV V j vl ∧ truncateSimplex j vl = ul ↔ vl = ul := by
    intro vl
    constructor
    · rintro ⟨hbarvl, hts⟩
      have h1 := (TRUNCATE_SIMPLEX_INITIAL_SUBLIST j vl vl).2
        ⟨INITIAL_SUBLIST_REFL vl, hbarvl.1⟩
      exact (hts.symm.trans h1.1).symm
    · rintro rfl
      exact ⟨hbar, TRUNCATE_SIMPLEX_REFL _ _ hbar.1⟩
  -- Base k = j: family = {ul}; j = 0 uses VORONOI_LIST_SING + CENTER_IN_VORONOI_CELL +
  -- CONVEX_VORONOI_CLOSED, and j > 0 uses Icc_eq_empty + CONVEX_VORONOI_LIST.
  have hbase : voronoiList V ul =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j (j - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 |
        barV V j vl ∧ truncateSimplex j vl = ul}} := by
    have hsingleton : {vl : List V3 | barV V j vl ∧ truncateSimplex j vl = ul} = {ul} := by
      ext v
      simpa only [Set.mem_setOf_eq, Set.mem_singleton_iff] using hclaim v
    rw [hsingleton, p6_sUnion_singleton_image]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 (show ul.length = 1 from hbar.1)
      rw [VORONOI_LIST_SING, show (0 : ℕ) - 1 = 0 from by omega]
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
        Set.insert_eq_of_mem (CENTER_IN_VORONOI_CELL V y).1,
        (CONVEX_VORONOI_CLOSED V y).convexHull_eq]
    · have hempty : Finset.Icc j (j - 1) = ∅ := Finset.Icc_eq_empty_iff.2 (by omega)
      have himge : {omegaListN V ul i | i ∈ Finset.Icc j (j - 1)} = (∅ : Set V3) := by
        rw [hempty]
        ext z
        simp
      rw [himge, Set.empty_union, (CONVEX_VORONOI_LIST V ul).convexHull_eq]
  -- Step k -> k + 1: (A) p6_union_split -> (B) stepB hull-window rearrange ->
  -- pointwise omega-window agreement vl <-> wl (OMEGA_LIST_N_LEMMA) ->
  -- p6_convexHull_sUnion_left (nonempty via BARV_EXISTS, convex via
  -- p6_gltvhum_union_g + CONVEX_VORONOI_LIST) -> p6_sUnion_image_image -> IH.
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
      rw [p6_convexHull_union_hull, Set.insert_eq, ← Set.union_assoc,
        ← p6_image_Icc_succ (omegaListN V v) j k hjk]
    -- (C)+(D) Inner identity: for fixed wl (barV V k wl), union over vl = hull of S_wl.
    have wl2 : ∀ wl : List V3, barV V k wl →
        ⋃₀ {convexHull ℝ ({omegaListN V v i | i ∈ Finset.Icc j k} ∪ voronoiList V v) |
            v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}} =
        convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪
          voronoiList V wl) := by
      intro wl hbw
      have hkC := p6_gltvhum_union_g V wl k hP hs hk3 hbw
      obtain ⟨v0, hv0, hv0t⟩ := BARV_EXISTS V wl k hP hs hk3 hbw
      have hne : ({convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)) |
          v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}} :
            Set (Set V3)).Nonempty :=
        ⟨convexHull ℝ (insert (omegaListN V v0 k) (voronoiList V v0)),
          ⟨v0, ⟨hv0, hv0t⟩, rfl⟩⟩
      have hconv : Convex ℝ (⋃₀ {convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)) |
          v ∈ {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl}}) := by
        rw [hkC]
        exact CONVEX_VORONOI_LIST V wl
      have hstar := p6_convexHull_sUnion_left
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
          have h5 := OMEGA_LIST_N_LEMMA V v i (k - i) (by omega)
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
      exact (p6_sUnion_image_congr hpt).trans
        ((p6_sUnion_image_image
            (F := {v : List V3 | barV V (k + 1) v ∧ truncateSimplex k v = wl})
            (fun v => convexHull ℝ (insert (omegaListN V v k) (voronoiList V v)))
            (fun c => convexHull ℝ ({omegaListN V wl i | i ∈ Finset.Icc j (k - 1)} ∪ c))).trans
          (hstar.symm.trans (by rw [hkC])))
    -- (A) Split over wl, apply wl2 pointwise, and close via the IH.
    rw [p6_union_split V ul j k hjk
      (fun vl => convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc j k} ∪
        voronoiList V vl))]
    refine ih.trans (p6_sUnion_image_congr ?_).symm
    intro wl hwl
    obtain ⟨hbw, -⟩ := hwl
    exact wl2 wl hbw
  ext k
  constructor
  · rintro ⟨hk, -⟩
    exact hk
  · intro hk
    have hkle : j ≤ k ∧ k ≤ 3 := Finset.mem_Icc.1 (Finset.mem_coe.1 hk)
    exact NUMSEG_SUBSET_INDUCT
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

/-- Rogers.hl:1152 `GLTVHUM`: the closed Voronoi cell of `u0` is covered by
the Rogers simplices rooted at `u0`. -/
theorem GLTVHUM (V : Set V3) (u0 p : V3) (h : Packing V ∧ saturated V) (hu0 : u0 ∈ V) :
    p ∈ voronoiClosed V u0 ↔
      ∃ vl : List V3, barV V 3 vl ∧ p ∈ rogers V vl ∧ truncateSimplex 0 vl = [u0] :=
  GLTVHUM_concl V u0 p h hu0


end Kepler.Text
