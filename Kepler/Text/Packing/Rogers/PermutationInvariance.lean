module

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Packing.Rogers.CircumcenterProjection
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Rogers Simplices: Bisector Affine Dimension and Permutation Invariance (`Rogers.hl`, Part 3)

Port of Flyspeck `packing/Rogers.hl` (`YIFVQDV_lemma_aff_dim` and `YIFVQDV_1`):
* Affine dimension identity for `voronoiList V vl` as an intersection of bisectors
  (`YIFVQDV_lemma_aff_dim`).
* Permutation invariance of `barV` under prefix permutations (`YIFVQDV_1`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical

/-- `affDim` of an affine hull (`p6_affDim_affineSpan` pattern). -/
private theorem p7_affDim_affineSpan (s : Set V3) :
    affDim ((affineSpan ℝ s : Set V3)) = affDim s := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs, affDim_empty, AffineSubspace.span_empty, AffineSubspace.bot_coe, affDim_empty]
  · have hne : s ≠ ∅ := Set.nonempty_iff_ne_empty.mp hs
    have hne2 : (affineSpan ℝ s : Set V3) ≠ ∅ := by
      intro h0
      exact hne (Set.subset_empty_iff.1 (h0 ▸ subset_affineSpan ℝ s))
    simp only [affDim, if_neg hne, if_neg hne2]
    rw [← AffineSubspace.direction_eq_vectorSpan (affineSpan ℝ s), direction_affineSpan]

/-- The bisector family over a set is itself an affine set (the carrier of
its affine hull, by `AFFINE_HULL_INTERS_BIS`). -/
private theorem p7_inters_bis_affine (p : V3) (s : Set V3) :
    ∃ K : AffineSubspace ℝ V3, (K : Set V3) = ⋂₀ {bis p v | v ∈ s} :=
  ⟨affineSpan ℝ (⋂₀ {bis p v | v ∈ s}), AFFINE_HULL_INTERS_BIS p s⟩

/-- HL `YIFVQDV_lemma_aff_dim` (Rogers.hl:8656). -/
theorem YIFVQDV_lemma_aff_dim (V : Set V3) (vl : List V3) (hV : Packing V)
    (hsub : setOfList vl ⊆ V) (hind : ¬ affineDependent (setOfList vl))
    (hl2 : hl vl < Real.sqrt 2) :
    affDim (voronoiList V vl) =
      affDim (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl}) := by
  classical
  rcases eq_or_ne (setOfList vl) (∅ : Set V3) with hE | hne
  · -- the empty list: both families are empty, both sides are `univ`
    cases vl with
    | nil =>
      have h1 : voronoiList V ([] : List V3) = (univ : Set V3) := by
        rw [voronoiList]
        ext q
        simp [voronoiSet, setOfList]
      have h2 : (⋂₀ {bis (hdV ([] : List V3)) v | v ∈ setOfList ([] : List V3)}) =
          (univ : Set V3) := by
        ext q
        simp [setOfList]
      rw [h1, h2]
    | cons a t =>
      have hmem : (a : V3) ∈ setOfList (a :: t) := by simp [setOfList]
      rw [hE] at hmem
      simp at hmem
  · -- the gap ball around the circumcenter
    have hgap : ∀ u ∈ setOfList vl, ∀ v ∈ V \ setOfList vl,
        dist v (circumcenter (setOfList vl)) > dist u (circumcenter (setOfList vl)) := by
      intro u hu v hv
      exact XYOFCGX V (setOfList vl) (circumcenter (setOfList vl)) hV hsub hind rfl hl2 u v
        hu hv
    obtain ⟨r, hrpos, hrgap⟩ := NEIGHBORHOOD_lemma V (setOfList vl)
      (circumcenter (setOfList vl)) hV hsub hgap
    have hdm : hdV vl ∈ setOfList vl := by
      cases vl with
      | nil =>
        have hE0 : setOfList ([] : List V3) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro q hq
          exact absurd (Set.mem_setOf.mp hq) List.not_mem_nil
        exact absurd hE0 hne
      | cons a t => simp [setOfList, hdV]
    have hlen1 : 1 ≤ vl.length := by
      cases vl with
      | nil =>
        exact absurd (Set.eq_empty_of_forall_notMem fun q hq => by
          simp [setOfList] at hq) hne
      | cons a t => simp
    have hpH : circumcenter (setOfList vl) ∈
        (affineSpan ℝ (voronoiList V vl) : Set V3) :=
      subset_affineSpan ℝ _ (CIRCUMCENTER_IN_VORONOI_SET V (setOfList vl) hV hsub hind hl2)
    have heq : (affineSpan ℝ (voronoiList V vl) : Set V3) ∩ Metric.ball
        (circumcenter (setOfList vl)) r =
        (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl}) ∩ Metric.ball
        (circumcenter (setOfList vl)) r := by
      ext q
      rw [Set.mem_inter_iff, Set.mem_inter_iff]
      constructor
      · rintro ⟨hqa, hqb⟩
        exact ⟨AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS V vl hsub hqa, hqb⟩
      · rintro ⟨hqt, hqb⟩
        have hqvc : q ∈ voronoiClosed V (hdV vl) := by
          intro w hw
          by_cases hwS : w ∈ setOfList vl
          · have h2 : dist q (hdV vl) = dist q w :=
              Set.mem_sInter.mp hqt _ (by simpa using ⟨w, hwS, rfl⟩)
            show dist q (hdV vl) ≤ dist q w
            linarith
          · have hg := hrgap q hqb (hdV vl) hdm w ⟨hw, hwS⟩
            rw [dist_comm w q, dist_comm (hdV vl) q] at hg
            exact le_of_lt hg
        have hqvl : q ∈ voronoiList V vl := by
          rw [VORONOI_LIST_EQ_INTERS_BIS V vl hsub hlen1]
          exact ⟨hqvc, hqt⟩
        exact ⟨subset_affineSpan ℝ _ hqvl, hqb⟩
    have hspaneq := AFFINES_INTER_BALL_EQ_IMP_EQ
      (affineSpan ℝ (voronoiList V vl) : Set V3)
      (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl})
      (circumcenter (setOfList vl)) r
      ⟨affineSpan ℝ (voronoiList V vl), rfl⟩
      (p7_inters_bis_affine (hdV vl) (setOfList vl)) hrpos heq hpH
    calc affDim (voronoiList V vl)
        = affDim ((affineSpan ℝ (voronoiList V vl) : Set V3)) :=
          (p7_affDim_affineSpan (voronoiList V vl)).symm
      _ = affDim (⋂₀ {bis (hdV vl) v | v ∈ setOfList vl}) := by rw [hspaneq]

/-! ## YIFVQDV_1 (permutation invariance) .. WQPRRDY (capstone) -/

/-! ### YIFVQDV_1 support kit (bisector dimensions and prefix dimensions) -/

/-- Four pairwise-distinct points give a 4-element set. -/
private theorem p7_card4_of_distinct {a b c d : V3} (h1 : a ≠ b) (h2 : a ≠ c)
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

/-- Three pairwise-distinct points give a 3-element set. -/
private theorem p7_card3_of_distinct {a b c : V3} (h1 : a ≠ b) (h2 : a ≠ c)
    (h3 : b ≠ c) : Nat.card ({a, b, c} : Set V3) = 3 := by
  have e1 : ({a, b, c} : Set V3).ncard = ({b, c} : Set V3).ncard + 1 :=
    Set.ncard_insert_of_notMem (by simp; tauto)
  have e2 : ({b, c} : Set V3).ncard = ({c} : Set V3).ncard + 1 :=
    Set.ncard_insert_of_notMem (by simp; tauto)
  have e3 : ({c} : Set V3).ncard = 1 := Set.ncard_singleton c
  have he : Nat.card ({a, b, c} : Set V3) = ({a, b, c} : Set V3).ncard := rfl
  omega

/-- Two distinct points give a 2-element set. -/
private theorem p7_card2_of_distinct {a b : V3} (h : a ≠ b) :
    Nat.card ({a, b} : Set V3) = 2 := by
  have e1 : ({a, b} : Set V3).ncard = ({b} : Set V3).ncard + 1 :=
    Set.ncard_insert_of_notMem (by simp [h])
  have e2 : ({b} : Set V3).ncard = 1 := Set.ncard_singleton b
  have he : Nat.card ({a, b} : Set V3) = ({a, b} : Set V3).ncard := rfl
  omega

/-- Affine dependence passes to supersets (contrapositive form used for
subsets of an affinely independent point set). -/
private theorem p7_not_affineDependent_subset {s t : Set V3} (hsub : s ⊆ t)
    (ht : ¬ affineDependent t) : ¬ affineDependent s := by
  intro hs
  exact ht (fun hti => hs (AffineIndependent.mono hti hsub))

/-- `voronoiNondg` only depends on the point set and the list length. -/
private theorem p7_voronoiNondg_congr {V : Set V3} {a b : List V3}
    (hset : setOfList a = setOfList b) (hlen : a.length = b.length) :
    voronoiNondg V a ↔ voronoiNondg V b := by
  simp only [voronoiNondg, voronoiList, hset, hlen]

/-- A list's point set is contained in the point set of any extension. -/
private theorem p7_setOfList_append {l1 l2 : List V3} :
    setOfList l1 ⊆ setOfList (l1 ++ l2) := by
  intro t ht
  exact List.mem_append.mpr (Or.inl ht)

/-- Initial sublists of a four-point list. -/
private theorem p7_initSublist_four {a b c d : V3} {zl : List V3}
    (hini : initialSublist zl [a, b, c, d]) (hz : 0 < zl.length) :
    zl = [a, b, c, d] ∨ zl = [a, b, c] ∨ zl = [a, b] ∨ zl = [a] := by
  obtain ⟨yl, hyl0⟩ := hini
  have h4 : ([a, b, c, d] : List V3).length = 4 := by simp
  have hlen0 : ([a, b, c, d] : List V3).length = zl.length + yl.length := by
    rw [hyl0, List.length_append]
  cases zl with
  | nil => exact absurd hz (by simp)
  | cons x t =>
    simp only [List.cons_append, List.nil_append] at hyl0
    cases t with
    | nil =>
      injection hyl0 with e1 _
      exact Or.inr (Or.inr (Or.inr (by rw [e1])))
    | cons y t2 =>
      cases t2 with
      | nil =>
        injection hyl0 with e1 e2
        injection e2 with e3 _
        exact Or.inr (Or.inr (Or.inl (by rw [e1, e3])))
      | cons z t3 =>
        cases t3 with
        | nil =>
          injection hyl0 with e1 e2
          injection e2 with e3 e4
          injection e4 with e5 _
          exact Or.inr (Or.inl (by rw [e1, e3, e5]))
        | cons w t4 =>
          cases t4 with
          | nil =>
            injection hyl0 with e1 e2
            injection e2 with e3 e4
            injection e4 with e5 e6
            injection e6 with e7 _
            exact Or.inl (by rw [e1, e3, e5, e7])
          | cons v t5 =>
            exfalso
            have h5 : 5 ≤ (x :: y :: z :: w :: v :: t5).length := by simp
            omega

/-- Initial sublists of a three-point list. -/
private theorem p7_initSublist_three {a b c : V3} {zl : List V3}
    (hini : initialSublist zl [a, b, c]) (hz : 0 < zl.length) :
    zl = [a, b, c] ∨ zl = [a, b] ∨ zl = [a] := by
  obtain ⟨yl, hyl0⟩ := hini
  have hlen0 : ([a, b, c] : List V3).length = zl.length + yl.length := by
    rw [hyl0, List.length_append]
  simp at hlen0
  cases zl with
  | nil => exact absurd hz (by simp)
  | cons x t =>
    simp only [List.cons_append, List.nil_append] at hyl0
    cases t with
    | nil =>
      injection hyl0 with e1 _
      exact Or.inr (Or.inr (by rw [e1]))
    | cons y t2 =>
      cases t2 with
      | nil =>
        injection hyl0 with e1 e2
        injection e2 with e3 _
        exact Or.inr (Or.inl (by rw [e1, e3]))
      | cons z t3 =>
        cases t3 with
        | nil =>
          injection hyl0 with e1 e2
          injection e2 with e3 e4
          injection e4 with e5 _
          exact Or.inl (by rw [e1, e3, e5])
        | cons w t4 =>
          exfalso
          have h5 : 4 ≤ (x :: y :: z :: w :: t4).length := by simp
          omega

/-- Initial sublists of a two-point list. -/
private theorem p7_initSublist_two {a b : V3} {zl : List V3}
    (hini : initialSublist zl [a, b]) (hz : 0 < zl.length) :
    zl = [a, b] ∨ zl = [a] := by
  obtain ⟨yl, hyl0⟩ := hini
  have hlen0 : ([a, b] : List V3).length = zl.length + yl.length := by
    rw [hyl0, List.length_append]
  simp at hlen0
  cases zl with
  | nil => exact absurd hz (by simp)
  | cons x t =>
    simp only [List.cons_append, List.nil_append] at hyl0
    cases t with
    | nil =>
      injection hyl0 with e1 _
      exact Or.inr (by rw [e1])
    | cons y t2 =>
      cases t2 with
      | nil =>
        injection hyl0 with e1 e2
        injection e2 with e3 _
        exact Or.inl (by rw [e1, e3])
      | cons z t3 =>
        exfalso
        have h4 : 3 ≤ (x :: y :: z :: t3).length := by simp
        omega

/-- Explicit shape of a length-one list. -/
private theorem p7_list1_eq (ul : List V3) (h : ul.length = 1) :
    ∃ u0, ul = [u0] := by
  cases ul with
  | nil => simp at h
  | cons u0 t =>
    cases t with
    | nil => exact ⟨u0, rfl⟩
    | cons u1 t => simp at h

/-- Explicit shape of a length-two list. -/
private theorem p7_list2_eq (ul : List V3) (h : ul.length = 2) :
    ∃ u0 u1, ul = [u0, u1] := by
  cases ul with
  | nil => simp at h
  | cons u0 t =>
    cases t with
    | nil => simp at h
    | cons u1 t =>
      cases t with
      | nil => exact ⟨u0, u1, rfl⟩
      | cons u2 t => simp at h

/-- Explicit shape of a length-three list. -/
private theorem p7_list3_eq (ul : List V3) (h : ul.length = 3) :
    ∃ u0 u1 u2, ul = [u0, u1, u2] := by
  cases ul with
  | nil => simp at h
  | cons u0 t =>
    cases t with
    | nil => simp at h
    | cons u1 t =>
      cases t with
      | nil => simp at h
      | cons u2 t =>
        cases t with
        | nil => exact ⟨u0, u1, u2, rfl⟩
        | cons u3 t => simp at h

/-- Explicit shape of a length-four list. -/
private theorem p7_list4_eq (ul : List V3) (h : ul.length = 4) :
    ∃ u0 u1 u2 u3, ul = [u0, u1, u2, u3] := by
  cases ul with
  | nil => simp at h
  | cons u0 t =>
    cases t with
    | nil => simp at h
    | cons u1 t =>
      cases t with
      | nil => simp at h
      | cons u2 t =>
        cases t with
        | nil => simp at h
        | cons u3 t =>
          cases t with
          | nil => exact ⟨u0, u1, u2, u3, rfl⟩
          | cons u4 t => simp at h

/-- The inner-product functional on `V3` (the `p15_dotR` pattern). -/
private noncomputable def p7_dotR (a : V3) : V3 →ₗ[ℝ] ℝ where
  toFun x := inner ℝ a x
  map_add' x y := inner_add_right a x y
  map_smul' r x := real_inner_smul_right a x r

/-- The coe family on a set has the set as its range. -/
private theorem p7_range_coe {S : Set V3} :
    Set.range (fun x : ↥S => (x : V3)) = S := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact x.2
  · intro hy; exact ⟨⟨y, hy⟩, rfl⟩

/-- For `a ≠ 0` the kernel of the inner-product functional has finrank `2`. -/
private theorem p7_finrank_ker_dot {a : V3} (ha : a ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (p7_dotR a)) = 2 := by
  have hDpos : (0:ℝ) < p7_dotR a a := by
    show 0 < inner ℝ a a
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr ha) 2
  have hrange_ne : LinearMap.range (p7_dotR a) ≠ ⊥ := by
    intro hbot
    have hx : p7_dotR a a ∈ LinearMap.range (p7_dotR a) := ⟨a, rfl⟩
    rw [hbot] at hx
    exact hDpos.ne' (Submodule.mem_bot (R := ℝ) |>.mp hx)
  have hnk := LinearMap.finrank_range_add_finrank_ker (p7_dotR a)
  have h3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
  rw [h3] at hnk
  have hfrle : Module.finrank ℝ (LinearMap.range (p7_dotR a)) ≤ 1 := by
    refine le_trans (Submodule.finrank_mono (le_top : LinearMap.range (p7_dotR a) ≤ _)) ?_
    simp
  have hfrne : Module.finrank ℝ (LinearMap.range (p7_dotR a)) ≠ 0 := by
    intro h
    apply hrange_ne
    exact (Submodule.finrank_eq_zero).mp h
  omega

/-- A bisector is the carrier of the affine subspace through the midpoint
with direction the kernel of the inner-product functional. -/
private theorem p7_bis_mk' (a b : V3) :
    (AffineSubspace.mk' ((2⁻¹ : ℝ) • (a + b))
        (LinearMap.ker (p7_dotR (b - a))) : Set V3) = bis a b := by
  ext x
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker]
  show inner ℝ (b - a) (x - (2⁻¹ : ℝ) • (a + b)) = 0 ↔ dist x a = dist x b
  have hsqinj : ‖x - a‖ = ‖x - b‖ ↔ ‖x - a‖ ^ 2 = ‖x - b‖ ^ 2 := by
    constructor
    · intro hh; rw [hh]
    · intro hh
      have hA : 0 ≤ ‖x - a‖ := norm_nonneg _
      have hB : 0 ≤ ‖x - b‖ := norm_nonneg _
      have hmul : (‖x - a‖ + ‖x - b‖) * (‖x - a‖ - ‖x - b‖) = 0 := by
        have key : ‖x - a‖ * ‖x - a‖ - ‖x - b‖ * ‖x - b‖ = 0 := by
          rw [← pow_two, ← pow_two, hh, sub_self]
        nlinarith [key]
      rcases mul_eq_zero.1 hmul with h | h
      · linarith
      · linarith
  rw [inner_sub_right, real_inner_smul_right, dist_eq_norm, dist_eq_norm, hsqinj,
    norm_sub_sq_real x a, norm_sub_sq_real x b]
  have hL : inner ℝ (b - a) x = inner ℝ b x - inner ℝ a x := inner_sub_left b a x
  have hE : inner ℝ (b - a) (a + b) = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_comm b a,
      real_inner_self_eq_norm_sq a, real_inner_self_eq_norm_sq b]
    ring
  rw [hL, hE]
  constructor <;> intro h
  · linarith [real_inner_comm x a, real_inner_comm x b]
  · linarith [real_inner_comm x a, real_inner_comm x b]

/-- The vector span of a three-point set is the span of the two differences
off the first point. -/
private theorem p7_vectorSpan_triple (x y z : V3) :
    vectorSpan ℝ ({x, y, z} : Set V3) = Submodule.span ℝ ({y - x, z - x} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ ({x, y, z} : Set V3) from by simp)]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro q ⟨p, hp, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  · rw [Submodule.span_le]
    rintro q (rfl | rfl)
    · exact Submodule.subset_span ⟨y, by simp, rfl⟩
    · exact Submodule.subset_span ⟨z, by simp, rfl⟩

/-- `affDim` of a nondegenerate bisector is `2`. -/
private theorem p7_affDim_bis_pair {u0 u1 : V3} (hne : u0 ≠ u1) :
    affDim (bis u0 u1) = 2 := by
  have hsub : u1 - u0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [BIS_EQ_HYPERPLANE]
  have heq : {x : V3 | 2 * ((u1 - u0) ⬝ᵥ x) = u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0} =
      {x : V3 | (u1 - u0) ⬝ᵥ x = (u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0) / 2} := by
    ext x
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact affDim_hyperplane hsub _

/-- The bisector family over a pair collapses to the one nontrivial
bisector (`bis u u = univ`). -/
private theorem p7_inters_bis_pair (u v : V3) :
    ⋂₀ {bis u w | w ∈ ({u, v} : Set V3)} = bis u v := by
  ext q
  rw [Set.mem_sInter]
  constructor
  · intro h
    exact h (bis u v) ⟨v, by simp, rfl⟩
  · intro h T hT
    rw [Set.mem_setOf_eq] at hT
    obtain ⟨w, hw, rfl⟩ := hT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hwu | hwv
    · rw [hwu]
      show dist q u = dist q u
      rfl
    · rw [hwv]
      exact h

/-- The bisector family over a triple collapses to the pair of nontrivial
bisectors. -/
private theorem p7_inters_bis_triple (u v w : V3) :
    ⋂₀ {bis u z | z ∈ ({u, v, w} : Set V3)} = bis u v ∩ bis u w := by
  ext q
  rw [Set.mem_sInter, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨h (bis u v) (by simpa using ⟨v, by simp, rfl⟩),
      h (bis u w) (by simpa using ⟨w, by simp, rfl⟩)⟩
  · rintro ⟨h1, h2⟩ T hT
    rw [Set.mem_setOf_eq] at hT
    obtain ⟨z, hz, rfl⟩ := hT
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hzu | hzv | hzw
    · rw [hzu]
      show dist q u = dist q u
      rfl
    · rw [hzv]
      exact h1
    · rw [hzw]
      exact h2

/-- Three pairwise distinct, non-collinear points: the two bisectors `bis u v`
and `bis u w` meet in a line, `affDim = 1`. -/
private theorem p7_affDim_bis2 {u v w : V3} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hnc : Module.finrank ℝ (vectorSpan ℝ ({u, v, w} : Set V3)) = 2) :
    affDim (bis u v ∩ bis u w) = 1 := by
  classical
  have hcard3 : Nat.card ({u, v, w} : Set V3) = 3 :=
    p7_card3_of_distinct huv huw hvw
  have hind3 : ¬ affineDependent ({u, v, w} : Set V3) := by
    rw [affineDependent, not_not]
    have hfin : ({u, v, w} : Set V3).Finite :=
      Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton w))
    haveI : Fintype ↥({u, v, w} : Set V3) := hfin.fintype
    have hcf : Fintype.card ↥({u, v, w} : Set V3) = 1 + 2 := by
      rw [← Nat.card_eq_fintype_card]
      exact hcard3
    rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ
      (fun x : ↥({u, v, w} : Set V3) => (x : V3)) hcf, p7_range_coe, hnc]
    norm_num
  -- nonempty: the triple circumcenter is equidistant from all three points
  have d0 := OAPVION2_concl ({u, v, w} : Set V3) hind3 u (by simp)
  have d1 := OAPVION2_concl ({u, v, w} : Set V3) hind3 v (by simp)
  have d2 := OAPVION2_concl ({u, v, w} : Set V3) hind3 w (by simp)
  have hc0 : circumcenter ({u, v, w} : Set V3) ∈ bis u v ∩ bis u w := by
    constructor
    · show dist (circumcenter ({u, v, w} : Set V3)) u =
        dist (circumcenter ({u, v, w} : Set V3)) v
      linarith
    · show dist (circumcenter ({u, v, w} : Set V3)) u =
        dist (circumcenter ({u, v, w} : Set V3)) w
      linarith
  have hne2 : (bis u v ∩ bis u w : Set V3).Nonempty := ⟨_, hc0⟩
  have hK1 : (AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + v))
      (LinearMap.ker (p7_dotR (v - u))) : Set V3) = bis u v := p7_bis_mk' u v
  have hK2 : (AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + w))
      (LinearMap.ker (p7_dotR (w - u))) : Set V3) = bis u w := p7_bis_mk' u w
  have hdir1 : (AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + v))
      (LinearMap.ker (p7_dotR (v - u)))).direction =
      LinearMap.ker (p7_dotR (v - u)) := AffineSubspace.direction_mk' _ _
  have hdir2 : (AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + w))
      (LinearMap.ker (p7_dotR (w - u)))).direction =
      LinearMap.ker (p7_dotR (w - u)) := AffineSubspace.direction_mk' _ _
  have hc0mem : circumcenter ({u, v, w} : Set V3) ∈
      ↑(AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + v)) (LinearMap.ker (p7_dotR (v - u))) ⊓
        AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + w)) (LinearMap.ker (p7_dotR (w - u)))) := by
    rw [AffineSubspace.mem_inf_iff]
    refine ⟨?_, ?_⟩
    · have h' : circumcenter ({u, v, w} : Set V3) ∈ bis u v := hc0.1
      rwa [← hK1] at h'
    · have h' : circumcenter ({u, v, w} : Set V3) ∈ bis u w := hc0.2
      rwa [← hK2] at h'
  have hcarrier : (bis u v ∩ bis u w : Set V3) =
      ↑(AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + v)) (LinearMap.ker (p7_dotR (v - u))) ⊓
        AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + w)) (LinearMap.ker (p7_dotR (w - u)))) := by
    rw [← hK1, ← hK2, ← AffineSubspace.coe_inf]
    try rfl
  have hdirEq : (AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + v))
      (LinearMap.ker (p7_dotR (v - u))) ⊓
      AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + w))
      (LinearMap.ker (p7_dotR (w - u)))).direction =
      LinearMap.ker (p7_dotR (v - u)) ⊓ LinearMap.ker (p7_dotR (w - u)) := by
    rw [AffineSubspace.direction_inf_of_mem_inf hc0mem, hdir1, hdir2]
  rw [affDim, if_neg (Set.nonempty_iff_ne_empty.mp hne2), hcarrier,
    ← AffineSubspace.direction_eq_vectorSpan, hdirEq]
  have h2K : Module.finrank ℝ (LinearMap.ker (p7_dotR (v - u))) = 2 :=
    p7_finrank_ker_dot (a := v - u) (sub_ne_zero.mpr (Ne.symm huv))
  have h2K' : Module.finrank ℝ (LinearMap.ker (p7_dotR (w - u))) = 2 :=
    p7_finrank_ker_dot (a := w - u) (sub_ne_zero.mpr (Ne.symm huw))
  have hspanspan : Submodule.span ℝ ({v - u, w - u} : Set V3) =
      vectorSpan ℝ ({u, v, w} : Set V3) := (p7_vectorSpan_triple u v w).symm
  -- upper bound: the kernel intersection sits in the orthogonal complement
  have hle : LinearMap.ker (p7_dotR (v - u)) ⊓
      LinearMap.ker (p7_dotR (w - u)) ≤
      (Submodule.span ℝ ({v - u, w - u} : Set V3))ᗮ := by
    intro q hq
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [Submodule.mem_span_pair] at hy
    obtain ⟨a, b, hb⟩ := hy
    have hq1 : inner ℝ (v - u) q = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hq).1
    have hq2 : inner ℝ (w - u) q = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hq).2
    rw [← hb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hq1, hq2]
    ring
  have hleFr : Module.finrank ℝ ↥(LinearMap.ker (p7_dotR (v - u)) ⊓
      LinearMap.ker (p7_dotR (w - u))) ≤
      Module.finrank ℝ ↥((Submodule.span ℝ ({v - u, w - u} : Set V3))ᗮ) :=
    Submodule.finrank_mono hle
  have horthrank : Module.finrank ℝ
      ((Submodule.span ℝ ({v - u, w - u} : Set V3))ᗮ) = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({v - u, w - u} : Set V3))
    have h3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
    rw [hspanspan, hnc] at h
    rw [hspanspan]
    omega
  -- lower bound: submodularity of finrank
  have hsubmod := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (p7_dotR (v - u))) (LinearMap.ker (p7_dotR (w - u)))
  have htop : Module.finrank ℝ ↥(LinearMap.ker (p7_dotR (v - u)) ⊔
      LinearMap.ker (p7_dotR (w - u))) ≤ 3 := by
    refine le_trans (Submodule.finrank_mono (le_top : _ ≤ ⊤)) ?_
    rw [finrank_top]
    exact (finrank_euclideanSpace_fin).le
  rw [h2K, h2K'] at hsubmod
  rw [horthrank] at hleFr
  omega

/-- A three-element subset of an affinely independent four-point set is
affinely independent. -/
private theorem p7_affInd_three_of_affInd4 {x0 x1 x2 x3 : V3}
    (hind : ¬ affineDependent ({x0, x1, x2, x3} : Set V3)) :
    ¬ affineDependent (setOfList [x0, x1, x2]) := by
  rw [show setOfList [x0, x1, x2] = ({x0, x1, x2} : Set V3) from by
    ext t; simp [setOfList]]
  exact p7_not_affineDependent_subset (by intro t ht; simp at ht ⊢; tauto) hind

/-- A non-collinear affinely independent triple spans a two-dimensional
vector space. -/
private theorem p7_finrank_vectorSpan_three {x0 x1 x2 : V3}
    (hd : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2)
    (hind : ¬ affineDependent ({x0, x1, x2} : Set V3)) :
    Module.finrank ℝ (vectorSpan ℝ ({x0, x1, x2} : Set V3)) = 2 := by
  have hcard := p7_card3_of_distinct hd.1 hd.2.1 hd.2.2
  have hfin : ({x0, x1, x2} : Set V3).Finite :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton x2))
  haveI : Fintype ↥({x0, x1, x2} : Set V3) := hfin.fintype
  have hcf : Fintype.card ↥({x0, x1, x2} : Set V3) = 1 + 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  have haff : AffineIndependent ℝ (fun x : ↥({x0, x1, x2} : Set V3) => (x : V3)) :=
    not_not.mp hind
  have hfr := (affineIndependent_iff_finrank_vectorSpan_eq ℝ
    (fun x : ↥({x0, x1, x2} : Set V3) => (x : V3)) hcf).mp haff
  rwa [p7_range_coe] at hfr

/-- `affDim (voronoiList V [a, b]) = 2` for a distinct pair below the
`sqrt 2` margin. -/
private theorem p7_affDim_voronoiList_pair (V : Set V3) (a b : V3)
    (hp : Packing V) (ha : a ∈ V) (hb : b ∈ V) (hne : a ≠ b)
    (hhl : hl [a, b] < Real.sqrt 2) :
    affDim (voronoiList V [a, b]) = 2 := by
  have hsub : setOfList [a, b] ⊆ V := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    exact absurd hx (by simp)
  have hpair : setOfList [a, b] = ({a, b} : Set V3) := by
    ext x; simp [setOfList]
  have hind : ¬ affineDependent (setOfList [a, b]) := by
    rw [affineDependent, not_not, hpair]
    have hfin : ({a, b} : Set V3).Finite := Set.Finite.insert _ (Set.finite_singleton b)
    haveI : Fintype ↥({a, b} : Set V3) := hfin.fintype
    have hcard : Fintype.card ↥({a, b} : Set V3) = 0 + 2 := by
      have hn : Nat.card ({a, b} : Set V3) = 2 := p7_card2_of_distinct hne
      rw [Nat.card_eq_fintype_card] at hn
      omega
    rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ
      (fun x : ↥({a, b} : Set V3) => (x : V3)) hcard, p7_range_coe,
      vectorSpan_pair, finrank_span_singleton
        (show (a -ᵥ b : V3) ≠ 0 from sub_ne_zero.mpr hne)]
    norm_num
  have hdim := YIFVQDV_lemma_aff_dim V [a, b] hp hsub hind hhl
  rw [hdim]
  have hhd : hdV [a, b] = a := rfl
  have hinter : (⋂₀ {bis (hdV [a, b]) v | v ∈ setOfList [a, b]}) = bis a b := by
    rw [hhd, hpair]
    exact p7_inters_bis_pair a b
  rw [hinter]
  exact p7_affDim_bis_pair hne

/-- The `k = 3` slice of `YIFVQDV_1`: `barV V 3` of a four-point list depends
only on its point set (full prefix by set congruence, singletons by
`AFF_DIM_VORONOI_CLOSED`, pairs and triples by `YIFVQDV_lemma_aff_dim` plus
the bisector dimension arithmetic). -/
private theorem p7_barV3_of_set (V : Set V3) (w0 w1 w2 w3 : V3) (hp : Packing V)
    (hsub : setOfList [w0, w1, w2, w3] ⊆ V)
    (hd : w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3)
    (hind : ¬ affineDependent (setOfList [w0, w1, w2, w3]))
    (hhl : hl [w0, w1, w2, w3] < Real.sqrt 2)
    (hfull : voronoiNondg V [w0, w1, w2, w3])
    (x0 x1 x2 x3 : V3) (hset : setOfList [x0, x1, x2, x3] = setOfList [w0, w1, w2, w3])
    (hdistx : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3) :
    barV V 3 [x0, x1, x2, x3] := by
  classical
  rw [hl] at hhl
  have hsab : setOfList [w0, w1, w2, w3] = ({w0, w1, w2, w3} : Set V3) := by
    ext t; simp [setOfList]
  have hcardw : Nat.card ({w0, w1, w2, w3} : Set V3) = 4 :=
    p7_card4_of_distinct hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
  have hs4 : ({x0, x1, x2, x3} : Set V3) = setOfList [x0, x1, x2, x3] := by
    ext t; simp [setOfList]
  have hcardx : Nat.card ({x0, x1, x2, x3} : Set V3) = 4 := by
    rw [hs4, hset, hsab, hcardw]
  have hindx : ¬ affineDependent ({x0, x1, x2, x3} : Set V3) := by
    rw [hs4, hset]
    exact hind
  have hsubmem : ∀ t ∈ ({x0, x1, x2, x3} : Set V3), t ∈ setOfList [w0, w1, w2, w3] := by
    intro t ht
    rw [hs4] at ht
    rw [hset] at ht
    exact ht
  refine ⟨rfl, fun vl hv => ?_⟩
  obtain ⟨hini, hpos⟩ := hv
  rcases p7_initSublist_four hini hpos with heq | heq | heq | heq
  · -- the full prefix: the same point set as the original list
    rw [heq]
    exact (p7_voronoiNondg_congr hset rfl).2 hfull
  · -- the triple prefix
    rw [heq]
    refine ⟨by norm_num, ?_, ?_⟩
    · intro t ht
      have ht' : t ∈ setOfList [x0, x1, x2, x3] := p7_setOfList_append ht
      rw [hset] at ht'
      exact hsub ht'
    · have hs3 : setOfList [x0, x1, x2] = ({x0, x1, x2} : Set V3) := by
        ext t; simp [setOfList]
      have hind3 : ¬ affineDependent (setOfList [x0, x1, x2]) :=
        p7_affInd_three_of_affInd4 hindx
      have hfr3 : Module.finrank ℝ (vectorSpan ℝ ({x0, x1, x2} : Set V3)) = 2 :=
        p7_finrank_vectorSpan_three
          ⟨hdistx.1, hdistx.2.1, hdistx.2.2.2.1⟩ (by rwa [← hs3])
      have hsub3 : setOfList [x0, x1, x2] ⊆ V := fun t ht => by
        have ht' : t ∈ setOfList [x0, x1, x2, x3] := p7_setOfList_append ht
        rw [hset] at ht'
        exact hsub ht'
      have hhl3 : hl [x0, x1, x2] < Real.sqrt 2 := by
        rw [hl, hs3]
        have hh : ∀ t ∈ ({x0, x1, x2} : Set V3), t ∈ setOfList [w0, w1, w2, w3] := by
          intro t ht
          rw [← hs3] at ht
          have ht' : t ∈ setOfList [x0, x1, x2, x3] := p7_setOfList_append ht
          rw [hset] at ht'
          exact ht'
        have hle := RADV_MONO (setOfList [w0, w1, w2, w3]) ({x0, x1, x2} : Set V3)
          hind hh (Set.nonempty_iff_ne_empty.mp ⟨x0, by simp⟩)
        linarith
      have hdim3 := YIFVQDV_lemma_aff_dim V [x0, x1, x2] hp hsub3 hind3 hhl3
      show affDim (voronoiList V [x0, x1, x2]) + ((3 : ℕ) : ℤ) = 4
      rw [hdim3, hs3]
      show affDim (⋂₀ {bis x0 v | v ∈ ({x0, x1, x2} : Set V3)}) + ((3 : ℕ) : ℤ) = 4
      rw [p7_inters_bis_triple,
        p7_affDim_bis2 hdistx.1 hdistx.2.1 hdistx.2.2.2.1 hfr3]
      norm_num
  · -- the pair prefix
    rw [heq]
    refine ⟨by norm_num, ?_, ?_⟩
    · intro t ht
      have ht' : t ∈ setOfList [x0, x1, x2, x3] := p7_setOfList_append ht
      rw [hset] at ht'
      exact hsub ht'
    · have hs2 : setOfList [x0, x1] = ({x0, x1} : Set V3) := by
        ext t; simp [setOfList]
      have hsub2 : setOfList [x0, x1] ⊆ V := fun t ht => by
        have ht' : t ∈ setOfList [x0, x1, x2, x3] := p7_setOfList_append ht
        rw [hset] at ht'
        exact hsub ht'
      have hx0V : x0 ∈ V := hsub2 (by simp [setOfList])
      have hx1V : x1 ∈ V := hsub2 (by simp [setOfList])
      have hhl2 : hl [x0, x1] < Real.sqrt 2 := by
        rw [hl, hs2]
        have hh : ∀ t ∈ ({x0, x1} : Set V3), t ∈ setOfList [w0, w1, w2, w3] := by
          intro t ht
          rw [← hs2] at ht
          have ht' : t ∈ setOfList [x0, x1, x2, x3] := p7_setOfList_append ht
          rw [hset] at ht'
          exact ht'
        have hle := RADV_MONO (setOfList [w0, w1, w2, w3]) ({x0, x1} : Set V3)
          hind hh (Set.nonempty_iff_ne_empty.mp ⟨x0, by simp⟩)
        linarith
      have hdim2 := p7_affDim_voronoiList_pair V x0 x1 hp hx0V hx1V hdistx.1 hhl2
      show affDim (voronoiList V [x0, x1]) + ((2 : ℕ) : ℤ) = 4
      rw [hdim2]
      norm_num
  · -- the singleton prefix
    rw [heq]
    refine ⟨by norm_num, ?_, ?_⟩
    · intro t ht
      have ht' : t ∈ setOfList [x0, x1, x2, x3] := p7_setOfList_append ht
      rw [hset] at ht'
      exact hsub ht'
    · show affDim (voronoiList V [x0]) + ((1 : ℕ) : ℤ) = 4
      rw [VORONOI_LIST_SING V x0, AFF_DIM_VORONOI_CLOSED V x0 hp]
      norm_num

/-- HL `YIFVQDV_1` (Rogers.hl:8777). -/
theorem YIFVQDV_1 (V : Set V3) (ul : List V3) (k : ℕ) (p : Equiv.Perm ℕ)
    (hV : Packing V) (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2)
    (hperm : permutes p (Set.Icc 0 k)) :
    barV V k (leftActionList p ul) := by
  classical
  have hlenu : ul.length = k + 1 := hb.1
  have hk3 : k ≤ 3 := BARV_IMP_K_LE_3 V ul k hb
  have hcardu : Nat.card (setOfList ul) = k + 1 :=
    (BARV_IMP_LENGTH_EQ_CARD V ul k hV hb).2
  have hpermL : permutes p {i : ℕ | i < ul.length} := by
    intro x
    have hx := hperm x
    simp only [Set.mem_Icc, Set.mem_setOf_eq] at hx ⊢
    rw [hlenu]
    omega
  have hset : setOfList (leftActionList p ul) = setOfList ul :=
    SET_OF_LIST_LEFT_ACTION_LIST ul p hpermL
  have hsubu : setOfList ul ⊆ V := BARV_SUBSET V k ul hb
  have hindu : ¬ affineDependent (setOfList ul) := BARV_AFFINE_INDEPENDENT V ul k hV hb
  have hfullu : voronoiNondg V ul :=
    hb.2 ul ⟨INITIAL_SUBLIST_REFL ul, by rw [hlenu]; omega⟩
  have hdistu : ∀ i j : ℕ, i < ul.length → j < ul.length → i ≠ j →
      elV ul i ≠ elV ul j := fun i j hi hj hij =>
    CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT ul (by rw [hcardu, hlenu]) i j hi hj hij
  refine ⟨?_, ?_⟩
  · rw [LENGTH_LEFT_ACTION_LIST, hlenu]
  · intro vl' ⟨hinit, hpos⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl | rfl
    · -- k = 0
      obtain ⟨u0, rfl⟩ := p7_list1_eq ul (by rw [hlenu])
      have hp0 : p 0 = 0 := by
        have h0 : (0:ℕ) ∈ Set.Icc 0 0 := Set.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩
        have h := (hperm 0).mp h0
        simpa [Set.mem_Icc] using h
      have hsymm0 : p.symm 0 = 0 := by
        have h1 : p.symm (p 0) = 0 := Equiv.symm_apply_apply p 0
        rwa [hp0] at h1
      have hvl : leftActionList p [u0] = [u0] := by
        simp [leftActionList, hsymm0]
      have hlen1 : (leftActionList p [u0]).length = 1 := by
        rw [LENGTH_LEFT_ACTION_LIST]; rfl
      have hlenvl' : vl'.length = 1 := by
        have hle := INITIAL_SUBLIST_LENGTH_LE hinit
        rw [hlen1] at hle
        omega
      have heq : vl' = leftActionList p [u0] :=
        INITIAL_SUBLIST_UNIQUE hinit (INITIAL_SUBLIST_REFL _) hlenvl' hlen1
      rw [heq, hvl]
      exact hfullu
    · -- k = 1
      obtain ⟨u0, u1, rfl⟩ := p7_list2_eq ul (by rw [hlenu])
      have hvl2 : (leftActionList p [u0, u1]).length = 2 := by
        rw [LENGTH_LEFT_ACTION_LIST]; rfl
      obtain ⟨a, b, hvl⟩ := p7_list2_eq (leftActionList p [u0, u1]) hvl2
      rw [hvl] at hset hinit
      have hsetab : setOfList [a, b] = setOfList [u0, u1] := hset
      have hcardab : Nat.card (setOfList [a, b]) = 2 := by
        rw [hsetab,
          show setOfList [u0, u1] = ({u0, u1} : Set V3) from by ext t; simp [setOfList]]
        exact p7_card2_of_distinct (hdistu 0 1 (by simp) (by simp) (by norm_num))
      have hneab : a ≠ b := by
        intro he
        have h1 := CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT [a, b]
          (by rw [hcardab]; rfl) 0 1 (by norm_num) (by norm_num) (by norm_num)
        exact h1 he
      rcases p7_initSublist_two hinit hpos with heq | heq
      · -- full prefix
        rw [heq]
        exact (p7_voronoiNondg_congr hsetab rfl).2 hfullu
      · -- singleton
        rw [heq]
        refine ⟨by norm_num, ?_, ?_⟩
        · intro t ht
          have ht' : t = a := by simpa [setOfList] using ht
          rw [ht']
          exact hsubu (by rw [← hsetab]; simp [setOfList])
        · show affDim (voronoiList V [a]) + ((1 : ℕ) : ℤ) = 4
          rw [VORONOI_LIST_SING V a, AFF_DIM_VORONOI_CLOSED V a hV]
          norm_num
    · -- k = 2
      obtain ⟨u0, u1, u2, rfl⟩ := p7_list3_eq ul (by rw [hlenu])
      have hvl3 : (leftActionList p [u0, u1, u2]).length = 3 := by
        rw [LENGTH_LEFT_ACTION_LIST]; rfl
      obtain ⟨a, b, c, hvl⟩ := p7_list3_eq (leftActionList p [u0, u1, u2]) hvl3
      rw [hvl] at hset hinit
      have hsetabc : setOfList [a, b, c] = setOfList [u0, u1, u2] := hset
      have hcardabc : Nat.card (setOfList [a, b, c]) = 3 := by
        rw [hsetabc,
          show setOfList [u0, u1, u2] = ({u0, u1, u2} : Set V3) from by ext t; simp [setOfList]]
        exact p7_card3_of_distinct
          (hdistu 0 1 (by simp) (by simp) (by norm_num))
          (hdistu 0 2 (by simp) (by simp) (by norm_num))
          (hdistu 1 2 (by simp) (by simp) (by norm_num))
      have hdistabc := CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT [a, b, c]
        (by rw [hcardabc]; rfl)
      have hab : a ≠ b := hdistabc 0 1 (by norm_num) (by norm_num) (by norm_num)
      have hac : a ≠ c := hdistabc 0 2 (by norm_num) (by norm_num) (by norm_num)
      have hbc : b ≠ c := hdistabc 1 2 (by norm_num) (by norm_num) (by norm_num)
      rcases p7_initSublist_three hinit hpos with heq | heq | heq
      · -- full prefix
        rw [heq]
        exact (p7_voronoiNondg_congr hsetabc rfl).2 hfullu
      · -- pair prefix
        rw [heq]
        refine ⟨by norm_num, ?_, ?_⟩
        · intro t ht
          have ht' : t ∈ setOfList [a, b, c] := p7_setOfList_append ht
          rw [hsetabc] at ht'
          exact hsubu ht'
        · have hsubp : setOfList [a, b] ⊆ setOfList [u0, u1, u2] := by
            rw [← hsetabc]
            exact p7_setOfList_append
          have hhla : hl [a, b] < Real.sqrt 2 := by
            have hle : radV (setOfList [a, b]) ≤ radV (setOfList [u0, u1, u2]) :=
              RADV_MONO (setOfList [u0, u1, u2]) (setOfList [a, b])
                hindu hsubp (Set.nonempty_iff_ne_empty.mp ⟨a, by simp [setOfList]⟩)
            have hhlu : radV (setOfList [u0, u1, u2]) < Real.sqrt 2 := by
              simpa [hl] using hl2
            rw [hl]
            linarith
          have haV : a ∈ V := hsubu (by rw [← hsetabc]; simp [setOfList])
          have hbV : b ∈ V := hsubu (by rw [← hsetabc]; simp [setOfList])
          have hdim2 := p7_affDim_voronoiList_pair V a b hV haV hbV hab hhla
          show affDim (voronoiList V [a, b]) + ((2 : ℕ) : ℤ) = 4
          rw [hdim2]
          norm_num
      · -- singleton prefix
        rw [heq]
        refine ⟨by norm_num, ?_, ?_⟩
        · intro t ht
          have ht' : t ∈ setOfList [a, b, c] := p7_setOfList_append ht
          rw [hsetabc] at ht'
          exact hsubu ht'
        · show affDim (voronoiList V [a]) + ((1 : ℕ) : ℤ) = 4
          rw [VORONOI_LIST_SING V a, AFF_DIM_VORONOI_CLOSED V a hV]
          norm_num
    · -- k = 3
      obtain ⟨u0, u1, u2, u3, rfl⟩ := p7_list4_eq ul (by rw [hlenu])
      have hvl4 : (leftActionList p [u0, u1, u2, u3]).length = 4 := by
        rw [LENGTH_LEFT_ACTION_LIST]; rfl
      obtain ⟨x0, x1, x2, x3, hvl⟩ := p7_list4_eq (leftActionList p [u0, u1, u2, u3]) hvl4
      rw [hvl] at hset hinit
      have hsetx : setOfList [x0, x1, x2, x3] = setOfList [u0, u1, u2, u3] := hset
      have hcardx4 : Nat.card (setOfList [x0, x1, x2, x3]) = 4 := by
        have hcardu4 : Nat.card (setOfList [u0, u1, u2, u3]) = 4 := by
          simpa using hcardu
        rw [hsetx, hcardu4]
      have hdistx4 := CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT [x0, x1, x2, x3]
        (by rw [hcardx4]; rfl)
      have hdx : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 :=
        ⟨hdistx4 0 1 (by norm_num) (by norm_num) (by norm_num),
         hdistx4 0 2 (by norm_num) (by norm_num) (by norm_num),
         hdistx4 0 3 (by norm_num) (by norm_num) (by norm_num),
         hdistx4 1 2 (by norm_num) (by norm_num) (by norm_num),
         hdistx4 1 3 (by norm_num) (by norm_num) (by norm_num),
         hdistx4 2 3 (by norm_num) (by norm_num) (by norm_num)⟩
      have hdu : u0 ≠ u1 ∧ u0 ≠ u2 ∧ u0 ≠ u3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 :=
        ⟨hdistu 0 1 (by simp) (by simp) (by norm_num),
         hdistu 0 2 (by simp) (by simp) (by norm_num),
         hdistu 0 3 (by simp) (by simp) (by norm_num),
         hdistu 1 2 (by simp) (by simp) (by norm_num),
         hdistu 1 3 (by simp) (by simp) (by norm_num),
         hdistu 2 3 (by simp) (by simp) (by norm_num)⟩
      have hfullu4 : voronoiNondg V [u0, u1, u2, u3] := by simpa using hfullu
      have hindu4 : ¬ affineDependent (setOfList [u0, u1, u2, u3]) := by simpa using hindu
      have hhlu4 : hl [u0, u1, u2, u3] < Real.sqrt 2 := by simpa using hl2
      have hsubu4 : setOfList [u0, u1, u2, u3] ⊆ V := by simpa using hsubu
      have hbar3 : barV V 3 [x0, x1, x2, x3] :=
        p7_barV3_of_set V u0 u1 u2 u3 hV hsubu4 hdu hindu4 hhlu4 hfullu4
          x0 x1 x2 x3 hsetx hdx
      exact hbar3.2 vl' ⟨hinit, hpos⟩

end Kepler.Text
