module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Fan.Polytope
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

@[expose] public section

/-!
# Marchal-Cell Permutation Symmetries and Vertex Characterization (`RVFXZBU`, `HDTFNFZ`, `YNHYJIT`)

Port of Flyspeck `packing/RVFXZBU.hl`, `packing/HDTFNFZ.hl`, and `packing/YNHYJIT.hl`:
* Tail-fixed permutation kit, `{0, 1}`-swap invariance, and `S₃` left-action properties
  (`LEFT_ACTION_LIST_PROPERTIES`).
* `RVFXZBU`: invariance of `mcell i V ul` under permutations of indices `0..i-1`.
* `HDTFNFZ`: the vertex set `VX V X` of a non-null Marchal cell `X` equals `V ∩ X`.
* `YNHYJIT`: left-action invariance of `barV` and `omegaListN` in the small-truncation regime.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ### Tail-fixed permutation kit (added with the ENCODING-FIX) -/

/-- Membership in a list via `getD` (used to see through `leftActionList`). -/
private theorem mem_iff_getD_p10 {α : Type*} [Inhabited α] {ul : List α} {x : α} :
    x ∈ ul ↔ ∃ k, k < ul.length ∧ ul.getD k default = x := by
  induction ul with
  | nil => simp
  | cons a tl ih =>
    constructor
    · intro hmem
      rcases List.mem_cons.1 hmem with hax | hm
      · have h0 : (a :: tl).getD 0 default = a := rfl
        exact ⟨0, by simp only [List.length_cons]; omega, h0.trans hax.symm⟩
      · obtain ⟨k, hk, hx⟩ := ih.1 hm
        refine ⟨k + 1, by simp only [List.length_cons]; omega, ?_⟩
        simpa using hx
    · rintro ⟨k, hk, hx⟩
      cases k with
      | zero =>
        have hax : a = x := hx
        subst hax
        simp
      | succ k =>
        refine List.mem_cons_of_mem _ (ih.2 ⟨k, ?_, ?_⟩)
        · simpa using hk
        · simpa using hx

/-- A permutation weakly permuting `Icc 0 (i-1)` and fixing every `j ≥ i`
maps `m < i` into `[0, i)` and conversely (it bijects the initial block). -/
private theorem p_lt_i_iff_p10 {p : Equiv.Perm ℕ} {i : ℕ}
    (hperm : permutes p (Set.Icc 0 (i - 1))) (hfix : ∀ j, i ≤ j → p j = j)
    (m : ℕ) : m < i ↔ p m < i := by
  constructor
  · intro hm
    by_cases hge : i ≤ m
    · rw [hfix m hge]; exact hm
    · have hmem : m ∈ Set.Icc 0 (i - 1) := ⟨by omega, by omega⟩
      have hp := (hperm m).mp hmem
      simp only [Set.mem_Icc] at hp
      omega
  · intro hm
    by_cases hge : i ≤ m
    · rw [hfix m hge] at hm; omega
    · omega

/-- Same, for the inverse permutation. -/
private theorem psymm_lt_i_p10 {p : Equiv.Perm ℕ} {i : ℕ}
    (_hperm : permutes p (Set.Icc 0 (i - 1))) (hfix : ∀ j, i ≤ j → p j = j)
    {m : ℕ} (hm : m < i) : p.symm m < i := by
  by_contra hge
  have h1 : p (p.symm m) = p.symm m := hfix _ (by omega)
  rw [Equiv.apply_symm_apply] at h1
  omega

/-- Under the ENCODING-FIX hypotheses the left action only permutes the
entries of a length-`i` list, so the point set is unchanged. -/
private theorem setOfList_leftActionList_fix_p10 {p : Equiv.Perm ℕ} {ul : List V3}
    {i : ℕ} (hlen : ul.length = i)
    (hperm : permutes p (Set.Icc 0 (i - 1))) (hfix : ∀ j, i ≤ j → p j = j) :
    setOfList (leftActionList p ul) = setOfList ul := by
  have hpu : ∀ m, m < ul.length → p.symm m < ul.length := by
    intro m hm
    have h1 : m < i := by rw [← hlen]; exact hm
    have h2 : p.symm m < i := psymm_lt_i_p10 hperm hfix h1
    rw [← hlen] at h2
    exact h2
  have hpk : ∀ k, k < ul.length → p k < ul.length := by
    intro k hk
    have h1 : k < i := by rw [← hlen]; exact hk
    have h2 : p k < i := (p_lt_i_iff_p10 hperm hfix k).1 h1
    rw [← hlen] at h2
    exact h2
  ext x
  have e : leftActionList p ul
      = (List.range ul.length).map (fun j => ul.getD (p.symm j) default) := rfl
  simp only [setOfList, e, List.mem_map, List.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, hj, hx⟩
    exact mem_iff_getD_p10.2 ⟨p.symm j, hpu j hj, hx⟩
  · intro hmem
    obtain ⟨k, hk, hx⟩ := mem_iff_getD_p10.1 hmem
    refine ⟨p k, hpk k hk, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact hx

/-- The identity permutation acts trivially. -/
private theorem leftActionList_refl_p10 {α : Type*} [Inhabited α] (ul : List α) :
    leftActionList (Equiv.refl ℕ) ul = ul := by
  apply List.ext_get
  · simp [leftActionList]
  · intro n _ h2
    simp [leftActionList, Equiv.refl_symm, h2]

/-- A typed permutation fixing `0` and every `j ≥ 1` is the identity. -/
private theorem eq_refl_of_fix_p10 {p : Equiv.Perm ℕ}
    (h0 : p 0 = 0) (hfix : ∀ j, 1 ≤ j → p j = j) : p = Equiv.refl ℕ :=
  Equiv.ext fun j => by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact h0
    · simpa using hfix j hj

/-! ### The `{0,1}`-swap invariance kit (ports the core of marchal2.hl:5848
`LEFT_ACTION_LIST_1_PROPERTIES` for the `i = 2` case of `RVFXZBU`)

Geometric heart: the omega tower points `ω₂, ω₃` of a `barV V 3` list lie in
`voronoiList V (truncateSimplex 1 ul)` (PA5 `OMEGA_LIST_N_IN_VORONOI_LIST`,
monotone in the truncation), and every point of the pair cell is equidistant
from the two pair points — so the `mxi` selection predicate (hull of
`{ω₂, ω₃}` at `√2` from the head) reads the same at `u0` and `u1`. -/

/-- `closestPoint` only sees the query point through distances on `K`. -/
private theorem closestPoint_congr_p10 {K : Set V3} {x x' : V3}
    (h : ∀ y ∈ K, dist x y = dist x' y) : closestPoint K x = closestPoint K x' := by
  show Classical.epsilon (fun y => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z)
      = Classical.epsilon (fun y => y ∈ K ∧ ∀ z ∈ K, dist x' y ≤ dist x' z)
  congr 1
  funext y
  refine propext ⟨fun h1 => ⟨h1.1, ?_⟩, fun h1 => ⟨h1.1, ?_⟩⟩
  · intro z hz
    rw [← h z hz, ← h y h1.1]
    exact h1.2 z hz
  · intro z hz
    rw [h z hz, h y h1.1]
    exact h1.2 z hz

/-- Every point of the pair Voronoi cell is equidistant from the pair. -/
private theorem voronoiList2_dist_p10 {V : Set V3} {a b x : V3}
    (haV : a ∈ V) (hbV : b ∈ V) (hx : x ∈ voronoiList V [a, b]) :
    dist x a = dist x b := by
  have hmem : x ∈ ⋂₀ {voronoiClosed V v | v ∈ (setOfList [a, b] : Set V3)} := hx
  have ha : x ∈ voronoiClosed V a :=
    Set.mem_sInter.1 hmem _ ⟨a, by simp [setOfList], rfl⟩
  have hb : x ∈ voronoiClosed V b :=
    Set.mem_sInter.1 hmem _ ⟨b, by simp [setOfList], rfl⟩
  simp only [voronoiClosed, Set.mem_setOf_eq] at ha hb
  exact le_antisymm (ha b hbV) (hb a haV)

/-- `voronoiList` only sees the list through its point set. -/
private theorem voronoiList_setOfList_p10 {V : Set V3} {ul vl : List V3}
    (h : setOfList ul = setOfList vl) : voronoiList V ul = voronoiList V vl := by
  show voronoiSet V (setOfList ul) = voronoiSet V (setOfList vl)
  exact congrArg (voronoiSet V) h

/-- Swapping the first two entries does not change the point set. -/
private theorem setOfList_swap_head_p10 {a b : V3} {l : List V3} :
    setOfList (a :: b :: l) = setOfList (b :: a :: l) := by
  ext x
  simp only [setOfList, Set.mem_setOf_eq, List.mem_cons]
  tauto

/-- Enlarging the point set shrinks the cell. -/
private theorem voronoiList_mono_p10 {V : Set V3} {ul vl : List V3}
    (hsub : setOfList ul ⊆ setOfList vl) : voronoiList V vl ⊆ voronoiList V ul := by
  intro x hx
  have hmem : x ∈ ⋂₀ {voronoiClosed V v | v ∈ (setOfList vl : Set V3)} := hx
  refine Set.mem_sInter.2 fun w hw => ?_
  obtain ⟨v, hv, rfl⟩ := hw
  exact Set.mem_sInter.1 hmem (voronoiClosed V v) ⟨v, hsub hv, rfl⟩

/-- `omega_list_n V · 1` is invariant under swapping the first two entries:
the closest point of the pair cell is read through equidistance, so the
query head `u1` vs `u0` does not matter. -/
private theorem omegaListN1_swap_p10 (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) :
    omegaListN V [u1, u0, u2, u3] 1 = omegaListN V [u0, u1, u2, u3] 1 := by
  show closestPoint (voronoiList V (truncateSimplex 1 [u1, u0, u2, u3]))
      (hdV [u1, u0, u2, u3]) =
    closestPoint (voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]))
      (hdV [u0, u1, u2, u3])
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u1 u0 u2 u3).2.2,
      (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2,
      show hdV [u1, u0, u2, u3] = u1 from rfl,
      show hdV [u0, u1, u2, u3] = u0 from rfl,
      voronoiList_setOfList_p10 setOfList_swap_head_p10]
  refine closestPoint_congr_p10 fun y hy => ?_
  rw [dist_comm u1 y, dist_comm u0 y]
  exact (voronoiList2_dist_p10 hu0 hu1 hy).symm

/-- `omega_list_n V · 2` is invariant under the `{0,1}`-swap (same 3-point
cell, same query after the level-1 invariance). -/
private theorem omegaListN2_swap_p10 (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) :
    omegaListN V [u1, u0, u2, u3] 2 = omegaListN V [u0, u1, u2, u3] 2 := by
  show closestPoint (voronoiList V (truncateSimplex 2 [u1, u0, u2, u3]))
      (omegaListN V [u1, u0, u2, u3] 1) =
    closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 1)
  rw [omegaListN1_swap_p10 V u0 u1 u2 u3 hu0 hu1,
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u1 u0 u2 u3).2,
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2,
      voronoiList_setOfList_p10 setOfList_swap_head_p10]

/-- `omega_list_n V · 3` is invariant under the `{0,1}`-swap (same 4-point
cell, same query after the level-2 invariance). -/
private theorem omegaListN3_swap_p10 (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) :
    omegaListN V [u1, u0, u2, u3] 3 = omegaListN V [u0, u1, u2, u3] 3 := by
  show closestPoint (voronoiList V (truncateSimplex 3 [u1, u0, u2, u3]))
      (omegaListN V [u1, u0, u2, u3] 2) =
    closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3]))
      (omegaListN V [u0, u1, u2, u3] 2)
  rw [omegaListN2_swap_p10 V u0 u1 u2 u3 hu0 hu1,
      TRUNCATE_SIMPLEX_EXPLICIT_3 u1 u0 u2 u3,
      TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3,
      voronoiList_setOfList_p10 setOfList_swap_head_p10]

/-- `mxi` is invariant under the `{0,1}`-swap: the branch condition reads
`hl` of equal point sets, the true branch is the level-2 invariance, and in
the epsilon branch the selection predicate is the same function — the hull
of `{ω₂, ω₃}` sits in the pair cell, where `u0` and `u1` are equidistant.
(The geometric core of HL `LEFT_ACTION_LIST_1_PROPERTIES`,
marchal2.hl:5848, minus the `barV` persistence clause, which `RVFXZBU`
does not need.) -/
private theorem mxi_swap_p10 (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hbar : barV V 3 [u0, u1, u2, u3]) :
    mxi V [u1, u0, u2, u3] = mxi V [u0, u1, u2, u3] := by
  have hhl : hl (truncateSimplex 2 [u1, u0, u2, u3])
      = hl (truncateSimplex 2 [u0, u1, u2, u3]) := by
    show radV (setOfList (truncateSimplex 2 [u1, u0, u2, u3]))
        = radV (setOfList (truncateSimplex 2 [u0, u1, u2, u3]))
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u1 u0 u2 u3).2,
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
    exact congrArg _ setOfList_swap_head_p10
  -- both omega points sit in the pair cell (equidistant from `u0` and `u1`)
  have hω2 : omegaListN V [u0, u1, u2, u3] 2 ∈ voronoiList V [u0, u1] := by
    have h := OMEGA_LIST_N_IN_VORONOI_LIST (V := V) (ul := [u0, u1, u2, u3]) (k := 3)
      (i := 2) hbar (by omega)
    have hsub : setOfList (truncateSimplex 1 [u0, u1, u2, u3])
        ⊆ setOfList (truncateSimplex 2 [u0, u1, u2, u3]) := by
      rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2,
        (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
      simp [setOfList]
    have h2 := voronoiList_mono_p10 hsub h
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2] at h2
    exact h2
  have hω3 : omegaListN V [u0, u1, u2, u3] 3 ∈ voronoiList V [u0, u1] := by
    have h := OMEGA_LIST_N_IN_VORONOI_LIST (V := V) (ul := [u0, u1, u2, u3]) (k := 3)
      (i := 3) hbar (by omega)
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3] at h
    have hsub : setOfList (truncateSimplex 1 [u0, u1, u2, u3])
        ⊆ setOfList [u0, u1, u2, u3] := by
      rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2]
      simp [setOfList]
    have h2 := voronoiList_mono_p10 hsub h
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2] at h2
    exact h2
  have heq : ∀ y ∈ voronoiList V [u0, u1], dist y u0 = dist y u1 :=
    fun y hy => voronoiList2_dist_p10 hu0 hu1 hy
  by_cases hcond : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3])
  · simp only [mxi]
    rw [if_pos (by rw [hhl]; exact hcond), if_pos hcond,
      omegaListN2_swap_p10 V u0 u1 u2 u3 hu0 hu1]
  · simp only [mxi]
    rw [if_neg (by rw [hhl]; exact hcond), if_neg hcond]
    refine congrArg Classical.epsilon ?_
    funext q
    have h2r : hdV [u1, u0, u2, u3] = u1 := rfl
    have h2l : hdV [u0, u1, u2, u3] = u0 := rfl
    have hull2 : ∀ q' ∈ convexHull ℝ {omegaListN V [u0, u1, u2, u3] 2,
        omegaListN V [u0, u1, u2, u3] 3}, q' ∈ voronoiList V [u0, u1] := fun q' hq' =>
      convexHull_min (Set.pair_subset_iff.mpr ⟨hω2, hω3⟩)
        (CONVEX_VORONOI_LIST V [u0, u1]) hq'
    rw [omegaListN2_swap_p10 V u0 u1 u2 u3 hu0 hu1,
      omegaListN3_swap_p10 V u0 u1 u2 u3 hu0 hu1, h2r, h2l]
    exact propext ⟨fun hq => ⟨hq.1, by rw [heq q (hull2 q hq.1)]; exact hq.2⟩,
      fun hq => ⟨hq.1, by rw [← heq q (hull2 q hq.1)]; exact hq.2⟩⟩

/-- `mcell 2` is invariant under swapping the first two entries: the
dispatch condition reads `hl` of equal point sets, the two mutual
`rconeGe` factors trade places, and the `affGe` wedge only sees the base
as a point set — with the `mxi`/`ω₃` invariances above. (HL `RVFXZBU.hl`
core case, via marchal2.hl:5848.) -/
private theorem mcell2_swap_p10 (V : Set V3) (u0 u1 u2 u3 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hbar : barV V 3 [u0, u1, u2, u3]) :
    mcell 2 V [u1, u0, u2, u3] = mcell 2 V [u0, u1, u2, u3] := by
  have eL : mcell 2 V [u1, u0, u2, u3] = mcell2 V [u1, u0, u2, u3] := by
    rw [mcell, if_neg (show (2:ℕ) ≠ 0 by decide), if_neg (show (2:ℕ) ≠ 1 by decide),
      if_pos rfl]
  have eR : mcell 2 V [u0, u1, u2, u3] = mcell2 V [u0, u1, u2, u3] := by
    rw [mcell, if_neg (show (2:ℕ) ≠ 0 by decide), if_neg (show (2:ℕ) ≠ 1 by decide),
      if_pos rfl]
  rw [eL, eR]
  simp only [mcell2]
  rw [show hdV [u1, u0, u2, u3].tail = u0 from rfl,
    show hdV [u0, u1, u2, u3].tail = u1 from rfl,
    show hdV [u1, u0, u2, u3] = u1 from rfl,
    show hdV [u0, u1, u2, u3] = u0 from rfl]
  have hhl1 : hl (truncateSimplex 1 [u1, u0, u2, u3])
      = hl (truncateSimplex 1 [u0, u1, u2, u3]) := by
    show radV (setOfList (truncateSimplex 1 [u1, u0, u2, u3]))
        = radV (setOfList (truncateSimplex 1 [u0, u1, u2, u3]))
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u1 u0 u2 u3).2.2,
      (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2]
    exact congrArg _ setOfList_swap_head_p10
  have hhl0 : hl [u1, u0, u2, u3] = hl [u0, u1, u2, u3] := by
    show radV (setOfList [u1, u0, u2, u3]) = radV (setOfList [u0, u1, u2, u3])
    exact congrArg _ setOfList_swap_head_p10
  by_cases hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3]
  · have hcondL : hl (truncateSimplex 1 [u1, u0, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u1, u0, u2, u3] :=
      ⟨by rw [hhl1]; exact hcond.1, by rw [hhl0]; exact hcond.2⟩
    rw [if_pos hcondL, if_pos hcond, hhl1,
      mxi_swap_p10 V u0 u1 u2 u3 hu0 hu1 hbar,
      omegaListN3_swap_p10 V u0 u1 u2 u3 hu0 hu1,
      Set.inter_comm (rconeGe u1 u0 _) (rconeGe u0 u1 _),
      show ({u1, u0} : Set V3) = {u0, u1} from Set.pair_comm u1 u0]
  · rw [if_neg (fun hc => hcond ⟨by rw [← hhl1]; exact hc.1, by rw [← hhl0]; exact hc.2⟩),
      if_neg hcond]

/-! ### The `S₃` left-action kit (`p10la_*`): ports the core of
marchal2.hl:4460 `LEFT_ACTION_LIST_PROPERTIES` — `barV` persistence and the
ω₂/ω₃/`mxi` invariances closing the `i = 3` branches of `RVFXZBU`/`YNHYJIT`
below (and `PackingAuto14.QZKSYKG1` i = 3 at the next wave, PA14 importing
PA10).

Declared here rather than consumed from `PackingAuto12` (which carries a
`LEFT_ACTION_LIST_PROPERTIES` built on the same marchal2.hl source): PA12
imports PA10, so a PA10 → PA12 edge would be an import cycle. The `p10la_*`
pieces are a same-statement re-derivation of PA12's `p12_*` kit (verbatim
bodies, renamed); at merge time PA10 is the natural home of the public
`LEFT_ACTION_LIST_PROPERTIES` and the PA12 sibling retires.

Geometric heart: ω₂/ω₃ lie in the Voronoi cells of the level-2/full
truncations (`OMEGA_LIST_N_IN_VORONOI_LIST`), hence are equidistant from
every point of those truncations' point sets — in particular from the acted
head `w0` and the original head `u0`; equidistance propagates along the
ω₂--ω₃ segment (`p10la_seg_dist_eq`), so the `mxi` epsilon-selection
predicates coincide pointwise (`p10la_mxi_leftAction`). The `barV V 3`
persistence reads through the same-set congruence of `voronoiList` plus
`AFF_DIM_VORONOI_CLOSED` (singletons) and `p10la_affDim_voronoiList_pair`
(pairs, via `YIFVQDV_lemma_aff_dim`). -/


private theorem p10la_symm_lt3 (p : Equiv.Perm ℕ) (_hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) {j : ℕ} (hj : j < 3) : p.symm j < 3 := by
  by_contra h
  have h3 : 3 ≤ p.symm j := Nat.le_of_not_lt h
  have h4 := hfix (p.symm j) h3
  rw [Equiv.apply_symm_apply] at h4
  omega


private theorem p10la_permutes_four (p : Equiv.Perm ℕ) (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) : permutes p {i : ℕ | i < 4} := by
  intro x
  constructor
  · intro hx
    by_cases hx3 : x < 3
    · have hp := (hperm x).1 (Set.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp hx3⟩)
      exact Nat.lt_of_le_of_lt (Set.mem_Icc.mp hp).2 (by norm_num)
    · have hx3' : 3 ≤ x := Nat.le_of_not_lt hx3
      have hx3'' : x = 3 := le_antisymm (Nat.lt_succ_iff.mp hx) hx3'
      rw [hx3'', hfix 3 (by norm_num)]
      norm_num
  · intro hpx
    by_contra hx
    have hx4 : 4 ≤ x := Nat.le_of_not_lt hx
    rw [hfix x (le_trans (by norm_num) hx4)] at hpx
    exact absurd hpx (Nat.not_lt.mpr hx4)


private theorem p10la_leftActionList_four_explicit (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3) :
    leftActionList p [u0, u1, u2, u3]
      = [[u0, u1, u2, u3].getD (p.symm 0) default, [u0, u1, u2, u3].getD (p.symm 1) default,
         [u0, u1, u2, u3].getD (p.symm 2) default,
         [u0, u1, u2, u3].getD (p.symm 3) default] := by
  simp only [leftActionList]
  norm_num [List.range_succ, List.range_zero]


private theorem p10la_getD_symm_mem (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3)
    (hperm : permutes p (Set.Icc 0 2)) (hfix : ∀ j : ℕ, 3 ≤ j → p j = j)
    {j : ℕ} (hj : j < 3) :
    [u0, u1, u2, u3].getD (p.symm j) default ∈ ({u0, u1, u2} : Set V3) := by
  have hs := p10la_symm_lt3 p hperm hfix hj
  interval_cases h : p.symm j <;> simp



private theorem p10la_setOfList_trunc2_leftAction (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3)
    (hperm : permutes p (Set.Icc 0 2)) (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) :
    setOfList (truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])) = {u0, u1, u2} := by
  rw [p10la_leftActionList_four_explicit]
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2
    ([u0, u1, u2, u3].getD (p.symm 0) default) ([u0, u1, u2, u3].getD (p.symm 1) default)
    ([u0, u1, u2, u3].getD (p.symm 2) default)
    ([u0, u1, u2, u3].getD (p.symm 3) default)).2]
  ext x
  simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact p10la_getD_symm_mem p u0 u1 u2 u3 hperm hfix (by norm_num)
    · exact p10la_getD_symm_mem p u0 u1 u2 u3 hperm hfix (by norm_num)
    · exact p10la_getD_symm_mem p u0 u1 u2 u3 hperm hfix (by norm_num)
  · rintro (hx | hx | hx)
    · rw [hx]
      have hp0 : p 0 < 3 := by
        have h := (hperm 0).1 (Set.mem_Icc.mpr ⟨Nat.zero_le _, by norm_num⟩)
        exact Nat.lt_of_le_of_lt (Set.mem_Icc.mp h).2 (by norm_num)
      have e : [u0, u1, u2, u3].getD (p.symm (p 0)) default = u0 := by
        rw [Equiv.symm_apply_apply]; rfl
      interval_cases h : p 0
      · exact Or.inl e.symm
      · exact Or.inr (Or.inl e.symm)
      · exact Or.inr (Or.inr e.symm)
    · rw [hx]
      have hp1 : p 1 < 3 := by
        have h := (hperm 1).1 (Set.mem_Icc.mpr ⟨Nat.zero_le _, by norm_num⟩)
        exact Nat.lt_of_le_of_lt (Set.mem_Icc.mp h).2 (by norm_num)
      have e : [u0, u1, u2, u3].getD (p.symm (p 1)) default = u1 := by
        rw [Equiv.symm_apply_apply]; rfl
      interval_cases h : p 1
      · exact Or.inl e.symm
      · exact Or.inr (Or.inl e.symm)
      · exact Or.inr (Or.inr e.symm)
    · rw [hx]
      have hp2 : p 2 < 3 := by
        have h := (hperm 2).1 (Set.mem_Icc.mpr ⟨Nat.zero_le _, by norm_num⟩)
        exact Nat.lt_of_le_of_lt (Set.mem_Icc.mp h).2 (by norm_num)
      have e : [u0, u1, u2, u3].getD (p.symm (p 2)) default = u2 := by
        rw [Equiv.symm_apply_apply]; rfl
      interval_cases h : p 2
      · exact Or.inl e.symm
      · exact Or.inr (Or.inl e.symm)
      · exact Or.inr (Or.inr e.symm)

private theorem p10la_hull_pair (a b : V3) : convexHull ℝ {a, b} = segment ℝ a b := by
  refine Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · refine convexHull_min (fun w hw => ?_) (convex_segment (𝕜 := ℝ) a b) hz
    rcases hw with rfl | hw'
    · exact left_mem_segment ℝ _ _
    · rw [hw']
      exact right_mem_segment ℝ _ _
  · rcases hz with ⟨u, w, hu, hw, huw, rfl⟩
    have hconv := convex_convexHull (𝕜 := ℝ) (s := ({a, b} : Set V3))
    exact hconv (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      hu hw huw

/-- A finite set's `toFinset` is determined by its elements. -/

private theorem p10la_affDim_bis_pair {u0 u1 : V3} (hne : u0 ≠ u1) :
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

private theorem p10la_inters_bis_pair (u v : V3) :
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

/-- The coe family on a set has the set as its range. -/

private theorem p10la_range_coe {S : Set V3} :
    Set.range (fun x : ↥S => (x : V3)) = S := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact x.2
  · intro hy; exact ⟨⟨y, hy⟩, rfl⟩


private theorem p10la_affDim_voronoiList_pair (V : Set V3) (a b : V3)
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
      have hn : Nat.card ({a, b} : Set V3) = 2 := by
        have e1 : ({a, b} : Set V3).ncard = ({b} : Set V3).ncard + 1 :=
          Set.ncard_insert_of_notMem (by simp [hne])
        have e2 : ({b} : Set V3).ncard = 1 := Set.ncard_singleton b
        have he : Nat.card ({a, b} : Set V3) = ({a, b} : Set V3).ncard := rfl
        rw [he, e1, e2]
      rw [Nat.card_eq_fintype_card] at hn
      omega
    rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ
      (fun x : ↥({a, b} : Set V3) => (x : V3)) hcard, p10la_range_coe,
      vectorSpan_pair, finrank_span_singleton
        (show (a -ᵥ b : V3) ≠ 0 from sub_ne_zero.mpr hne)]
    norm_num
  have hdim := YIFVQDV_lemma_aff_dim V [a, b] hp hsub hind hhl
  rw [hdim]
  have hhd : hdV [a, b] = a := rfl
  have hinter : (⋂₀ {bis (hdV [a, b]) v | v ∈ setOfList [a, b]}) = bis a b := by
    rw [hhd]
    rw [hpair]
    exact p10la_inters_bis_pair a b
  rw [hinter]
  exact p10la_affDim_bis_pair hne


private theorem p10la_norm_sq_dot (v : V3) :
    ‖v‖ ^ 2 = (v : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) := by
  have h := real_inner_self_eq_norm_sq v
  rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- Membership in two Voronoi cells forces equidistance. -/

private theorem p10la_dist_eq_of_mem {V : Set V3} {a b x : V3} (ha : a ∈ V) (hb : b ∈ V)
    (h0 : x ∈ voronoiClosed V a) (h1 : x ∈ voronoiClosed V b) : dist x a = dist x b :=
  le_antisymm (h0 b hb) (h1 a ha)

/-- equidistant endpoints propagate along the segment. -/

private theorem p10la_seg_dist_eq {a b x y : V3} (h1 : dist a x = dist a y)
    (h2 : dist b x = dist b y) {p : V3} (hp : p ∈ segment ℝ a b) : dist p x = dist p y := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hp
  have hbrin : ∀ u v w : Fin 3 → ℝ, u ⬝ᵥ (v - w) = u ⬝ᵥ v - u ⬝ᵥ w := dotProduct_sub
  have hcomm : ∀ u v : Fin 3 → ℝ, u ⬝ᵥ v = v ⬝ᵥ u := dotProduct_comm
  have haddl : ∀ u v w : Fin 3 → ℝ, (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w := add_dotProduct
  have hsmull : ∀ (r : ℝ) (u w : Fin 3 → ℝ), (r • u) ⬝ᵥ w = r * (u ⬝ᵥ w) := smul_dotProduct
  have hsqrw : ∀ u v : Fin 3 → ℝ, (u - v) ⬝ᵥ (u - v) = u ⬝ᵥ u - 2 * (v ⬝ᵥ u) + v ⬝ᵥ v := by
    intro u v
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, hcomm v u]
    ring
  have key : ∀ z : V3, dist z x ^ 2 - dist z y ^ 2
      = 2 * ((z : Fin 3 → ℝ) ⬝ᵥ ((y : Fin 3 → ℝ) - (x : Fin 3 → ℝ)))
        + (((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ)) - ((y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ))) := by
    intro z
    rw [dist_eq_norm, dist_eq_norm, p10la_norm_sq_dot (z - x), p10la_norm_sq_dot (z - y),
      WithLp.ofLp_sub, WithLp.ofLp_sub,
      hsqrw (z : Fin 3 → ℝ) (x : Fin 3 → ℝ), hsqrw (z : Fin 3 → ℝ) (y : Fin 3 → ℝ),
      hbrin (z : Fin 3 → ℝ) (y : Fin 3 → ℝ) (x : Fin 3 → ℝ),
      hcomm (x : Fin 3 → ℝ) (z : Fin 3 → ℝ), hcomm (y : Fin 3 → ℝ) (z : Fin 3 → ℝ)]
    ring
  have hlin : (α • a + β • b : V3) ⬝ᵥ ((y : Fin 3 → ℝ) - (x : Fin 3 → ℝ))
      = α * ((a : Fin 3 → ℝ) ⬝ᵥ ((y : Fin 3 → ℝ) - (x : Fin 3 → ℝ)))
        + β * ((b : Fin 3 → ℝ) ⬝ᵥ ((y : Fin 3 → ℝ) - (x : Fin 3 → ℝ))) := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, haddl, hsmull, hsmull]
  have haff : dist (α • a + β • b) x ^ 2 - dist (α • a + β • b) y ^ 2 = 0 := by
    have hsum : (α + β) * ((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ)
              - (y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ))
        = ((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ) - (y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ)) := by
      rw [hαβ, one_mul]
    have φa : dist a x ^ 2 - dist a y ^ 2 = 0 := by rw [h1]; ring
    have φb : dist b x ^ 2 - dist b y ^ 2 = 0 := by rw [h2]; ring
    have e4t : 2 * ((a : Fin 3 → ℝ) ⬝ᵥ ((y : Fin 3 → ℝ) - (x : Fin 3 → ℝ)))
        + ((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ) - (y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ)) = 0 := by
      rw [← key a]
      exact φa
    have e5t : 2 * ((b : Fin 3 → ℝ) ⬝ᵥ ((y : Fin 3 → ℝ) - (x : Fin 3 → ℝ)))
        + ((x : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ) - (y : Fin 3 → ℝ) ⬝ᵥ (y : Fin 3 → ℝ)) = 0 := by
      rw [← key b]
      exact φb
    rw [key (α • a + β • b), hlin]
    linear_combination α * e4t + β * e5t - hsum
  have hsq : dist (α • a + β • b) x ^ 2 = dist (α • a + β • b) y ^ 2 :=
    sub_eq_zero.1 haff
  rw [sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at hsq
  exact hsq

/-- The left action of a permutation of `{0,1,2}` fixing the tail preserves
`barV V 3` (the `barV` half of HOL `LEFT_ACTION_LIST_PROPERTIES`).  Prefixes of
length `1,2,3,4` are dispatched by `AFF_DIM_VORONOI_CLOSED`, the pair-cell
dimension lemma, `TRUNCATE_SIMPLEX_BARV` on the first triple (the set is
unchanged by the permutation), and `barV`'s full-list clause. -/

private theorem p10la_barV_three_leftAction {V : Set V3} {ul : List V3} {p : Equiv.Perm ℕ}
    (hpack : Packing V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) :
    barV V 3 (leftActionList p ul) := by
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hbar
  subst hul
  set yl := leftActionList p [u0, u1, u2, u3] with hyl
  have hyllen : yl.length = 4 := by rw [hyl, LENGTH_LEFT_ACTION_LIST]; rfl
  set g : ℕ → V3 := fun j => [u0, u1, u2, u3].getD (p.symm j) default with hg
  have hyl_exp : yl = [g 0, g 1, g 2, g 3] := by
    rw [hyl]; exact p10la_leftActionList_four_explicit p u0 u1 u2 u3
  have hcard : Nat.card (setOfList [u0, u1, u2, u3]) = 4 :=
    (BARV_IMP_LENGTH_EQ_CARD V [u0, u1, u2, u3] 3 hpack hbar).2
  have hVsub : setOfList [u0, u1, u2, u3] ⊆ V :=
    BARV_SUBSET V 3 [u0, u1, u2, u3] hbar
  have htriV : ({u0, u1, u2} : Set V3) ⊆ V := by
    intro x hx
    apply hVsub
    simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    tauto
  have hg0V : g 0 ∈ V :=
    htriV (p10la_getD_symm_mem p u0 u1 u2 u3 hperm hfix (j := 0) (by norm_num))
  have hg1V : g 1 ∈ V :=
    htriV (p10la_getD_symm_mem p u0 u1 u2 u3 hperm hfix (j := 1) (by norm_num))
  have hg01 : g 0 ≠ g 1 := by
    intro he
    have h0 : p.symm 0 < 4 := by
      have := p10la_symm_lt3 p hperm hfix (j := 0) (by norm_num); omega
    have h1 : p.symm 1 < 4 := by
      have := p10la_symm_lt3 p hperm hfix (j := 1) (by norm_num); omega
    have hne : p.symm 0 ≠ p.symm 1 := fun h =>
      absurd (p.symm.injective h) (by decide : (0:ℕ) ≠ 1)
    exact (CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT [u0, u1, u2, u3] hcard
      (p.symm 0) (p.symm 1) h0 h1 hne) he
  have hhl2 : hl [g 0, g 1] < Real.sqrt 2 := by
    have htri : ({u0, u1, u2} : Set V3) = setOfList [u0, u1, u2] := by
      ext x; simp [setOfList]
    have hsub_t : setOfList [g 0, g 1] ⊆ ({u0, u1, u2} : Set V3) := by
      intro x hx
      simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact p10la_getD_symm_mem p u0 u1 u2 u3 hperm hfix (j := 0) (by norm_num)
      · exact p10la_getD_symm_mem p u0 u1 u2 u3 hperm hfix (j := 1) (by norm_num)
    have hbar2 : barV V 2 [u0, u1, u2] := by
      have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hbar (by norm_num)
      rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
    have hhind3 : ¬ affineDependent ({u0, u1, u2} : Set V3) := by
      have h := BARV_AFFINE_INDEPENDENT V [u0, u1, u2] 2 hpack hbar2
      rwa [htri]
    have hne_t : setOfList [g 0, g 1] ≠ ∅ := by
      intro h
      have hmem : g 0 ∈ setOfList [g 0, g 1] := by simp [setOfList]
      rw [h] at hmem
      exact hmem
    have hradv := RADV_MONO ({u0, u1, u2} : Set V3) (setOfList [g 0, g 1])
      hhind3 hsub_t hne_t
    have hh1 : hl [u0, u1, u2] < Real.sqrt 2 := by
      have := h1
      rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at this
    have heq : radV ({u0, u1, u2} : Set V3) = hl [u0, u1, u2] := by
      rw [hl]; exact congrArg radV htri
    rw [hl]
    exact lt_of_le_of_lt hradv (by rw [heq]; exact hh1)
  have hbar2 : barV V 2 [u0, u1, u2] := by
    have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hbar (by norm_num)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
  have hsetf : setOfList yl = setOfList [u0, u1, u2, u3] := by
    rw [hyl]
    exact SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p
      (by simpa using p10la_permutes_four p hperm hfix)
  have hdim_full : affDim (voronoiList V [u0, u1, u2, u3]) + ((4 : ℕ) : ℤ) = 4 :=
    (hbar.2 [u0, u1, u2, u3] ⟨INITIAL_SUBLIST_REFL _, by simp⟩).2.2
  have hdim_tri : affDim (voronoiList V [u0, u1, u2]) + ((3 : ℕ) : ℤ) = 4 :=
    (hbar2.2 [u0, u1, u2] ⟨INITIAL_SUBLIST_REFL _, by simp⟩).2.2
  have hdim_pair : affDim (voronoiList V [g 0, g 1]) = 2 :=
    p10la_affDim_voronoiList_pair V (g 0) (g 1) hpack hg0V hg1V hg01 hhl2
  refine ⟨hyllen, ?_⟩
  rintro vl ⟨hinit, hpos⟩
  have hle : vl.length ≤ 4 := by
    have := INITIAL_SUBLIST_LENGTH_LE hinit
    omega
  have hvltrunc := INITIAL_SUBLIST_IMP_TRUNCATE_SIMPLEX hinit (by omega : 1 ≤ vl.length)
  refine ⟨by omega, ?_, ?_⟩
  · intro x hx
    have h1 : x ∈ setOfList yl := SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit hx
    rw [hsetf] at h1
    exact hVsub h1
  · interval_cases hlen : vl.length
    · -- length 1
      have hvl1 : vl = [g 0] := by
        rw [hvltrunc.1]
        show truncateSimplex 0 yl = [g 0]
        rw [hyl_exp]
        rw [TRUNCATE_0_EQ_HEAD _ (by simp)]
        rfl
      rw [hvl1, VORONOI_LIST_SING (V := V) (u := g 0),
        AFF_DIM_VORONOI_CLOSED V (g 0) hpack]
      norm_num
    · -- length 2
      have hvl2 : vl = [g 0, g 1] := by
        rw [hvltrunc.1]
        show truncateSimplex 1 yl = [g 0, g 1]
        rw [hyl_exp]
        exact (TRUNCATE_SIMPLEX_EXPLICIT_1 (g 0) (g 1) (g 2) (g 3)).2.2
      rw [hvl2, hdim_pair]
      norm_num
    · -- length 3
      have hvl3 : vl = truncateSimplex 2 (leftActionList p [u0, u1, u2, u3]) := by
        rw [hvltrunc.1, hyl]
      have hset3 : setOfList vl = setOfList [u0, u1, u2] := by
        rw [hvl3, p10la_setOfList_trunc2_leftAction p u0 u1 u2 u3 hperm hfix]
        ext x; simp [setOfList]
      have hcongr : voronoiList V vl = voronoiList V [u0, u1, u2] := by
        rw [voronoiList, voronoiList, hset3]
      rw [hcongr]; exact hdim_tri
    · -- length 4
      have hvl4 : vl = yl := by
        rw [hvltrunc.1]
        show truncateSimplex 3 yl = yl
        exact TRUNCATE_SIMPLEX_REFL 3 yl (by rw [hyllen])
      have hset4 : setOfList vl = setOfList [u0, u1, u2, u3] := by
        rw [hvl4]; exact hsetf
      have hcongr : voronoiList V vl = voronoiList V [u0, u1, u2, u3] := by
        rw [voronoiList, voronoiList, hset4]
      rw [hcongr]; exact hdim_full

/-- Membership of the omega points in a truncation's Voronoi cell makes them
equidistant from all points of that truncation (both in `V`). -/

private theorem p10la_omega_dist_eq {V : Set V3} {wl : List V3} {j : ℕ} {a b : V3}
    (hmem : omegaListN V wl j ∈ voronoiList V (truncateSimplex j wl))
    (ha : a ∈ setOfList (truncateSimplex j wl)) (hb : b ∈ setOfList (truncateSimplex j wl))
    (haV : a ∈ V) (hbV : b ∈ V) :
    dist (omegaListN V wl j) a = dist (omegaListN V wl j) b := by
  rw [voronoiList, voronoiSet, Set.mem_sInter] at hmem
  have h0 : omegaListN V wl j ∈ voronoiClosed V a :=
    hmem _ (Set.mem_setOf.2 ⟨a, ha, rfl⟩)
  have h1 : omegaListN V wl j ∈ voronoiClosed V b :=
    hmem _ (Set.mem_setOf.2 ⟨b, hb, rfl⟩)
  exact p10la_dist_eq_of_mem haV hbV h0 h1

/-- `omegaListN` at level `2` is the circumcenter of the first triple below
the `sqrt 2` margin (HOL `OMEGA_LIST_2_EXPLICIT_NEW`). -/

private theorem p10la_omega2_eq_circumcenter (V : Set V3) (ul : List V3)
    (u0 u1 u2 u3 : V3) (hpack : Packing V) (hb : barV V 3 ul)
    (hul : ul = [u0, u1, u2, u3])
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2) :
    omegaListN V ul 2 = circumcenter (setOfList (truncateSimplex 2 ul)) := by
  subst hul
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
  have hbar2 : barV V 2 [u0, u1, u2] := by
    have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by norm_num)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
  have hlt : hl [u0, u1, u2] < Real.sqrt 2 := by
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h1
  rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3,
    XNHPWAB1 V [u0, u1, u2] 2 hpack hbar2 hlt]

/-- The last omega point of a `barV V 3` list is the singleton Voronoi point. -/

private theorem p10la_mxi_leftAction {V : Set V3} {ul xl : List V3}
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (hhl2 : hl (truncateSimplex 2 xl) = hl (truncateSimplex 2 ul))
    (hω2 : omegaListN V xl 2 = omegaListN V ul 2)
    (hω3 : omegaListN V xl 3 = omegaListN V ul 3)
    (hseg : ∀ q ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3),
      dist q (hdV xl) = dist q (hdV ul)) :
    mxi V xl = mxi V ul := by
  have h1x : hl (truncateSimplex 2 xl) < Real.sqrt 2 := by rw [hhl2]; exact h1
  have hpointwise : ∀ q : V3,
      (q ∈ convexHull ℝ {omegaListN V xl 2, omegaListN V xl 3} ∧
        dist q (hdV xl) = Real.sqrt 2) ↔
      (q ∈ convexHull ℝ {omegaListN V ul 2, omegaListN V ul 3} ∧
        dist q (hdV ul) = Real.sqrt 2) := by
    intro q
    rw [hω2, hω3]
    constructor
    · rintro ⟨hm, hd⟩
      have hq : q ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3) := by
        rwa [p10la_hull_pair] at hm
      exact ⟨hm, by rw [← hseg q hq]; exact hd⟩
    · rintro ⟨hm, hd⟩
      have hq : q ∈ segment ℝ (omegaListN V ul 2) (omegaListN V ul 3) := by
        rwa [p10la_hull_pair] at hm
      exact ⟨hm, by rw [hseg q hq]; exact hd⟩
  unfold mxi
  rw [if_neg (not_le.mpr h1x), if_neg (not_le.mpr h1)]
  exact congrArg Classical.epsilon (funext fun q => propext (hpointwise q))


/-- `omega_list_n V · 3` only reads the level-3 truncation (the whole list,
`TRUNCATE_SIMPLEX_REFL`) and the level-2 query point: equal point sets and the
level-2 invariance make it equal. -/
private theorem p10la_omega3_eq_of_set {V : Set V3} {wl zl : List V3}
    (hlen : wl.length = 3 + 1) (hlen2 : zl.length = 3 + 1)
    (hset : setOfList wl = setOfList zl)
    (hω2 : omegaListN V wl 2 = omegaListN V zl 2) :
    omegaListN V wl 3 = omegaListN V zl 3 := by
  show closestPoint (voronoiList V (truncateSimplex 3 wl)) (omegaListN V wl 2) =
    closestPoint (voronoiList V (truncateSimplex 3 zl)) (omegaListN V zl 2)
  rw [TRUNCATE_SIMPLEX_REFL 3 wl hlen, TRUNCATE_SIMPLEX_REFL 3 zl hlen2,
    hω2, voronoiList, voronoiList, hset]

/-- HOL `LEFT_ACTION_LIST_PROPERTIES` (marchal2.hl:4460-4474): the S₃ action on
`left_action_list p ul` preserves `barV V 3`, the omega points 2 and 3, and
`mxi` — on a `barV V 3` list with the level-2 truncation below `√2`, the whole
simplex at least `√2`, and `p` permuting `{0,1,2}` with every `j ≥ 3` fixed.
The HOL `permutes` is complement-fixing; the Lean encoding takes the
tail-fixedness as the explicit hypothesis `hfix` (SF-48, approved 2026-10-22,
same encoding as the `PackingAuto12` same-source sibling whose `p12_*` kit
this block mirrors verbatim — PA12 imports PA10, so the kit lives here).

Port provenance (2026-10-23 wave): the geometric core is the equidistance of
ω₂/ω₃ from every point of their Voronoi cells (`p10la_omega_dist_eq`), which
makes the acted head and the original head equidistant along the ω₂--ω₃
segment (`p10la_seg_dist_eq`), so the `mxi` epsilon predicates coincide
pointwise (`p10la_mxi_leftAction`). Consumers: `RVFXZBU`/`YNHYJIT` below
(i = 3 branches) and, at the next wave, `PackingAuto14.QZKSYKG1` i = 3 (PA14
imports PA10; the interface is this public statement verbatim). -/
theorem LEFT_ACTION_LIST_PROPERTIES {V : Set V3} {ul xl : List V3} {p : Equiv.Perm ℕ}
    (hpack : Packing V) (hsat : saturated V) (hbar : barV V 3 ul)
    (h1 : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 2))
    (hfix : ∀ j : ℕ, 3 ≤ j → p j = j)
    (hxl : xl = leftActionList p ul) :
    barV V 3 xl ∧
      omegaListN V xl 2 = omegaListN V ul 2 ∧
      omegaListN V xl 3 = omegaListN V ul 3 ∧
      mxi V xl = mxi V ul := by
  subst hxl
  have _h2 := h2
  have hbxl := p10la_barV_three_leftAction hpack hbar h1 hperm hfix
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hbar
  subst hul
  obtain ⟨w0, w1, w2, w3, hwl⟩ :=
    BARV_3_EXPLICIT V (leftActionList p [u0, u1, u2, u3]) hbxl
  rw [hwl] at hbxl ⊢
  have hset_pref3 : setOfList [w0, w1, w2] = ({u0, u1, u2} : Set V3) := by
    rw [← (TRUNCATE_SIMPLEX_EXPLICIT_2 w0 w1 w2 w3).2, ← hwl]
    exact p10la_setOfList_trunc2_leftAction p u0 u1 u2 u3 hperm hfix
  have hset_pref3u : setOfList [u0, u1, u2] = ({u0, u1, u2} : Set V3) := by
    ext x; simp [setOfList]
  have hset_tr2 : setOfList (truncateSimplex 2 [w0, w1, w2, w3])
      = setOfList (truncateSimplex 2 [u0, u1, u2, u3]) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 w0 w1 w2 w3).2,
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, hset_pref3, hset_pref3u]
  have hset_full : setOfList [w0, w1, w2, w3] = setOfList [u0, u1, u2, u3] := by
    rw [← hwl]
    exact SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p
      (by simpa using p10la_permutes_four p hperm hfix)
  have hhl2 : hl (truncateSimplex 2 [w0, w1, w2, w3])
      = hl (truncateSimplex 2 [u0, u1, u2, u3]) := by
    rw [hl, hl, hset_tr2]
  have h1x : hl (truncateSimplex 2 [w0, w1, w2, w3]) < Real.sqrt 2 := by
    rw [hhl2]; exact h1
  have hω2 : omegaListN V [w0, w1, w2, w3] 2
      = omegaListN V [u0, u1, u2, u3] 2 := by
    rw [p10la_omega2_eq_circumcenter V [w0, w1, w2, w3] w0 w1 w2 w3 hpack hbxl rfl h1x,
      p10la_omega2_eq_circumcenter V [u0, u1, u2, u3] u0 u1 u2 u3 hpack hbar rfl h1,
      hset_tr2]
  have hω3 : omegaListN V [w0, w1, w2, w3] 3
      = omegaListN V [u0, u1, u2, u3] 3 :=
    p10la_omega3_eq_of_set (by rw [hbxl.1]) (by rw [hbar.1]) hset_full hω2
  have htriV : ({u0, u1, u2} : Set V3) ⊆ V := by
    intro x hx
    have hb := BARV_SUBSET V 3 [u0, u1, u2, u3] hbar
    apply hb
    simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢
    tauto
  have hw0V : w0 ∈ V := by
    apply htriV
    have hw : w0 ∈ setOfList [w0, w1, w2] := by simp [setOfList]
    rw [hset_pref3] at hw
    exact hw
  have hu0V : u0 ∈ V := by
    apply htriV
    simp
  have hw0_pref : w0 ∈ setOfList (truncateSimplex 2 [u0, u1, u2, u3]) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2, hset_pref3u, ← hset_pref3]
    simp [setOfList]
  have hu0_pref : u0 ∈ setOfList (truncateSimplex 2 [u0, u1, u2, u3]) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
    simp [setOfList]
  have hw0_full : w0 ∈ setOfList [u0, u1, u2, u3] := by
    rw [← hset_full]
    simp [setOfList]
  have hu0_full : u0 ∈ setOfList [u0, u1, u2, u3] := by simp [setOfList]
  have hseg : ∀ q ∈ segment ℝ (omegaListN V [u0, u1, u2, u3] 2)
      (omegaListN V [u0, u1, u2, u3] 3),
      dist q (hdV [w0, w1, w2, w3]) = dist q (hdV [u0, u1, u2, u3]) := by
    intro q hq
    apply p10la_seg_dist_eq
    · exact p10la_omega_dist_eq
        (hmem := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 2 hbar (by norm_num))
        hw0_pref hu0_pref hw0V hu0V
    · exact p10la_omega_dist_eq
        (hmem := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 3 hbar le_rfl)
        (by rw [TRUNCATE_SIMPLEX_EXPLICIT_3]; exact hw0_full)
        (by rw [TRUNCATE_SIMPLEX_EXPLICIT_3]; exact hu0_full) hw0V hu0V
    · exact hq
  have hmxi : mxi V [w0, w1, w2, w3] = mxi V [u0, u1, u2, u3] :=
    p10la_mxi_leftAction h1 hhl2 hω2 hω3 hseg
  exact ⟨hbxl, hω2, hω3, hmxi⟩



/-! ## RVFXZBU (RVFXZBU.hl:32-195): cell invariance under the left action -/

/-- HOL `RVFXZBU_concl` (RVFXZBU.hl:32-36): permuting the first `i` points
of a `barV V 3` list by `p` leaves the cell `mcell i` unchanged.
DISCHARGES: PackingAuto2.RVFXZBU3_concl — but only modulo the tail-fixedness
side condition added below: the Auto2 interface (weak `permutes`, no `hfix`)
is false as stated and needs the same ENCODING-FIX (owned elsewhere).

-- ENCODING-FIX 2026-09-17: added tail-fixedness hypothesis per HOL source.
HOL-Light `permutes` (`Library/perms.ml`) is complement-fixing
(`p permutes s := ∀ x, x ∉ s → p x = x`), so `p permutes 0..(i-1)` for the
typed `Equiv.Perm ℕ` is exactly `∀ j ≥ i, p j = j`; with only the weak
pointwise `permutes` the statement is false (`p` a transposition of `2,3`
weakly permutes `Icc 0 1` yet changes `hl ul`, hence `mcell4`, on
`[u0;u1;u2;u3]`).

Proof status: cases `i = 0, 1` (`p` forced to `Equiv.refl`), `i = 2`
(CLOSED 2026-10-19 wave: the `{0,1}`-swap kit above ports the geometric
core of `LEFT_ACTION_LIST_1_PROPERTIES` (marchal2.hl:5848) — `mxi` reads
only the hull of `{ω₂, ω₃}` in the pair Voronoi cell where `u0`/`u1` are
equidistant, plus `omegaListN` 1/2/3 invariance by closest-point
congruence) and `i = 4` (`mcell4` depends only on `setOfList`/`hl`) are
proved; case `i = 3` remains `sorry`: it needs the ported
`LEFT_ACTION_LIST_PROPERTIES` (marchal2.hl:4460) — `ω₂` invariance under
the `S₃`-action (the closest point of the 3-point cell is read through the
circumaxis projection, a genuine geometry bite). -/
theorem RVFXZBU {V : Set V3} {ul : List V3} {i : ℕ} {p : Equiv.Perm ℕ}
    (hi : i ∈ ({0, 1, 2, 3, 4} : Set ℕ))
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j, i ≤ j → p j = j) :
    mcell i V (leftActionList p ul) = mcell i V ul := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · -- i = 0: hfix forces p = refl
    have hp : p = Equiv.refl ℕ :=
      eq_refl_of_fix_p10 (hfix 0 (Nat.zero_le 0))
        (fun j hj => hfix j (by omega))
    subst hp
    rw [leftActionList_refl_p10]
  · -- i = 1: hperm forces p 0 = 0, hfix the tail, so p = refl
    have h0 : p 0 = 0 := by
      have hin : (0:ℕ) ∈ Set.Icc 0 (1 - 1) := Set.mem_Icc.2 (by omega)
      have hp0 := (hperm 0).mp hin
      simp only [Set.mem_Icc] at hp0
      omega
    have hp : p = Equiv.refl ℕ := eq_refl_of_fix_p10 h0 hfix
    subst hp
    rw [leftActionList_refl_p10]
  · -- i = 2: CLOSED (2026-10-19 wave). p is the identity or the {0,1}-swap;
    -- in both cases mcell2 is invariant (mcell2_swap_p10 above, via the
    -- bisector-blind mxi kit porting marchal2.hl:5848).
    obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hbar
    subst hul
    have hVsub : (setOfList [u0, u1, u2, u3] : Set V3) ⊆ V := BARV_SUBSET V 3 _ hbar
    have hu0 : u0 ∈ V := hVsub (by simp [setOfList])
    have hu1 : u1 ∈ V := hVsub (by simp [setOfList])
    have hp0m : p 0 ∈ Set.Icc 0 (2 - 1) := (hperm 0).mp (by simp [Set.mem_Icc])
    have hp0' : p 0 = 0 ∨ p 0 = 1 := by
      simp only [Set.mem_Icc] at hp0m; omega
    rcases hp0' with h0 | h0
    · -- p fixes 0, so p 1 = 1 (injectivity on the block) and p = refl
      have hp1 : p 1 = 1 := by
        have hp1m : p 1 ∈ Set.Icc 0 (2 - 1) := (hperm 1).mp (by simp [Set.mem_Icc])
        simp only [Set.mem_Icc] at hp1m
        rcases Nat.eq_zero_or_pos (p 1) with hz | hp
        · exact absurd (Equiv.injective p (hz.trans h0.symm)) (by decide)
        · omega
      have hpr : p = Equiv.refl ℕ := eq_refl_of_fix_p10 h0 (fun j hj => by
        rcases Nat.lt_or_ge j 2 with hlt | hge
        · have hj1 : j = 1 := by omega
          rw [hj1]; exact hp1
        · exact hfix j hge)
      subst hpr
      rw [leftActionList_refl_p10]
    · -- p swaps 0 and 1: leftActionList p ul = [u1, u0, u2, u3]
      have hp1 : p 1 = 0 := by
        have hp1m : p 1 ∈ Set.Icc 0 (2 - 1) := (hperm 1).mp (by simp [Set.mem_Icc])
        simp only [Set.mem_Icc] at hp1m
        rcases Nat.eq_zero_or_pos (p 1) with hz | hp
        · exact hz
        · have h11 : p 1 = 1 := by omega
          exact absurd (Equiv.injective p (h11.trans h0.symm)) (by decide)
      have hs0 : p.symm 0 = 1 := by rw [← hp1]; exact Equiv.symm_apply_apply p 1
      have hs1 : p.symm 1 = 0 := by rw [← h0]; exact Equiv.symm_apply_apply p 0
      have hs2 : p.symm 2 = 2 := by
        rw [show p.symm 2 = p.symm (p 2) by rw [hfix 2 (le_refl 2)]]
        exact Equiv.symm_apply_apply p 2
      have hs3 : p.symm 3 = 3 := by
        rw [show p.symm 3 = p.symm (p 3) by rw [hfix 3 (by omega)]]
        exact Equiv.symm_apply_apply p 3
      have hxl : leftActionList p [u0, u1, u2, u3] = [u1, u0, u2, u3] := by
        show (List.range [u0, u1, u2, u3].length).map
          (fun i => [u0, u1, u2, u3].getD (p.symm i) default) = [u1, u0, u2, u3]
        rw [show [u0, u1, u2, u3].length = 4 from rfl,
          show List.range 4 = [0, 1, 2, 3] from rfl,
          List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
        simp [hs0, hs1, hs2, hs3]
      rw [hxl]
      exact mcell2_swap_p10 V u0 u1 u2 u3 hu0 hu1 hbar
  · -- i = 3: CLOSED (2026-10-23 wave). The `mcell3` regime condition either
    -- fails on both sides (both cells `∅`) or holds, and in the latter case
    -- `LEFT_ACTION_LIST_PROPERTIES` above (the `p10la_*` kit, porting
    -- marchal2.hl:4460) transports the truncation point set, `mxi`, and `hl`.
    have hL : mcell 3 V (leftActionList p ul) = mcell3 V (leftActionList p ul) := by
      rw [mcell, if_neg (show (3:ℕ) ≠ 0 by omega), if_neg (by omega),
        if_neg (by omega), if_pos rfl]
    have hR : mcell 3 V ul = mcell3 V ul := by
      rw [mcell, if_neg (show (3:ℕ) ≠ 0 by omega), if_neg (by omega),
        if_neg (by omega), if_pos rfl]
    rw [hL, hR, mcell3, mcell3]
    have hsetFull : setOfList (leftActionList p ul) = setOfList ul := by
      obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hbar
      rw [hul]
      exact SET_OF_LIST_LEFT_ACTION_LIST [u0, u1, u2, u3] p
        (by simpa using p10la_permutes_four p hperm hfix)
    have hsetTr2 : setOfList (truncateSimplex 2 (leftActionList p ul))
        = setOfList (truncateSimplex 2 ul) := by
      obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hbar
      rw [hul, p10la_setOfList_trunc2_leftAction p u0 u1 u2 u3 hperm hfix,
        (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
      ext x; simp [setOfList]
    have hhlFull : hl (leftActionList p ul) = hl ul := by rw [hl, hl, hsetFull]
    have hhlTr2 : hl (truncateSimplex 2 (leftActionList p ul))
        = hl (truncateSimplex 2 ul) := by rw [hl, hl, hsetTr2]
    by_cases hcond : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
    · obtain ⟨-, hω2, hω3, hmxi⟩ :=
        LEFT_ACTION_LIST_PROPERTIES (V := V) (p := p) hpack hsat hbar hcond.1 hcond.2
          hperm hfix rfl
      rw [if_pos (show hl (truncateSimplex 2 (leftActionList p ul)) < Real.sqrt 2 ∧
          Real.sqrt 2 ≤ hl (leftActionList p ul) from
          ⟨by rw [hhlTr2]; exact hcond.1, by rw [hhlFull]; exact hcond.2⟩),
        if_pos hcond, hsetTr2, hmxi]
    · rw [if_neg (fun hc => hcond ⟨by rw [← hhlTr2]; exact hc.1,
          by rw [← hhlFull]; exact hc.2⟩), if_neg hcond]
  · -- i = 4: mcell4 depends only on setOfList and hl
    have h4 : ul.length = 3 + 1 := hbar.1
    have hlen : ul.length = 4 := by omega
    have hset := setOfList_leftActionList_fix_p10 hlen hperm hfix
    have hhl : hl (leftActionList p ul) = hl ul := by rw [hl, hl, hset]
    have hL : mcell 4 V (leftActionList p ul) = mcell4 V (leftActionList p ul) := by
      rw [mcell, if_neg (show (4:ℕ) ≠ 0 by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
    have hR : mcell 4 V ul = mcell4 V ul := by
      rw [mcell, if_neg (show (4:ℕ) ≠ 0 by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
    rw [hL, hR, mcell4, mcell4, hhl, hset]

/-! ## HDTFNFZ (HDTFNFZ.hl:32-111): vertices of a non-null cell -/

/-- HOL `HDTFNFZ_concl` (HDTFNFZ.hl:32-38): for a non-null cell,
`VX V X = V ∩ X`.
DISCHARGES: PackingAuto2.HDTFNFZ_concl.

FULLY PROVED (2026-09-30) by consuming the PackingAuto11 `LEPJBDJ` /
`LEPJBDJ_0` interfaces (audit-upgrade; the k = 2, 3 geometry bites
`k2Case`/`k3Subset` remain `sorry`ed upstream in Auto11). The HL proof
unfolds `VX` through `cell_params` and applies them at
`(if k ≤ 3 then k else 4, ul)`; here the epsilon selection
`cellParams V X = (m, wl)` is read through `Classical.epsilon_spec` (the
predicate is satisfiable at `(min k 4, ul)` via the `mcell` dispatch),
`¬nullSet X` gives `X ≠ ∅`, and `LEPJBDJ`/`LEPJBDJ_0` at `(m, wl)` identify
`V ∩ X` with the truncated list point set — exactly the `VX` body. -/
theorem HDTFNFZ {V : Set V3} {ul : List V3} {k : ℕ} {v : V3} {X : Set V3}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hX : X = mcell k V ul) (hnull : ¬nullSet X) :
    VX V X = V ∩ X := by
  classical
  -- the cell-parameters selection is satisfiable: (min k 4, ul) works
  have hwit : (min k 4 : ℕ) ≤ 4 ∧ barV V 3 ul ∧ X = mcell (min k 4) V ul := by
    refine ⟨by omega, hbar, ?_⟩
    rcases le_or_gt k 4 with hle | hgt
    · rw [min_eq_left hle]; exact hX
    · rw [min_eq_right (by omega : (4:ℕ) ≤ k), hX, mcell,
        if_neg (show k ≠ 0 by omega), if_neg (show k ≠ 1 by omega),
        if_neg (show k ≠ 2 by omega), if_neg (show k ≠ 3 by omega),
        mcell, if_neg (show (4:ℕ) ≠ 0 by omega), if_neg (show (4:ℕ) ≠ 1 by omega),
        if_neg (show (4:ℕ) ≠ 2 by omega), if_neg (show (4:ℕ) ≠ 3 by omega)]
  -- the selected parameters satisfy the same predicate
  set pp := cellParams V X with hpc
  have hsel : pp.1 ≤ 4 ∧ barV V 3 pp.2 ∧ X = mcell pp.1 V pp.2 :=
    Classical.epsilon_spec
      (p := fun p : ℕ × List V3 => p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2)
      ⟨(min k 4, ul), hwit⟩
  -- X is nonempty (positive volume)
  have hXne : X ≠ ∅ := by
    intro he
    exact hnull (by rw [nullSet, he]; exact MeasureTheory.measure_empty)
  -- dispatch on the selected level
  by_cases hm0 : pp.1 = 0
  · -- VX V X = ∅ and V ∩ X = ∅ (LEPJBDJ_0)
    have hvx : VX V X = ∅ := by
      rw [VX, if_neg hnull]
      show (if pp.1 = 0 then ∅ else setOfList (truncateSimplex (pp.1 - 1) pp.2)) = ∅
      rw [hm0]
      simp
    rw [hvx, hsel.2.2, hm0]
    exact (LEPJBDJ_0 V pp.2 hsat hpack hsel.2.1).symm
  · -- VX V X = setOfList (truncateSimplex (pp.1 - 1) pp.2) and V ∩ X via LEPJBDJ
    have hm1 : 1 ≤ pp.1 := by omega
    have hvx : VX V X = setOfList (truncateSimplex (pp.1 - 1) pp.2) := by
      rw [VX, if_neg hnull]
      show (if pp.1 = 0 then ∅ else setOfList (truncateSimplex (pp.1 - 1) pp.2))
        = setOfList (truncateSimplex (pp.1 - 1) pp.2)
      rw [if_neg hm0]
    have hmX' : X = mcell pp.1 V pp.2 := hsel.2.2
    have hne : mcell pp.1 V pp.2 ≠ ∅ := by
      rw [← hmX']; exact hXne
    rw [hvx, hmX']
    exact (LEPJBDJ V pp.2 pp.1 hsat hpack hsel.2.1 hm1 hsel.1 hne).symm

/-! ## YNHYJIT (YNHYJIT.hl:33-103): left-action invariance of omega points -/

/-- HOL `YNHYJIT_concl` (YNHYJIT.hl:33-40): when the level `i-1`
truncation is small and the whole simplex is large, the left action of a
permutation of `0..i-1` preserves `barV` and the omega points at levels
`i-1..3`.

-- ENCODING-FIX 2026-09-17: added tail-fixedness hypothesis per HOL source.
Same weak-`permutes` gap as `RVFXZBU`: the HL proof applies
`LEFT_ACTION_LIST_1_PROPERTIES`/`LEFT_ACTION_LIST_PROPERTIES`, whose
`p permutes 0..(i-1)` (complement-fixing `Library/perms.ml` semantics)
fixes every index `≥ i`; with only the pointwise-membership `permutes`
the conclusion fails, e.g. at `j = i-1` for permutations moving later
in-range indices. The faithful side condition is `∀ j ≥ i, p j = j`
(the earlier `≥ i-1` guess was off by one: the block `0..i-1` moves).

Proof status: case `i = 4` is discharged by contradiction
(`truncate_simplex 3 ul = ul` via `BARV_3_EXPLICIT` +
`TRUNCATE_SIMPLEX_EXPLICIT_3`, so `h1` contradicts `h2`); cases
`i = 2, 3` remain `sorry`: they need the ported
`LEFT_ACTION_LIST_1_PROPERTIES`/`LEFT_ACTION_LIST_PROPERTIES`
(marchal2.hl:5848/4460) — `barV` persistence of the swapped list and
`omegaListN` invariance under the `{0,1}`-swap resp. the `S₃`-action. -/
theorem YNHYJIT {V : Set V3} {ul vl : List V3} {i : ℕ} {p : Equiv.Perm ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hi : i ∈ ({2, 3, 4} : Set ℕ))
    (h1 : hl (truncateSimplex (i - 1) ul) < Real.sqrt 2)
    (h2 : Real.sqrt 2 ≤ hl ul)
    (hperm : permutes p (Set.Icc 0 (i - 1)))
    (hfix : ∀ j, i ≤ j → p j = j)
    (hvl : vl = leftActionList p ul) :
    barV V 3 vl ∧
      ∀ j : ℕ, i - 1 ≤ j → j ≤ 3 → omegaListN V vl j = omegaListN V ul j := by
  subst hvl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl
  · -- i = 2: CLOSED (2026-10-23 wave). `p` is the identity or the `{0,1}`-swap.
    -- `barV` persistence reads through the same-set congruence of `voronoiList`
    -- (the swapped prefixes carry the point sets of the `ul` prefixes), and the
    -- omega invariances at levels 1-3 are the `{0,1}`-swap kit above (the
    -- geometric core of `LEFT_ACTION_LIST_1_PROPERTIES`, marchal2.hl:5848).
    obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hbar
    subst hul
    have hVsub : (setOfList [u0, u1, u2, u3] : Set V3) ⊆ V := BARV_SUBSET V 3 _ hbar
    have hu0 : u0 ∈ V := hVsub (by simp [setOfList])
    have hu1 : u1 ∈ V := hVsub (by simp [setOfList])
    have hp0m : p 0 ∈ Set.Icc 0 (2 - 1) := (hperm 0).mp (by simp [Set.mem_Icc])
    have hp0' : p 0 = 0 ∨ p 0 = 1 := by
      simp only [Set.mem_Icc] at hp0m; omega
    rcases hp0' with h0 | h0
    · -- p fixes 0, so p 1 = 1 (injectivity on the block) and p = refl
      have hp1 : p 1 = 1 := by
        have hp1m : p 1 ∈ Set.Icc 0 (2 - 1) := (hperm 1).mp (by simp [Set.mem_Icc])
        simp only [Set.mem_Icc] at hp1m
        rcases Nat.eq_zero_or_pos (p 1) with hz | hp
        · exact absurd (Equiv.injective p (hz.trans h0.symm)) (by decide)
        · omega
      have hpr : p = Equiv.refl ℕ := eq_refl_of_fix_p10 h0 (fun j hj => by
        rcases Nat.lt_or_ge j 2 with hlt | hge
        · have hj1 : j = 1 := by omega
          rw [hj1]; exact hp1
        · exact hfix j hge)
      subst hpr
      rw [leftActionList_refl_p10]
      exact ⟨hbar, fun j _ _ => rfl⟩
    · -- p swaps 0 and 1: leftActionList p ul = [u1, u0, u2, u3]
      have hp1 : p 1 = 0 := by
        have hp1m : p 1 ∈ Set.Icc 0 (2 - 1) := (hperm 1).mp (by simp [Set.mem_Icc])
        simp only [Set.mem_Icc] at hp1m
        rcases Nat.eq_zero_or_pos (p 1) with hz | hp
        · exact hz
        · have h11 : p 1 = 1 := by omega
          exact absurd (Equiv.injective p (h11.trans h0.symm)) (by decide)
      have hs0 : p.symm 0 = 1 := by rw [← hp1]; exact Equiv.symm_apply_apply p 1
      have hs1 : p.symm 1 = 0 := by rw [← h0]; exact Equiv.symm_apply_apply p 0
      have hs2 : p.symm 2 = 2 := by
        rw [show p.symm 2 = p.symm (p 2) by rw [hfix 2 (le_refl 2)]]
        exact Equiv.symm_apply_apply p 2
      have hs3 : p.symm 3 = 3 := by
        rw [show p.symm 3 = p.symm (p 3) by rw [hfix 3 (by omega)]]
        exact Equiv.symm_apply_apply p 3
      have hxl : leftActionList p [u0, u1, u2, u3] = [u1, u0, u2, u3] := by
        show (List.range [u0, u1, u2, u3].length).map
          (fun i => [u0, u1, u2, u3].getD (p.symm i) default) = [u1, u0, u2, u3]
        rw [show [u0, u1, u2, u3].length = 4 from rfl,
          show List.range 4 = [0, 1, 2, 3] from rfl,
          List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil]
        simp [hs0, hs1, hs2, hs3]
      rw [hxl]
      refine ⟨?_, ?_⟩
      · -- barV V 3 [u1, u0, u2, u3]: same-set congruence against the ul prefixes
        refine ⟨rfl, ?_⟩
        intro vl ⟨hinit, hpos⟩
        have hle : vl.length ≤ 4 := INITIAL_SUBLIST_LENGTH_LE hinit
        have htr := INITIAL_SUBLIST_IMP_TRUNCATE_SIMPLEX hinit hpos
        have hsetFull : setOfList [u1, u0, u2, u3] = setOfList [u0, u1, u2, u3] :=
          setOfList_swap_head_p10
        have hsub : setOfList vl ⊆ V := by
          intro x hx
          refine hVsub ?_
          have hx' := SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit hx
          rw [hsetFull] at hx'
          exact hx'
        have h01 := hbar.2 [u0, u1] ⟨INITIAL_SUBLIST_APPEND [u0, u1] [u2, u3], by simp⟩
        have h012 := hbar.2 [u0, u1, u2] ⟨INITIAL_SUBLIST_APPEND [u0, u1, u2] [u3], by simp⟩
        have hfull := hbar.2 [u0, u1, u2, u3] ⟨INITIAL_SUBLIST_REFL _, by simp⟩
        refine ⟨by omega, hsub, ?_⟩
        interval_cases hlen : vl.length
        · -- vl = [u1]
          have hv : vl = [u1] := by
            rw [htr.1]
            show truncateSimplex 0 [u1, u0, u2, u3] = [u1]
            rw [TRUNCATE_0_EQ_HEAD _ (by simp)]
            rfl
          rw [hv, VORONOI_LIST_SING, AFF_DIM_VORONOI_CLOSED V u1 hpack]
          norm_num
        · -- vl = [u1, u0]
          have hv : vl = [u1, u0] := by
            rw [htr.1]
            exact (TRUNCATE_SIMPLEX_EXPLICIT_1 u1 u0 u2 u3).2.2
          rw [hv, voronoiList_setOfList_p10 setOfList_swap_head_p10]
          exact h01.2.2
        · -- vl = [u1, u0, u2]
          have hv : vl = [u1, u0, u2] := by
            rw [htr.1]
            exact (TRUNCATE_SIMPLEX_EXPLICIT_2 u1 u0 u2 u3).2
          rw [hv, voronoiList_setOfList_p10 setOfList_swap_head_p10]
          exact h012.2.2
        · -- vl = [u1, u0, u2, u3]
          rw [htr.1]
          show affDim (voronoiList V (truncateSimplex 3 [u1, u0, u2, u3])) + 4 = 4
          rw [TRUNCATE_SIMPLEX_REFL 3 _ (by simp),
            voronoiList_setOfList_p10 setOfList_swap_head_p10]
          exact hfull.2.2
      · -- omegaListN invariance at levels 1-3 (the {0,1}-swap kit)
        intro j hj1 hj3
        interval_cases j
        · exact omegaListN1_swap_p10 V u0 u1 u2 u3 hu0 hu1
        · exact omegaListN2_swap_p10 V u0 u1 u2 u3 hu0 hu1
        · exact omegaListN3_swap_p10 V u0 u1 u2 u3 hu0 hu1
  · -- i = 3: CLOSED (2026-10-23 wave). Exactly the LEFT_ACTION_LIST_PROPERTIES
    -- regime (the p10la_* kit): barV persistence of the acted list plus the
    -- omegaListN invariances at levels 2-3 under the S3-action.
    have h12 : hl (truncateSimplex 2 ul) < Real.sqrt 2 := h1
    obtain ⟨hbxl, hω2, hω3, -⟩ :=
      LEFT_ACTION_LIST_PROPERTIES (V := V) (p := p) hpack hsat hbar h12 h2 hperm hfix rfl
    refine ⟨hbxl, fun j hj1 hj3 => ?_⟩
    rcases Nat.lt_or_ge j 3 with hlt | hge
    · have hj2 : j = 2 := by omega
      rw [hj2]; exact hω2
    · have hj4 : j = 3 := by omega
      rw [hj4]; exact hω3
  · -- i = 4: hypotheses are contradictory
    exfalso
    obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hbar
    subst hul
    rw [TRUNCATE_SIMPLEX_EXPLICIT_3] at h1
    linarith

end Kepler.Text
