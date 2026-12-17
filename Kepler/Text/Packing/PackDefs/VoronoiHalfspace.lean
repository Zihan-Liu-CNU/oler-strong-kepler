module

public import Kepler.Text.Packing.PackDefs.Defs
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
# Voronoi Cell Bisectors, Halfspaces, and Face Chains

Self-contained Voronoi/bisector/halfspace lemmas (`initialSublist`, `truncateSimplex`,
`bisLe`, `voronoiClosed`, `voronoiList`, `omegaListN`, `HALFSPACE_EQ`, `IDBEZAL`,
`POLYHEDRON_VORONOI_LIST`) supporting `GLTVHUM_concl` and `DUUNHOR_concl`.
-/

set_option maxHeartbeats 5000000

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

private def voronoiOpen (V : Set V3) (v : V3) : Set V3 :=
  {x | ∀ w ∈ V, w ≠ v → dist x v < dist x w}

private def bis (u v : V3) : Set V3 := {x | dist x u = dist x v}

/-! ## Voronoi Cell & Bisector Kit (`p2g_*` self-contained port)

Self-contained `p2g_`-prefixed Voronoi, bisector, and halfspace lemmas supporting
`GLTVHUM_concl` and `DUUNHOR_concl` without introducing import cycles. -/

/-! ### §0 `initialSublist` / `truncateSimplex` kit -/

/-- pack3.hl:55 `discrete`. Self-contained copy. -/
private def p2gDiscrete (S : Set V3) : Prop :=
  ∃ e : ℝ, 0 < e ∧ ∀ x y : V3, x ∈ S → y ∈ S → dist x y < e → x = y

/-- pack3.hl:992 `INITIAL_SUBLIST_APPEND`. Self-contained copy. -/
private theorem p2g_INITIAL_SUBLIST_APPEND (ul vl : List V3) :
    initialSublist ul (ul ++ vl) := ⟨vl, rfl⟩

/-- pack3.hl:1022 `INITIAL_SUBLIST_UNIQUE`. Self-contained copy. -/
private theorem p2g_INITIAL_SUBLIST_UNIQUE {xl yl zl : List V3} {n : ℕ}
    (h1 : initialSublist xl zl) (h2 : initialSublist yl zl)
    (hl1 : xl.length = n) (hl2 : yl.length = n) : xl = yl := by
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  have heq : xl ++ t1 = yl ++ t2 := by rw [← ht1, ht2]
  rcases List.append_eq_append_iff.1 heq with ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩
  · rw [List.length_append, hl1] at hl2
    have ht0 : t.length = 0 := by omega
    rw [List.length_eq_zero_iff.1 ht0, List.append_nil]
  · rw [List.length_append, hl2] at hl1
    have ht0 : t.length = 0 := by omega
    rw [List.length_eq_zero_iff.1 ht0, List.append_nil]

/-- pack3.hl:1044 `INITIAL_SUBLIST_TRANS`. Self-contained copy. -/
private theorem p2g_INITIAL_SUBLIST_TRANS {xl yl zl : List V3}
    (h1 : initialSublist xl yl) (h2 : initialSublist yl zl) :
    initialSublist xl zl := by
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  exact ⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc]⟩

/-- pack3.hl:1051 `INITIAL_SUBLIST_REFL`. Self-contained copy. -/
theorem p2g_INITIAL_SUBLIST_REFL (ul : List V3) :
    initialSublist ul ul := ⟨[], by simp⟩

/-- pack3.hl:1108 `INITIAL_SUBLIST_LENGTH_LE`. Self-contained copy. -/
private theorem p2g_INITIAL_SUBLIST_LENGTH_LE {xl zl : List V3}
    (h : initialSublist xl zl) : xl.length ≤ zl.length := by
  obtain ⟨yl, hyl⟩ := h
  rw [hyl, List.length_append]
  omega

/-- pack3.hl:1235 `INITIAL_SUBLIST_HD`. Self-contained copy. -/
private theorem p2g_INITIAL_SUBLIST_HD (ul : List V3) (h : 1 ≤ ul.length) :
    initialSublist [hdV ul] ul := by
  cases ul with
  | nil => simp at h
  | cons a t => exact ⟨t, rfl⟩

/-- pack3.hl:1303 `SET_OF_LIST_INITIAL_SUBLIST_SUBSET`. Self-contained copy. -/
theorem p2g_SET_OF_LIST_INITIAL_SUBLIST_SUBSET {vl ul : List V3}
    (h : initialSublist vl ul) : setOfList vl ⊆ setOfList ul := by
  obtain ⟨t, ht⟩ := h
  intro x hx
  rw [ht]
  exact List.mem_append.2 (Or.inl hx)

/-- Epsilon-choice specification of `truncateSimplex`. -/
private theorem p2g_trunc_init_len (k : ℕ) (zl : List V3) (h : k + 1 ≤ zl.length) :
    initialSublist (truncateSimplex k zl) zl ∧ (truncateSimplex k zl).length = k + 1 := by
  have heps := @Classical.epsilon_spec _
    (fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl zl)
    ⟨zl.take (k + 1), List.length_take_of_le (by omega),
      ⟨zl.drop (k + 1), (List.take_append_drop (k + 1) zl).symm⟩⟩
  exact ⟨heps.2, heps.1⟩

/-- pack3.hl:1760 `TRUNCATE_SIMPLEX_INITIAL_SUBLIST`. Self-contained copy. -/
theorem p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST (k : ℕ) (xl zl : List V3) :
    (truncateSimplex k zl = xl ∧ k + 1 ≤ zl.length) ↔
      initialSublist xl zl ∧ xl.length = k + 1 := by
  constructor
  · rintro ⟨heps, hle⟩
    have hw : (truncateSimplex k zl).length = k + 1 ∧
        initialSublist (truncateSimplex k zl) zl :=
      Classical.epsilon_spec
        (p := fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl zl)
        ⟨zl.take (k + 1), List.length_take_of_le (by omega),
          ⟨zl.drop (k + 1), (List.take_append_drop (k + 1) zl).symm⟩⟩
    rw [heps] at hw
    exact ⟨hw.2, hw.1⟩
  · rintro ⟨hinit, hlen⟩
    have hle2 := p2g_INITIAL_SUBLIST_LENGTH_LE hinit
    have hw : (truncateSimplex k zl).length = k + 1 ∧
        initialSublist (truncateSimplex k zl) zl :=
      Classical.epsilon_spec
        (p := fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl zl)
        ⟨zl.take (k + 1), List.length_take_of_le (by omega),
          ⟨zl.drop (k + 1), (List.take_append_drop (k + 1) zl).symm⟩⟩
    refine ⟨(p2g_INITIAL_SUBLIST_UNIQUE hinit hw.2 hlen hw.1).symm, by omega⟩

/-- HOL `BARV_INITIAL_SUBLIST`: `barV` descends to initial sublists. -/
private theorem barV_of_initialSublist_p2 (V : Set V3) (k : ℕ) (ul : List V3) (vl : List V3)
    (hbar : barV V k ul) (hsub : initialSublist vl ul) (hpos : 0 < vl.length) :
    barV V (vl.length - 1) vl := by
  refine ⟨by omega, fun wl hwl => hbar.2 wl ⟨p2g_INITIAL_SUBLIST_TRANS hwl.1 hsub, hwl.2⟩⟩

/-- pack3.hl:1777 `TRUNCATE_SIMPLEX_BARV`. Self-contained copy. -/
theorem p2g_TRUNCATE_SIMPLEX_BARV (V : Set V3) (r k : ℕ) (zl : List V3)
    (hbar : barV V k zl) (hr : r ≤ k) : barV V r (truncateSimplex r zl) := by
  have hbl := hbar.1
  have h1 := p2g_trunc_init_len r zl (by omega)
  have hb := barV_of_initialSublist_p2 V k zl (truncateSimplex r zl) hbar h1.1 (by omega)
  rw [h1.2] at hb
  simpa using hb

/-- pack3.hl:1792 `TRUNCATE_SIMPLEX_REFL`. Self-contained copy. -/
theorem p2g_TRUNCATE_SIMPLEX_REFL (k : ℕ) (ul : List V3) (h : ul.length = k + 1) :
    truncateSimplex k ul = ul := by
  have heps : (truncateSimplex k ul).length = k + 1 ∧ initialSublist (truncateSimplex k ul) ul :=
    Classical.epsilon_spec (p := fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl ul)
      ⟨ul, h, p2g_INITIAL_SUBLIST_REFL ul⟩
  exact p2g_INITIAL_SUBLIST_UNIQUE heps.2 (p2g_INITIAL_SUBLIST_REFL ul) heps.1 h

/-- pack3.hl:1799 `TRUNCATE_0_EQ_HEAD`. Self-contained copy. -/
theorem p2g_TRUNCATE_0_EQ_HEAD (ul : List V3) (h : 1 ≤ ul.length) :
    truncateSimplex 0 ul = [hdV ul] := by
  have hw : (truncateSimplex 0 ul).length = 0 + 1 ∧
      initialSublist (truncateSimplex 0 ul) ul :=
    Classical.epsilon_spec (p := fun vl : List V3 => vl.length = 0 + 1 ∧ initialSublist vl ul)
      ⟨[hdV ul], rfl, p2g_INITIAL_SUBLIST_HD ul h⟩
  have h1 := p2g_trunc_init_len 0 ul h
  exact p2g_INITIAL_SUBLIST_UNIQUE h1.1 (p2g_INITIAL_SUBLIST_HD ul h) hw.1 rfl

/-- HOL `TRUNCATE_TRUNCATE_SIMPLEX` (`pack3.hl:1831`). -/
theorem p2g_TRUNCATE_TRUNCATE_SIMPLEX (ul : List V3) (i j : ℕ) (hij : i ≤ j)
    (h : j + 1 ≤ ul.length) :
    truncateSimplex i (truncateSimplex j ul) = truncateSimplex i ul := by
  have hB := p2g_trunc_init_len j ul h
  have hlen : i + 1 ≤ (truncateSimplex j ul).length := by omega
  have hA := p2g_trunc_init_len i (truncateSimplex j ul) hlen
  have hC := p2g_trunc_init_len i ul (by omega)
  exact p2g_INITIAL_SUBLIST_UNIQUE (p2g_INITIAL_SUBLIST_TRANS hA.1 hB.1) hC.1 hA.2 hC.2

/-- pack3.hl:1822 `HD_TRUNCATE_SIMPLEX`. Self-contained copy. -/
private theorem p2g_HD_TRUNCATE_SIMPLEX (ul : List V3) (j : ℕ) (h : j + 1 ≤ ul.length) :
    hdV (truncateSimplex j ul) = hdV ul := by
  have h1 := p2g_trunc_init_len j ul h
  obtain ⟨yl, hyl⟩ := h1.1
  cases ul with
  | nil => exact absurd h (by simp [List.length_nil])
  | cons a t =>
    cases hs : truncateSimplex j (a :: t) with
    | nil =>
      rw [hs] at h1
      rw [List.length_nil] at h1
      exact absurd h1.2 (by omega)
    | cons b s =>
      rw [hs] at hyl
      injection hyl with e1 _
      simp only [hdV]
      exact e1.symm

/-- pack3.hl:1686 `BARV_SUBSET`. Self-contained copy. -/
theorem p2g_BARV_SUBSET (V : Set V3) (k : ℕ) (ul : List V3) (hbar : barV V k ul) :
    setOfList ul ⊆ V :=
      (hbar.2 ul ⟨p2g_INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).2.1

/-- pack3.hl:1702 `BARV_CONS`. Self-contained copy. -/
private theorem p2g_BARV_CONS (V : Set V3) (k : ℕ) (ul : List V3) (hbar : barV V k ul) :
    ∃ hd : V3, ∃ tl : List V3, ul = hd :: tl ∧ hd = hdV ul := by
  cases ul with
  | nil => exact absurd hbar.1 (by simp)
  | cons a t => exact ⟨a, t, rfl, rfl⟩

/-- pack3.hl:1740 `BARV_IMP_K_LE_3`. Self-contained copy. -/
theorem p2g_BARV_IMP_K_LE_3 (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : k ≤ 3 := by
  have h1 := hbar.2 ul ⟨p2g_INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩
  have h2 := h1.1
  have h3 := hbar.1
  omega

/-! ### §1 Bisector kit -/

/-- Dot-product left-linearity helper for bisectors. -/
private theorem p2g_dsub_dot (a b z : V3) : (a - b) ⬝ᵥ z = a ⬝ᵥ z - b ⬝ᵥ z := by
  rw [← inner_eq_dot (a - b) z, inner_sub_left, inner_eq_dot a z, inner_eq_dot b z]

/-- Dot-product characterization of the bisector `{y | dist y u = dist y v}`. -/
theorem p2g_bis_mem_eq (u v x : V3) :
    x ∈ ({y : V3 | dist y u = dist y v} : Set V3) ↔ 2 * ((v - u) ⬝ᵥ x) = v ⬝ᵥ v - u ⬝ᵥ u := by
  have hnorm : ∀ w : V3, ‖w‖ ^ 2 = w ⬝ᵥ w := by
    intro w
    rw [← inner_eq_dot w w, real_inner_self_eq_norm_sq]
  have key : ∀ w : V3, ‖x - w‖ ^ 2 = ‖x‖ ^ 2 - 2 * (w ⬝ᵥ x) + w ⬝ᵥ w := by
    intro w
    have h1 := norm_sub_sq_real (x := x) (y := w)
    rw [← real_inner_comm x w, inner_eq_dot w x, hnorm w] at h1
    linarith
  simp only [Set.mem_setOf_eq, dist_eq_norm]
  constructor
  · intro h
    have h2 : ‖x - u‖ ^ 2 = ‖x - v‖ ^ 2 := by rw [h]
    have h3 := key u
    have h4 := key v
    rw [p2g_dsub_dot]
    linarith
  · intro h
    rw [p2g_dsub_dot] at h
    have h2 : ‖x - u‖ ^ 2 = ‖x - v‖ ^ 2 := by
      have h3 := key u
      have h4 := key v
      linarith
    have e1 : Real.sqrt (‖x - u‖ ^ 2) = ‖x - u‖ := Real.sqrt_sq (norm_nonneg _)
    have e2 : Real.sqrt (‖x - v‖ ^ 2) = ‖x - v‖ := Real.sqrt_sq (norm_nonneg _)
    have h4 : Real.sqrt (‖x - u‖ ^ 2) = Real.sqrt (‖x - v‖ ^ 2) := by rw [h2]
    rw [e1, e2] at h4
    exact h4

/-- Dot-product characterization of `bisLe u v`. -/
private theorem p2g_bis_mem_le (u v x : V3) :
    x ∈ bisLe u v ↔ 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u := by
  have hnorm : ∀ w : V3, ‖w‖ ^ 2 = w ⬝ᵥ w := by
    intro w
    rw [← inner_eq_dot w w, real_inner_self_eq_norm_sq]
  have key : ∀ w : V3, ‖x - w‖ ^ 2 = ‖x‖ ^ 2 - 2 * (w ⬝ᵥ x) + w ⬝ᵥ w := by
    intro w
    have h1 := norm_sub_sq_real (x := x) (y := w)
    rw [← real_inner_comm x w, inner_eq_dot w x, hnorm w] at h1
    linarith
  simp only [bisLe, Set.mem_setOf_eq, dist_eq_norm]
  constructor
  · intro h
    have h2 : ‖x - u‖ ^ 2 ≤ ‖x - v‖ ^ 2 := by
      have hnu : 0 ≤ ‖x - u‖ := norm_nonneg _
      have hnv : 0 ≤ ‖x - v‖ := norm_nonneg _
      calc ‖x - u‖ ^ 2 = ‖x - u‖ * ‖x - u‖ := sq _
        _ ≤ ‖x - v‖ * ‖x - u‖ := by nlinarith
        _ ≤ ‖x - v‖ * ‖x - v‖ := by nlinarith
        _ = ‖x - v‖ ^ 2 := (sq _).symm
    have h3 := key u
    have h4 := key v
    rw [p2g_dsub_dot]
    linarith
  · intro h
    rw [p2g_dsub_dot] at h
    have h2 : ‖x - u‖ ^ 2 ≤ ‖x - v‖ ^ 2 := by
      have h3 := key u
      have h4 := key v
      linarith
    calc ‖x - u‖ = Real.sqrt (‖x - u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖x - v‖ ^ 2) := Real.sqrt_le_sqrt h2
      _ = ‖x - v‖ := Real.sqrt_sq (norm_nonneg _)

/-- pack3.hl:34 `BIS_SYM`. Self-contained copy. -/
private theorem p2g_BIS_SYM (p q : V3) : bis p q = bis q p :=
  Set.ext fun _ => eq_comm

/-- pack3.hl:385 `BIS_EQ_HYPERPLANE`. Self-contained copy. -/
private theorem p2g_BIS_EQ_HYPERPLANE (u v : V3) :
    bis u v = {x : V3 | 2 * ((v - u) ⬝ᵥ x) = v ⬝ᵥ v - u ⬝ᵥ u} :=
  Set.ext (p2g_bis_mem_eq u v)

/-- pack3.hl:391 `BIS_LE_EQ_HALFSPACE`. Self-contained copy. -/
private theorem p2g_BIS_LE_EQ_HALFSPACE (u v : V3) :
    bisLe u v = {x : V3 | 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u} :=
  Set.ext (p2g_bis_mem_le u v)

/-- pack3.hl:397 `CONVEX_BIS_LE`. Self-contained copy. -/
private theorem p2g_CONVEX_BIS_LE (u v : V3) : Convex ℝ (bisLe u v) := by
  intro x hx y hy a b ha hb hab
  rw [p2g_BIS_LE_EQ_HALFSPACE] at hx hy ⊢
  simp only [Set.mem_setOf_eq] at hx hy ⊢
  rw [← inner_eq_dot (v - u) (a • x + b • y), inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_eq_dot (v - u) x, inner_eq_dot (v - u) y]
  have h1 : 2 * (a * ((v - u) ⬝ᵥ x)) ≤ a * (v ⬝ᵥ v - u ⬝ᵥ u) := by
    rw [show 2 * (a * ((v - u) ⬝ᵥ x)) = a * (2 * ((v - u) ⬝ᵥ x)) from by ring]
    exact mul_le_mul_of_nonneg_left hx ha
  have h2 : 2 * (b * ((v - u) ⬝ᵥ y)) ≤ b * (v ⬝ᵥ v - u ⬝ᵥ u) := by
    rw [show 2 * (b * ((v - u) ⬝ᵥ y)) = b * (2 * ((v - u) ⬝ᵥ y)) from by ring]
    exact mul_le_mul_of_nonneg_left hy hb
  have h5 : a * (v ⬝ᵥ v - u ⬝ᵥ u) + b * (v ⬝ᵥ v - u ⬝ᵥ u) = v ⬝ᵥ v - u ⬝ᵥ u := by
    rw [← add_mul, hab, one_mul]
  rw [mul_add]
  linarith

/-- pack3.hl:402 `CLOSED_BIS_LE`. Self-contained copy. -/
private theorem p2g_CLOSED_BIS_LE (u v : V3) : IsClosed (bisLe u v) := by
  have hc : Continuous fun x : V3 => (v - u) ⬝ᵥ x := by
    have h2 : Continuous fun t : V3 => inner ℝ (v - u) t :=
      continuous_const.inner continuous_id
    simpa [inner_eq_dot] using h2
  rw [p2g_BIS_LE_EQ_HALFSPACE]
  exact isClosed_le (continuous_const.mul hc) continuous_const

/-- pack3.hl:406 `CONVEX_BIS`. Self-contained copy. -/
private theorem p2g_CONVEX_BIS (u v : V3) : Convex ℝ (bis u v) := by
  have h : bis u v = bisLe u v ∩ bisLe v u := by
    ext x
    simp only [bis, bisLe, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · intro h1
      exact ⟨le_of_eq h1, le_of_eq h1.symm⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm h1 h2
  rw [h]
  exact (p2g_CONVEX_BIS_LE u v).inter (p2g_CONVEX_BIS_LE v u)

/-- Rogers.hl:35 `BIS_FACE_OF_BIS_LE`.Self-contained copy. -/
private theorem p2g_BIS_FACE_OF_BIS_LE (u v : V3) : FaceOf (bis u v) (bisLe u v) := by
  refine ⟨fun x hx => by simpa only [bisLe, Set.mem_setOf_eq] using le_of_eq hx,
    p2g_CONVEX_BIS u v, ?_⟩
  intro a b x ha hb hx hseg
  rw [p2g_BIS_EQ_HYPERPLANE] at hx ⊢
  simp only [Set.mem_setOf_eq] at hx ⊢
  rw [p2g_BIS_LE_EQ_HALFSPACE] at ha hb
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

/-! ### §2 Voronoi cell kit -/

/-- pack3.hl:464 `CLOSED_DISCRETE`. Self-contained copy. -/
private theorem p2g_CLOSED_DISCRETE (A : Set V3) (hA : p2gDiscrete A) : IsClosed A := by
  obtain ⟨e, he, hsep⟩ := hA
  have hsub : closure A ⊆ A := by
    intro x hxc
    by_contra hxA
    obtain ⟨y0, hy0A, hy0d⟩ := Metric.mem_closure_iff.1 hxc (e / 2) (by linarith)
    have hball : ∀ z ∈ A, dist x z < e / 2 → z = y0 := by
      intro z hz hzd
      exact (hsep y0 z hy0A hz (by
        have ht := dist_triangle y0 x z
        rw [dist_comm y0 x] at ht
        linarith)).symm
    have hpos : 0 < dist x y0 := dist_pos.2 fun h => hxA (h ▸ hy0A)
    obtain ⟨z, hzA, hzd⟩ := Metric.mem_closure_iff.1 hxc (dist x y0 / 2) (by positivity)
    have hzlt : dist x z < e / 2 := by linarith
    have hzy := hball z hzA hzlt
    rw [hzy] at hzd
    linarith
  exact closure_subset_iff_isClosed.1 hsub

/-- pack3.hl:536 `PACKING_IMP_DISCRETE`. Self-contained copy. -/
private theorem p2g_PACKING_IMP_DISCRETE (V : Set V3) (hV : Packing V) : p2gDiscrete V :=
  ⟨2, two_pos, fun x y hx hy hlt => hV x hx y hy hlt⟩

/-- pack3.hl:613 `CENTER_IN_VORONOI_CELL`. Self-contained copy. -/
theorem p2g_CENTER_IN_VORONOI_CELL (V : Set V3) (v : V3) :
    v ∈ voronoiClosed V v ∧ v ∈ ({x : V3 | ∀ w ∈ V, w ≠ v → dist x v < dist x w} : Set V3) := by
  refine ⟨fun w _ => by rw [dist_self]; exact dist_nonneg, fun w _ hwne => by
    rw [dist_self v]
    exact dist_pos.2 (Ne.symm hwne)⟩

/-- pack3.hl:629 `VORONOI_CLOSED_CONTAINS_BALL`. Self-contained copy.
 -/
private theorem p2g_VORONOI_CLOSED_CONTAINS_BALL (V : Set V3) (v : V3) (hV : Packing V) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball v r ⊆ voronoiClosed V v := by
  by_cases hvV : v ∈ V
  · refine ⟨1, one_pos, fun x hx w hw => ?_⟩
    by_cases hvw : w = v
    · subst hvw; exact le_refl _
    · have h2 : 2 ≤ dist v w := by
        have h3 := hV.dist_ge_two hw hvV hvw
        rwa [dist_comm w v] at h3
      have h1 : dist x v < 1 := Metric.mem_ball.1 hx
      have ht := dist_triangle v x w
      rw [dist_comm v x] at ht
      linarith
  · have hVcl : IsClosed V := p2g_CLOSED_DISCRETE V (p2g_PACKING_IMP_DISCRETE V hV)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVcl.isOpen_compl v (by simpa using hvV)
    refine ⟨ε / 4, by linarith, fun x hx u hu => ?_⟩
    have hge : ∀ u ∈ V, ε ≤ dist v u := by
      intro u hu
      refine le_of_not_gt fun hcon => ?_
      have hmem : u ∈ Metric.ball v ε := Metric.mem_ball.2 (by rw [dist_comm]; exact hcon)
      have hc : u ∈ Vᶜ := hball hmem
      rw [Set.mem_compl_iff] at hc
      exact hc hu
    have hxv := Metric.mem_ball.1 hx
    have ht := dist_triangle v x u
    rw [dist_comm v x] at ht
    have hge' := hge u hu
    linarith

/-- Any set containing a nonempty open ball has affine hull `univ`. -/
private theorem p2g_CONTAINS_BALL_AFFINE_HULL (s : Set V3) (x : V3) (r : ℝ) (hr : 0 < r)
    (h : Metric.ball x r ⊆ s) : affineSpan ℝ s = ⊤ :=
  affineSpan_eq_top_of_nonempty_interior
    ⟨x, (interior_maximal
      ((subset_convexHull ℝ (Metric.ball x r)).trans (convexHull_mono h))
      Metric.isOpen_ball) (Metric.mem_ball_self hr)⟩

/-- Any set containing a nonempty open ball in `V3` has `affDim = 3`. -/
private theorem p2g_affDim_of_mem_ball (s : Set V3) (x : V3) (r : ℝ) (hr : 0 < r)
    (hsub : Metric.ball x r ⊆ s) : affDim s = 3 := by
  have hne : s ≠ ∅ := fun hc => nonempty_iff_ne_empty.1
    ⟨x, hsub (Metric.mem_ball_self hr)⟩ hc
  have htop : affineSpan ℝ s = ⊤ := p2g_CONTAINS_BALL_AFFINE_HULL s x r hr hsub
  have hd : vectorSpan ℝ s = ⊤ := by
    rw [← direction_affineSpan, htop]
    exact AffineSubspace.direction_top _ _ _
  rw [affDim, if_neg hne, hd, finrank_top, finrank_euclideanSpace_fin]
  norm_num

/-- pack3.hl:753 `AFF_DIM_VORONOI_CLOSED`. Self-contained copy. -/
theorem p2g_AFF_DIM_VORONOI_CLOSED (V : Set V3) (v : V3) (hV : Packing V) :
    affDim (voronoiClosed V v) = 3 := by
  obtain ⟨r, hr, hball⟩ := p2g_VORONOI_CLOSED_CONTAINS_BALL V v hV
  exact p2g_affDim_of_mem_ball _ v r hr hball

/-- pack3.hl:789 `VORONOI_CLOSED_EQ_INTERS_BIS_LE`. Self-contained copy. -/
private theorem p2g_VORONOI_CLOSED_EQ_INTERS_BIS_LE (S : Set V3) (v : V3) :
    voronoiClosed S v = ⋂₀ ((fun w : V3 => bisLe v w) '' S) := by
  rw [voronoiClosed]
  ext x
  refine ⟨fun h t ht => ?_, fun h w hw => h (bisLe v w) ⟨w, hw, rfl⟩⟩
  obtain ⟨w, hw, heq⟩ := ht
  rw [← heq]
  exact h w hw

/-- pack3.hl:940 `CONVEX_VORONOI_CLOSED`. Self-contained copy. -/
theorem p2g_CONVEX_VORONOI_CLOSED (S : Set V3) (v : V3) :
    Convex ℝ (voronoiClosed S v) := by
  rw [p2g_VORONOI_CLOSED_EQ_INTERS_BIS_LE]
  refine convex_sInter ?_
  rintro t ⟨w, -, rfl⟩
  exact p2g_CONVEX_BIS_LE v w

/-- pack3.hl:949 `CLOSED_VORONOI_CLOSED`. Self-contained copy. -/
theorem p2g_CLOSED_VORONOI_CLOSED (S : Set V3) (v : V3) :
    IsClosed (voronoiClosed S v) := by
  rw [p2g_VORONOI_CLOSED_EQ_INTERS_BIS_LE]
  refine isClosed_sInter ?_
  rintro t ⟨w, -, rfl⟩
  exact p2g_CLOSED_BIS_LE v w

/-- pack3.hl:1949 `VORONOI_SET_SING`. Self-contained copy. -/
private theorem p2g_VORONOI_SET_SING (V : Set V3) (u : V3) :
    voronoiSet V {u} = voronoiClosed V u := by
  ext x
  constructor
  · intro h t ht
    exact h (voronoiClosed V u) ⟨u, rfl, rfl⟩ t ht
  · intro h t ht
    obtain ⟨v, hv, hvt⟩ := ht
    rw [Set.mem_singleton_iff.1 hv] at hvt
    rw [← hvt]
    exact h

/-- pack3.hl:1961 `VORONOI_LIST_SING`. Self-contained copy. -/
theorem p2g_VORONOI_LIST_SING (V : Set V3) (u : V3) :
    voronoiList V [u] = voronoiClosed V u := by
  have hs : setOfList [u] = {u} := by simp [setOfList]
  rw [voronoiList, hs, p2g_VORONOI_SET_SING]

/-- pack3.hl:2115 `VORONOI_LIST_INTER_BIS`. Self-contained copy. -/
private theorem p2g_VORONOI_LIST_INTER_BIS (V : Set V3) (ul : List V3) (v : V3) (h : V3)
    (t : List V3) (hsub : setOfList ul ⊆ V) (hv : v ∈ V) (hcons : ul = h :: t) :
    voronoiList V ul ∩ bis h v = voronoiList V (ul ++ [v]) := by
  subst hcons
  have hVh : h ∈ V := hsub (by simp [setOfList])
  ext x
  simp only [Set.mem_inter_iff, bis, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hxl, hbis⟩
    intro T hT
    obtain ⟨w, hw, rfl⟩ := hT
    intro z hz
    have hw2 : w ∈ (h :: (t ++ [v]) : List V3) := hw
    rcases List.mem_cons.1 hw2 with heq | hwt
    · rw [heq]
      have hm : h ∈ setOfList (h :: t) := by simp [setOfList]
      exact hxl (voronoiClosed V h) ⟨h, hm, rfl⟩ z hz
    · rcases List.mem_append.1 hwt with hw' | heq2
      · have hm : w ∈ setOfList (h :: t) := by
          simp only [setOfList, List.mem_cons]
          exact Or.inr hw'
        exact hxl (voronoiClosed V w) ⟨w, hm, rfl⟩ z hz
      · rw [List.mem_singleton.1 heq2, ← hbis]
        have hm : h ∈ setOfList (h :: t) := by simp [setOfList]
        exact hxl (voronoiClosed V h) ⟨h, hm, rfl⟩ z hz
  · rintro hxm
    refine ⟨?_, ?_⟩
    · intro T hT
      obtain ⟨w, hw, rfl⟩ := hT
      intro z hz
      have hw2 : w ∈ (h :: t : List V3) := hw
      rcases List.mem_cons.1 hw2 with heq | hw'
      · rw [heq]
        have hm : h ∈ setOfList (h :: (t ++ [v])) := by
          simp only [setOfList, List.mem_cons]
          exact Or.inl rfl
        exact hxm (voronoiClosed V h) ⟨h, hm, rfl⟩ z hz
      · have hm : w ∈ setOfList (h :: (t ++ [v])) := by
          simp only [setOfList, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl hw')
        exact hxm (voronoiClosed V w) ⟨w, hm, rfl⟩ z hz
    · have hm1 : h ∈ setOfList (h :: (t ++ [v])) := by
        simp only [setOfList, List.mem_cons]
        exact Or.inl rfl
      have hm2 : v ∈ setOfList (h :: (t ++ [v])) := by
        simp only [setOfList, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr (Or.inl rfl))
      have h1 : dist x h ≤ dist x v := hxm (voronoiClosed V h) ⟨h, hm1, rfl⟩ v hv
      have h2 : dist x v ≤ dist x h := hxm (voronoiClosed V v) ⟨v, hm2, rfl⟩ h hVh
      exact le_antisymm h1 h2

/-- pack3.hl:2380 `CONVEX_VORONOI_LIST`. Self-contained copy. -/
theorem p2g_CONVEX_VORONOI_LIST (V : Set V3) (ul : List V3) :
    Convex ℝ (voronoiList V ul) := by
  rw [voronoiList, voronoiSet]
  refine convex_sInter ?_
  rintro t ⟨w, -, rfl⟩
  exact p2g_CONVEX_VORONOI_CLOSED V w

/-- pack3.hl:2370 `CLOSED_VORONOI_LIST`. Self-contained copy. -/
theorem p2g_CLOSED_VORONOI_LIST (V : Set V3) (ul : List V3) :
    IsClosed (voronoiList V ul) := by
  rw [voronoiList, voronoiSet]
  refine isClosed_sInter ?_
  rintro t ⟨w, -, rfl⟩
  exact p2g_CLOSED_VORONOI_CLOSED V w

/-! ### §3 `omegaListN` kit (`pack3.hl:2423/2451/2472`) -/

/-- pack3.hl:2391 `AFF_DIM_VORONOI_LIST`. Self-contained copy. -/
theorem p2g_AFF_DIM_VORONOI_LIST (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : affDim (voronoiList V ul) = 3 - k := by
  have h1 := hbar.1
  have h3 := (hbar.2 ul ⟨p2g_INITIAL_SUBLIST_REFL ul, by simp [hbar.1]⟩).2.2
  omega

/-- HOL `BARV_IMP_VORONOI_LIST_NOT_EMPTY` (`pack3.hl:2451`). -/
theorem p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY (V : Set V3) (ul : List V3) (k : ℕ)
    (hbar : barV V k ul) : voronoiList V ul ≠ ∅ := by
  intro hc
  have hdim := p2g_AFF_DIM_VORONOI_LIST V ul k hbar
  rw [hc, affDim_empty] at hdim
  have hkle := p2g_BARV_IMP_K_LE_3 V ul k hbar
  omega

/-- HOL `OMEGA_LIST_N_LEMMA` (`pack3.hl:2423`): `omegaListN` depends only on the `k`-prefix. -/
theorem p2g_OMEGA_LIST_N_LEMMA (V : Set V3) (ul : List V3) (k i : ℕ)
    (h : k + i + 1 ≤ ul.length) :
    omegaListN V ul k = omegaListN V (truncateSimplex (k + i) ul) k := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.zero_add]
    exact (p2g_HD_TRUNCATE_SIMPLEX ul i (by omega)).symm
  | succ k ih =>
    have h' : k + (i + 1) + 1 ≤ ul.length := by omega
    have h2 := ih (i + 1) h'
    have hshift : k + (i + 1) = k + 1 + i := by omega
    rw [hshift] at h2
    have htt := p2g_TRUNCATE_TRUNCATE_SIMPLEX ul (k + 1) (k + 1 + i) (by omega) (by omega)
    show closestPoint (voronoiList V (truncateSimplex (k + 1) ul)) (omegaListN V ul k) =
      closestPoint (voronoiList V (truncateSimplex (k + 1) (truncateSimplex (k + 1 + i) ul)))
        (omegaListN V (truncateSimplex (k + 1 + i) ul) k)
    rw [htt, h2]

/-- HOL `OMEGA_LIST_N_IN_VORONOI_LIST` (`pack3.hl:2472`): `omegaListN V ul k ∈ voronoiList V (truncateSimplex k ul)`. -/
theorem p2g_OMEGA_LIST_N_IN_VORONOI_LIST (V : Set V3) (ul : List V3) (k i : ℕ)
    (hbar : barV V k ul) (hi : i ≤ k) :
    omegaListN V ul i ∈ voronoiList V (truncateSimplex i ul) := by
  have hbl : ul.length = k + 1 := hbar.1
  have hne : ∀ j : ℕ, j ≤ k → (voronoiList V (truncateSimplex j ul)).Nonempty := by
    intro j hj
    exact Set.nonempty_iff_ne_empty.mpr
      (p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY V (truncateSimplex j ul) j
        (p2g_TRUNCATE_SIMPLEX_BARV V j k ul hbar hj))
  induction i with
  | zero =>
    rw [show omegaListN V ul 0 = hdV ul from rfl, p2g_TRUNCATE_0_EQ_HEAD ul (by omega),
      p2g_VORONOI_LIST_SING]
    exact (p2g_CENTER_IN_VORONOI_CELL V (hdV ul)).1
  | succ n ih =>
    show closestPoint (voronoiList V (truncateSimplex (n + 1) ul))
      (omegaListN V ul n) ∈ voronoiList V (truncateSimplex (n + 1) ul)
    have hKne := hne (n + 1) (by omega)
    have hKconv : Convex ℝ (voronoiList V (truncateSimplex (n + 1) ul)) :=
      p2g_CONVEX_VORONOI_LIST V (truncateSimplex (n + 1) ul)
    have hKcomp : IsComplete (voronoiList V (truncateSimplex (n + 1) ul)) :=
      (p2g_CLOSED_VORONOI_LIST V (truncateSimplex (n + 1) ul)).isComplete
    obtain ⟨y, hyK, hynorm⟩ := exists_norm_eq_iInf_of_complete_convex hKne hKcomp hKconv
      (omegaListN V ul n)
    -- Apply `ciInf_le` in bound-variable form to avoid `isDefEq` unfolding on `⟨z, hz⟩`.
    have hstep : ∀ w : ↥(voronoiList V (truncateSimplex (n + 1) ul)),
        ‖omegaListN V ul n - y‖ ≤ ‖omegaListN V ul n - ↑w‖ := by
      intro w
      rw [hynorm]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun v => norm_nonneg _⟩ w
    have hmin : ∀ z ∈ voronoiList V (truncateSimplex (n + 1) ul),
        dist (omegaListN V ul n) y ≤ dist (omegaListN V ul n) z := by
      intro z hz
      rw [dist_eq_norm, dist_eq_norm]
      exact hstep ⟨z, hz⟩
    exact (Classical.epsilon_spec
      (p := fun y : V3 => y ∈ voronoiList V (truncateSimplex (n + 1) ul) ∧
        ∀ z ∈ voronoiList V (truncateSimplex (n + 1) ul),
          dist (omegaListN V ul n) y ≤ dist (omegaListN V ul n) z)
      ⟨y, hyK, hmin⟩).1

/-! ### §4 Voronoi list face chain -/

/-- `voronoiList V ul` equals `voronoiClosed V (hdV ul)` intersected with the bisectors of `setOfList ul`. -/
private theorem p2g_voronoi_list_eq_inters_bis (V : Set V3) (ul : List V3)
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

/-- Rogers.hl:52 `KHEJKCI_GEN`.Self-contained copy. -/
private theorem p2g_KHEJKCI_GEN (V : Set V3) (k r : ℕ) (ul vl : List V3)
    (hs : saturated V) (hP : Packing V) (hk : barV V k ul) (hr : barV V r vl)
    (hinit : initialSublist ul vl) :
    FaceOf (voronoiList V vl) (voronoiList V ul) := by
  obtain ⟨h, t, hcons, -⟩ := p2g_BARV_CONS V k ul hk
  obtain ⟨yl, hvle⟩ := hinit
  have hvcons : vl = h :: (t ++ yl) := by rw [hvle, hcons]; rfl
  have hsubU : setOfList (h :: t) ⊆ V := by rw [← hcons]; exact p2g_BARV_SUBSET V k ul hk
  have hsubV : setOfList (h :: (t ++ yl)) ⊆ V := by
    rw [← hvcons]; exact p2g_BARV_SUBSET V r vl hr
  rw [hcons, hvcons,
    p2g_voronoi_list_eq_inters_bis V (h :: t) hsubU (by simp),
    p2g_voronoi_list_eq_inters_bis V (h :: (t ++ yl)) hsubV (by simp)]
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
  · exact Convex.inter (p2g_CONVEX_VORONOI_CLOSED V (hdV (h :: (t ++ yl))))
      (convex_sInter fun T hT => by
        obtain ⟨u, -, rfl⟩ := by simpa using hT
        exact p2g_CONVEX_BIS _ _)
  · intro a b x ha hb hx hseg
    obtain ⟨ha1, -⟩ := ha
    obtain ⟨hb1, -⟩ := hb
    obtain ⟨hx1, hx2⟩ := hx
    have hstep : ∀ u ∈ setOfList (h :: (t ++ yl)), a ∈ bis h u ∧ b ∈ bis h u := by
      intro u hu
      have huV : u ∈ V := hsubV hu
      have hxT : x ∈ bis h u := hx2 _ (by simpa using ⟨u, hu, rfl⟩)
      exact (p2g_BIS_FACE_OF_BIS_LE h u).2.2 a b x (ha1 u huV) (hb1 u huV) hxT hseg
    refine ⟨⟨ha1, ?_⟩, ⟨hb1, ?_⟩⟩
    · rw [Set.mem_sInter]
      rintro T ⟨u, hu, rfl⟩
      exact (hstep u hu).1
    · rw [Set.mem_sInter]
      rintro T ⟨u, hu, rfl⟩
      exact (hstep u hu).2

/-! ### §3.5 Closed Voronoi cell bisector chain and canonical halfspace representation -/

/-- pack3.hl:306 `INTERS_UNIV`. -/
private theorem p2g_INTERS_UNIV {α : Type*} (f : Set (Set α)) : ⋂₀ f = ⋂₀ (f \ {Set.univ}) := by
  ext x
  constructor
  · exact fun h t ⟨ht, _⟩ => h t ht
  · intro h t ht
    by_cases htU : t = Set.univ
    · simp [htU]
    · exact h t ⟨ht, htU⟩

/-- pack3.hl:312 `INTERS_INTER_INTERS`. -/
private theorem p2g_INTERS_INTER_INTERS {α : Type*} (f g : Set (Set α)) :
    ⋂₀ f ∩ ⋂₀ g = ⋂₀ (f ∪ g) :=
  Set.sInter_union f g |>.symm

/-- pack3.hl:428 `MID_POINT_EXISTS`. -/
private theorem p2g_MID_POINT_EXISTS (v w : V3) (d : ℝ) (hd1 : 0 ≤ d) (hd2 : d ≤ dist v w) :
    ∃ x : V3, dist v x + dist x w = dist v w ∧ dist v x = d := by
  by_cases hvw : v = w
  · subst hvw
    have hd0 : d = 0 := by have h := dist_self v; linarith
    refine ⟨v, ?_, ?_⟩ <;> simp [dist_self, hd0]
  · have hD : 0 < dist v w := dist_pos.2 hvw
    have hpos : 0 ≤ d / dist v w := div_nonneg hd1 hD.le
    have hle1 : d / dist v w ≤ 1 := (div_le_one hD).2 hd2
    have hnorm : ‖w - v‖ = dist v w := by rw [← dist_eq_norm, dist_comm]
    have xeq : dist (v + (d / dist v w) • (w - v)) v = d := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hpos, hnorm]
      field_simp
    have xeq2 : dist (v + (d / dist v w) • (w - v)) w = dist v w - d := by
      rw [dist_eq_norm]
      have hex : (v + (d / dist v w) • (w - v)) - w =
          ((d / dist v w) - 1) • (w - v) := by
        rw [sub_smul, smul_sub, one_smul]
        abel
      rw [hex, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (by linarith : (d / dist v w) - 1 ≤ 0), hnorm]
      field_simp
      ring
    have xe1 : dist v (v + (d / dist v w) • (w - v)) = d := by
      rw [dist_comm]
      exact xeq
    exact ⟨v + (d / dist v w) • (w - v), by rw [xe1, xeq2]; ring, xe1⟩

/-- pack3.hl:541 `KIUMVTC`. -/
private theorem p2g_KIUMVTC (p : V3) (r : ℝ) (V : Set V3) (hV : Packing V) :
    (V ∩ Metric.ball p r).Finite := by
  by_cases hr : r ≤ 0
  · rw [Metric.ball_eq_empty.2 hr]
    simp
  · have hV' : Packing ((fun x : V3 => x - p) '' V) := by
      intro u hu v hv hlt
      obtain ⟨u, huV, rfl⟩ := hu
      obtain ⟨v, hvV, rfl⟩ := hv
      have hab : (u - p) - (v - p) = u - v := by abel
      have h1 : dist u v < 2 := by
        rw [dist_eq_norm, ← hab, ← dist_eq_norm]
        exact hlt
      exact congrArg (fun x => x - p) (hV u huV v hvV h1)
    have hfin : (((fun x : V3 => x - p) '' V) ∩ Metric.ball 0 r).Finite :=
      hV'.finite_inter_ball r
    have hsub : V ∩ Metric.ball p r ⊆
        (fun x : V3 => x + p) '' ((fun x : V3 => x - p) '' V ∩ Metric.ball 0 r) := by
      rintro x ⟨hxV, hxb⟩
      refine ⟨x - p, ⟨⟨x, hxV, rfl⟩, ?_⟩, by simp⟩
      have h0 : dist 0 (x - p) = dist x p := by
        rw [dist_eq_norm, dist_eq_norm, zero_sub, norm_neg]
      exact Metric.mem_ball.2 (by rw [dist_comm, h0]; exact hxb)
    have himg : ((fun x : V3 => x + p) ''
        ((fun x : V3 => x - p) '' V ∩ Metric.ball 0 r)).Finite :=
      Set.Finite.image (fun x : V3 => x + p) hfin
    exact himg.subset hsub

/-- pack3.hl:767 `VORONOI_BALL2`. -/
theorem p2g_VORONOI_BALL2 (V : Set V3) (v : V3) (hs : saturated V) :
    voronoiClosed V v ⊆ Metric.ball v 2 := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hs x
  exact Metric.mem_ball.2 (lt_of_le_of_lt (hx y hy) hxy)

/-- pack3.hl:823 `VORONOI_INTER_BIS_LE`. -/
private theorem p2g_VORONOI_INTER_BIS_LE (V : Set V3) (v : V3) (hV : Packing V) (hs : saturated V)
    (hv : v ∈ V) :
    voronoiClosed V v =
      ⋂₀ ((fun u : V3 => bisLe v u) '' {u : V3 | u ∈ V ∧ u ∈ Metric.ball v 4 ∧ u ≠ v}) := by
  ext x
  constructor
  · intro hx T hT
    obtain ⟨u, hu, rfl⟩ := hT
    exact hx u hu.1
  · intro hx w hw
    by_cases hwb : w ∈ Metric.ball v 4
    · by_cases hwv : w = v
      · subst hwv; exact le_refl _
      · exact hx (bisLe v w) ⟨w, ⟨hw, hwb, hwv⟩, rfl⟩
    · simp only [Metric.mem_ball, not_lt] at hwb
      have hx2 : dist x v ≤ 2 := by
        by_contra hcon
        push_neg at hcon
        have hdist : dist v x = dist x v := dist_comm v x
        obtain ⟨q, hqx, hqv⟩ := p2g_MID_POINT_EXISTS v x 2 (by norm_num : (0:ℝ) ≤ 2)
          (by rw [hdist]; linarith)
        obtain ⟨p, hpV, hpq⟩ := hs q
        have hpb : dist p v < 4 := by
          have h0 : dist p q = dist q p := dist_comm p q
          have h1 : dist q v = 2 := by rw [dist_comm q v]; exact hqv
          have h2 := dist_triangle p q v
          rw [h0] at h2
          linarith
        have hpv : p ≠ v := by
          intro h0
          rw [h0] at hpq
          have h3 : dist q v = 2 := by rw [dist_comm q v]; exact hqv
          linarith
        have hB : dist x v ≤ dist x p := hx (bisLe v p) ⟨p, ⟨hpV, Metric.mem_ball.2 hpb, hpv⟩, rfl⟩
        have h1 : dist x v = 2 + dist x q := by
          have e1 : dist q x = dist x q := dist_comm q x
          have e2 : dist v x = dist x v := hdist
          linarith
        have h2 : dist x p ≤ dist x q + dist q p := dist_triangle x q p
        linarith
      have h3 : dist w v ≤ dist x v + dist x w := by
        have h := dist_triangle w x v
        have e1 : dist w x = dist x w := dist_comm w x
        linarith
      linarith

/-- pack3.hl:886 `VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE`. -/
private theorem p2g_VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE (V : Set V3) (v : V3) (hV : Packing V)
    (hs : saturated V) (hv : v ∈ V) :
    ∃ W : Set V3, W ⊆ V ∧ v ∉ W ∧ W.Finite ∧
      voronoiClosed V v = ⋂₀ ((fun u : V3 => bisLe v u) '' W) := by
  refine ⟨(V ∩ Metric.ball v 4) \ {v}, fun u hu => hu.1.1, ?_, ?_, ?_⟩
  · intro hcon
    exact hcon.2 rfl
  · exact (p2g_KIUMVTC v 4 V hV).subset Set.diff_subset
  · have hidx : {u : V3 | u ∈ V ∧ u ∈ Metric.ball v 4 ∧ u ≠ v} =
        (V ∩ Metric.ball v 4) \ {v} := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_diff, Set.mem_singleton_iff]
      tauto
    have hIB := p2g_VORONOI_INTER_BIS_LE V v hV hs hv
    rwa [hidx] at hIB

/-- `bisLe u v` is a polyhedron (a closed halfspace, or `univ` when `u = v`). -/
private theorem p2g_polyhedron_bisLe (u v : V3) : polyhedron (bisLe u v) := by
  by_cases huv : u = v
  · rw [huv]
    have huniv : bisLe v v = (Set.univ : Set V3) := by
      ext y
      simp [bisLe]
    rw [huniv]
    exact POLYHEDRON_UNIV
  · rw [p2g_BIS_LE_EQ_HALFSPACE]
    have hdadd : ∀ (a b z : V3), (a + b) ⬝ᵥ z = a ⬝ᵥ z + b ⬝ᵥ z := by
      intro a b z
      rw [← inner_eq_dot (a + b) z, inner_add_left, inner_eq_dot a z, inner_eq_dot b z]
    have hset : {x : V3 | 2 * ((v - u) ⬝ᵥ x) ≤ v ⬝ᵥ v - u ⬝ᵥ u} =
        {x : V3 | (v - u + (v - u)) ⬝ᵥ x ≤ v ⬝ᵥ v - u ⬝ᵥ u} := by
      ext x
      simp only [Set.mem_setOf_eq]
      rw [hdadd]
      constructor
      · intro h
        linarith
      · intro h
        linarith
    rw [hset]
    refine POLYHEDRON_HALFSPACE_LE ?_ (v ⬝ᵥ v - u ⬝ᵥ u)
    intro h0
    have h2 : (2:ℝ) • (v - u) = 0 := by rw [two_smul]; exact h0
    exact huv (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left (by norm_num))).symm

/-- pack3.hl:916 `VORONOI_POLYHEDRON`. -/
private theorem p2g_VORONOI_POLYHEDRON (V : Set V3) (v : V3) (hV : Packing V) (hs : saturated V)
    (hv : v ∈ V) : polyhedron (voronoiClosed V v) := by
  obtain ⟨W, hWV, hvW, hWfin, hWeq⟩ :=
    p2g_VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE V v hV hs hv
  rw [hWeq]
  refine POLYHEDRON_INTERS (hWfin.image fun u : V3 => bisLe v u) ?_
  rintro T ⟨u, hu, rfl⟩
  exact p2g_polyhedron_bisLe v u

/-- pack3.hl:2148 `INTER_AFFINE_HULL`. -/
private theorem p2g_INTER_AFFINE_HULL (s : Set V3) :
    s = ((affineSpan ℝ s : Set V3) ∩ s) := by
  exact (Set.inter_eq_self_of_subset_right (subset_affineSpan ℝ s)).symm

/-- pack3.hl:2211/2235 `MINIMAL_INTERS_EXISTS`/`MINIMAL_INTER_INTERS_EXISTS`
common core (`p5_minimal_inters_aux`). -/
private theorem p2g_minimal_inters_aux {α : Type*} (s t : Set α) (f : Set (Set α))
    (hf : f.Finite) (hs : s = t ∩ ⋂₀ f) :
    ∃ g ⊆ f, s = t ∩ ⋂₀ g ∧ ∀ g' ⊂ g, s ⊂ t ∩ ⋂₀ g' := by
  classical
  set A : Set (Set (Set α)) := {g : Set (Set α) | g ⊆ f ∧ s = t ∩ ⋂₀ g} with hAdef
  have hAfin : A.Finite := hf.powerset.subset (fun g hg => hg.1)
  have hAne : A.Nonempty := ⟨f, le_refl _, hs⟩
  obtain ⟨g, hgA, hmin⟩ := Set.exists_min_image A (fun g => Nat.card ↥g) hAfin hAne
  refine ⟨g, hgA.1, hgA.2, ?_⟩
  intro g' hg'
  have hsub : s ⊆ t ∩ ⋂₀ g' := by
    rw [hgA.2]
    rintro x ⟨hx1, hx2⟩
    exact ⟨hx1, fun T hT => hx2 T (hg'.1 hT)⟩
  refine Set.ssubset_iff_subset_ne.2 ⟨hsub, ?_⟩
  intro heq
  have hg'A : g' ∈ A := ⟨hg'.1.trans hgA.1, heq⟩
  have hgfin : g.Finite := hf.subset hgA.1
  have hlt : Nat.card ↥g' < Nat.card ↥g := hgfin.card_lt_card hg'
  exact absurd (hmin g' hg'A) (not_le.2 hlt)

/-- pack3.hl:2235 `MINIMAL_INTER_INTERS_EXISTS`. -/
private theorem p2g_MINIMAL_INTER_INTERS_EXISTS {α : Type*} (s t : Set α) (f : Set (Set α))
    (hf : f.Finite) (hs : s = t ∩ ⋂₀ f) :
    ∃ g ⊆ f, s = t ∩ ⋂₀ g ∧ ∀ g' ⊂ g, s ⊂ t ∩ ⋂₀ g' :=
  p2g_minimal_inters_aux s t f hf hs

/-- pack3.hl:2068 `LIST_SUBSET`. -/
private theorem p2g_LIST_SUBSET (V : Set V3) (ul : List V3) (h : V3) (t : List V3)
    (hsub : setOfList ul ⊆ V) (hcons : ul = h :: t) : h ∈ V ∧ setOfList t ⊆ V := by
  refine ⟨hsub ?_, fun u hu => hsub ?_⟩
  · rw [hcons]
    simp only [setOfList, List.mem_cons]
    exact Or.inl rfl
  · rw [hcons]
    simp only [setOfList, List.mem_cons]
    exact Or.inr hu

/-- pack3.hl:2080 `VORONOI_LIST_BIS_LE`. -/
private theorem p2g_VORONOI_LIST_BIS_LE (V : Set V3) (ul : List V3) (h : V3) (t : List V3)
    (hsub : setOfList ul ⊆ V) (hcons : ul = h :: t) :
    voronoiList V ul = voronoiClosed V h ∩ ⋂₀ ((fun u : V3 => bisLe u h) '' setOfList t) := by
  subst hcons
  have hVh : h ∈ V := hsub (by simp [setOfList])
  ext x
  constructor
  · intro hx
    have h1 : x ∈ voronoiClosed V h :=
      hx (voronoiClosed V h) ⟨h, by simp [setOfList], rfl⟩
    have h2 : ∀ u ∈ setOfList t, dist x u ≤ dist x h := fun u hu =>
      hx (voronoiClosed V u) ⟨u, by
        simp only [setOfList, List.mem_cons]
        exact Or.inr hu, rfl⟩ h hVh
    exact ⟨h1, Set.mem_sInter.2 fun T hT => by
      obtain ⟨u, hu, rfl⟩ := hT
      exact h2 u hu⟩
  · rintro ⟨hcell, hu⟩
    have hu' : ∀ u ∈ setOfList t, x ∈ bisLe u h := fun u hmem =>
      Set.mem_sInter.1 hu (bisLe u h) ⟨u, hmem, rfl⟩
    intro T hT
    obtain ⟨v, hv, rfl⟩ := hT
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hcell
    · intro w hw
      have hv2 : dist x v ≤ dist x h := hu' v hv
      have hc : dist x h ≤ dist x w := hcell w hw
      exact le_trans hv2 hc

/-- HOL `VORONOI_LIST_CANONICAL` (`pack3.hl:2260`). -/
private theorem p2g_VORONOI_LIST_CANONICAL (V : Set V3) (ul : List V3) (h : V3) (t : List V3)
    (hV : Packing V) (hs : saturated V) (hsub : setOfList ul ⊆ V) (hcons : ul = h :: t) :
    ∃ K : Set (Set V3), K.Finite ∧
      voronoiList V ul = ((affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K) ∧
      (∀ a ∈ K, ∃ v ∈ V, v ≠ h ∧ (a = bisLe v h ∨ a = bisLe h v)) ∧
      (∀ K' ⊂ K, voronoiList V ul ⊂ ((affineSpan ℝ (voronoiList V ul : Set V3) : Set V3) ∩ ⋂₀ K')) := by
  subst hcons
  obtain ⟨hVh, hsubt⟩ := p2g_LIST_SUBSET V (h :: t) h t hsub rfl
  obtain ⟨W, hWV, hvW, hWfin, hWeq⟩ :=
    p2g_VORONOI_CLOSED_EQ_FINITE_INTERS_BIS_LE V h hV hs hVh
  have huniv : ∀ z : V3, bisLe z z = (Set.univ : Set V3) := fun z => by ext y; simp [bisLe]
  set K₀ : Set (Set V3) := (fun u : V3 => bisLe h u) '' W ∪ (fun u : V3 => bisLe u h) '' setOfList t
    with hK₀def
  have hK₀fin : K₀.Finite := (hWfin.image _).union ((List.finite_toSet t).image _)
  have heq₀ : voronoiList V (h :: t) = ⋂₀ K₀ := by
    rw [p2g_VORONOI_LIST_BIS_LE V (h :: t) h t hsub rfl, hWeq, ← p2g_INTERS_INTER_INTERS]
  have hmem₀ : ∀ a ∈ K₀ \ {(Set.univ : Set V3)},
      ∃ v ∈ V, v ≠ h ∧ (a = bisLe v h ∨ a = bisLe h v) := by
    intro a ha
    obtain ⟨haK, haU⟩ := ha
    rcases haK with hmem | hmem
    · obtain ⟨u, huW, rfl⟩ := hmem
      refine ⟨u, hWV huW, ?_, Or.inr rfl⟩
      intro h0
      apply haU
      show bisLe h u ∈ {(Set.univ : Set V3)}
      rw [h0, huniv h]
      exact rfl
    · obtain ⟨u, hu, rfl⟩ := hmem
      refine ⟨u, hsubt hu, ?_, Or.inl rfl⟩
      intro h0
      apply haU
      show bisLe u h ∈ {(Set.univ : Set V3)}
      rw [h0, huniv h]
      exact rfl
  have heqK : voronoiList V (h :: t) =
      ((affineSpan ℝ (voronoiList V (h :: t)) : Set V3) ∩ ⋂₀ (K₀ \ {(Set.univ : Set V3)})) := by
    have hstep : ⋂₀ (K₀ \ {(Set.univ : Set V3)}) = ⋂₀ K₀ := (p2g_INTERS_UNIV K₀).symm
    rw [hstep, ← heq₀]
    exact p2g_INTER_AFFINE_HULL _
  have hKfin : (K₀ \ {(Set.univ : Set V3)}).Finite := hK₀fin.subset Set.diff_subset
  obtain ⟨g, hg₀, hgeq, hgmin⟩ := p2g_MINIMAL_INTER_INTERS_EXISTS
    (voronoiList V (h :: t)) ((affineSpan ℝ (voronoiList V (h :: t)) : Set V3))
    (K₀ \ {(Set.univ : Set V3)}) hKfin heqK
  refine ⟨g, hKfin.subset hg₀, hgeq, ?_, hgmin⟩
  intro a ha
  exact hmem₀ a (hg₀ ha)

/-- Rogers.hl:172 `VORONOI_BARV_CANONICAL`.Self-contained copy. -/
private theorem p2g_VORONOI_BARV_CANONICAL (V : Set V3) (k : ℕ) (ul : List V3)
    (hP : Packing V) (hs : saturated V) (hk : barV V k ul) :
    ∃ K : Set (Set V3), K.Finite ∧
      voronoiList V ul = (affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K ∧
      (∀ a ∈ K, ∃ v ∈ V, v ≠ hdV ul ∧ (a = bisLe v (hdV ul) ∨ a = bisLe (hdV ul) v)) ∧
      ∀ K' ⊂ K, voronoiList V ul ⊂
        (affineSpan ℝ (voronoiList V ul) : Set V3) ∩ ⋂₀ K' := by
  obtain ⟨h, t, hcons, -⟩ := p2g_BARV_CONS V k ul hk
  have hhdev : hdV (h :: t) = h := rfl
  rw [hcons, hhdev]
  exact p2g_VORONOI_LIST_CANONICAL V (h :: t) h t hP hs
    (by rw [← hcons]; exact p2g_BARV_SUBSET V k ul hk) rfl

/-- Prefix characterization of `initialSublist`. -/
private theorem p2g_initial_sublist_prefix {w u z : List V3}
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

/-- HOL `REAL_LINE_BOUNDED` (`Rogers.hl:192`). -/
private theorem p2g_REAL_LINE_BOUNDED (a b : ℝ) (h : ∀ t : ℝ, t * a ≤ b) : a = 0 := by
  by_contra hne
  have h1 : (b + 1) / a * a = b + 1 := by field_simp
  linarith [h ((b + 1) / a), h1]

/-- HOL `HALFSPACE_EQ` (`Rogers.hl:212`): equality criterion for linear halfspaces. -/
private theorem p2g_HALFSPACE_EQ (a : V3) (b : ℝ) (c : V3) (d : ℝ) :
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
        have h := p2g_REAL_LINE_BOUNDED ((a ⬝ᵥ a) * (c ⬝ᵥ c) - (a ⬝ᵥ c) * (a ⬝ᵥ c))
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

/-- HOL `HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS` (`Rogers.hl:397`). -/
private theorem p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a v w : V3) (b : ℝ) (ha : a ≠ 0)
    (h : {x : V3 | a ⬝ᵥ x ≤ b} = bisLe v w) :
    {x : V3 | a ⬝ᵥ x = b} = bis v w := by
  have e0 : ∀ y : V3, ((2 : ℝ) • (w - v)) ⬝ᵥ y = 2 * ((w - v) ⬝ᵥ y) :=
    fun y => smul_dotProduct 2 ((w - v : V3) : Fin 3 → ℝ) (y : Fin 3 → ℝ)
  have h2 : {x : V3 | a ⬝ᵥ x ≤ b} =
    {y : V3 | ((2 : ℝ) • (w - v)) ⬝ᵥ y ≤ w ⬝ᵥ w - v ⬝ᵥ v} := by
    rw [h, p2g_BIS_LE_EQ_HALFSPACE]
    ext y
    simp only [Set.mem_setOf_eq, e0]
  rcases (p2g_HALFSPACE_EQ a b ((2 : ℝ) • (w - v)) (w ⬝ᵥ w - v ⬝ᵥ v)).1 h2 with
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
    rw [p2g_BIS_EQ_HYPERPLANE v w]
    ext y
    simp only [Set.mem_setOf_eq, e1, ← e2]
    constructor
    · intro hh
      rw [hh]
    · intro hh
      exact mul_left_cancel₀ (ne_of_gt ht3) hh
  · exact absurd hcase.1 ha

/-- HOL `FACET_OF_POLYHEDRON_EXPLICIT_BIS` (`Rogers.hl:417`). -/
private theorem p2g_FACET_OF_POLYHEDRON_EXPLICIT_BIS (V : Set V3) (K : Set (Set V3)) (s : Set V3)
    (u : V3) (h1 : K.Finite) (h2 : s = (affineSpan ℝ s : Set V3) ∩ ⋂₀ K)
    (h3 : ∀ a ∈ K, ∃ v ∈ V, v ≠ u ∧ (a = bisLe v u ∨ a = bisLe u v))
    (h4 : ∀ K' ⊂ K, s ⊂ (affineSpan ℝ s : Set V3) ∩ ⋂₀ K') :
    ∀ c : Set V3, FacetOf c s ↔
      ∃ v ∈ V, (bisLe v u ∈ K ∨ bisLe u v ∈ K) ∧ c = s ∩ bis u v := by
  classical
  intro c
  -- every bisector constraint is a nonzero linear halfspace (Rogers.hl:417)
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
          · rw [heq, p2g_BIS_LE_EQ_HALFSPACE]
            ext x
            simp only [Set.mem_setOf_eq, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]
        · refine ⟨(2 : ℝ) • (v - u), v ⬝ᵥ v - u ⬝ᵥ u, ?_⟩
          intro _
          refine ⟨?_, ?_⟩
          · intro hcon
            exact hvu (sub_eq_zero.mp
              ((smul_eq_zero.mp hcon).resolve_left (by norm_num)))
          · rw [heq, p2g_BIS_LE_EQ_HALFSPACE]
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
    · have hplane := p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a h) v u (b h)
        (hab h hK).1 ((hab h hK).2.symm.trans heq)
      exact ⟨v, hvV, Or.inl (by rw [← heq]; exact hK), by rw [hplane, p2g_BIS_SYM]⟩
    · have hplane := p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a h) u v (b h)
        (hab h hK).1 ((hab h hK).2.symm.trans heq)
      exact ⟨v, hvV, Or.inr (by rw [← heq]; exact hK), by rw [hplane]⟩
  · rintro ⟨v, hvV, hKmem, rfl⟩
    rcases hKmem with hKmem | hKmem
    · have hplane := p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a (bisLe v u))
        v u (b (bisLe v u)) (hab _ hKmem).1 (hab _ hKmem).2.symm
      exact ⟨bisLe v u, hKmem, by rw [hplane, p2g_BIS_SYM]⟩
    · have hplane := p2g_HALFSPACE_EQ_BIS_LE_IMP_HYPERPLANE_EQ_BIS (a (bisLe u v))
        u v (b (bisLe u v)) (hab _ hKmem).1 (hab _ hKmem).2.symm
      exact ⟨bisLe u v, hKmem, by rw [hplane]⟩

/-- Rogers.hl:523 `IDBEZAL`.Self-contained copy. -/
theorem p2g_IDBEZAL (V : Set V3) (ul : List V3) (k : ℕ) (F : Set V3)
    (hs : saturated V) (hP : Packing V) (hbar : barV V k ul) (h3 : k < 3) :
    FacetOf F (voronoiList V ul) ↔
      ∃ vl : List V3, F = voronoiList V vl ∧ barV V (k + 1) vl ∧
        truncateSimplex k vl = ul := by
  constructor
  · intro hF
    obtain ⟨h, t, hcons, hhd⟩ := p2g_BARV_CONS V k ul hbar
    have hcons' : ul = hdV ul :: t := hcons.trans (by rw [← hhd])
    have hsub : setOfList ul ⊆ V := p2g_BARV_SUBSET V k ul hbar
    obtain ⟨K, hKfin, hKeq, hKprop, hKmin⟩ := p2g_VORONOI_BARV_CANONICAL V k ul hP hs hbar
    obtain ⟨v, hvV, hKin, hFv⟩ :=
      (p2g_FACET_OF_POLYHEDRON_EXPLICIT_BIS V K (voronoiList V ul) (hdV ul) hKfin hKeq
        hKprop hKmin F).mp hF
    have hts : truncateSimplex k (ul ++ [v]) = ul :=
      ((p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul (ul ++ [v])).2
        ⟨p2g_INITIAL_SUBLIST_APPEND ul [v], hbar.1⟩).1
    have hFext : voronoiList V (ul ++ [v]) = F := by
      rw [← p2g_VORONOI_LIST_INTER_BIS V ul v (hdV ul) t hsub hvV hcons', hFv]
    have hbarext : barV V (k + 1) (ul ++ [v]) := by
      refine ⟨by rw [List.length_append, List.length_singleton, hbar.1], ?_⟩
      rintro w ⟨hwinit, hwpos⟩
      by_cases hlen : w.length ≤ k + 1
      · have hwinit' : initialSublist w ul :=
          p2g_initial_sublist_prefix hwinit (p2g_INITIAL_SUBLIST_APPEND ul [v])
            (by rw [hbar.1]; exact hlen)
        exact hbar.2 w ⟨hwinit', hwpos⟩
      · have hlenEq : w.length = (ul ++ [v]).length := by
          have hwle := p2g_INITIAL_SUBLIST_LENGTH_LE hwinit
          rw [List.length_append, List.length_singleton, hbar.1] at hwle ⊢
          omega
        have hwEq : w = ul ++ [v] :=
          p2g_INITIAL_SUBLIST_UNIQUE hwinit (p2g_INITIAL_SUBLIST_REFL (ul ++ [v])) hlenEq rfl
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
          rw [p2g_AFF_DIM_VORONOI_LIST V ul k hbar] at h1
          omega
    exact ⟨ul ++ [v], hFext.symm, hbarext, hts⟩
  · rintro ⟨vl, hFvl, hbarvl, hts⟩
    obtain ⟨hinit, hlenul⟩ := (p2g_TRUNCATE_SIMPLEX_INITIAL_SUBLIST k ul vl).1 ⟨hts, by
      have := hbarvl.1
      omega⟩
    rw [hFvl]
    refine ⟨p2g_KHEJKCI_GEN V k (k + 1) ul vl hs hP hbar hbarvl hinit, ?_, ?_⟩
    · exact p2g_BARV_IMP_VORONOI_LIST_NOT_EMPTY V vl (k + 1) hbarvl
    · rw [p2g_AFF_DIM_VORONOI_LIST V vl (k + 1) hbarvl, p2g_AFF_DIM_VORONOI_LIST V ul k hbar]
      omega

/-- pack3.hl:2297 `POLYHEDRON_VORONOI_LIST`. -/
theorem p2g_POLYHEDRON_VORONOI_LIST (V : Set V3) (ul : List V3) (hV : Packing V)
    (hs : saturated V) (hsub : setOfList ul ⊆ V) : polyhedron (voronoiList V ul) := by
  rcases ul with _ | ⟨h, t⟩
  · have h0 : voronoiList V [] = (Set.univ : Set V3) := by
      rw [voronoiList, voronoiSet]
      have h1 : setOfList ([] : List V3) = (∅ : Set V3) := by ext x; simp [setOfList]
      rw [h1]
      simp
    rw [h0]
    exact POLYHEDRON_UNIV
  · obtain ⟨hVh, hsubt⟩ := p2g_LIST_SUBSET V (h :: t) h t hsub rfl
    rw [p2g_VORONOI_LIST_BIS_LE V (h :: t) h t hsub rfl]
    refine POLYHEDRON_INTER (p2g_VORONOI_POLYHEDRON V h hV hs hVh) ?_
    refine POLYHEDRON_INTERS ((List.finite_toSet t).image fun u : V3 => bisLe u h) ?_
    rintro T ⟨u, hu, rfl⟩
    exact p2g_polyhedron_bisLe u h

end Kepler.Text
