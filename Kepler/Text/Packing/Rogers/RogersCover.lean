module

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion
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
public import Kepler.Text.Packing.Rogers.VoronoiFacets

@[expose] public section

/-!
# Rogers Simplices: `ODIGPXU`, `DUUNHOR`, and Circumcenter `OAPVION1..3` (`Rogers.hl`, Part 1B)

Port of Flyspeck `packing/Rogers.hl` (lines 1256–4046):
* Voronoi cell uniqueness, closest-point properties, and `ODIGPXU`
  (`VORONOI_CLOSED_EQ_LEMMA`, `OMEGA_LIST_N_EQ`, `ODIGPXU`, `OMEGA_LIST_N_IN_FACET`).
* Full affine dimension of Rogers simplices and coplanar intersection (`ROGERS_AFF_DIM_FULL`,
  `AFF_DIM_FINITE_UNION_LE`, `DUUNHOR`).
* Affine/linear independence, unique linear-system solutions, and circumcenter
  characterization (`UNIQUE_SOLUTION_AFFINE_INDEPENDENT`, `OAPVION1`, `OAPVION2`,
  `OAPVION3`, `CIRCUMCENTER_1`, `CIRCUMCENTER_TRANSLATION`, `RADV_TRANSLATION`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical EuclideanGeometry

/-! ## Rogers.hl:1256-1681 — Voronoi cells, ODIGPXU, omega/truncate kit -/

/-- Rogers.hl:1256 `VORONOI_CLOSED_EQ_LEMMA`. -/
theorem VORONOI_CLOSED_EQ_LEMMA (V : Set V3) (u v : V3) (hP : Packing V) (hu : u ∈ V)
    (hv : v ∈ V) (h : voronoiClosed V u = voronoiClosed V v) : u = v := by
  have h1 := (CENTER_IN_VORONOI_CELL V u).1
  rw [h] at h1
  have h3 := h1 u hu
  have h4 : dist u v ≤ 0 := by simpa using h3
  exact dist_le_zero.mp h4

/-- Auxiliary: `closest_point K x = x` when `x IN K`
(closest_point is a selection; used for `OMEGA_LIST_N_EQ`). -/
theorem CLOSEST_POINT_MEM (K : Set V3) (x : V3) (hx : x ∈ K) : closestPoint K x = x := by
  have h := Classical.epsilon_spec
    (p := fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z)
    ⟨x, hx, by intro z _; rw [dist_self x]; exact dist_nonneg⟩
  have h2 : dist x (closestPoint K x) ≤ 0 :=
    (h.2 x hx).trans (by rw [dist_self x])
  exact (dist_le_zero.mp h2).symm

/-- Rogers.hl:1342 `OMEGA_LIST_N_EQ`. -/
theorem OMEGA_LIST_N_EQ (V : Set V3) (ul : List V3) (i : ℕ)
    (h : omegaListN V ul i ∈ voronoiList V (truncateSimplex (i + 1) ul)) :
    omegaListN V ul (i + 1) = omegaListN V ul i := by
  show closestPoint (voronoiList V (truncateSimplex (i + 1) ul))
    (omegaListN V ul i) = omegaListN V ul i
  exact CLOSEST_POINT_MEM _ _ h

/-- Rogers.hl:1267 `ODIGPXU_lemma`. (The `polyhedron` hypothesis is not
needed: the equality of the two rays from `p0` through the facet points
`p`, `q` forces `q` onto the open segment `p0`–`p` unless `s ≤ t`, and the
face condition of `f'` then pulls `p0` into `f'`.) -/
theorem ODIGPXU_lemma (P f f' : Set V3) (p0 p q : V3) (t s : ℝ) (hP : polyhedron P)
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
theorem ODIGPXU (P f f' : Set V3) (p0 p q : V3) (t s : ℝ) (hP : polyhedron P)
    (hp0 : p0 ∈ P) (hf : p0 ∉ f ∪ f') (h1 : FacetOf f P) (h2 : FacetOf f' P)
    (hp : p ∈ f) (hq : q ∈ f') (ht : 0 < t) (hs : 0 < s)
    (heq : (1 - t) • p0 + t • p = (1 - s) • p0 + s • q) : s = t :=
  le_antisymm (ODIGPXU_lemma P f f' p0 p q t s hP hp0 hf h1 h2 hp hq ht hs heq)
    (ODIGPXU_lemma P f' f p0 q p s t hP hp0 (by rw [Set.union_comm]; exact hf) h2 h1
      hq hp hs ht heq.symm)

/-- Rogers.hl:1462 `VORONOI_SET_SUBSET`. -/
theorem VORONOI_SET_SUBSET (V : Set V3) (s t : Set V3) (h : s ⊆ t) :
    voronoiSet V t ⊆ voronoiSet V s := by
  intro x hx
  simp only [voronoiSet, Set.mem_sInter] at hx ⊢
  intro A hA
  obtain ⟨v, hv, rfl⟩ := hA
  exact hx _ ⟨v, h hv, rfl⟩

private theorem initialSublist_truncate_truncate (ul : List V3) {i j : ℕ} (hij : i ≤ j)
    (hj : j + 1 ≤ ul.length) :
    initialSublist (truncateSimplex i ul) (truncateSimplex j ul) := by
  rw [← TRUNCATE_TRUNCATE_SIMPLEX ul i j hij hj]
  exact ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST i (truncateSimplex i (truncateSimplex j ul))
    (truncateSimplex j ul)).mp ⟨rfl, by
      rw [LENGTH_TRUNCATE_SIMPLEX j ul hj]; omega⟩).1

private theorem voronoiList_initialSublist_mono (V : Set V3) (t u : List V3)
    (h : initialSublist t u) : voronoiList V u ⊆ voronoiList V t :=
  VORONOI_SET_SUBSET V (setOfList t) (setOfList u) (SET_OF_LIST_INITIAL_SUBLIST_SUBSET h)

/-- Rogers.hl:1360 `OMEGA_LIST_N_IN_FACET`. -/
theorem OMEGA_LIST_N_IN_FACET (V : Set V3) (ul : List V3) (k i : ℕ) (hP : Packing V)
    (hs : saturated V) (hbar : barV V k ul) (hik : i < k) :
    ∃ F : Set V3, FacetOf F (voronoiList V (truncateSimplex i ul)) ∧
      voronoiList V (truncateSimplex (i + 1) ul) = F ∧
      ∀ j, i < j → j ≤ k → omegaListN V ul j ∈ F := by
  have hkle : k ≤ 3 := BARV_IMP_K_LE_3 V ul k hbar
  have hilt : i < 3 := by omega
  have hbi : barV V i (truncateSimplex i ul) :=
    TRUNCATE_SIMPLEX_BARV V i k ul hbar (by omega)
  refine ⟨voronoiList V (truncateSimplex (i + 1) ul), ?_, rfl, ?_⟩
  · rw [IDBEZAL V (truncateSimplex i ul) i
      (voronoiList V (truncateSimplex (i + 1) ul)) hs hP hbi hilt]
    refine ⟨truncateSimplex (i + 1) ul, rfl,
      TRUNCATE_SIMPLEX_BARV V (i + 1) k ul hbar (by omega), ?_⟩
    exact TRUNCATE_TRUNCATE_SIMPLEX ul i (i + 1) (by omega)
      (by have := hbar.1; omega)
  · intro j hj hjk
    exact voronoiList_initialSublist_mono V (truncateSimplex (i + 1) ul)
      (truncateSimplex j ul)
      (initialSublist_truncate_truncate ul (by omega) (by have := hbar.1; omega))
      (OMEGA_LIST_N_IN_VORONOI_LIST V ul k j hbar hjk)

/-- Rogers.hl:1433 `OMEGA_LIST_N_IN_VORONOI_LIST_GEN`. -/
theorem OMEGA_LIST_N_IN_VORONOI_LIST_GEN (V : Set V3) (ul : List V3) (k i j : ℕ)
    (hP : Packing V) (hs : saturated V) (hbar : barV V k ul) (hij : i ≤ j) (hjk : j ≤ k) :
    omegaListN V ul j ∈ voronoiList V (truncateSimplex i ul) :=
  voronoiList_initialSublist_mono V (truncateSimplex i ul) (truncateSimplex j ul)
    (initialSublist_truncate_truncate ul hij (by have := hbar.1; omega))
    (OMEGA_LIST_N_IN_VORONOI_LIST V ul k j hbar hjk)

/-- Rogers.hl:1468 `TRUNCATE_SIMPLEX_SUBSET`. (HOL states this over generic
`(A)list`; the local truncate kit is `List V3`-typed.) -/
theorem TRUNCATE_SIMPLEX_SUBSET (ul : List V3) (i j : ℕ) (hji : j ≤ i)
    (hi : i + 1 ≤ ul.length) :
    setOfList (truncateSimplex j ul) ⊆ setOfList (truncateSimplex i ul) := by
  rw [← TRUNCATE_TRUNCATE_SIMPLEX ul j i hji hi]
  exact SET_OF_LIST_INITIAL_SUBLIST_SUBSET
    (((TRUNCATE_SIMPLEX_INITIAL_SUBLIST j (truncateSimplex j (truncateSimplex i ul))
      (truncateSimplex i ul)).mp ⟨rfl, by
        rw [LENGTH_TRUNCATE_SIMPLEX i ul hi]; omega⟩).1)

/-- Rogers.hl:1484 `OMEGA_LIST_N_EQ_GEN`. -/
theorem OMEGA_LIST_N_EQ_GEN (V : Set V3) (ul : List V3) (k i j : ℕ) (hP : Packing V)
    (hs : saturated V) (hbar : barV V k ul) (hij : i < j) (hjk : j ≤ k)
    (hmem : omegaListN V ul i ∈ voronoiList V (truncateSimplex j ul)) :
    omegaListN V ul (i + 1) = omegaListN V ul i := by
  refine OMEGA_LIST_N_EQ V ul i ?_
  exact voronoiList_initialSublist_mono V (truncateSimplex (i + 1) ul)
    (truncateSimplex j ul)
    (initialSublist_truncate_truncate ul (by omega) (by have := hbar.1; omega)) hmem

/-- Rogers.hl:1551 `SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET`. (V3-typed kit.) -/
theorem SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET (ul : List V3) (k : ℕ)
    (h : k + 1 ≤ ul.length) : setOfList (truncateSimplex k ul) ⊆ setOfList ul :=
  SET_OF_LIST_INITIAL_SUBLIST_SUBSET
    ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST k (truncateSimplex k ul) ul).mp ⟨rfl, h⟩).1

/-- Rogers.hl:1641 `VORONOI_LIST_AFF_DIM`. -/
theorem VORONOI_LIST_AFF_DIM (V : Set V3) (ul : List V3) (k i : ℕ) (hbar : barV V k ul)
    (hi : i ≤ k) : affDim (voronoiList V (truncateSimplex i ul)) = 3 - i :=
  AFF_DIM_VORONOI_LIST V (truncateSimplex i ul) i
    (TRUNCATE_SIMPLEX_BARV V i k ul hbar hi)

/-- Rogers.hl:1499 `CARD_LE_3`. -/
theorem CARD_LE_3 {α : Type*} (s : Set α) (h1 : s ≠ ∅) (h2 : s.Finite)
    (h3 : Nat.card s ≤ 3) : ∃ x y z : α, s = {x, y, z} := by
  classical
  haveI := h2.fintype
  have hF : (h2.toFinset : Set α) = s := h2.coe_toFinset
  have hmem : ∀ a : α, a ∈ h2.toFinset ↔ a ∈ s := fun a => by
    rw [show (a ∈ h2.toFinset) ↔ (a ∈ (h2.toFinset : Set α)) from Iff.rfl, hF]
  have hle : h2.toFinset.card ≤ 3 := by
    have hct : h2.toFinset.card = Nat.card s := by
      rw [h2.card_toFinset, Nat.card_eq_fintype_card]
    omega
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h1
  have hxF : x ∈ h2.toFinset := (hmem x).mpr hx
  have hins : h2.toFinset = insert x (h2.toFinset.erase x) :=
    (Finset.insert_erase hxF).symm
  have hG : h2.toFinset.erase x = ∅ ∨ (∃ y : α, h2.toFinset.erase x = {y}) ∨
      (∃ y z : α, h2.toFinset.erase x = {y, z} ∧ y ≠ z) := by
    have hgc := Finset.card_erase_of_mem hxF
    rcases Nat.lt_or_ge (h2.toFinset.erase x).card 1 with hc0 | hc1
    · have he : (h2.toFinset.erase x).card = 0 := by omega
      left
      exact Finset.card_eq_zero.mp he
    rcases Nat.lt_or_ge (h2.toFinset.erase x).card 2 with hc1' | hc2
    · right
      have he : (h2.toFinset.erase x).card = 1 := by omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp he
      exact Or.inl ⟨y, hy⟩
    · right
      have he : (h2.toFinset.erase x).card = 2 := by omega
      obtain ⟨y, z, hyz, hcard2⟩ := Finset.card_eq_two.mp he
      exact Or.inr ⟨y, z, hcard2, hyz⟩
  rcases hG with hG0 | ⟨y, hG2⟩ | ⟨y, z, hG2, -⟩
  · refine ⟨x, x, x, ?_⟩
    rw [← hF, hins, hG0]
    simp
  · refine ⟨x, y, y, ?_⟩
    rw [← hF, hins, hG2]
    simp
  · refine ⟨x, y, z, ?_⟩
    rw [← hF, hins, hG2]
    simp

/-! ## Rogers.hl:1521-1681 — dimension/coplanarity; Rogers.hl:1682 DUUNHOR;
Rogers.hl:3106-3851 — linear algebra and circumcenter kit -/

/-! ### Dimension and coplanarity support kit -/

-- membership transport along direction inclusion
private theorem p6b_affineSpan_subset {s t : Set V3} {p : V3} (hps : p ∈ s) (hpt : p ∈ t)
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
private theorem p6b_finrank_sup_le (M N : Submodule ℝ V3) :
    Module.finrank ℝ ↥(M ⊔ N) ≤ Module.finrank ℝ ↥M + Module.finrank ℝ ↥N := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq M N
  have h0 : (0 : ℕ) ≤ Module.finrank ℝ ↥(M ⊓ N) := Nat.zero_le _
  have h1 : (0 : ℕ) ≤ Module.finrank ℝ ↥(M ⊔ N) := Nat.zero_le _
  omega

/-- The core extraction: a submodule of finrank ≤ 2 is contained in the span of two vectors. -/
private theorem p6b_span_two_of_finrank {W : Submodule ℝ V3}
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
      simp only [Set.mem_image, Set.mem_range]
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

/-- Rogers.hl:1521 `AFF_DIM_LE_2_IMP_COPLANAR`. -/
theorem AFF_DIM_LE_2_IMP_COPLANAR (s : Set V3) (h : affDim s ≤ 2) : Coplanar s := by
  classical
  rcases Set.eq_empty_or_nonempty s with hs0 | hsne
  · subst hs0
    exact ⟨0, 0, 0, Set.empty_subset _⟩
  · obtain ⟨p0, hp0s⟩ := hsne
    have hsne : s ≠ ∅ := nonempty_iff_ne_empty.1 ⟨p0, hp0s⟩
    rw [affDim, if_neg hsne] at h
    obtain ⟨d, hd⟩ := p6b_span_two_of_finrank (Int.ofNat_le.mp h)
    refine ⟨p0, p0 + d 0, p0 + d 1, ?_⟩
    refine p6b_affineSpan_subset hp0s (by simp) ?_
    refine le_trans hd ?_
    rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp :
      p0 ∈ ({p0, p0 + d 0, p0 + d 1} : Set V3))]
    refine Submodule.span_mono ?_
    intro z hz
    obtain ⟨i, rfl⟩ := hz
    refine ⟨p0 + d i, ?_, by simp [vsub_eq_sub]⟩
    fin_cases i <;> simp

/-- Rogers.hl:1559 `ROGERS_AFF_DIM_FULL`. -/
theorem ROGERS_AFF_DIM_FULL (V : Set V3) (ul : List V3) (hbar : barV V 3 ul)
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

/-- Rogers.hl:1657 `AFF_DIM_FINITE_UNION_LE`. -/
theorem AFF_DIM_FINITE_UNION_LE (s t : Set V3) (hs : s.Finite) :
    affDim (s ∪ t) ≤ (Nat.card s : ℤ) + affDim t := by
  classical
  rcases Set.eq_empty_or_nonempty s with hse | hsne
  · rw [hse, Set.empty_union]
    have h0 : (0 : ℤ) ≤ (Nat.card (↑(∅ : Set V3)) : ℤ) := by
      have hz : Nat.card (↑(∅ : Set V3)) = 0 :=
        Nat.card_eq_zero.mpr (Or.inl (⟨IsEmpty.false⟩ : IsEmpty (↑(∅ : Set V3))))
      omega
    exact le_add_of_nonneg_left h0
  · obtain ⟨y0, hy0s⟩ := hsne
    have hsne : s ≠ ∅ := nonempty_iff_ne_empty.1 ⟨y0, hy0s⟩
    haveI := hs.fintype
    set S : Finset V3 := hs.toFinset.erase y0 with hS
    set A : Finset V3 := S.image (fun x : V3 => x -ᵥ y0) with hA
    have hy0S : y0 ∈ hs.toFinset := (hs.mem_toFinset).mpr hy0s
    have hcard : Nat.card s = hs.toFinset.card := by
      rw [Nat.card_eq_fintype_card, hs.card_toFinset]
    have hScard : S.card + 1 = Nat.card s := by
      rw [hS, hcard, Finset.card_erase_add_one hy0S]
    have hspanA : Submodule.span ℝ ((fun x : V3 => x -ᵥ y0) '' s) ≤
        Submodule.span ℝ (↑A : Set V3) := by
      rw [Submodule.span_le]
      rintro z ⟨x, hx, rfl⟩
      by_cases hxy : x = y0
      · subst hxy; simp
      · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x,
          (Finset.mem_erase.2 ⟨hxy, (hs.mem_toFinset).mpr hx⟩), rfl⟩))
    have hAfr : Module.finrank ℝ (Submodule.span ℝ (↑A : Set V3)) ≤ A.card :=
      finrank_span_finset_le_card A
    have hAcard : (A.card : ℤ) ≤ (Nat.card s : ℤ) - 1 := by
      have h2 : A.card ≤ S.card := Finset.card_image_le
      rw [hcard]
      have h3 : (S.card : ℤ) + 1 = ((hs.toFinset.card : ℕ) : ℤ) := by
        exact_mod_cast hScard.trans hcard
      linarith
    rcases Set.eq_empty_or_nonempty t with hte | htne
    · rw [hte, Set.union_empty, affDim_empty, affDim, if_neg hsne]
      have hvs : vectorSpan ℝ s = Submodule.span ℝ ((fun x : V3 => x -ᵥ y0) '' s) :=
        vectorSpan_eq_span_vsub_set_right ℝ hy0s
      rw [hvs]
      have hmono : Module.finrank ℝ (Submodule.span ℝ ((fun x : V3 => x -ᵥ y0) '' s)) ≤
          Module.finrank ℝ (Submodule.span ℝ (↑A : Set V3)) := Submodule.finrank_mono hspanA
      have h1 : (Module.finrank ℝ (Submodule.span ℝ ((fun x : V3 => x -ᵥ y0) '' s)) : ℤ)
          ≤ (Nat.card s : ℤ) - 1 := by
        have h3 := hmono
        have h4 := hAfr
        omega
      linarith
    · obtain ⟨x0, hx0⟩ := htne
      have htne : t ≠ ∅ := nonempty_iff_ne_empty.1 ⟨x0, hx0⟩
      set D : Set V3 := {(x0 -ᵥ y0 : V3)} with hD
      set BIG : Set V3 := (↑A : Set V3) ∪ ((vectorSpan ℝ t : Set V3) ∪ D) with hBIG
      have hAS : Submodule.span ℝ (↑A : Set V3) ≤ Submodule.span ℝ BIG := by
        refine Submodule.span_mono ?_
        intro z hz
        exact Set.mem_union_left _ hz
      have hTS : ∀ x ∈ vectorSpan ℝ t, (x : V3) ∈ Submodule.span ℝ BIG := by
        intro x hx
        refine Submodule.span_mono (fun w hw => Set.mem_union_right (↑A : Set V3)
          (Set.mem_union_left D hw)) (Submodule.subset_span (by exact hx))
      have hDS : Submodule.span ℝ D ≤ Submodule.span ℝ BIG := by
        refine Submodule.span_mono ?_
        intro z hz
        exact Set.mem_union_right (↑A : Set V3)
          (Set.mem_union_right (↑(vectorSpan ℝ t) : Set V3) hz)
      have hneg : ∀ {K : Submodule ℝ V3} {x : V3}, x ∈ K → -x ∈ K := fun hx => by
        simpa using Submodule.smul_mem _ (-1) hx
      have hkey : vectorSpan ℝ (s ∪ t) ≤ Submodule.span ℝ BIG := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro z ⟨p, hp, q, hq, rfl⟩
        simp only [Set.mem_union] at hp hq
        have hzero' : (0 : V3) ∈ (Submodule.span ℝ BIG : Submodule ℝ V3) :=
          Submodule.zero_mem _
        have hxy2' : (x0 -ᵥ y0 : V3) ∈ (D : Set V3) := by rw [hD]; simp
        have hAdiff : ∀ x ∈ s, (x -ᵥ y0 : V3) ∈ Submodule.span ℝ (↑A : Set V3) := by
          intro x hx
          by_cases hxy : x = y0
          · subst hxy; simp
          · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨x,
              (Finset.mem_erase.2 ⟨hxy, (hs.mem_toFinset).mpr hx⟩), rfl⟩))
        have hxy2 : (x0 -ᵥ y0 : V3) ∈ Submodule.span ℝ {(x0 -ᵥ y0 : V3)} :=
          Submodule.subset_span (by simp)
        rcases hp with hp | hp <;> rcases hq with hq | hq
        · show (p -ᵥ q : V3) ∈ Submodule.span ℝ BIG
          have heq : (p -ᵥ q : V3) = (p -ᵥ y0) - (q -ᵥ y0) := by
            simp only [vsub_eq_sub]
            abel
          rw [heq]
          exact Submodule.sub_mem _ (hAS (hAdiff p hp)) (hAS (hAdiff q hq))
        · show (p -ᵥ q : V3) ∈ Submodule.span ℝ BIG
          have h1 : (p -ᵥ y0 : V3) ∈ Submodule.span ℝ BIG := hAS (hAdiff p hp)
          have h2 : -(x0 -ᵥ y0 : V3) ∈ Submodule.span ℝ BIG :=
            hDS (hneg (Submodule.subset_span hxy2'))
          have h3 : -(q -ᵥ x0 : V3) ∈ Submodule.span ℝ BIG :=
            hTS _ (hneg (vsub_mem_vectorSpan ℝ hq hx0))
          have hdecomp : (p -ᵥ q : V3) = (p -ᵥ y0) + -(x0 -ᵥ y0) + -(q -ᵥ x0) := by
            simp only [vsub_eq_sub]
            abel
          rw [hdecomp]
          exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3
        · show (p -ᵥ q : V3) ∈ Submodule.span ℝ BIG
          have h1 : (p -ᵥ x0 : V3) ∈ Submodule.span ℝ BIG :=
            hTS _ (vsub_mem_vectorSpan ℝ hp hx0)
          have h2 : (x0 -ᵥ y0 : V3) ∈ Submodule.span ℝ BIG :=
            hDS (Submodule.subset_span hxy2')
          have h3 : -(q -ᵥ y0 : V3) ∈ Submodule.span ℝ BIG :=
            hAS (hneg (hAdiff q hq))
          have hdecomp : (p -ᵥ q : V3) = (p -ᵥ x0) + (x0 -ᵥ y0) + -(q -ᵥ y0) := by
            simp only [vsub_eq_sub]
            abel
          rw [hdecomp]
          exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3
        · show (p -ᵥ q : V3) ∈ Submodule.span ℝ BIG
          exact hTS _ (vsub_mem_vectorSpan ℝ hp hq)
      -- assemble the finrank bound
      have hunion : (s ∪ t).Nonempty := ⟨y0, Set.mem_union_left _ hy0s⟩
      have hsup2 : Module.finrank ℝ (Submodule.span ℝ BIG) ≤
          A.card + Module.finrank ℝ (vectorSpan ℝ t) + 1 := by
        have hA : Module.finrank ℝ (Submodule.span ℝ (↑A : Set V3)) ≤ A.card :=
          finrank_span_finset_le_card A
        have h1 : Module.finrank ℝ (Submodule.span ℝ D) ≤ 1 := by
          rw [hD]
          by_cases hv0 : (x0 -ᵥ y0 : V3) = 0
          · have hz : (ℝ ∙ (x0 -ᵥ y0 : V3)) = (⊥ : Submodule ℝ V3) := by
              have hz0 : (x0 -ᵥ y0 : V3) = 0 := hv0
              rw [hz0]
              exact Submodule.span_singleton_eq_bot.mpr rfl
            rw [hz]; simp
          · exact le_of_eq (finrank_span_singleton hv0)
        have hT : Module.finrank ℝ (Submodule.span ℝ (↑(vectorSpan ℝ t) : Set V3))
            = Module.finrank ℝ (vectorSpan ℝ t) := by
          rw [Submodule.span_eq (vectorSpan ℝ t)]
        rw [hBIG, Submodule.span_union, Submodule.span_union]
        have e1 := p6b_finrank_sup_le (Submodule.span ℝ (↑A : Set V3))
          (Submodule.span ℝ ((↑(vectorSpan ℝ t) : Set V3) ∪ D))
        rw [Submodule.span_union] at e1
        have e2 := p6b_finrank_sup_le (Submodule.span ℝ (↑(vectorSpan ℝ t) : Set V3))
          (Submodule.span ℝ D)
        omega
      have hstep : (affDim (s ∪ t) : ℤ) ≤ (A.card : ℤ) + affDim t + 1 := by
        rw [affDim, if_neg (nonempty_iff_ne_empty.1 hunion)]
        have hmono : Module.finrank ℝ (vectorSpan ℝ (s ∪ t)) ≤
            Module.finrank ℝ (Submodule.span ℝ BIG) := Submodule.finrank_mono hkey
        have h4 : Module.finrank ℝ (vectorSpan ℝ t) = affDim t := by
          rw [affDim, if_neg htne]
        omega
      linarith

/-- Rogers.hl:1682 `DUUNHOR`: distinct Rogers simplices meet in a coplanar
set. (The `packing`/`saturated` hypotheses are consumed by
`PackingAuto2.DUUNHOR_concl`; the r2 statement-fix added them there —
see docs/statement-fix-proposals.md item 13.) -/
theorem DUUNHOR (V : Set V3) (ul vl : List V3) (hP : Packing V) (hs : saturated V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl) (hne : rogers V ul ≠ rogers V vl) :
    Coplanar (rogers V ul ∩ rogers V vl) :=
  DUUNHOR_concl V ul vl hP hs hul hvl hne

/-- Rogers.hl:3106 `AFFINE_INDEPENDENT_IMP_INDEPENDENT`. -/
theorem AFFINE_INDEPENDENT_IMP_INDEPENDENT (S : Set V3) (hS : ¬affineDependent S) :
    ∀ x ∈ S, LinearIndependent ℝ (fun y : (S \ {x} : Set V3) => (y : V3) - x) := by
  intro x hx
  rw [affineDependent, not_not,
    affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) hx] at hS
  -- transport the index type: the image set is the family `y ↦ y - x` in range form
  have hcoee : ((fun v : ↥((fun p : V3 => (p -ᵥ x : V3)) '' (S \ {x})) => (v : V3)) ∘
      (Equiv.Set.image (fun z : V3 => z - x) (S \ {x})
        (fun z₁ z₂ h => by
          have h2 := congrArg (fun z : V3 => z + x) h
          simpa using h2))) =
      (fun y : (S \ {x} : Set V3) => ((y : V3) - x)) := by
    funext y
    rfl
  exact (linearIndependent_equiv'
    (Equiv.Set.image (fun z : V3 => z - x) (S \ {x})
      (fun z₁ z₂ h => by
        have h2 := congrArg (fun z : V3 => z + x) h
        simpa using h2)) hcoee).mpr hS

/-- Rogers.hl:3141 `ORTHOGONAL_TO_SPAN_EXISTS`. -/
theorem ORTHOGONAL_TO_SPAN_EXISTS (s t : Set V3)
    (h1 : s ⊆ (Submodule.span ℝ t : Set V3))
    (h2 : Module.finrank ℝ (Submodule.span ℝ s) <
      Module.finrank ℝ (Submodule.span ℝ t)) :
    ∃ v : V3, v ≠ 0 ∧ v ∈ Submodule.span ℝ t ∧ ∀ x ∈ s, x ⬝ᵥ v = 0 := by
  have hUW : (Submodule.span ℝ s : Submodule ℝ V3) ≤ Submodule.span ℝ t :=
    Submodule.span_le.2 h1
  have hfd : Module.finrank ℝ (Submodule.span ℝ s) +
      (Module.finrank ℝ (Submodule.span ℝ t) -
        Module.finrank ℝ (Submodule.span ℝ s)) =
      Module.finrank ℝ (Submodule.span ℝ t) := by omega
  have hKfr : Module.finrank ℝ ↥((Submodule.span ℝ s)ᗮ ⊓ Submodule.span ℝ t) =
      Module.finrank ℝ (Submodule.span ℝ t) -
        Module.finrank ℝ (Submodule.span ℝ s) :=
    Submodule.finrank_add_inf_finrank_orthogonal' hUW hfd
  have hKne : ((Submodule.span ℝ s)ᗮ ⊓ Submodule.span ℝ t : Submodule ℝ V3) ≠ ⊥ := by
    intro hcon
    rw [hcon] at hKfr
    have h0 : Module.finrank ℝ (Submodule.span ℝ t) -
        Module.finrank ℝ (Submodule.span ℝ s) = 0 := by
      rw [← hKfr]
      exact finrank_bot ℝ V3
    omega
  obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  refine ⟨v, hv0, hvK.2, ?_⟩
  intro x hx
  have hxU : x ∈ (Submodule.span ℝ s : Submodule ℝ V3) := Submodule.subset_span hx
  have horth := (Submodule.mem_orthogonal (Submodule.span ℝ s) v).1 hvK.1 x hxU
  exact (inner_eq_dot x v).symm.trans horth

/-- Rogers.hl:3286 `ORTHOGONAL_TO_ALL_IMP_ZERO`. -/
theorem ORTHOGONAL_TO_ALL_IMP_ZERO (v : V3) (s : Set V3)
    (h1 : v ∈ Submodule.span ℝ s) (h2 : ∀ x ∈ s, v ⬝ᵥ x = 0) : v = 0 := by
  have hss : (Submodule.span ℝ s) ≤ LinearMap.ker (innerSL ℝ v).toLinearMap := by
    rw [Submodule.span_le]
    rintro x hx
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply]
    rw [inner_eq_dot]
    exact h2 x hx
  have hself : inner ℝ v v = 0 := by
    have hk := hss h1
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at hk
    exact hk
  rw [inner_self_eq_zero] at hself
  exact hself

/-- Rogers.hl:3224 `INDEPENDENT_EXPLICIT_NUMSEG`. -/
theorem INDEPENDENT_EXPLICIT_NUMSEG (v : ℕ → V3) (f : ℕ → ℝ) (n : ℕ)
    (h1 : ∀ i j : ℕ, i ∈ Finset.Icc 1 n → j ∈ Finset.Icc 1 n → v i = v j → i = j)
    (h2 : LinearIndependent ℝ (fun i : (Finset.Icc (1 : ℕ) n : Finset ℕ) => v (i : ℕ)))
    (h3 : (∑ i ∈ Finset.Icc (1 : ℕ) n, f i • v (i : ℕ)) = 0) :
    ∀ i ∈ Finset.Icc (1 : ℕ) n, f i = 0 := by
  have key : ∀ j : (Finset.Icc (1 : ℕ) n : Finset ℕ), f (j : ℕ) = 0 :=
    (Fintype.linearIndependent_iff.mp h2
      (fun i : (Finset.Icc (1 : ℕ) n : Finset ℕ) => f (i : ℕ))
      (by
        have heq := Finset.sum_coe_sort (Finset.Icc (1 : ℕ) n)
          (fun i : ℕ => f i • v i)
        rw [heq]
        exact h3))
  intro i hi
  exact key ⟨i, hi⟩

/-- Rogers.hl:3325 `UNIQUE_SOLUTION_lemma`. -/
theorem UNIQUE_SOLUTION_lemma (S : Set V3) (b : V3 → ℝ)
    (hS : LinearIndependent ℝ (fun x : S => (x : V3))) :
    ∃! p : V3, p ∈ Submodule.span ℝ S ∧ ∀ x ∈ S, p ⬝ᵥ x = b x := by
  classical
  have hSfin : S.Finite := hS.setFinite
  haveI : Fintype ↥S := hSfin.fintype
  have hrange : Set.range (fun x : S => (x : V3)) = (↑S : Set V3) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  have hfrU : Module.finrank ℝ (Submodule.span ℝ (↑S : Set V3)) = Fintype.card ↥S := by
    have h := finrank_span_eq_card hS
    rwa [hrange] at h
  -- the pairing linear map `p ↦ (⟪p, x⟫)_{x ∈ S}`
  set g : (Submodule.span ℝ (↑S : Set V3)) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun p x => inner ℝ (p : V3) (x : V3)
      map_add' := by
        intro p q
        funext x
        simp [Submodule.coe_add, inner_add_left]
      map_smul' := by
        intro r p
        funext x
        simp [real_inner_smul_left] } with hg
  have hgApp : ∀ (p : Submodule.span ℝ (↑S : Set V3)) (x : S),
      g p x = inner ℝ (p : V3) (x : V3) := fun p x => rfl
  -- injectivity: a vector pairing trivially with all of S and lying in the span is 0
  have hkinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    simp only [LinearMap.mem_ker] at hp
    have hp0 : ∀ x ∈ S, inner ℝ (p : V3) (x : V3) = 0 := by
      intro x hx
      have h1 := congrFun hp ⟨x, hx⟩
      rw [hgApp] at h1
      simpa using h1
    have hsub : Submodule.span ℝ (↑S : Set V3) ≤
        LinearMap.ker (innerSL ℝ (p : V3)).toLinearMap := by
      rw [Submodule.span_le]
      rintro x hx
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply]
      exact hp0 x hx
    have hpp : inner ℝ (p : V3) (p : V3) = 0 := by
      have h1 := hsub p.2
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at h1
      exact h1
    rw [inner_self_eq_zero] at hpp
    exact Subtype.ext hpp
  -- equal finranks upgrade injectivity to surjectivity
  have hsurj : Function.Surjective g := by
    have hdim : Module.finrank ℝ (Submodule.span ℝ (↑S : Set V3)) =
        Module.finrank ℝ (S → ℝ) := by
      rw [Module.finrank_pi ℝ, hfrU]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hkinj
  obtain ⟨p, hp⟩ := hsurj (fun x : ↥S => b (x : V3))
  have hpPair : ∀ x ∈ S, (p : V3) ⬝ᵥ x = b x := by
    intro x hx
    have h1 := congrFun hp ⟨x, hx⟩
    rw [hgApp] at h1
    exact (inner_eq_dot (p : V3) x).symm.trans h1
  refine ⟨(p : V3), ⟨p.2, hpPair⟩, ?_⟩
  · rintro q ⟨hqU, hq⟩
    have hd : q - (p : V3) ∈ Submodule.span ℝ (↑S : Set V3) :=
      Submodule.sub_mem _ hqU p.2
    have hd0 : ∀ x ∈ S, inner ℝ (q - (p : V3)) (x : V3) = 0 := by
      intro x hx
      have h1 := hq x hx
      have h2 := hpPair x hx
      rw [inner_sub_left, inner_eq_dot, inner_eq_dot, h1, h2, sub_self]
    have hdker : Submodule.span ℝ (↑S : Set V3) ≤
        LinearMap.ker (innerSL ℝ (q - (p : V3))).toLinearMap := by
      rw [Submodule.span_le]
      rintro x hx
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply]
      exact hd0 x hx
    have hdd : inner ℝ (q - (p : V3)) (q - (p : V3)) = 0 := by
      have h1 := hdker hd
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at h1
      exact h1
    rw [inner_self_eq_zero] at hdd
    exact sub_eq_zero.mp hdd

/-- Rogers.hl:3609 `UNIQUE_SOLUTION_AFFINE_INDEPENDENT`. -/
theorem UNIQUE_SOLUTION_AFFINE_INDEPENDENT (S : Set V3) (b : V3 → ℝ)
    (h1 : S ≠ ∅) (h2 : ¬affineDependent S) :
    ∃! p : V3, p ∈ (affineSpan ℝ S : Set V3) ∧
      ∀ x ∈ S, ∀ y ∈ S, p ⬝ᵥ (x - y) = b x - b y := by
  classical
  obtain ⟨s0, hs0⟩ := Set.nonempty_iff_ne_empty.mpr h1
  -- linear independence of the `z ↦ z - s0` family on `S \ {s0}` (local lemma)
  have hli := AFFINE_INDEPENDENT_IMP_INDEPENDENT S h2 s0 hs0
  set T0 : Set V3 := (fun z : V3 => z - s0) '' (S \ {s0}) with hT0def
  have hzinj : Function.Injective (fun z : V3 => z - s0) := fun z₁ z₂ hz => by
    have h2' := congrArg (fun z : V3 => z + s0) hz
    simpa using h2'
  -- transport to the image set `T0` via the bijection `z ↦ z - s0`
  have hT0li : LinearIndependent ℝ (fun w : T0 => (w : V3)) := by
    have hcoee : ((fun v : ↥((fun z : V3 => z - s0) '' (S \ {s0})) => (v : V3)) ∘
        Equiv.Set.image (fun z : V3 => z - s0) (S \ {s0}) hzinj) =
        (fun y : (S \ {s0} : Set V3) => ((y : V3) - s0)) := by
      funext y
      simp [Equiv.Set.image_apply]
    exact (linearIndependent_equiv'
      (Equiv.Set.image (fun z : V3 => z - s0) (S \ {s0}) hzinj) hcoee).mp hli
  -- `cb` prescribes the pairing values on `T0` (inner form throughout)
  set cb : V3 → ℝ := fun w => b (w + s0) - b s0 - inner ℝ s0 w with hcb
  obtain ⟨q, ⟨hqmem, hqpair⟩, hquniq⟩ := UNIQUE_SOLUTION_lemma T0 cb hT0li
  have hspanT0 : Submodule.span ℝ T0 = vectorSpan ℝ S := by
    rw [hT0def]
    have hv := vectorSpan_eq_span_vsub_set_right ℝ hs0
    rw [hv]
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.2 ?_
      rintro w ⟨x, hxS, rfl⟩
      obtain ⟨hxin, -⟩ := (Set.mem_sdiff x).mp hxS
      exact Submodule.subset_span ⟨x, hxin, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro w ⟨x, hxin, rfl⟩
      by_cases hxs : x = s0
      · subst hxs
        simp
      · exact Submodule.subset_span ⟨x, ⟨hxin, hxs⟩, by simp [vsub_eq_sub]⟩
  refine ⟨s0 + q, ⟨?_, ?_⟩, ?_⟩
  · -- membership: s0 + q ∈ affineSpan S
    have hs0in : s0 ∈ (affineSpan ℝ S : Set V3) :=
      SetLike.mem_coe.mpr (mem_affineSpan ℝ hs0)
    have hdir : (s0 + q -ᵥ s0 : V3) ∈ (affineSpan ℝ S).direction := by
      rw [direction_affineSpan, ← hspanT0]
      simpa [vsub_eq_sub, add_sub_cancel] using hqmem
    have hv := AffineSubspace.vadd_mem_of_mem_direction hdir hs0in
    rw [vadd_eq_add] at hv
    have hx2 : (s0 + q -ᵥ s0) + s0 = s0 + q := by rw [← vadd_eq_add, vsub_vadd]
    rwa [hx2] at hv
  · -- the full pairing property
    have hpairI : ∀ z ∈ S, inner ℝ (s0 + q) (z - s0) = b z - b s0 := by
      intro z hz
      by_cases hz0 : z = s0
      · subst hz0
        rw [sub_self, inner_zero_right]
        ring
      · have hzs : z ∈ S \ {s0} := ⟨hz, by simp [Set.mem_singleton_iff, hz0]⟩
        have hzT0 : (z - s0 : V3) ∈ T0 := by
          rw [hT0def]
          exact ⟨z, hzs, rfl⟩
        have hqp : inner ℝ q (z - s0) = cb (z - s0) := by
          rw [inner_eq_dot]
          exact hqpair (z - s0) hzT0
        have hqp2 : inner ℝ q (z - s0) = b z - b s0 - inner ℝ s0 (z - s0) := by
          rw [hqp]
          show b ((z - s0) + s0) - b s0 - inner ℝ s0 (z - s0)
              = b z - b s0 - inner ℝ s0 (z - s0)
          rw [sub_add_cancel]
        rw [inner_add_left, hqp2]
        linarith
    intro x hx y hy
    have keyI : inner ℝ (s0 + q) (x - y) = b x - b y := by
      rw [(show (x : V3) - y = (x - s0) - (y - s0) from by abel), inner_sub_right,
        hpairI x hx, hpairI y hy]
      ring
    exact (inner_eq_dot (s0 + q) (x - y)).symm.trans keyI
  · -- uniqueness
    rintro p' ⟨hp'mem, hp'pair⟩
    have hp'mem' : p' ∈ (affineSpan ℝ S : Set V3) := hp'mem
    have hq'mem : p' -ᵥ s0 ∈ Submodule.span ℝ T0 := by
      rw [hspanT0, ← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction
        (SetLike.mem_coe.mp hp'mem') (SetLike.mem_coe.mpr (mem_affineSpan ℝ hs0))
    have hq'cb : ∀ w ∈ T0, (p' -ᵥ s0) ⬝ᵥ w = cb w := by
      rintro w ⟨z, hzS, rfl⟩
      have hzin : z ∈ S := hzS.1
      have hkeyI : inner ℝ p' (z - s0) = b z - b s0 := by
        rw [inner_eq_dot]
        exact hp'pair z hzin s0 hs0
      have hmain : inner ℝ (p' -ᵥ s0) (z - s0)
          = b ((z - s0) + s0) - b s0 - inner ℝ s0 (z - s0) := by
        rw [vsub_eq_sub, inner_sub_left, hkeyI, sub_add_cancel]
      exact (inner_eq_dot (p' -ᵥ s0) (z - s0)).symm.trans hmain
    have hfin := hquniq (p' -ᵥ s0) ⟨hq'mem, hq'cb⟩
    rw [vsub_eq_sub, sub_eq_iff_eq_add] at hfin
    rw [hfin, add_comm]

/-- Rogers.hl:3802 `CIRCUMCENTER_lemma`. -/
theorem CIRCUMCENTER_lemma (S : Set V3) (h1 : S ≠ ∅) (h2 : ¬affineDependent S) :
    ∃! p : V3, p ∈ (affineSpan ℝ S : Set V3) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist p x = dist p y := by
  obtain ⟨y0, hy0⟩ := Set.nonempty_iff_ne_empty.mpr h1
  refine ⟨circumcenter S, ⟨OAPVION1_concl S h1 h2, ?_⟩, ?_⟩
  · intro x hx y hy
    rw [(OAPVION2_concl S h2 x hx).symm, OAPVION2_concl S h2 y hy]
  · rintro q ⟨hqm, hq⟩
    exact OAPVION3_concl S h2 q hqm ⟨dist q y0, fun w hw => (hq y0 hy0 w hw).symm⟩

/-- Rogers.hl:3816 `CIRCUMCENTER_LEMMA`. -/
theorem CIRCUMCENTER_LEMMA (S : Set V3) (h1 : S ≠ ∅) (h2 : ¬affineDependent S) :
    ∃! p : V3, p ∈ (affineSpan ℝ S : Set V3) ∧ ∃ c : ℝ, ∀ w ∈ S, c = dist p w := by
  refine ⟨circumcenter S, ⟨OAPVION1_concl S h1 h2,
    ⟨radV S, fun w hw => OAPVION2_concl S h2 w hw⟩⟩, ?_⟩
  rintro q ⟨hqm, c, hc⟩
  exact OAPVION3_concl S h2 q hqm ⟨c, fun w hw => (hc w hw).symm⟩

/-- Rogers.hl:3843 `OAPVION1`: the circumcenter lies on the affine hull. -/
theorem OAPVION1 (S : Set V3) (h1 : S ≠ ∅) (h2 : ¬affineDependent S) :
    circumcenter S ∈ (affineSpan ℝ S : Set V3) :=
  OAPVION1_concl S h1 h2

/-- Rogers.hl:3851 `OAPVION2`: all points of `S` are at circumradius
distance from the circumcenter. -/
theorem OAPVION2 (S : Set V3) (h2 : ¬affineDependent S) :
    ∀ w ∈ S, radV S = dist (circumcenter S) w :=
  OAPVION2_concl S h2

/-! ## Rogers.hl:3892-4340 — circumcenter characterisation, MHFTTZN -/

/-- Rogers.hl:3892 `OAPVION3`: the circumcenter is the unique equidistant
point on the affine hull. -/
theorem OAPVION3 (S : Set V3) (h2 : ¬affineDependent S) :
    ∀ p : V3, p ∈ (affineSpan ℝ S : Set V3) → (∃ c : ℝ, ∀ w ∈ S, dist p w = c) →
      p = circumcenter S :=
  OAPVION3_concl S h2

/-- Rogers.hl:3935 `CIRCUMCENTER_1`. -/
theorem CIRCUMCENTER_1 (x : V3) : circumcenter {x} = x := by
  have h := Classical.epsilon_spec
    (p := fun v : V3 => v ∈ (affineSpan ℝ ({x} : Set V3) : Set V3) ∧
      ∃ c : ℝ, ∀ w ∈ ({x} : Set V3), c = dist v w)
    ⟨x, SetLike.mem_coe.mpr (mem_affineSpan ℝ (Set.mem_singleton x)), 0, by simp⟩
  exact (AffineSubspace.mem_affineSpan_singleton ℝ V3).mp (SetLike.mem_coe.mpr h.1)

/-- Rogers.hl:3945 `CIRCUMCENTER_NOT_EQ`: a nondegenerate finite set (here:
`1 < CARD S`) contains none of its own circumcenter. -/
theorem CIRCUMCENTER_NOT_EQ (S : Set V3) (h1 : ¬affineDependent S)
    (h2 : 1 < Nat.card S) : ∀ x ∈ S, circumcenter S ≠ x := by
  intro x hx hcc
  have hwne : ∃ w ∈ S, w ≠ x := by
    by_contra hcon
    have hsub : S ⊆ ({x} : Set V3) := by
      intro y hy
      by_contra hne
      exact hcon ⟨y, hy, hne⟩
    have hfin : ({x} : Set V3).Finite := Set.finite_singleton x
    have hcard : Nat.card S ≤ Nat.card ({x} : Set V3) := Nat.card_mono hfin hsub
    have hone : Nat.card ({x} : Set V3) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => Subtype.ext ((Set.mem_singleton_iff.1 a.property).trans
        (Set.mem_singleton_iff.2 b.property).symm)⟩, ⟨⟨x, Set.mem_singleton x⟩⟩⟩
    omega
  obtain ⟨w, hwS, hwx⟩ := hwne
  have hrw := OAPVION2_concl S h1 w hwS
  have hrx := OAPVION2_concl S h1 x hx
  rw [hcc] at hrw hrx
  have hzw : dist x w = 0 := by rw [← hrw, hrx, dist_self]
  exact hwx (dist_eq_zero.mp hzw).symm

/-- The translate of an affinely independent set is affinely independent
(used for `CIRCUMCENTER_TRANSLATION` / `RADV_TRANSLATION`). -/
private theorem p6_not_affdep_image (s : Set V3) (a : V3) (h2 : ¬affineDependent s) :
    ¬affineDependent ((fun x : V3 => a + x) '' s) := by
  let hidx : ↥s ≃ (↥((fun x : V3 => a + x) '' s : Set V3)) :=
    { toFun := fun x => ⟨a + (x : V3), ⟨x, x.2, rfl⟩⟩
      invFun := fun y => ⟨(y : V3) - a, by
        obtain ⟨z, hz, heq⟩ := y.2
        rw [← heq]
        simpa using hz⟩
      left_inv := fun x => Subtype.ext (show a + (x : V3) - a = (x : V3) from by simp)
      right_inv := fun y =>
        Subtype.ext (show a + ((y : V3) - a) = (y : V3) from by simp) }
  have hcoe : (fun y : ↥((fun x : V3 => a + x) '' s : Set V3) => (y : V3)) ∘ hidx =
      (AffineEquiv.constVAdd ℝ V3 a) ∘ (fun x : ↥s => (x : V3)) := by
    rfl
  rw [affineDependent, not_not]
  have hA : AffineIndependent ℝ
      ((fun y : ↥((fun x : V3 => a + x) '' s : Set V3) => (y : V3)) ∘ hidx) := by
    rw [hcoe, AffineEquiv.affineIndependent_iff]
    exact not_not.mp h2
  exact (affineIndependent_equiv hidx).mp hA

/-- Rogers.hl:3972 `CIRCUMCENTER_TRANSLATION`. -/
theorem CIRCUMCENTER_TRANSLATION (s : Set V3) (a : V3) (h1 : s ≠ ∅)
    (h2 : ¬affineDependent s) :
    circumcenter ((fun x : V3 => a + x) '' s) = a + circumcenter s := by
  have hind' := p6_not_affdep_image s a h2
  have hmem : (a + circumcenter s) ∈
      ((affineSpan ℝ ((fun x : V3 => a + x) '' s : Set V3) : Set V3)) := by
    have h1' : (a + circumcenter s : V3) ∈
        AffineSubspace.map (AffineEquiv.constVAdd ℝ V3 a) (affineSpan ℝ s) := by
      rw [AffineSubspace.mem_map]
      exact ⟨circumcenter s, OAPVION1_concl s h1 h2, rfl⟩
    rwa [AffineSubspace.map_span] at h1'
  refine (OAPVION3_concl _ hind' _ hmem ⟨radV s, ?_⟩).symm
  rintro w ⟨z, hz, rfl⟩
  rw [dist_add_left, OAPVION2_concl s h2 z hz]

/-- Rogers.hl:4002 `RADV_TRANSLATION`. -/
theorem RADV_TRANSLATION (s : Set V3) (a : V3) (h : ¬affineDependent s) :
    radV ((fun x : V3 => a + x) '' s) = radV s := by
  rcases eq_or_ne s ∅ with hse | hse
  · rw [hse, Set.image_empty]
  · obtain ⟨z, hzs⟩ := Set.nonempty_iff_ne_empty.mpr hse
    have hind' := p6_not_affdep_image s a h
    have hTne : ((fun x : V3 => a + x) '' s) ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp (Set.image_nonempty.mpr ⟨z, hzs⟩)
    have hzT : (a + z) ∈ ((fun x : V3 => a + x) '' s) := ⟨z, hzs, rfl⟩
    rw [OAPVION2_concl _ hind' (a + z) hzT, CIRCUMCENTER_TRANSLATION s a hse h,
      OAPVION2_concl s h z hzs, dist_add_left]

/-- Rogers.hl:4046 `AFF_INTER_SUBSET_INTER_AFF`. -/
theorem AFF_INTER_SUBSET_INTER_AFF (s t : Set V3) :
    (affineSpan ℝ (s ∩ t) : Set V3) ⊆
      (affineSpan ℝ s : Set V3) ∩ (affineSpan ℝ t : Set V3) := by
  intro x hx
  exact ⟨SetLike.le_def.mp (affineSpan_mono ℝ Set.inter_subset_left) hx,
    SetLike.le_def.mp (affineSpan_mono ℝ Set.inter_subset_right) hx⟩


end Kepler.Text
