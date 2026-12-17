module

public import Kepler.Text.Packing.PackDefs.Defs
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
public import Kepler.Text.Packing.MarchalCells.QzksykgCover
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Fan.Polytope
public import Kepler.Geom.LuneVolume
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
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
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Marchal Cells: Annulus Boundary Counting and Ball Bounds

Flyspeck source: `packing/marchal3.hl` (lines 47–1167).

Defines `intBall`, `conicCap`, open `wedge`, and unordered-pair helpers (`patternPair`,
`pairOf`), proves Rogers/Voronoi and Marchal-cell vertex membership (`HD_IN_ROGERS`,
`ROGERS_SUBSET_VORONOI_CLOSED`, `HD_IN_MCELL`), finiteness of the Marchal cell family
meeting a bounded region (`FINITE_MCELL_SET_LEMMA`), quadratic growth of spherical shell
volumes and packing counts (`CARD_BOUNDARY_INT_BALL_BOUND`, `BOUNDARY_VOLUME`,
`PACKING_BALL_BOUNDARY`), and the radius-4 enclosure of Marchal cells (`MCELL_SUBSET_BALL_4`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Support kit (private, `p15_` prefix; plus the new chapter defs) -/

/-- HOL `int_ball` (mirror of `PackingAuto1.lean:84`; that olean is not
importable in this checkout, so the chapter keeps its own copy): the integer
lattice points inside the ball. -/
def intBall (c : V3) (r : ℝ) : Set V3 :=
  {x : V3 | (∀ i : Fin 3, ∃ n : ℤ, (x i : ℝ) = (n : ℝ)) ∧ x ∈ Metric.ball c r}

/-- HOL `conic_cap` (flyspeck_multivariate.ml:4832):
`conic_cap v0 v1 r a = normball v0 r INTER rcone_gt v0 v1 a`. -/
noncomputable def conicCap (v0 v1 : V3) (r a : ℝ) : Set V3 :=
  Metric.closedBall v0 r ∩ rconeGt v0 v1 a

/-- HOL `wedge` (flyspeck_multivariate.ml:3714), the OPEN wedge; distinct
from PackingAuto2's closed `wedgeGe`. -/
def wedge (v0 v1 w1 w2 : V3) : Set V3 :=
  {y : V3 | ¬Collinear3 v0 v1 y ∧ 0 < azim v0 v1 w1 y ∧
    azim v0 v1 w1 y < azim v0 v1 w1 w2}

/-- HOL pattern abstraction `\{u, v}. g u v` (used by `gammaY`, `pre_beta`,
`BETA_PAIR_THM`, `BETA_SET_2_THM`, `SUM_PAIR_2_SET` in marchal3.hl): rendered
by a Classical choice of the value over the ordered-pair presentations, in
the same style as the `gammaX` rendering in PackingAuto2. The `Nonempty β`
constraint is an artifact of the choice rendering (HOL's `@x.` has junk on
empty domains). -/
noncomputable def patternPair {β : Type*} [Nonempty β] (g : V3 → V3 → β) : Set V3 → β :=
  fun e => Classical.epsilon fun x : β => ∃ u v : V3, e = ({u, v} : Set V3) ∧ g u v = x

/-- Ordered-pair choice for an unordered pair `e`, mirroring the
`Classical.epsilon fun r => e = {r.1, r.2}` rendering used for `gammaX`. -/
noncomputable def pairOf (e : Set V3) : V3 × V3 :=
  Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}

private theorem pairOf_spec {e : Set V3} (h : ∃ u v : V3, e = ({u, v} : Set V3)) :
    {(pairOf e).1, (pairOf e).2} = e := by
  obtain ⟨u, v, hv⟩ := h
  have hs := Classical.epsilon_spec (p := fun r : V3 × V3 => e = {r.1, r.2}) ⟨(u, v), hv⟩
  exact hs.symm

theorem p15_arcV_sym (u v w : V3) : arcV u v w = arcV u w v := by
  unfold arcV
  congr 1
  simp [dotProduct_comm, mul_comm]

private theorem p15_arcV_range (u v w : V3) : 0 ≤ arcV u v w ∧ arcV u v w ≤ Real.pi := by
  rw [arcV]
  exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem p15_dihV_range (x y z t : V3) : 0 ≤ dihV x y z t ∧ dihV x y z t ≤ Real.pi := by
  unfold dihV
  exact p15_arcV_range 0 _ _

theorem p15_setOfList_finite {α : Type*} (ul : List α) : (setOfList ul).Finite := by
  refine Set.Finite.subset ul.toFinset.finite_toSet ?_
  intro x hx
  exact List.mem_toFinset.mpr hx

theorem p15_card_image {α β : Type*} (F : α → β) (S : Set α)
    (hInj : Set.InjOn F S) : Nat.card ↥(F '' S) = Nat.card ↥S :=
  Nat.card_congr (Equiv.Set.imageOfInjOn F S hInj).symm

theorem p15_dot_contOn {X : Type*} [TopologicalSpace X] {s : Set X}
    {f g : X → V3} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x ⬝ᵥ g x) s := by
  have h : (fun x : X => f x ⬝ᵥ g x) = fun x => inner ℝ (f x) (g x) := by
    funext x
    exact (inner_eq_dot _ _).symm
  rw [h]
  exact hf.inner hg

/-! ## marchal3.hl:47-1167 Lemma 1-3: Rogers/voronoi membership, finite mcell sets -/

/-- marchal3.hl:47 `HD_IN_ROGERS`. -/
theorem HD_IN_ROGERS (V : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) : hdV ul ∈ rogers V ul := by
  rw [ROGERS_EXPLICIT V ul hs hp hb]
  exact IN_SET_IMP_IN_CONVEX_HULL_SET _ _ (Set.mem_insert _ _)

/-- marchal3.hl:56 `ROGERS_SUBSET_VORONOI_CLOSED`. -/
theorem ROGERS_SUBSET_VORONOI_CLOSED (V : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) : rogers V ul ⊆ voronoiClosed V (hdV ul) := by
  intro x hx
  rw [ROGERS_EXPLICIT V ul hs hp hb] at hx
  have hconv : Convex ℝ (voronoiClosed V (hdV ul)) := CONVEX_VORONOI_CLOSED V (hdV ul)
  have hω : ∀ i : ℕ, i ≤ 3 →
      omegaListN V ul i ∈ voronoiClosed V (hdV ul) := by
    intro i hi
    have hw := OMEGA_LIST_N_IN_VORONOI_LIST V ul 3 i hb hi
    rw [voronoiList, voronoiSet] at hw
    have hmemF : (voronoiClosed V (hdV ul) : Set V3) ∈
        {x | ∃ v ∈ setOfList (truncateSimplex i ul), voronoiClosed V v = x} :=
      ⟨hdV ul, by
        rw [← HD_TRUNCATE_SIMPLEX ul i (by rw [hb.1]; omega)]
        exact HD_IN_SET_OF_LIST (truncateSimplex i ul)
          (by rw [LENGTH_TRUNCATE_SIMPLEX i ul (by rw [hb.1]; omega)]; omega), rfl⟩
    exact (Set.sInter_subset_of_mem hmemF) hw
  have hmem : ∀ z ∈ ({hdV ul, omegaListN V ul 1, omegaListN V ul 2, omegaListN V ul 3} :
      Set V3), z ∈ voronoiClosed V (hdV ul) := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · intro w _
      rw [dist_self]
      exact dist_nonneg
    · rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact hω 1 (by omega)
      · rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact hω 2 (by omega)
        · rcases Set.mem_singleton_iff.mp hz with rfl
          exact hω 3 (by omega)
  exact convexHull_min hmem hconv hx

/-- HOL `BARV_3_IMP_FINITE_lemma1` (QZYZMJC.hl:62-100; private `p15_` copy of
the proved PackingAuto16 template, discharging to
`Kepler.Text.PackingAuto12.VORONOI_LIST_3_SINGLETON_EXPLICIT`): two list
points of a `barV V 3` simplex over a saturated packing are less than `4`
apart. -/
private theorem p15_barV3ImpFinite1 {V : Set V3} {ul : List V3} {u v : V3}
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (huv : {u, v} ⊆ setOfList ul) : dist u v < 4 := by
  obtain ⟨a, ha1, _ha2, _ha3⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V ul hp hs hb
  have hamem : a ∈ voronoiList V ul := by rw [ha1]; exact rfl
  have key : ∀ s ∈ setOfList ul, dist a s < 2 := by
    intro s hsmem
    obtain ⟨y, hyV, hyd⟩ := hs a
    have hmem : a ∈ ⋂₀ {voronoiClosed V w | w ∈ setOfList ul} := hamem
    have has : a ∈ voronoiClosed V s :=
      Set.mem_sInter.mp hmem (voronoiClosed V s) ⟨s, hsmem, rfl⟩
    have h1 : dist a s ≤ dist a y := by
      simpa only [voronoiClosed, Set.mem_setOf_eq] using has y hyV
    calc dist a s ≤ dist a y := h1
      _ < 2 := hyd
  have hdu : dist a u < 2 := key u (huv (by simp))
  have hdv : dist a v < 2 := key v (huv (by simp))
  calc dist u v ≤ dist u a + dist a v := dist_triangle u a v
    _ < 4 := by rw [dist_comm u a]; linarith

/-- HOL `BARV_3_IMP_FINITE_lemma2` (QZYZMJC.hl:104-110; private `p15_` copy
of the proved PackingAuto16 template): the whole list sits in the radius-`4`
ball around any of its points. -/
theorem p15_barV3ImpFinite2 {V : Set V3} {ul : List V3} {v : V3}
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hv : v ∈ setOfList ul) :
    setOfList ul ⊆ Metric.ball v 4 := by
  intro s hsmem
  refine p15_barV3ImpFinite1 hp hs hb ?_
  intro x hx
  rcases (by simpa using hx : x = s ∨ x = v) with hx1 | hx1
  · rw [hx1]
    exact hsmem
  · rw [hx1]
    exact hv

/-- marchal3.hl:101 `HD_IN_MCELL`. -/
theorem HD_IN_MCELL (V : Set V3) (ul : List V3) (i : ℕ) (X : Set V3)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell i V ul)
    (hne : X ≠ ∅) (hi : i ≠ 0) : hdV ul ∈ X := by
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hb
  have hsethd : hdV ul ∈ setOfList ul :=
    HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega)
  by_cases h1 : i = 1
  · -- i = 1: the Rogers simplex inside cball(HD, √2) minus the strict cone
    -- at HD; the head is in the simplex, in the closed ball, off the cone
    -- (its dot product at the tip vanishes).
    have hX1 : X = mcell1 V ul := by
      rw [hX, h1]
      exact (MCELL_EXPLICIT 1 V ul).2.1
    rw [hX1] at hne ⊢
    rw [mcell1] at hne ⊢
    by_cases hcond : Real.sqrt 2 ≤ hl ul
    · rw [if_pos hcond]
      refine ⟨⟨HD_IN_ROGERS V ul hs hp hb, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_self]
        exact Real.sqrt_nonneg _
      · intro hmem
        simp only [rconeGt, Set.mem_setOf_eq] at hmem
        rw [sub_self, dist_self] at hmem
        simp at hmem
    · rw [if_neg hcond] at hne
      exact absurd rfl hne
  by_cases h2 : i = 2
  · -- i = 2: the edge cell; the head is at the tip of both cones (vanishing
    -- dot / a ≤ 1 arithmetic) and a vertex of the aff_ge wedge.
    have hX2 : X = mcell2 V ul := by
      rw [hX, h2]
      exact (MCELL_EXPLICIT 2 V ul).2.2.1
    rw [hX2] at hne ⊢
    rw [mcell2] at hne ⊢
    by_cases hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
    · rw [if_pos hcond]
      simp only []
      obtain ⟨hlt2, _⟩ := hcond
      have hale : hl (truncateSimplex 1 ul) / Real.sqrt 2 ≤ 1 :=
        (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (le_of_lt hlt2)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [rconeGe, Set.mem_setOf_eq]
        rw [sub_self, dist_self]
        simp
      · simp only [rconeGe, Set.mem_setOf_eq]
        have hdot : inner ℝ (hdV ul - hdV ul.tail) (hdV ul - hdV ul.tail)
            = (hdV ul - hdV ul.tail) ⬝ᵥ (hdV ul - hdV ul.tail) :=
          inner_eq_dot _ _
        rw [← hdot, real_inner_self_eq_norm_sq, dist_eq_norm]
        rw [pow_two]
        have hd2 : 0 ≤ ‖hdV ul - hdV ul.tail‖ * ‖hdV ul - hdV ul.tail‖ :=
          mul_nonneg (norm_nonneg _) (norm_nonneg _)
        calc ‖hdV ul - hdV ul.tail‖ * ‖hdV ul - hdV ul.tail‖
            = ‖hdV ul - hdV ul.tail‖ * ‖hdV ul - hdV ul.tail‖ * 1 := (mul_one _).symm
          _ ≥ ‖hdV ul - hdV ul.tail‖ * ‖hdV ul - hdV ul.tail‖ *
              (hl (truncateSimplex 1 ul) / Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left hale hd2
      · exact CONVEX_HULL_4_SUBSET_AFF_GE_2_2 _ _ _ _
          (IN_SET_IMP_IN_CONVEX_HULL_SET _ _ (by simp))
    · rw [if_neg hcond] at hne
      exact absurd rfl hne
  by_cases h3 : i = 3
  · -- i = 3: the facet cell is the hull of the first three points (plus mxi);
    -- the head is the first truncation point.
    have hX3 : X = mcell3 V ul := by
      rw [hX, h3]
      exact (MCELL_EXPLICIT 3 V ul).2.2.2.1
    rw [hX3] at hne ⊢
    rw [mcell3] at hne ⊢
    by_cases hcond : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
    · rw [if_pos hcond]
      refine IN_SET_IMP_IN_CONVEX_HULL_SET _ _ (Or.inl ?_)
      rw [← HD_TRUNCATE_SIMPLEX ul 2 (by rw [hb.1]; omega)]
      exact HD_IN_SET_OF_LIST (truncateSimplex 2 ul)
        (by rw [LENGTH_TRUNCATE_SIMPLEX 2 ul (by rw [hb.1]; omega)]; omega)
    · rw [if_neg hcond] at hne
      exact absurd rfl hne
  -- 4 ≤ i: the whole Delaunay tetrahedron; the head is a list point.
  have h4 : 4 ≤ i := by omega
  have hX4 : X = mcell4 V ul := by
    rw [hX]
    exact (MCELL_EXPLICIT i V ul).2.2.2.2 h4
  rw [hX4] at hne ⊢
  rw [mcell4] at hne ⊢
  by_cases hcond : hl ul < Real.sqrt 2
  · rw [if_pos hcond]
    exact IN_SET_IMP_IN_CONVEX_HULL_SET _ _ hsethd
  · rw [if_neg hcond] at hne
    exact absurd rfl hne

/-- marchal3.hl:231 `FINITE_MCELL_SET_lemma1`. -/
theorem FINITE_MCELL_SET_lemma1 (V : Set V3) (ul : List V3) (i : ℕ) (r : ℝ) (X : Set V3)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell i V ul)
    (hball : X ⊆ Metric.ball 0 r) (hne : X ≠ ∅) :
    ∀ u ∈ setOfList ul, u ∈ Metric.ball 0 (r + 6) := by
  have hsethd : hdV ul ∈ setOfList ul :=
    HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega)
  have hsub : setOfList ul ⊆ Metric.ball (hdV ul) 4 :=
    p15_barV3ImpFinite2 hp hs hb hsethd
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · -- i = 0: a cell point sees the head at distance < 2 (saturation via
    -- rogers ⊆ voronoi_closed), so every list point is within r + 2 + 4.
    subst h0
    have hX0 : X = rogers V ul \ Metric.ball (hdV ul) (Real.sqrt 2) := by
      rw [hX]
      exact (MCELL_EXPLICIT 0 V ul).1
    obtain ⟨s, hsmem⟩ := Set.nonempty_iff_ne_empty.mpr hne
    rw [hX0, Set.mem_sdiff] at hsmem
    obtain ⟨yro, _hnball⟩ := hsmem
    have hvoro : s ∈ voronoiClosed V (hdV ul) :=
      ROGERS_SUBSET_VORONOI_CLOSED V ul hs hp hb yro
    obtain ⟨y, hyV, hyd⟩ := hs s
    have h1 : dist s (hdV ul) ≤ dist s y := by
      simpa only [voronoiClosed, Set.mem_setOf_eq] using hvoro y hyV
    have h2 : dist s (hdV ul) < 2 := by linarith
    have hsX : s ∈ X := by
      rw [hX0]
      exact ⟨yro, _hnball⟩
    have hs0 : dist s 0 < r := hball hsX
    intro u hu
    have hu4 : dist u (hdV ul) < 4 := hsub hu
    rw [Metric.mem_ball]
    have t1 : dist u 0 ≤ dist u (hdV ul) + dist (hdV ul) 0 := dist_triangle u (hdV ul) 0
    have t2 : dist (hdV ul) 0 ≤ dist (hdV ul) s + dist s 0 := dist_triangle (hdV ul) s 0
    have h2' : dist (hdV ul) s < 2 := by rw [dist_comm]; exact h2
    linarith
  · -- i ≠ 0: the head itself is a cell point, hence within ball 0 r.
    have hhdX : hdV ul ∈ X := HD_IN_MCELL V ul i X hp hs hb hX hne hpos.ne'
    have hhd0 : dist (hdV ul) 0 < r := hball hhdX
    intro u hu
    have hu4 : dist u (hdV ul) < 4 := hsub hu
    rw [Metric.mem_ball]
    have t1 : dist u 0 ≤ dist u (hdV ul) + dist (hdV ul) 0 := dist_triangle u (hdV ul) 0
    linarith

/-- marchal3.hl:329 `FINITE_MCELL_SET_LEMMA_concl` (a plain statement `let`
in the source). -/
def FINITE_MCELL_SET_LEMMA_concl : Prop :=
  ∀ (V : Set V3) (r : ℝ), Packing V → saturated V →
    {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}.Finite

/-- marchal3.hl:332 `FINITE_MCELL_SET_LEMMA` (statement is
`FINITE_MCELL_SET_LEMMA_concl`). -/
theorem FINITE_MCELL_SET_LEMMA : FINITE_MCELL_SET_LEMMA_concl := by
  intro V r hp hs
  -- KIUMVTC: `V ∩ ball(0, r+6)` is finite.
  have hs1 : (V ∩ Metric.ball 0 (r + 6)).Finite := hp.finite_inter_ball (r + 6)
  -- the 4-point lists drawn from `V ∩ ball(0, r+6)`
  have hs2 : ({ul : List V3 | ∃ u0 u1 u2 u3 : V3, u0 ∈ V ∩ Metric.ball 0 (r + 6) ∧
      u1 ∈ V ∩ Metric.ball 0 (r + 6) ∧ u2 ∈ V ∩ Metric.ball 0 (r + 6) ∧
      u3 ∈ V ∩ Metric.ball 0 (r + 6) ∧ ul = [u0, u1, u2, u3]}).Finite := by
    have hsub : {ul : List V3 | ∃ u0 u1 u2 u3 : V3, u0 ∈ V ∩ Metric.ball 0 (r + 6) ∧
        u1 ∈ V ∩ Metric.ball 0 (r + 6) ∧ u2 ∈ V ∩ Metric.ball 0 (r + 6) ∧
        u3 ∈ V ∩ Metric.ball 0 (r + 6) ∧ ul = [u0, u1, u2, u3]} ⊆
        (fun q : V3 × V3 × V3 × V3 => [q.1, q.2.1, q.2.2.1, q.2.2.2]) ''
        ((V ∩ Metric.ball 0 (r + 6)) ×ˢ ((V ∩ Metric.ball 0 (r + 6)) ×ˢ
          ((V ∩ Metric.ball 0 (r + 6)) ×ˢ (V ∩ Metric.ball 0 (r + 6))))) := by
      intro l hl
      rw [Set.mem_setOf_eq] at hl
      obtain ⟨u0, u1, u2, u3, h0, h1', h2', h3', rfl⟩ := hl
      exact ⟨(u0, u1, u2, u3),
        Set.mem_prod.mpr ⟨h0, Set.mem_prod.mpr ⟨h1', Set.mem_prod.mpr ⟨h2', h3'⟩⟩⟩, rfl⟩
    exact Set.Finite.subset ((hs1.prod (hs1.prod (hs1.prod hs1))).image _) hsub
  -- the parameter pairs `(i, ul)`, `i ≤ 4`, `ul` a 4-point list as above
  have hs3 : (((Set.Iic (4 : ℕ)) ×ˢ {ul : List V3 | ∃ u0 u1 u2 u3 : V3,
      u0 ∈ V ∩ Metric.ball 0 (r + 6) ∧ u1 ∈ V ∩ Metric.ball 0 (r + 6) ∧
      u2 ∈ V ∩ Metric.ball 0 (r + 6) ∧ u3 ∈ V ∩ Metric.ball 0 (r + 6) ∧
      ul = [u0, u1, u2, u3]}).Finite) := (Set.finite_Iic 4).prod hs2
  have hsub : {X : Set V3 | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} ⊆
      insert (∅ : Set V3)
        ((fun t : ℕ × List V3 => mcell t.1 V t.2) '' ((Set.Iic (4 : ℕ)) ×ˢ
          {ul : List V3 | ∃ u0 u1 u2 u3 : V3, u0 ∈ V ∩ Metric.ball 0 (r + 6) ∧
            u1 ∈ V ∩ Metric.ball 0 (r + 6) ∧ u2 ∈ V ∩ Metric.ball 0 (r + 6) ∧
            u3 ∈ V ∩ Metric.ball 0 (r + 6) ∧ ul = [u0, u1, u2, u3]})) := by
    intro X hX
    rw [Set.mem_setOf_eq] at hX
    obtain ⟨hballX, hcellX⟩ := hX
    have hcellX' : ∃ i ul, X = mcell i V ul ∧ barV V 3 ul := hcellX
    obtain ⟨i, ul, hXmul, hbul⟩ := hcellX'
    by_cases hne : X = ∅
    · exact Or.inl hne
    · refine Or.inr ⟨(if i ≤ 4 then i else 4, ul), Set.mem_prod.mpr ⟨?_, ?_⟩, ?_⟩
      · by_cases hle : i ≤ 4
        · rw [if_pos hle]
          exact hle
        · rw [if_neg hle]
          exact le_refl 4
      · obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hbul
        have hmemV : ∀ u ∈ setOfList ul, u ∈ V ∩ Metric.ball 0 (r + 6) := by
          intro u hu
          exact ⟨BARV_SUBSET V 3 ul hbul hu,
            FINITE_MCELL_SET_lemma1 V ul i r X hp hs hbul hXmul hballX hne u hu⟩
        exact ⟨u0, u1, u2, u3, hmemV u0 (by rw [hul]; simp [setOfList]),
          hmemV u1 (by rw [hul]; simp [setOfList]),
          hmemV u2 (by rw [hul]; simp [setOfList]),
          hmemV u3 (by rw [hul]; simp [setOfList]), hul⟩
      · by_cases hle : i ≤ 4
        · rw [if_pos hle, hXmul]
        · rw [if_neg hle, hXmul]
          exact ((MCELL_EXPLICIT i V ul).2.2.2.2 (by omega)).symm
  exact Set.Finite.subset (Set.Finite.insert (∅ : Set V3)
    (hs3.image (fun t : ℕ × List V3 => mcell t.1 V t.2))) hsub

/-! ### pa15-residual-w1 kit D: lattice annulus counting

Closes `CARD_BOUNDARY_INT_BALL_BOUND_1`/`CARD_BOUNDARY_INT_BALL_BOUND`.
Copies: `p15w1_finite_of_injOn_image`/`p15w1_norm_sq_eq_sum_three(_sub)` from
PackingAuto1 (:94/:99/:109; olean not importable here), `p15w1_intBall_finite`
from PackingAuto1 `finite_int_ball` (:115, `int_ball` = this `intBall`),
`p15w1_BOUNDARY_VOLUME` = verbatim body copy of PA15 `BOUNDARY_VOLUME` (:484,
declared below this point; needed early for the shell-volume input).
`p15w1_intBall_dist_ge` is new (distinct lattice points: distance >= 1).
Counting route = the proven `PACKING_BALL_BOUNDARY` pattern with unit balls
replaced by radius-1/2 balls.
-/

private theorem p15w1_finite_of_injOn_image {α β : Type*} {s : Set α} {f : α → β}
    (hinj : Set.InjOn f s) (hi : (f '' s).Finite) : s.Finite :=
  (Set.finite_image_iff hinj).mp hi
private theorem p15w1_norm_sq_eq_sum_three (x : V3) : ‖x‖ ^ 2 = ∑ i : Fin 3, ((x : Fin 3 → ℝ) i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
private theorem p15w1_norm_sq_eq_sum_three_sub (a b : V3) :
    ‖a - b‖ ^ 2 = ∑ i : Fin 3, (((a : Fin 3 → ℝ) i) - ((b : Fin 3 → ℝ) i)) ^ 2 :=
  p15w1_norm_sq_eq_sum_three (a - b)


theorem p15w1_intBall_finite (c : V3) (r : ℝ) : (intBall c r).Finite := by
  classical
  set B : ℝ := r + ‖c‖ + 1 with hBdef
  set box : Set (Fin 3 → ℤ) :=
    Set.univ.pi (fun _ : Fin 3 => Set.Ico (Int.floor (-B)) (Int.ceil B)) with hboxdef
  have hboxfin : box.Finite :=
    Set.Finite.pi (fun _ : Fin 3 => Set.finite_Ico _ _)
  set f : V3 → (Fin 3 → ℤ) := fun x i => Int.floor ((x : Fin 3 → ℝ) i) with hfdef
  have hfloor_eq : ∀ z : ℝ, (∃ n : ℤ, z = (n : ℝ)) → Int.floor z = z := by
    rintro z ⟨n, rfl⟩; simp
  have hcomp : ∀ (z : V3) (i : Fin 3), ((z : Fin 3 → ℝ) i) ^ 2 ≤ ‖z‖ ^ 2 := by
    intro z i
    rw [p15w1_norm_sq_eq_sum_three z]
    exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg _) (Finset.mem_univ i)
  have hinj : Set.InjOn f (intBall c r) := by
    intro x hx y hy hxy
    obtain ⟨hxlat, -⟩ := hx
    obtain ⟨hylat, -⟩ := hy
    have hxy' : ((x : Fin 3 → ℝ)) = ((y : Fin 3 → ℝ)) := by
      funext i
      have hxi : ((x : Fin 3 → ℝ) i) = ((Int.floor ((x : Fin 3 → ℝ) i) : ℤ) : ℝ) :=
        (hfloor_eq _ (hxlat i)).symm
      have hyi : ((y : Fin 3 → ℝ) i) = ((Int.floor ((y : Fin 3 → ℝ) i) : ℤ) : ℝ) :=
        (hfloor_eq _ (hylat i)).symm
      have hi := congrFun hxy i
      simp only [hfdef] at hi
      rw [hxi, hyi, hi]
    calc x = WithLp.toLp 2 ((x : Fin 3 → ℝ)) := (WithLp.toLp_ofLp 2 x).symm
      _ = WithLp.toLp 2 ((y : Fin 3 → ℝ)) := by rw [hxy']
      _ = y := WithLp.toLp_ofLp 2 y
  have himage : f '' (intBall c r) ⊆ box := by
    rintro z ⟨x, hxmem, rfl⟩
    obtain ⟨hxlat, hxball⟩ := hxmem
    have hxb : ‖x - c‖ < r := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.mp hxball
    have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg (x - c)) hxb
    refine Set.mem_pi.mpr fun i _ => ?_
    have hcabs : |((c : Fin 3 → ℝ) i)| ≤ ‖c‖ := by
      rw [abs_le]
      have h1 : ((c : Fin 3 → ℝ) i) ^ 2 ≤ ‖c‖ ^ 2 := hcomp c i
      have h2 : 0 ≤ ‖c‖ := norm_nonneg c
      have h3 : 0 ≤ |((c : Fin 3 → ℝ) i)| := abs_nonneg _
      constructor <;> nlinarith
    have hxabs : |((x : Fin 3 → ℝ) i) - ((c : Fin 3 → ℝ) i)| < r := by
      rw [abs_lt]
      have h1 : ((x : Fin 3 → ℝ) i - (c : Fin 3 → ℝ) i) ^ 2 ≤ ‖x - c‖ ^ 2 := hcomp (x - c) i
      have h2 : ‖x - c‖ ^ 2 < r ^ 2 := (sq_lt_sq₀ (norm_nonneg (x - c)) hrpos.le).mpr hxb
      have h3 : ((x : Fin 3 → ℝ) i - (c : Fin 3 → ℝ) i) ^ 2 < r ^ 2 := lt_of_le_of_lt h1 h2
      constructor <;> nlinarith
    have hxin : ((x : Fin 3 → ℝ) i) ∈ Set.Ioo (-B) B := by
      rw [Set.mem_Ioo]
      have hci := abs_le.mp hcabs
      have hxi := abs_lt.mp hxabs
      constructor <;> linarith
    have hlo : Int.floor (-B) ≤ Int.floor ((x : Fin 3 → ℝ) i) :=
      Int.floor_le_floor hxin.1.le
    have hhi : Int.floor ((x : Fin 3 → ℝ) i) < Int.ceil B := by
      have h1 : ((Int.floor ((x : Fin 3 → ℝ) i) : ℤ) : ℝ) < ((Int.ceil B : ℤ) : ℝ) := by
        have ha : ((Int.floor ((x : Fin 3 → ℝ) i) : ℤ) : ℝ) ≤ ((x : Fin 3 → ℝ) i) :=
          Int.floor_le _
        have hb : B ≤ ((Int.ceil B : ℤ) : ℝ) := Int.le_ceil B
        linarith [hxin.2]
      exact Int.cast_lt.mp h1
    rw [hfdef]
    exact Set.mem_Ico.mpr ⟨hlo, hhi⟩
  have himfin : (f '' (intBall c r)).Finite := hboxfin.subset himage
  exact p15w1_finite_of_injOn_image hinj himfin


/-- Coordinate squared difference is bounded by the squared norm
(`PackingAuto1.lean` `hcomp`, PA1-proof). -/
private theorem p15w1_coord_sq_le_norm_sq (a b : V3) (i : Fin 3) :
    (((a : Fin 3 → ℝ) i) - ((b : Fin 3 → ℝ) i)) ^ 2 ≤ ‖a - b‖ ^ 2 := by
  calc (((a : Fin 3 → ℝ) i) - ((b : Fin 3 → ℝ) i)) ^ 2
      ≤ ∑ j : Fin 3, (((a : Fin 3 → ℝ) j) - ((b : Fin 3 → ℝ) j)) ^ 2 :=
        Finset.single_le_sum
          (f := fun j => (((a : Fin 3 → ℝ) j) - ((b : Fin 3 → ℝ) j)) ^ 2)
          (fun j (_ : j ∈ Finset.univ) => sq_nonneg _) (Finset.mem_univ i)
    _ = ‖a - b‖ ^ 2 := (p15w1_norm_sq_eq_sum_three_sub a b).symm

/-- Two distinct lattice points (`intBall` members) are at distance at least 1
(some coordinate differs by a nonzero integer, and every coordinate difference
is dominated by the norm). -/
private theorem p15w1_intBall_dist_ge {x y : V3}
    (hx : ∀ i : Fin 3, ∃ n : ℤ, (x i : ℝ) = (n : ℝ))
    (hy : ∀ i : Fin 3, ∃ n : ℤ, (y i : ℝ) = (n : ℝ)) (hne : x ≠ y) : 1 ≤ dist x y := by
  have hxy : (x : Fin 3 → ℝ) ≠ (y : Fin 3 → ℝ) := by
    intro hc
    apply hne
    calc x = WithLp.toLp 2 (x : Fin 3 → ℝ) := (WithLp.toLp_ofLp 2 x).symm
      _ = WithLp.toLp 2 (y : Fin 3 → ℝ) := by rw [hc]
      _ = y := WithLp.toLp_ofLp 2 y
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, (x : Fin 3 → ℝ) i ≠ (y : Fin 3 → ℝ) i := by
    by_contra hcon
    refine hxy (funext fun i => ?_)
    by_contra hij
    exact hcon ⟨i, hij⟩
  obtain ⟨nx, hnx⟩ := hx i
  obtain ⟨ny, hny⟩ := hy i
  have hne2 : (nx : ℝ) ≠ (ny : ℝ) := by
    intro hc
    exact hi (by rw [hnx, hny]; exact hc)
  have hint : (nx - ny : ℤ) ≠ 0 := by
    intro h0
    have h' : (nx : ℤ) = ny := sub_eq_zero.mp h0
    exact hne2 (by rw [h'])
  have hcoord : (1:ℝ) ≤ ((nx : ℝ) - (ny : ℝ)) ^ 2 := by
    have hab : (1:ℝ) ≤ |((nx - ny : ℤ) : ℝ)| := by
      have h := Int.abs_lt_one_iff.not.mpr hint
      exact le_of_not_gt (by exact_mod_cast h)
    have hcast : ((nx : ℝ) - (ny : ℝ)) = ((nx - ny : ℤ) : ℝ) := by push_cast; ring
    have h1 : (1:ℝ) ≤ |((nx - ny : ℤ) : ℝ)| ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hab 2)
    rw [hcast, ← sq_abs]
    exact h1
  have h2 := p15w1_coord_sq_le_norm_sq (a := x) (b := y) i
  rw [hnx, hny] at h2
  have h3 : dist x y = ‖x - y‖ := dist_eq_norm x y
  have hd : (0:ℝ) ≤ dist x y := dist_nonneg
  nlinarith [hcoord, h2, h3 ▸ h2, hd]

private theorem p15w1_BOUNDARY_VOLUME (p : V3) (k1 k2 : ℝ) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      volume.real (Metric.ball p (r + k1) \ Metric.ball p (r - k2)) ≤ C * r ^ 2 := by
  classical
  refine ⟨(Real.pi * 4 / 3) * (3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2), ?_⟩
  intro r hr1
  by_cases hk : 0 ≤ k1 + k2
  · have hRle : r - k2 ≤ r + k1 := by linarith
    have hsub : Metric.ball p (r - k2) ⊆ Metric.ball p (r + k1) :=
      Metric.ball_subset_ball hRle
    have hfin : volume (Metric.ball p (r + k1)) ≠ ⊤ := by
      rw [EuclideanSpace.volume_ball_fin_three]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top
    rw [measureReal_sdiff hsub measurableSet_ball hfin]
    have hbu : volume.real (Metric.ball p (r + k1))
        = max (r + k1) 0 ^ 3 * (Real.pi * 4 / 3) := by
      rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal (by positivity)]
    have hbl : volume.real (Metric.ball p (r - k2))
        = max (r - k2) 0 ^ 3 * (Real.pi * 4 / 3) := by
      rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal (by positivity)]
    rw [hbu, hbl]
    have hcube : max (r + k1) 0 ^ 3 - max (r - k2) 0 ^ 3
        ≤ 3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2 * r ^ 2 := by
      set u := max (r + k1) 0 with hu
      set l := max (r - k2) 0 with hl
      have hu0 : 0 ≤ u := le_max_right _ _
      have hl0 : 0 ≤ l := le_max_right _ _
      have hlu : l ≤ u := by
        rw [hu, hl]; exact max_le_max hRle (le_refl 0)
      have hub : u ≤ (|k1| + 1) * r := by
        have h1 : r + k1 ≤ r + |k1| := by
          have := le_abs_self k1; linarith
        have h2 : r + |k1| ≤ r + |k1| * r := by
          have : |k1| * 1 ≤ |k1| * r := by
            exact mul_le_mul_of_nonneg_left hr1 (abs_nonneg k1)
          nlinarith
        have h3 : r + |k1| * r = (|k1| + 1) * r := by ring
        have h0 : (0:ℝ) ≤ (|k1| + 1) * r := by positivity
        rw [hu]; exact max_le (by linarith) h0
      have hkey : ∀ a b : ℝ, max a 0 - max b 0 ≤ max (a - b) 0 := by
        intro a b
        have h : max a 0 ≤ max (a - b) 0 + max b 0 := by
          refine max_le ?_ ?_
          · have h1 : a - b ≤ max (a - b) 0 := le_max_left _ _
            have h2 : b ≤ max b 0 := le_max_left _ _
            linarith
          · have h1 : (0:ℝ) ≤ max (a - b) 0 := le_max_right _ _
            have h2 : (0:ℝ) ≤ max b 0 := le_max_right _ _
            linarith
        linarith
      have hud : u - l ≤ max (k1 + k2) 0 := by
        rw [hu, hl]
        have h := hkey (r + k1) (r - k2)
        have h2 : r + k1 - (r - k2) = k1 + k2 := by ring
        rw [h2] at h
        exact h
      have hq : u ^ 2 + u * l + l ^ 2 ≤ 3 * u ^ 2 := by
        nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hlu), sq_nonneg (u - l), hu0, hl0]
      have hM0 : 0 ≤ max (k1 + k2) 0 := le_max_right _ _
      calc u ^ 3 - l ^ 3 = (u - l) * (u ^ 2 + u * l + l ^ 2) := by ring
        _ ≤ max (k1 + k2) 0 * (3 * u ^ 2) := by
            apply mul_le_mul hud hq (by positivity) hM0
        _ ≤ max (k1 + k2) 0 * (3 * (((|k1| + 1) * r) ^ 2)) := by
            have hu2 : u ^ 2 ≤ ((|k1| + 1) * r) ^ 2 := by
              have h0 : (0:ℝ) ≤ (|k1| + 1) * r := by positivity
              exact pow_le_pow_left₀ hu0 hub 2
            have : 3 * u ^ 2 ≤ 3 * (((|k1| + 1) * r) ^ 2) := by linarith
            exact mul_le_mul_of_nonneg_left this hM0
        _ = 3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2 * r ^ 2 := by ring
    have hcpos : 0 < Real.pi * 4 / 3 := by positivity
    have hstep : max (r + k1) 0 ^ 3 * (Real.pi * 4 / 3)
        - max (r - k2) 0 ^ 3 * (Real.pi * 4 / 3)
        = (max (r + k1) 0 ^ 3 - max (r - k2) 0 ^ 3) * (Real.pi * 4 / 3) := by ring
    rw [hstep]
    calc (max (r + k1) 0 ^ 3 - max (r - k2) 0 ^ 3) * (Real.pi * 4 / 3)
        ≤ (3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2 * r ^ 2) * (Real.pi * 4 / 3) :=
          mul_le_mul_of_nonneg_right hcube hcpos.le
      _ = (Real.pi * 4 / 3) * (3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2) * r ^ 2 := by ring
  · have hk' : k1 + k2 < 0 := not_le.mp hk
    have hempty : Metric.ball p (r + k1) \ Metric.ball p (r - k2) = ∅ := by
      rw [sdiff_eq_empty]
      exact Metric.ball_subset_ball (by linarith)
    rw [hempty]
    simp only [measure_empty, Measure.real_def, ENNReal.toReal_zero]
    have h1 : max (k1 + k2) 0 = 0 := max_eq_right (not_le.mp hk).le
    have hz : (Real.pi * 4 / 3) * (3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2) * r ^ 2 = 0 := by
      rw [h1]; ring
    rw [hz]


/-- marchal3.hl:443 `CARD_BOUNDARY_INT_BALL_BOUND_1`. -/
theorem CARD_BOUNDARY_INT_BALL_BOUND_1 (x : V3) (k1 k2 : ℝ) (hk1 : 0 < k1) (hk2 : 0 < k2) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (((Nat.card ↥((intBall x (r + k1)) \ (intBall x (r - k2))) : ℕ) : ℝ)) ≤ C * r ^ 2 := by
  classical
  obtain ⟨Cv, hCv⟩ := p15w1_BOUNDARY_VOLUME x (k1 + 1 / 2) (k2 + 1 / 2)
  refine ⟨Cv / (Real.pi * 4 / 3 * (1 / 2) ^ 3), ?_⟩
  intro r hr1
  set A : Set V3 := (intBall x (r + k1)) \ (intBall x (r - k2)) with hA
  have hfinA : A.Finite := by
    refine (p15w1_intBall_finite x (r + k1)).subset ?_
    intro z hz
    rw [hA] at hz
    exact hz.1
  have hshell : (⋃ z ∈ hfinA.toFinset, Metric.ball z (1 / 2))
      ⊆ Metric.ball x (r + (k1 + 1 / 2)) \ Metric.ball x (r - (k2 + 1 / 2)) := by
    intro w hw
    simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hw
    obtain ⟨z, hzT, hwz⟩ := hw
    have hzA : z ∈ A := (Set.Finite.mem_toFinset hfinA).mp hzT
    rw [hA] at hzA
    obtain ⟨⟨hzl, hzp⟩, hzn⟩ := hzA
    have hzp' : dist z x < r + k1 := Metric.mem_ball.mp hzp
    have hwz' : dist w z < 1 / 2 := Metric.mem_ball.mp hwz
    have hzn' : z ∉ Metric.ball x (r - k2) := fun h => hzn ⟨hzl, h⟩
    have hzn2 : r - k2 ≤ dist z x := le_of_not_gt (fun h => hzn' (Metric.mem_ball.mpr h))
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball]
      calc dist w x ≤ dist w z + dist z x := dist_triangle w z x
        _ < 1 / 2 + (r + k1) := by linarith
        _ = r + (k1 + 1 / 2) := by ring
    · rw [Metric.mem_ball]
      have h1 : dist z x ≤ dist z w + dist w x := dist_triangle z w x
      rw [dist_comm z w] at h1
      linarith
  have hdisj : (hfinA.toFinset : Set V3).PairwiseDisjoint (fun z => Metric.ball z (1 / 2)) := by
    intro u hu v hv hne
    have huA : u ∈ A := (Set.Finite.mem_toFinset hfinA).mp hu
    have hvA : v ∈ A := (Set.Finite.mem_toFinset hfinA).mp hv
    rw [hA] at huA hvA
    have hdist := p15w1_intBall_dist_ge (x := u) (y := v) huA.1.1 hvA.1.1 hne
    simp only [Function.onFun]
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne'
    obtain ⟨w, hwu, hwv⟩ := Set.nonempty_iff_ne_empty.mpr hne'
    have : dist u v ≤ dist u w + dist w v := dist_triangle u w v
    rw [Metric.mem_ball] at hwu hwv
    linarith [dist_comm u w ▸ hwu]
  have hfr : ∀ z ∈ hfinA.toFinset, volume (Metric.ball z (1 / 2)) ≠ ⊤ := by
    intro z _
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hsum := measureReal_biUnion_finset (μ := volume) (s := hfinA.toFinset)
    (f := fun z => Metric.ball z (1 / 2)) hdisj (fun z _ => measurableSet_ball) hfr
  have hfshell :
      volume (Metric.ball x (r + (k1 + 1 / 2)) \ Metric.ball x (r - (k2 + 1 / 2))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.sdiff_subset))
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hle := measureReal_mono hshell hfshell (μ := volume)
  rw [hsum] at hle
  have hbv : ∀ z ∈ hfinA.toFinset, volume.real (Metric.ball z (1 / 2))
      = Real.pi * 4 / 3 * (1 / 2) ^ 3 := by
    intro z _
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1 / 2),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [Finset.sum_congr rfl hbv, Finset.sum_const, nsmul_eq_mul] at hle
  have hCv' := hCv r hr1
  have hunit : (0:ℝ) < Real.pi * 4 / 3 * (1 / 2) ^ 3 := by positivity
  have hcard : (((hfinA.toFinset.card : ℕ) : ℝ)) * (Real.pi * 4 / 3 * (1 / 2) ^ 3)
      ≤ Cv * r ^ 2 := le_trans hle hCv'
  have hnat : Nat.card ↥A = hfinA.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfinA]
  rw [hnat]
  calc ((hfinA.toFinset.card : ℕ) : ℝ)
      = (((hfinA.toFinset.card : ℕ) : ℝ) * (Real.pi * 4 / 3 * (1 / 2) ^ 3))
          / (Real.pi * 4 / 3 * (1 / 2) ^ 3) := by field_simp
    _ ≤ (Cv * r ^ 2) / (Real.pi * 4 / 3 * (1 / 2) ^ 3) :=
        div_le_div_of_nonneg_right hcard hunit.le
    _ = Cv / (Real.pi * 4 / 3 * (1 / 2) ^ 3) * r ^ 2 := by ring


/-- marchal3.hl:513 `CARD_BOUNDARY_INT_BALL_BOUND`. -/
theorem CARD_BOUNDARY_INT_BALL_BOUND (x : V3) (k1 k2 : ℝ) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (((Nat.card ↥((intBall x (r + k1)) \ (intBall x (r - k2))) : ℕ) : ℝ)) ≤ C * r ^ 2 := by
  classical
  by_cases hkpos : 0 < k1 ∧ 0 < k2
  · exact CARD_BOUNDARY_INT_BALL_BOUND_1 x k1 k2 hkpos.1 hkpos.2
  · obtain ⟨C, hC⟩ := CARD_BOUNDARY_INT_BALL_BOUND_1 x (max k1 0 + 1) (max k2 0 + 1)
      (by linarith [le_max_right k1 0]) (by linarith [le_max_right k2 0])
    refine ⟨C, fun r hr1 => ?_⟩
    have hsub : (intBall x (r + k1)) \ (intBall x (r - k2)) ⊆
        (intBall x (r + (max k1 0 + 1))) \ (intBall x (r - (max k2 0 + 1))) := by
      intro z hz
      obtain ⟨⟨hzl, hzp⟩, hzn⟩ := hz
      have hk1le : k1 ≤ max k1 0 + 1 := by linarith [le_max_left k1 0]
      have hk2ge : k2 ≤ max k2 0 + 1 := by linarith [le_max_left k2 0]
      refine ⟨⟨hzl, ?_⟩, ?_⟩
      · rw [Metric.mem_ball] at hzp ⊢
        linarith
      · intro hcon
        obtain ⟨-, hbal⟩ := hcon
        exact hzn ⟨hzl, by
          rw [Metric.mem_ball] at hbal ⊢
          linarith⟩
    have hfinB : ((intBall x (r + (max k1 0 + 1))) \ (intBall x (r - (max k2 0 + 1)))).Finite :=
      (p15w1_intBall_finite x (r + (max k1 0 + 1))).sdiff
    have hcard : ((Nat.card ↥((intBall x (r + k1)) \ (intBall x (r - k2))) : ℕ) : ℝ)
        ≤ ((Nat.card ↥((intBall x (r + (max k1 0 + 1))) \ (intBall x (r - (max k2 0 + 1)))) : ℕ) : ℝ) := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfinB)
    have hc := hC r hr1
    calc ((Nat.card ↥((intBall x (r + k1)) \ (intBall x (r - k2))) : ℕ) : ℝ)
        ≤ ((Nat.card ↥((intBall x (r + (max k1 0 + 1))) \ (intBall x (r - (max k2 0 + 1)))) : ℕ) : ℝ) := hcard
      _ ≤ C * r ^ 2 := hc


/-- Flyspeck (`marchal3.hl:610` `BOUNDARY_VOLUME`): the Lebesgue volume of a thickened
spherical shell `ball p (r + k1) \ ball p (r - k2)` grows at most quadratically in `r ≥ 1`. -/
theorem BOUNDARY_VOLUME (p : V3) (k1 k2 : ℝ) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      volume.real (Metric.ball p (r + k1) \ Metric.ball p (r - k2)) ≤ C * r ^ 2 := by
  classical
  refine ⟨(Real.pi * 4 / 3) * (3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2), ?_⟩
  intro r hr1
  by_cases hk : 0 ≤ k1 + k2
  · have hRle : r - k2 ≤ r + k1 := by linarith
    have hsub : Metric.ball p (r - k2) ⊆ Metric.ball p (r + k1) :=
      Metric.ball_subset_ball hRle
    have hfin : volume (Metric.ball p (r + k1)) ≠ ⊤ := by
      rw [EuclideanSpace.volume_ball_fin_three]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top
    rw [measureReal_sdiff hsub measurableSet_ball hfin]
    have hbu : volume.real (Metric.ball p (r + k1))
        = max (r + k1) 0 ^ 3 * (Real.pi * 4 / 3) := by
      rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal (by positivity)]
    have hbl : volume.real (Metric.ball p (r - k2))
        = max (r - k2) 0 ^ 3 * (Real.pi * 4 / 3) := by
      rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal (by positivity)]
    rw [hbu, hbl]
    have hcube : max (r + k1) 0 ^ 3 - max (r - k2) 0 ^ 3
        ≤ 3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2 * r ^ 2 := by
      set u := max (r + k1) 0 with hu
      set l := max (r - k2) 0 with hl
      have hu0 : 0 ≤ u := le_max_right _ _
      have hl0 : 0 ≤ l := le_max_right _ _
      have hlu : l ≤ u := by
        rw [hu, hl]; exact max_le_max hRle (le_refl 0)
      have hub : u ≤ (|k1| + 1) * r := by
        have h1 : r + k1 ≤ r + |k1| := by
          have := le_abs_self k1; linarith
        have h2 : r + |k1| ≤ r + |k1| * r := by
          have : |k1| * 1 ≤ |k1| * r := by
            exact mul_le_mul_of_nonneg_left hr1 (abs_nonneg k1)
          nlinarith
        have h3 : r + |k1| * r = (|k1| + 1) * r := by ring
        have h0 : (0:ℝ) ≤ (|k1| + 1) * r := by positivity
        rw [hu]; exact max_le (by linarith) h0
      have hkey : ∀ a b : ℝ, max a 0 - max b 0 ≤ max (a - b) 0 := by
        intro a b
        have h : max a 0 ≤ max (a - b) 0 + max b 0 := by
          refine max_le ?_ ?_
          · have h1 : a - b ≤ max (a - b) 0 := le_max_left _ _
            have h2 : b ≤ max b 0 := le_max_left _ _
            linarith
          · have h1 : (0:ℝ) ≤ max (a - b) 0 := le_max_right _ _
            have h2 : (0:ℝ) ≤ max b 0 := le_max_right _ _
            linarith
        linarith
      have hud : u - l ≤ max (k1 + k2) 0 := by
        rw [hu, hl]
        have h := hkey (r + k1) (r - k2)
        have h2 : r + k1 - (r - k2) = k1 + k2 := by ring
        rw [h2] at h
        exact h
      have hq : u ^ 2 + u * l + l ^ 2 ≤ 3 * u ^ 2 := by
        nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hlu), sq_nonneg (u - l), hu0, hl0]
      have hM0 : 0 ≤ max (k1 + k2) 0 := le_max_right _ _
      calc u ^ 3 - l ^ 3 = (u - l) * (u ^ 2 + u * l + l ^ 2) := by ring
        _ ≤ max (k1 + k2) 0 * (3 * u ^ 2) := by
            apply mul_le_mul hud hq (by positivity) hM0
        _ ≤ max (k1 + k2) 0 * (3 * (((|k1| + 1) * r) ^ 2)) := by
            have hu2 : u ^ 2 ≤ ((|k1| + 1) * r) ^ 2 := by
              have h0 : (0:ℝ) ≤ (|k1| + 1) * r := by positivity
              exact pow_le_pow_left₀ hu0 hub 2
            have : 3 * u ^ 2 ≤ 3 * (((|k1| + 1) * r) ^ 2) := by linarith
            exact mul_le_mul_of_nonneg_left this hM0
        _ = 3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2 * r ^ 2 := by ring
    have hcpos : 0 < Real.pi * 4 / 3 := by positivity
    have hstep : max (r + k1) 0 ^ 3 * (Real.pi * 4 / 3)
        - max (r - k2) 0 ^ 3 * (Real.pi * 4 / 3)
        = (max (r + k1) 0 ^ 3 - max (r - k2) 0 ^ 3) * (Real.pi * 4 / 3) := by ring
    rw [hstep]
    calc (max (r + k1) 0 ^ 3 - max (r - k2) 0 ^ 3) * (Real.pi * 4 / 3)
        ≤ (3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2 * r ^ 2) * (Real.pi * 4 / 3) :=
          mul_le_mul_of_nonneg_right hcube hcpos.le
      _ = (Real.pi * 4 / 3) * (3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2) * r ^ 2 := by ring
  · have hk' : k1 + k2 < 0 := not_le.mp hk
    have hempty : Metric.ball p (r + k1) \ Metric.ball p (r - k2) = ∅ := by
      rw [sdiff_eq_empty]
      exact Metric.ball_subset_ball (by linarith)
    rw [hempty]
    simp only [measure_empty, Measure.real_def, ENNReal.toReal_zero]
    have h1 : max (k1 + k2) 0 = 0 := max_eq_right (not_le.mp hk).le
    have hz : (Real.pi * 4 / 3) * (3 * max (k1 + k2) 0 * (|k1| + 1) ^ 2) * r ^ 2 = 0 := by
      rw [h1]; ring
    rw [hz]

/-- Flyspeck (`marchal3.hl:737` `PACKING_BALL_BOUNDARY`): the number of packing points in
a spherical shell `(V ∩ ball p (r + k1)) \ (V ∩ ball p (r - k2))` grows at most quadratically
in `r ≥ 1`, by placing disjoint unit balls inside the thickened shell and applying `BOUNDARY_VOLUME`. -/
theorem PACKING_BALL_BOUNDARY (V : Set V3) (p : V3) (k1 k2 : ℝ) (hp : Packing V) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r →
      (((Nat.card ↥((V ∩ Metric.ball p (r + k1)) \ (V ∩ Metric.ball p (r - k2))) : ℕ) : ℝ))
        ≤ C * r ^ 2 := by
  classical
  obtain ⟨Cv, hCv⟩ := BOUNDARY_VOLUME p (k1 + 1) (k2 + 1)
  refine ⟨Cv / (Real.pi * 4 / 3), ?_⟩
  intro r hr1
  set A : Set V3 := (V ∩ Metric.ball p (r + k1)) \ (V ∩ Metric.ball p (r - k2)) with hA
  have hfin : A.Finite := by
    refine Set.Finite.subset (hp.finite_inter_ball (r + k1 + ‖p‖ + 1)) ?_
    intro v hv
    rw [hA] at hv
    obtain ⟨⟨hvV, hvp⟩, -⟩ := hv
    refine ⟨hvV, ?_⟩
    rw [Metric.mem_ball] at hvp ⊢
    have hpd : dist p 0 = ‖p‖ := by rw [dist_eq_norm, sub_zero]
    calc dist v 0 ≤ dist v p + dist p 0 := dist_triangle v p 0
      _ < r + k1 + ‖p‖ + 1 := by rw [hpd]; linarith
  have hshell : (⋃ v ∈ hfin.toFinset, Metric.ball v 1)
      ⊆ Metric.ball p (r + (k1 + 1)) \ Metric.ball p (r - (k2 + 1)) := by
    intro w hw
    simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hw
    obtain ⟨v, hvT, hwv⟩ := hw
    have hvA : v ∈ A := (Set.Finite.mem_toFinset hfin).mp hvT
    rw [hA] at hvA
    obtain ⟨⟨hvV, hvp⟩, hvn⟩ := hvA
    have hvp' : dist v p < r + k1 := Metric.mem_ball.mp hvp
    have hwv' : dist w v < 1 := Metric.mem_ball.mp hwv
    have hvn' : v ∉ Metric.ball p (r - k2) := fun h => hvn ⟨hvV, h⟩
    have hvn2 : r - k2 ≤ dist v p := le_of_not_gt (fun h => hvn' (Metric.mem_ball.mpr h))
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball]
      calc dist w p ≤ dist w v + dist v p := dist_triangle w v p
        _ < 1 + (r + k1) := by linarith
        _ = r + (k1 + 1) := by ring
    · rw [Metric.mem_ball]
      have h1 : dist v p ≤ dist v w + dist w p := dist_triangle v w p
      rw [dist_comm v w] at h1
      linarith
  have hdisj : (hfin.toFinset : Set V3).PairwiseDisjoint (fun v => Metric.ball v 1) := by
    intro u hu v hv hne
    have huA : u ∈ A := (Set.Finite.mem_toFinset hfin).mp hu
    have hvA : v ∈ A := (Set.Finite.mem_toFinset hfin).mp hv
    have hdist := hp.dist_ge_two (by rw [hA] at huA; exact huA.1.1)
      (by rw [hA] at hvA; exact hvA.1.1) hne
    simp only [Function.onFun]
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne'
    obtain ⟨w, hwu, hwv⟩ := Set.nonempty_iff_ne_empty.mpr hne'
    have : dist u v ≤ dist u w + dist w v := dist_triangle u w v
    rw [Metric.mem_ball] at hwu hwv
    linarith [dist_comm u w ▸ hwu]
  have hfr : ∀ v ∈ hfin.toFinset, volume (Metric.ball v 1) ≠ ⊤ := by
    intro v _
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hsum := measureReal_biUnion_finset (μ := volume) (s := hfin.toFinset)
    (f := fun v => Metric.ball v 1) hdisj (fun v _ => measurableSet_ball) hfr
  have hfshell : volume (Metric.ball p (r + (k1 + 1)) \ Metric.ball p (r - (k2 + 1))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.sdiff_subset))
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hle := measureReal_mono hshell hfshell (μ := volume)
  rw [hsum] at hle
  have hbv : ∀ v ∈ hfin.toFinset, volume.real (Metric.ball v 1) = Real.pi * 4 / 3 := by
    intro v _
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1),
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
  rw [Finset.sum_congr rfl hbv, Finset.sum_const, nsmul_eq_mul] at hle
  have hCv' := hCv r hr1
  have h4 : (0:ℝ) < Real.pi * 4 / 3 := by positivity
  have hcard : (((hfin.toFinset.card : ℕ) : ℝ)) * (Real.pi * 4 / 3)
      ≤ Cv * r ^ 2 := le_trans hle hCv'
  have hnat : Nat.card ↥A = hfin.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  rw [hnat]
  calc ((hfin.toFinset.card : ℕ) : ℝ)
      = (((hfin.toFinset.card : ℕ) : ℝ) * (Real.pi * 4 / 3)) / (Real.pi * 4 / 3) := by
        field_simp
    _ ≤ (Cv * r ^ 2) / (Real.pi * 4 / 3) := by
        exact div_le_div_of_nonneg_right hcard h4.le
    _ = Cv / (Real.pi * 4 / 3) * r ^ 2 := by ring

/-- `HL_2` inside PA15's prefix (`HL_2` itself is declared later in the file):
`hl [u, v] = dist u v / 2` (private copy of the `HL_2` body). -/
private theorem p15_hl_pair2 (u v : V3) : hl [u, v] = dist u v / 2 := by
  have hset : setOfList [u, v] = ({u, v} : Set V3) := by
    ext x
    simp [setOfList]
  have hcc : circumcenter ({u, v} : Set V3) = midpoint ℝ u v := CIRCUMCENTER_2 u v
  have hexi : ∃ c : ℝ, ∀ w ∈ ({u, v} : Set V3),
      c = dist (circumcenter ({u, v} : Set V3)) w := by
    refine ⟨dist (midpoint ℝ u v) u, ?_⟩
    rw [hcc]
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw'
    · rfl
    · rcases Set.mem_singleton_iff.mp hw' with rfl
      simp
  have key : radV ({u, v} : Set V3) = dist (circumcenter ({u, v} : Set V3)) u :=
    (Classical.epsilon_spec (p := fun c : ℝ => ∀ w ∈ ({u, v} : Set V3),
      c = dist (circumcenter ({u, v} : Set V3)) w) hexi) u (Set.mem_insert u {v})
  have hhl : hl [u, v] = dist (circumcenter ({u, v} : Set V3)) u := by
    show radV (setOfList [u, v]) = _
    rw [hset, key]
  rw [hhl, hcc]
  simp
  ring

/-- `hl` of a pair inside PA15's prefix (`HL_2` is declared later in the file,
and `MCELL_SUBSET_BALL_4` needs it earlier): private copy of the `HL_2` body. -/
private theorem p15_omega_dist_hdA (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (j : ℕ) (hj : j ≤ 3) :
    dist (hdV ul) (omegaListN V ul j) < 2 := by
  obtain ⟨y, hyV, hyd⟩ := hs (omegaListN V ul j)
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · rw [h0, omegaListN, dist_self]
    norm_num
  · have hmem := OMEGA_LIST_N_IN_VORONOI_LIST V ul 3 j hb hj
    rw [voronoiList, voronoiSet] at hmem
    have hmemF : (voronoiClosed V (hdV ul) : Set V3) ∈
        {x | ∃ v ∈ setOfList (truncateSimplex j ul), voronoiClosed V v = x} :=
      ⟨hdV ul, by
        rw [← HD_TRUNCATE_SIMPLEX ul j (by rw [hb.1]; omega)]
        exact HD_IN_SET_OF_LIST (truncateSimplex j ul)
          (by rw [LENGTH_TRUNCATE_SIMPLEX j ul (by rw [hb.1]; omega)]; omega), rfl⟩
    have has := Set.sInter_subset_of_mem hmemF hmem
    have h1 : dist (omegaListN V ul j) (hdV ul) ≤ dist (omegaListN V ul j) y := by
      simpa only [voronoiClosed, Set.mem_setOf_eq] using has y hyV
    rw [dist_comm]
    linarith

/-- `VOL_POS_LT_AFF_DIM_3` (AJRIPQN.hl:42-60) inside PA15's prefix (private
copy of `PackingAuto17.volPosLtAffDim3_p17`, which is not importable). -/
private theorem p15_volPosAffDim3 (S : Set V3) (hs : MeasurableSet S)
    (hv : 0 < volume S) : affDim S = 3 := by
  rcases Set.eq_empty_or_nonempty S with rfl | hne
  · rw [measure_empty] at hv
    exact absurd hv (by norm_num)
  · by_contra hcon
    have hne' : S ≠ ∅ := (Set.nonempty_iff_ne_empty).mp hne
    have hfr : (Module.finrank ℝ (vectorSpan ℝ S) : ℤ) = affDim S := by
      rw [affDim, if_neg hne']
    have hV3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
    have hle : Module.finrank ℝ (vectorSpan ℝ S) ≤ 3 := by
      simpa [hV3] using Submodule.finrank_le (vectorSpan ℝ S)
    rcases Nat.lt_or_ge (Module.finrank ℝ (vectorSpan ℝ S)) 3 with hlt' | h3
    · have htop : (vectorSpan ℝ S : Submodule ℝ V3) ≠ ⊤ := by
        intro htop
        rw [htop] at hlt'
        simp [finrank_top, hV3] at hlt'
      have htop_aff : (affineSpan ℝ S : AffineSubspace ℝ V3) ≠ ⊤ := by
        intro hE
        exact htop (AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V3 V3 hE)
      have h0 : volume ((affineSpan ℝ S : AffineSubspace ℝ V3) : Set V3) = 0 :=
        MeasureTheory.Measure.addHaar_affineSubspace volume (affineSpan ℝ S) htop_aff
      have hmono : volume S ≤ volume ((affineSpan ℝ S : AffineSubspace ℝ V3) : Set V3) :=
        measure_mono (subset_affineSpan ℝ S)
      rw [h0] at hmono
      exact absurd hmono (not_le.mpr hv)
    · exact hcon (by rw [← hfr]; exact_mod_cast le_antisymm hle h3)

/-- Flyspeck (`marchal3.hl:831` `MCELL_SUBSET_BALL_4`): every Marchal cell `X ∈ mcellSet V`
of a saturated packing is contained in an open ball of radius `4` around some point `p`. -/
theorem MCELL_SUBSET_BALL_4 (V : Set V3) (X : Set V3) (hp : Packing V) (hs : saturated V)
    (hm : X ∈ mcellSet V) : ∃ p : V3, X ⊆ Metric.ball p 4 := by
  classical
  obtain ⟨i, ul, hX, hb⟩ := hm
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hb
  have hsethd : hdV ul ∈ setOfList ul := HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega)
  have hlist4 : setOfList ul ⊆ Metric.ball (hdV ul) 4 := p15_barV3ImpFinite2 hp hs hb hsethd
  have hrog : rogers V ul ⊆ Metric.ball (hdV ul) 4 := by
    rw [ROGERS_EXPLICIT V ul hs hp hb]
    refine convexHull_min ?_ (convex_ball _ _)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [Metric.mem_ball, dist_self]; norm_num
    · exact Metric.mem_ball.mpr (by
        have h := p15_omega_dist_hdA V ul hp hs hb 1 (by norm_num)
        rw [dist_comm]; linarith)
    · exact Metric.mem_ball.mpr (by
        have h := p15_omega_dist_hdA V ul hp hs hb 2 (by norm_num)
        rw [dist_comm]; linarith)
    · exact Metric.mem_ball.mpr (by
        have h := p15_omega_dist_hdA V ul hp hs hb 3 (by norm_num)
        rw [dist_comm]; linarith)
  by_cases h0 : i = 0
  · refine ⟨hdV ul, ?_⟩
    have hX0 : X = mcell0 V ul := by rw [hX, h0]; exact (MCELL_EXPLICIT 0 V ul).1
    rw [hX0, mcell0]
    exact fun x hx => hrog hx.1
  by_cases h1 : i = 1
  · refine ⟨hdV ul, ?_⟩
    have hX1 : X = mcell1 V ul := by rw [hX, h1]; exact (MCELL_EXPLICIT 1 V ul).2.1
    rw [hX1, mcell1]
    by_cases hc : Real.sqrt 2 ≤ hl ul
    · rw [if_pos hc]
      exact fun x hx => hrog hx.1.1
    · rw [if_neg hc]
      exact Set.empty_subset _
  by_cases h2 : i = 2
  · -- i = 2: the two mutual `rconeGe` bounds sum to a diameter bound
    refine ⟨hdV ul, ?_⟩
    have hX2 : X = mcell2 V ul := by rw [hX, h2]; exact (MCELL_EXPLICIT 2 V ul).2.2.1
    rw [hX2, mcell2]
    by_cases hc : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
    · rw [if_pos hc]
      have hhd : hdV ul = u0 := by rw [hul]; rfl
      have htail : hdV ul.tail = u1 := by rw [hul]; rfl
      have htr1 : truncateSimplex 1 ul = [u0, u1] := by
        rw [hul]; exact (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2
      have ha_val : hl (truncateSimplex 1 ul) / Real.sqrt 2
          = dist u0 u1 / (2 * Real.sqrt 2) := by
        rw [htr1, p15_hl_pair2]
        ring
      have hsubV : setOfList ul ⊆ V := BARV_SUBSET V 3 ul hb
      have hu0V : u0 ∈ V := hsubV (by rw [hul]; simp [setOfList])
      have hu1V : u1 ∈ V := hsubV (by rw [hul]; simp [setOfList])
      have hu0u1 : u0 ≠ u1 := by
        intro hEq
        have hinit : initialSublist [u0, u1] ul := by
          rw [hul]; exact ⟨[u2, u3], rfl⟩
        have hnd : voronoiNondg V [u0, u1] := hb.2 [u0, u1] ⟨hinit, by simp⟩
        obtain ⟨-, -, hdim⟩ := hnd
        have hlen : (([u0, u1] : List V3).length : ℤ) = 2 := by simp
        rw [hlen] at hdim
        have hdim2 : affDim (voronoiList V [u0, u1]) = 2 := by linarith
        rw [hEq] at hdim2
        have hvl : voronoiList V [u1, u1] = voronoiClosed V u1 := by
          have hset : setOfList [u1, u1] = ({u1} : Set V3) := by
            ext y; simp [setOfList]
          rw [voronoiList, hset, VORONOI_SET_SING]
        rw [hvl] at hdim2
        have hmeas : MeasurableSet (voronoiClosed V u1) :=
          (CLOSED_VORONOI_CLOSED V u1).measurableSet
        have hvpos : 0 < volume (voronoiClosed V u1) := by
          have hb1 : Metric.ball u1 1 ⊆ voronoiClosed V u1 := by
            intro y hy
            simp only [voronoiClosed, Set.mem_setOf_eq]
            intro w hw
            rw [Metric.mem_ball] at hy
            rcases eq_or_ne w u1 with rfl | hne
            · exact le_refl _
            · have h2' : 2 ≤ dist w u1 := Packing.dist_ge_two hp hw hu1V hne
              have h3' : dist w u1 ≤ dist w y + dist y u1 := dist_triangle w y u1
              have hy' : dist y u1 < 1 := hy
              have h4 : dist w y = dist y w := dist_comm w y
              linarith
          have hmono := measure_mono hb1 (μ := volume)
          have hbpos : 0 < volume (Metric.ball u1 1) := by
            rw [EuclideanSpace.volume_ball_fin_three]
            refine ENNReal.mul_pos ?_ ?_
            · simp
            · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          exact lt_of_lt_of_le hbpos hmono
        have h3 := p15_volPosAffDim3 (voronoiClosed V u1) hmeas hvpos
        rw [h3] at hdim2
        norm_num at hdim2
      have hdpos : 0 < dist u0 u1 := by
        have h2' : 2 ≤ dist u0 u1 := Packing.dist_ge_two hp hu0V hu1V hu0u1
        linarith
      intro x hx
      simp only [rconeGe, Set.mem_inter_iff, Set.mem_setOf_eq] at hx
      obtain ⟨⟨hx1, hx2⟩, -⟩ := hx
      rw [hhd, htail] at hx1 hx2
      rw [ha_val] at hx1 hx2
      -- dot identity: the two cone dots sum to ‖u1-u0‖²
      have hdot : (x - u0) ⬝ᵥ (u1 - u0) + (x - u1) ⬝ᵥ (u0 - u1)
          = (u1 - u0) ⬝ᵥ (u1 - u0) := by
        simp only [dotProduct, PiLp.sub_apply, Pi.sub_apply, Fin.sum_univ_three]
        ring
      have hdist_norm : dist u0 u1 = ‖u1 - u0‖ := by
        rw [dist_comm, dist_eq_norm]
      have hvv : (u1 - u0) ⬝ᵥ (u1 - u0) = dist u0 u1 ^ 2 := by
        have h1 : (u1 - u0) ⬝ᵥ (u1 - u0) = ‖u1 - u0‖ ^ 2 := by
          rw [← inner_eq_dot]
          exact real_inner_self_eq_norm_sq _
        rw [h1, hdist_norm]
      have hsum : dist x u0 * dist u1 u0 * (dist u0 u1 / (2 * Real.sqrt 2))
          + dist x u1 * dist u0 u1 * (dist u0 u1 / (2 * Real.sqrt 2))
          ≤ (u1 - u0) ⬝ᵥ (u1 - u0) := by
        rw [← hdot]
        linarith [hx1, hx2]
      rw [hvv] at hsum
      have hd10 : dist u1 u0 = dist u0 u1 := dist_comm u1 u0
      rw [hd10] at hsum
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      set c := dist u0 u1 * (dist u0 u1 / (2 * Real.sqrt 2)) with hcdef
      have hcpos : 0 < c := by
        rw [hcdef]
        have h2' : 0 < dist u0 u1 / (2 * Real.sqrt 2) := by positivity
        exact mul_pos hdpos h2'
      have hkey : (dist x u0 + dist x u1) * c ≤ dist u0 u1 ^ 2 := by
        have heq : dist x u0 * dist u0 u1 * (dist u0 u1 / (2 * Real.sqrt 2))
            + dist x u1 * dist u0 u1 * (dist u0 u1 / (2 * Real.sqrt 2))
            = (dist x u0 + dist x u1) * c := by
          rw [hcdef]; ring
        linarith [hsum, heq]
      have hcval : dist u0 u1 ^ 2 = c * (2 * Real.sqrt 2) := by
        rw [hcdef]
        field_simp
      have hdx : dist x u0 + dist x u1 ≤ 2 * Real.sqrt 2 := by
        have h1 : (dist x u0 + dist x u1) * c ≤ (2 * Real.sqrt 2) * c := by
          rw [hcval] at hkey
          linarith [hkey]
        exact le_of_mul_le_mul_right h1 hcpos
      rw [Metric.mem_ball, hhd]
      have h4 : 2 * Real.sqrt 2 < 4 := by
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have hnon : 0 ≤ dist x u1 := dist_nonneg
      linarith
    · rw [if_neg hc]
      exact Set.empty_subset _
  by_cases h3 : i = 3
  · refine ⟨hdV ul, ?_⟩
    have hX3 : X = mcell3 V ul := by rw [hX, h3]; exact (MCELL_EXPLICIT 3 V ul).2.2.2.1
    rw [hX3, mcell3]
    by_cases hc : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
    · rw [if_pos hc]
      obtain ⟨s, -, hdist, hseq⟩ := MXI_EXPLICIT V ul u0 u1 u2 u3 hs hp hb hul hc.1 hc.2
      refine convexHull_min ?_ (convex_ball _ _)
      intro z hz
      rcases hz with hz | hz
      · exact hlist4 (SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul 2 (by rw [hb.1]; norm_num) hz)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        rw [← hseq, Metric.mem_ball, dist_comm, hdist]
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    · rw [if_neg hc]
      exact Set.empty_subset _
  · have h4 : 4 ≤ i := by omega
    refine ⟨hdV ul, ?_⟩
    have hX4 : X = mcell4 V ul := by
      rw [hX]
      exact (MCELL_EXPLICIT i V ul).2.2.2.2 h4
    rw [hX4, mcell4]
    by_cases hc : hl ul < Real.sqrt 2
    · rw [if_pos hc]
      refine convexHull_min ?_ (convex_ball _ _)
      intro z hz
      exact hlist4 hz
    · rw [if_neg hc]
      exact Set.empty_subset _

/-- private `p15_` helper for the future `MCELL_SUBSET_BALL_4` fill (wave 2C):
every omega point of a `barV V 3` list sits strictly within distance `2` of the
head — the Rogers hull vertices all lie in `closedBall (hdV ul) 2`. Route:
`OMEGA_LIST_N_IN_VORONOI_LIST` + `voronoiSet` as a closed-voronoi sInter over
the truncation (the `ROGERS_SUBSET_VORONOI_CLOSED` pattern) + saturation. -/
theorem p15_omega_dist_hd (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (j : ℕ) (hj : j ≤ 3) :
    dist (hdV ul) (omegaListN V ul j) < 2 := by
  obtain ⟨y, hyV, hyd⟩ := hs (omegaListN V ul j)
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · rw [h0, omegaListN, dist_self]
    norm_num
  · have hmem := OMEGA_LIST_N_IN_VORONOI_LIST V ul 3 j hb hj
    rw [voronoiList, voronoiSet] at hmem
    have hmemF : (voronoiClosed V (hdV ul) : Set V3) ∈
        {x | ∃ v ∈ setOfList (truncateSimplex j ul), voronoiClosed V v = x} :=
      ⟨hdV ul, by
        rw [← HD_TRUNCATE_SIMPLEX ul j (by rw [hb.1]; omega)]
        exact HD_IN_SET_OF_LIST (truncateSimplex j ul)
          (by rw [LENGTH_TRUNCATE_SIMPLEX j ul (by rw [hb.1]; omega)]; omega), rfl⟩
    have has := Set.sInter_subset_of_mem hmemF hmem
    have h1 : dist (omegaListN V ul j) (hdV ul) ≤ dist (omegaListN V ul j) y := by
      simpa only [voronoiClosed, Set.mem_setOf_eq] using has y hyV
    rw [dist_comm]
    linarith

end Kepler.Text
