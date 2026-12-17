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
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary
public import Kepler.Text.Packing.MarchalCells.SmallestAngle
public import Kepler.Text.Packing.MarchalCells.CellRigidity
public import Kepler.Text.Packing.MarchalCells.DihedralSymmetry

@[expose] public section

/-!
# Marchal Cells: Cell Vertex Cardinality and `gammaX` Uniform Bounds

Flyspeck source: `packing/marchal3.hl` (lines 5833–6809).

Defines `gammaY` and proves ordered/unordered pair-sum halving (`BETA_SET_2_THM`,
`SUM_PAIR_2_SET`), vertex and incident-cell cardinality bounds (`CARD_LIST_klemma*`,
`BOUNDS_VGEN_klemma`, `BOUNDS_V4_klemma`, `CARD_MCELL_CONTAINS_POINT_klemma`),
edge containment and finiteness (`MCELL_SUBSET_BALL8_2`, `EDGEX_SUBSET_MCELL`,
`CRITICAL_EDGEX_SUBSET_MCELL`, `FINITE_VX`, `CARD_EDGEX_LE_16`), and uniform
upper bounds on `gammaY` and `gammaX` (`gamma_y_pos_le`, `gamma_y_lmfun_bound2`,
`BOUND_GAMMA_X_lmfun`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## marchal3.hl:5833-6809: gammaY, beta bookkeeping, klemma counting kit -/

/-- marchal3.hl:5833 `gammaY`: the per-edge contribution `dihX * f (hl [u;v])`
on `edgeX V X` (zero off `edgeX`); the HOL pattern abstraction `\{u,v}. ...`
is rendered through `pairOf`. -/
noncomputable def gammaY (V : Set V3) (X : Set V3) (f : ℝ → ℝ) : Set V3 → ℝ :=
  fun e => if e ∈ edgeX V X then
    dihX V X (pairOf e) * f (hl [(pairOf e).1, (pairOf e).2])
  else 0

/-- marchal3.hl:5844 `BETA_SET_2_THM`. -/
theorem BETA_SET_2_THM {β : Type*} [Nonempty β] (g : Set V3 → β) (u0 v0 : V3) :
    patternPair (fun u v => g {u, v}) {u0, v0} = g {u0, v0} :=
  pre_beta _ _ _ ⟨g, fun _ _ => rfl⟩

/-- marchal3.hl:5854 `SUM_PAIR_2_SET` (PROVED, lane pa15-nli5: the ordered
pair sum over `s ×ˢ s` is fibered over the unordered pair `{p.1, p.2}`, each
fiber being exactly the two orderings; the private PA18 twin
`p18_sum_pair_2_set` proved the same statement, this is the PA15 copy). -/
theorem SUM_PAIR_2_SET (f : Set V3 → ℝ) (s : Set V3) (d : ℝ) (hs : s.Finite) :
    setSum {p : V3 × V3 | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ d}
        (fun p => f {p.1, p.2}) =
      2 * setSum {e : Set V3 | ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ dist m n ≤ d ∧ e = {m, n}} f := by
  classical
  set O : Set (V3 × V3) := {p : V3 × V3 | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ d}
    with hOdef
  set E : Set (Set V3) := {e : Set V3 | ∃ m ∈ s, ∃ n ∈ s, m ≠ n ∧ dist m n ≤ d ∧ e = {m, n}}
    with hEdef
  have hOsub : O ⊆ s ×ˢ s := fun p hp => ⟨hp.1, hp.2.1⟩
  have hOfin : O.Finite := (hs.prod hs).subset hOsub
  have hEeq : E = (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' O := by
    ext e
    simp only [hEdef, hOdef, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨m, hm, n, hn, hne, hdle, rfl⟩
      exact ⟨(m, n), ⟨hm, hn, hne, hdle⟩, rfl⟩
    · rintro ⟨p, ⟨hm, hn, hne, hdle⟩, rfl⟩
      exact ⟨p.1, hm, p.2, hn, hne, hdle, rfl⟩
  have hEfin : E.Finite := by rw [hEeq]; exact hOfin.image _
  have hEtf : hEfin.toFinset = hOfin.toFinset.image (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) := by
    ext e
    rw [Set.Finite.mem_toFinset hEfin, hEeq, Set.mem_image, Finset.mem_image]
    simp only [← Set.Finite.mem_toFinset hOfin]
  have hfib : setSum O (fun p => f ({p.1, p.2} : Set V3))
      = ∑ e ∈ hEfin.toFinset,
        ∑ p ∈ hOfin.toFinset.filter
          (fun p => ({p.1, p.2} : Set V3) = e), f ({p.1, p.2} : Set V3) := by
    have himg : ∀ p ∈ O, ({p.1, p.2} : Set V3) ∈ E := fun p hp => by
      rw [hEeq]; exact ⟨p, hp, rfl⟩
    rw [setSum, dif_pos hOfin, hEtf]
    exact (Finset.sum_fiberwise_of_maps_to
      (t := hOfin.toFinset.image (fun p : V3 × V3 => ({p.1, p.2} : Set V3)))
      (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      (fun p => f ({p.1, p.2} : Set V3))).symm
  have hinner : ∀ e ∈ E,
      ∑ p ∈ hOfin.toFinset.filter (fun p => ({p.1, p.2} : Set V3) = e),
        f ({p.1, p.2} : Set V3) = 2 * f e := by
    intro e he
    have him : e ∈ (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' O := by
      rw [← hEeq]; exact he
    rw [Set.mem_image] at him
    obtain ⟨p0, hp0, rfl⟩ := him
    obtain ⟨hm, hn, hne, hdle⟩ := hp0
    have hmO1 : (p0.1, p0.2) ∈ O := ⟨hm, hn, hne, hdle⟩
    have hmO2 : (p0.2, p0.1) ∈ O :=
      ⟨hn, hm, fun h => hne h.symm, by rw [dist_comm]; exact hdle⟩
    have hcomm : ({p0.2, p0.1} : Set V3) = ({p0.1, p0.2} : Set V3) := by
      ext x
      simp
      tauto
    have hsub : hOfin.toFinset.filter
        (fun p => ({p.1, p.2} : Set V3) = ({p0.1, p0.2} : Set V3)) ⊆
        insert (p0.1, p0.2) ({(p0.2, p0.1)} : Finset (V3 × V3)) := by
      intro p hp
      have hpm : p ∈ O :=
        (Set.Finite.mem_toFinset hOfin).mp (Finset.mem_filter.mp hp).1
      have hpe : ({p.1, p.2} : Set V3) = ({p0.1, p0.2} : Set V3) :=
        (Finset.mem_filter.mp hp).2
      have hmemb2 : p.2 ∈ ({p0.1, p0.2} : Set V3) := by rw [← hpe]; simp
      have hmemb1 : p.1 ∈ ({p0.1, p0.2} : Set V3) := by rw [← hpe]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmemb1 hmemb2
      rcases hmemb2 with h21 | h22
      · rcases hmemb1 with h11 | h12
        · exact absurd (h11.trans h21.symm) hpm.2.2.1
        · exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_singleton.mpr (Prod.ext h12 h21)))
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext (by
          rcases hmemb1 with h11 | h12
          · exact h11
          · exact absurd (h12.trans h22.symm) hpm.2.2.1) h22))
    have hsup : insert (p0.1, p0.2) ({(p0.2, p0.1)} : Finset (V3 × V3)) ⊆
        hOfin.toFinset.filter
          (fun p => ({p.1, p.2} : Set V3) = ({p0.1, p0.2} : Set V3)) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with hp1 | hp2
      · subst hp1
        exact Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset hOfin).mpr hmO1, rfl⟩
      · rw [Finset.mem_singleton] at hp2
        subst hp2
        exact Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset hOfin).mpr hmO2, hcomm⟩
    have hne' : ((p0.1, p0.2) : V3 × V3) ∉ ({(p0.2, p0.1)} : Finset (V3 × V3)) := by
      intro hcon
      exact hne ((Prod.mk.injEq _ _ _ _).mp (Finset.mem_singleton.mp hcon)).1
    have heqf : hOfin.toFinset.filter
        (fun p => ({p.1, p.2} : Set V3) = ({p0.1, p0.2} : Set V3)) =
        insert (p0.1, p0.2) ({(p0.2, p0.1)} : Finset (V3 × V3)) :=
      Finset.ext fun p => ⟨fun hp => hsub hp, fun hp => hsup hp⟩
    rw [heqf, Finset.sum_insert hne', Finset.sum_singleton, hcomm]
    ring
  rw [hfib]
  have hstep : ∀ e ∈ hEfin.toFinset,
      ∑ p ∈ hOfin.toFinset.filter (fun p => ({p.1, p.2} : Set V3) = e),
        f ({p.1, p.2} : Set V3) = 2 * f e := fun e he =>
    hinner e ((Set.Finite.mem_toFinset hEfin).mp he)
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  rw [setSum, dif_pos hEfin]

/-- marchal3.hl:5893 `H0_LT_SQRT2`. -/
theorem H0_LT_SQRT2 : h0 < Real.sqrt 2 := by
  have h2 : ((1.26 : ℝ) ^ 2) < 2 := by norm_num
  have := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1.26 ^ 2) h2
  rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1.26)] at this

/-- marchal3.hl:5902 `gamma_y_pos_le`. -/
theorem gamma_y_pos_le (V : Set V3) (X : Set V3) (e : Set V3) (hp : Packing V)
    (hs : saturated V) (hm : X ∈ mcellSet V) (he : e ∈ edgeX V X) :
    0 ≤ gammaY V X lmfun e := by
  unfold gammaY
  by_cases hX : e ∈ edgeX V X
  · simp only [if_pos hX]
    exact mul_nonneg (DIHX_RANGE V X _ _).1 (lmfun_pos_le _)
  · simp only [if_neg hX]
    exact le_refl 0

/-- marchal3.hl:5944 `CARD_LIST_klemma`. -/
theorem CARD_LIST_klemma {α : Type*} (s : Set α) (t : Set (List α)) (hs : s.Finite)
    (ht : t.Finite) :
    Nat.card {y : List α | ∃ u0 ∈ s, ∃ y1 ∈ t, y = u0 :: y1} = Nat.card s * Nat.card t := by
  have heq : {y : List α | ∃ u0 ∈ s, ∃ y1 ∈ t, y = u0 :: y1}
      = (fun p : α × List α => p.1 :: p.2) '' (s ×ˢ t) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_prod]
    constructor
    · rintro ⟨u0, hu0, y1, hy1, rfl⟩
      exact ⟨(u0, y1), ⟨hu0, hy1⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  rw [heq, p15_card_image _ _ (fun p _ q _ h => by
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2)]
  rw [Nat.card_congr (Equiv.Set.prod s t), Nat.card_prod]

/-- marchal3.hl:5976 `CARD_LIST_klemma_2`. -/
theorem CARD_LIST_klemma_2 {α : Type*} (s : Set α) (t : Set (List α)) (hs : s.Finite)
    (ht : t.Finite) :
    Nat.card {y : List α | ∃ u0 ∈ s, ∃ y1 ∈ t, y = u0 :: y1} = Nat.card s * Nat.card t := by
  have heq : {y : List α | ∃ u0 ∈ s, ∃ y1 ∈ t, y = u0 :: y1}
      = (fun p : α × List α => p.1 :: p.2) '' (s ×ˢ t) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_prod]
    constructor
    · rintro ⟨u0, hu0, y1, hy1, rfl⟩
      exact ⟨(u0, y1), ⟨hu0, hy1⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  rw [heq, p15_card_image _ _ (fun p _ q _ h => by
    exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2)]
  rw [Nat.card_congr (Equiv.Set.prod s t), Nat.card_prod]

/-- marchal3.hl:6019 `CARD_LIST_4_klemma`. -/
theorem CARD_LIST_4_klemma {α : Type*} (s : Set α) (hs : s.Finite) :
    Nat.card {y : List α | ∃ u0 ∈ s, ∃ u1 ∈ s, ∃ u2 ∈ s, ∃ u3 ∈ s, y = [u0, u1, u2, u3]}
      = Nat.card s * Nat.card s * Nat.card s * Nat.card s := by
  have heq : {y : List α | ∃ u0 ∈ s, ∃ u1 ∈ s, ∃ u2 ∈ s, ∃ u3 ∈ s, y = [u0, u1, u2, u3]}
      = (fun p : ((α × α) × α) × α => [p.1.1.1, p.1.1.2, p.1.2, p.2]) ''
          ((s ×ˢ s) ×ˢ s) ×ˢ s := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_prod]
    constructor
    · rintro ⟨u0, hu0, u1, hu1, u2, hu2, u3, hu3, rfl⟩
      exact ⟨(((u0, u1), u2), u3), ⟨⟨⟨hu0, hu1⟩, hu2⟩, hu3⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.1.1, hp.1.1.1, p.1.1.2, hp.1.1.2, p.1.2, hp.1.2, p.2, hp.2, rfl⟩
  rw [heq, p15_card_image _ _ (fun p _ q _ h => by
    have h' : [p.1.1.1, p.1.1.2, p.1.2, p.2] = [q.1.1.1, q.1.1.2, q.1.2, q.2] := h
    have h1 := List.cons.inj h'
    have h2 := List.cons.inj h1.2
    have h3 := List.cons.inj h2.2
    have h4 := List.cons.inj h3.2
    exact Prod.ext (Prod.ext (Prod.ext h1.1 h2.1) h3.1) h4.1)]
  rw [Nat.card_congr (Equiv.Set.prod ((s ×ˢ s) ×ˢ s) s), Nat.card_prod,
    Nat.card_congr (Equiv.Set.prod (s ×ˢ s) s), Nat.card_prod,
    Nat.card_congr (Equiv.Set.prod s s), Nat.card_prod]

/-- marchal3.hl:6065 `BOUNDS_VGEN_klemma` (PROVED, lane pa15-nli5: the
`Packing.finite_inter_ball` volume-count argument with center `u0`; the unit
balls are pairwise disjoint and sit in `ball u0 (r+1)`, so the count is at
most the ball-volume ratio `(r+1)^3`). -/
theorem BOUNDS_VGEN_klemma (u0 : V3) (V : Set V3) (r : ℝ) (hr : 0 ≤ r) (hp : Packing V) :
    ((Nat.card ↥(V ∩ Metric.ball u0 r) : ℕ) : ℝ) ≤ (r + 1) ^ 3 := by
  classical
  have key : ∀ T : Finset V3, (∀ v ∈ T, v ∈ V ∩ Metric.ball u0 r) →
      (T.card : ℝ) ≤ (r + 1) ^ 3 := by
    intro T hT
    have hdisj : (T : Set V3).PairwiseDisjoint (fun v => Metric.ball v 1) := by
      intro u hu v hv hne
      have hdist := hp.dist_ge_two (hT u hu).1 (hT v hv).1 hne
      simp only [Function.onFun]
      rw [disjoint_iff_inter_eq_empty]
      by_contra hne'
      obtain ⟨w, hwu, hwv⟩ := Set.nonempty_iff_ne_empty.mpr hne'
      have : dist u v ≤ dist u w + dist w v := dist_triangle u w v
      rw [Metric.mem_ball] at hwu hwv
      linarith [dist_comm u w ▸ hwu]
    have hsub : (⋃ v ∈ T, Metric.ball v 1) ⊆ Metric.ball u0 (r + 1) := by
      intro w hw
      simp only [mem_iUnion, exists_prop] at hw
      obtain ⟨v, hvT, hwv⟩ := hw
      have hvr : dist v u0 < r := Metric.mem_ball.mp (hT v hvT).2
      rw [Metric.mem_ball] at hwv ⊢
      calc dist w u0 ≤ dist w v + dist v u0 := dist_triangle w v u0
      _ < 1 + r := by linarith
      _ = r + 1 := by ring
    have hmeas : ∀ v ∈ T, MeasurableSet (Metric.ball v 1) :=
      fun v _ => measurableSet_ball
    have hsum := measure_biUnion_finset hdisj hmeas (μ := volume)
    have hle := measure_mono hsub (μ := volume)
    rw [hsum] at hle
    simp only [EuclideanSpace.volume_ball_fin_three] at hle
    simp only [ENNReal.ofReal_one, one_pow, one_mul] at hle
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hr1 : (0 : ℝ) ≤ r + 1 := by linarith
    rw [← ENNReal.ofReal_pow hr1, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    nlinarith [Real.pi_pos]
  have hfin : (V ∩ Metric.ball u0 r).Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    obtain ⟨T, hTsub, hTcard⟩ :=
      hinf.exists_subset_card_eq (Nat.floor ((r + 1) ^ 3) + 1)
    have hbound := key T (fun v hv => hTsub (Finset.mem_coe.mpr hv))
    rw [hTcard] at hbound
    push_cast at hbound
    have hfl : (r + 1) ^ 3 < (Nat.floor ((r + 1) ^ 3) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    linarith
  have hcard : Nat.card ↥(V ∩ Metric.ball u0 r) = hfin.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
  rw [hcard]
  exact key hfin.toFinset (fun v hv => (Set.Finite.mem_toFinset hfin).mp hv)

/-- marchal3.hl:6142 `BOUNDS_V4_klemma`. -/
theorem BOUNDS_V4_klemma (u0 : V3) (V : Set V3) (hp : Packing V) :
    Nat.card ↥(V ∩ Metric.ball u0 4) ≤ 125 := by
  have h := BOUNDS_VGEN_klemma u0 V 4 (by norm_num) hp
  have hle : ((Nat.card ↥(V ∩ Metric.ball u0 4) : ℕ) : ℝ) ≤ (4 + 1) ^ 3 := h
  norm_num at hle ⊢
  exact_mod_cast hle

/-- marchal3.hl:6216 `CARD_MCELL_CONTAINS_POINT_klemma` (PROVED, lane
pa15-nli5, `c = 5 * 125^4`): a cell containing `u0` in its vertex set has a
`cellParams` list all of whose points lie within `4` of `u0`
(`p15_barV3ImpFinite2`, since `VX ⊆ setOfList`), so the cells inject into
`(i ≤ 4) × (4-lists over V ∩ ball u0 4)`; `CARD_LIST_4_klemma` +
`BOUNDS_V4_klemma` give the count. -/
theorem CARD_MCELL_CONTAINS_POINT_klemma :
    ∃ c : ℕ, ∀ (V : Set V3) (u0 : V3), saturated V → Packing V → u0 ∈ V →
      Nat.card {X : Set V3 | X ∈ mcellSet V ∧ u0 ∈ VX V X} ≤ c := by
  classical
  refine ⟨5 * 125 ^ 4, ?_⟩
  intro V u0 hs hp hu0
  set S : Set V3 := V ∩ Metric.ball u0 4 with hS
  have hSfin : S.Finite := by
    refine Set.Finite.subset (hp.finite_inter_ball (4 + ‖u0‖)) ?_
    intro x hx
    rw [hS] at hx
    obtain ⟨hxV, hxb⟩ := hx
    refine ⟨hxV, ?_⟩
    rw [Metric.mem_ball] at hxb ⊢
    have hd0 : dist u0 0 = ‖u0‖ := by rw [dist_eq_norm, sub_zero]
    calc dist x 0 ≤ dist x u0 + dist u0 0 := dist_triangle x u0 0
      _ < 4 + ‖u0‖ := by rw [hd0]; linarith
  set L : Set (List V3) := {ul : List V3 | ∃ a b c d : V3, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧
    d ∈ S ∧ ul = [a, b, c, d]} with hL
  have hLfin : L.Finite := by
    have hsub : L ⊆ (fun q : V3 × V3 × V3 × V3 => [q.1, q.2.1, q.2.2.1, q.2.2.2]) ''
        (S ×ˢ (S ×ˢ (S ×ˢ S))) := by
      rintro l ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
      exact ⟨(a, b, c, d), ⟨ha, hb, hc, hd⟩, rfl⟩
    exact Set.Finite.subset ((hSfin.prod (hSfin.prod (hSfin.prod hSfin))).image _) hsub
  have hLcard : Nat.card L = Nat.card S * Nat.card S * Nat.card S * Nat.card S := by
    rw [hL]
    have heq : {ul : List V3 | ∃ a b c d : V3, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧
        ul = [a, b, c, d]}
        = {y : List V3 | ∃ u0 ∈ S, ∃ u1 ∈ S, ∃ u2 ∈ S, ∃ u3 ∈ S, y = [u0, u1, u2, u3]} := by
      ext y
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
        exact ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
      · rintro ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
        exact ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
    rw [heq]
    exact CARD_LIST_4_klemma S hSfin
  have hsub : {X : Set V3 | X ∈ mcellSet V ∧ u0 ∈ VX V X} ⊆
      (fun t : ℕ × List V3 => mcell t.1 V t.2) '' ((Set.Iic (4 : ℕ)) ×ˢ L) := by
    intro X hX
    obtain ⟨hm, hu0vx⟩ := hX
    obtain ⟨hk4, hbarp, hXp⟩ := p15_cellParams_exists_of_mcellSet V X hm
    by_cases hnull : nullSet X
    · exfalso
      rw [VX, if_pos hnull] at hu0vx
      simpa using hu0vx
    by_cases hk0 : (cellParams V X).1 = 0
    · exfalso
      rw [VX, if_neg hnull, if_pos hk0] at hu0vx
      simpa using hu0vx
    · have hvx : VX V X =
          setOfList (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2) := by
        rw [VX, if_neg hnull, if_neg hk0]
      have hu0tr : u0 ∈ setOfList (truncateSimplex ((cellParams V X).1 - 1)
          (cellParams V X).2) := hvx ▸ hu0vx
      have hlen4 : (cellParams V X).2.length = 4 := by have := hbarp.1; omega
      obtain ⟨hsubl, -⟩ := (TRUNCATE_SIMPLEX_INITIAL_SUBLIST ((cellParams V X).1 - 1)
        (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2)
          (cellParams V X).2).1 ⟨rfl, by omega⟩
      rcases hsubl with ⟨yl, hyl⟩
      have hu0list : u0 ∈ setOfList (cellParams V X).2 := by
        rw [hyl]
        exact List.mem_append_left _ hu0tr
      obtain ⟨a, b, c, d, hulp⟩ := BARV_3_EXPLICIT V (cellParams V X).2 hbarp
      have hball := p15_barV3ImpFinite2 hp hs hbarp hu0list
      have hpts : ∀ z ∈ setOfList (cellParams V X).2, z ∈ S := by
        intro z hz
        rw [hS]
        exact ⟨BARV_SUBSET V 3 (cellParams V X).2 hbarp hz, hball hz⟩
      refine ⟨((cellParams V X).1, (cellParams V X).2), ⟨hk4, ?_⟩, hXp.symm⟩
      exact ⟨a, b, c, d, hpts a (by rw [hulp]; simp [setOfList]),
        hpts b (by rw [hulp]; simp [setOfList]),
        hpts c (by rw [hulp]; simp [setOfList]),
        hpts d (by rw [hulp]; simp [setOfList]), hulp⟩
  have hIfin : (Set.Iic (4 : ℕ) : Set ℕ).Finite := Set.finite_Iic 4
  have hdomfin : ((Set.Iic (4 : ℕ)) ×ˢ L).Finite := hIfin.prod hLfin
  have himgfin : ((fun t : ℕ × List V3 => mcell t.1 V t.2) ''
      ((Set.Iic (4 : ℕ)) ×ˢ L)).Finite := hdomfin.image _
  have hIic : (Set.Iic (4 : ℕ)).ncard = 5 := by
    rw [Set.ncard_Iic_nat]
  have hS125 : Nat.card S ≤ 125 := by
    rw [hS]
    exact BOUNDS_V4_klemma u0 V hp
  calc Nat.card {X : Set V3 | X ∈ mcellSet V ∧ u0 ∈ VX V X}
      ≤ Nat.card ↥((fun t : ℕ × List V3 => mcell t.1 V t.2) ''
          ((Set.Iic (4 : ℕ)) ×ˢ L)) := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard hsub himgfin
    _ ≤ Nat.card ↥((Set.Iic (4 : ℕ)) ×ˢ L) := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_image_le hdomfin
    _ = 5 * (Nat.card S * Nat.card S * Nat.card S * Nat.card S) := by
        rw [Nat.card_coe_set_eq, Set.ncard_prod, hIic, ← Nat.card_coe_set_eq, hLcard]
    _ ≤ 5 * 125 ^ 4 := by
        have h2 : Nat.card S * Nat.card S ≤ 125 * 125 := Nat.mul_le_mul hS125 hS125
        have h4 : Nat.card S * Nat.card S * Nat.card S * Nat.card S ≤ 125 ^ 4 := by
          calc Nat.card S * Nat.card S * Nat.card S * Nat.card S
              = (Nat.card S * Nat.card S) * (Nat.card S * Nat.card S) := by ring
            _ ≤ (125 * 125) * (125 * 125) := Nat.mul_le_mul h2 h2
            _ = 125 ^ 4 := by norm_num
        exact Nat.mul_le_mul_left 5 h4

/-- marchal3.hl:6450 `MCELL_SUBSET_BALL8_2`. -/
theorem MCELL_SUBSET_BALL8_2 (V : Set V3) (X : Set V3) (v : V3) (hp : Packing V)
    (hs : saturated V) (hm : X ∈ mcellSet V) (hv : v ∈ X) : X ⊆ Metric.ball v 8 := by
  simp only [mcellSet, Set.mem_setOf_eq] at hm
  obtain ⟨i, ul, rfl, hb⟩ := hm
  exact MCELL_SUBSET_BALL8 v ul i V hp hs hb hv

/-- marchal3.hl:6463 `EDGEX_SUBSET_MCELL` (via PackingAuto10 `HDTFNFZ`:
`VX V X = V ∩ X` on non-null mcells). -/
theorem EDGEX_SUBSET_MCELL (V : Set V3) (X : Set V3) (e : Set V3) (hp : Packing V)
    (hs : saturated V) (hm : X ∈ mcellSet V) (he : e ∈ edgeX V X) : e ⊆ X := by
  simp only [mcellSet, Set.mem_setOf_eq] at hm
  obtain ⟨i, ul, rfl, hb⟩ := hm
  simp only [edgeX, Set.mem_setOf_eq] at he
  obtain ⟨u0, u1, rfl, hu0, hu1, hne⟩ := he
  by_cases hnull : nullSet (mcell i V ul)
  · exfalso
    rw [VX, if_pos hnull] at hu0
    exact absurd hu0 (by simp)
  · have hVX : VX V (mcell i V ul) = V ∩ mcell i V ul :=
      @HDTFNFZ V ul i u0 (mcell i V ul) hs hp hb rfl hnull
    intro z hz
    rcases Set.mem_insert_iff.mp hz with hz0 | hz'
    · rw [hz0]
      exact (hVX ▸ hu0 : u0 ∈ V ∩ mcell i V ul).2
    · rcases Set.mem_singleton_iff.mp hz' with hz1
      rw [hz1]
      exact (hVX ▸ hu1 : u1 ∈ V ∩ mcell i V ul).2

/-- marchal3.hl:6474 `CRITICAL_EDGEX_SUBSET_MCELL`. -/
theorem CRITICAL_EDGEX_SUBSET_MCELL (V : Set V3) (X : Set V3) (e : Set V3) (hp : Packing V)
    (hs : saturated V) (hm : X ∈ mcellSet V) (he : e ∈ criticalEdgeX V X) : e ⊆ X := by
  simp only [criticalEdgeX, Set.mem_setOf_eq] at he
  rcases he with ⟨u0, u1, rfl, hex, _, _⟩
  exact EDGEX_SUBSET_MCELL V X {u0, u1} hp hs hm hex

/-- marchal3.hl:6485 `FINITE_VX`. -/
theorem FINITE_VX (V : Set V3) (X : Set V3) (hp : Packing V) (hs : saturated V)
    (hm : X ∈ mcellSet V) : (VX V X).Finite := by
  by_cases hnull : nullSet X
  · rw [VX, if_pos hnull]
    exact Set.finite_empty
  · by_cases hp0 : (cellParams V X).1 = 0
    · have hvx : VX V X = ∅ := by rw [VX, if_neg hnull, if_pos hp0]
      rw [hvx]
      exact Set.finite_empty
    · have hvx : VX V X =
          setOfList (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2) := by
        rw [VX, if_neg hnull, if_neg hp0]
      rw [hvx]
      exact p15_setOfList_finite _

/-! ### pa15-residual-w1 kit B: edgeX cardinality

Closes `CARD_EDGEX_LE_16`. `p15w1_vx_card_le4`/`p15w1_card_edgex_le16` are
verbatim copies of PA18 (:9594-:9677) with `p18_cellParams_spec` replaced by
PA15's own proven `p15_cellParams_exists_of_mcellSet` (:5029, same statement).
-/

private theorem p15w1_vx_card_le4 (V : Set V3) (X : Set V3) (hm : X ∈ mcellSet V) :
    Nat.card (VX V X) ≤ 4 := by
  classical
  by_cases hnull : nullSet X
  · rw [VX, if_pos hnull]
    simp
  · obtain ⟨hk, hbarq, hXq⟩ := p15_cellParams_exists_of_mcellSet V X hm
    by_cases hp0 : (cellParams V X).1 = 0
    · have hvx : VX V X = ∅ := by rw [VX, if_neg hnull, if_pos hp0]
      rw [hvx]
      simp
    · have hvx : VX V X = setOfList (truncateSimplex ((cellParams V X).1 - 1)
        (cellParams V X).2) := by
        rw [VX, if_neg hnull, if_neg hp0]
      rw [hvx]
      -- the truncation list has length k ≤ 4 (epsilon predicate satisfiable)
      have htsat : (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).length
          = (cellParams V X).1 - 1 + 1 := by
        have heps := @Classical.epsilon_spec _
          (fun vl : List V3 => vl.length = (cellParams V X).1 - 1 + 1 ∧
            initialSublist vl (cellParams V X).2)
          ⟨(cellParams V X).2.take ((cellParams V X).1 - 1 + 1),
            List.length_take_of_le (by rw [hbarq.1]; omega),
            ⟨(cellParams V X).2.drop ((cellParams V X).1 - 1 + 1),
              (List.take_append_drop _ _).symm⟩⟩
        exact heps.1
      have hL4 : (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).length ≤ 4 := by
        rw [htsat]; omega
      have hfinL : (setOfList (truncateSimplex ((cellParams V X).1 - 1)
          (cellParams V X).2)).Finite :=
        Set.Finite.ofFinset
          (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset
          (fun x => by simp [setOfList])
      have heqf : hfinL.toFinset =
          (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset := by
        ext x
        simp [setOfList]
      have hc : Nat.card ↥(setOfList (truncateSimplex ((cellParams V X).1 - 1)
          (cellParams V X).2)) = hfinL.toFinset.card := by
        rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfinL]
      rw [hc, heqf]
      exact (List.toFinset_card_le _).trans hL4

private theorem p15w1_card_edgex_le16 (V : Set V3) (X : Set V3) (hm : X ∈ mcellSet V) :
    Nat.card (edgeX V X) ≤ 16 := by
  classical
  have hfin : (VX V X).Finite := by
    by_cases hnull : nullSet X
    · rw [VX, if_pos hnull]
      exact Set.finite_empty
    · by_cases hp0 : (cellParams V X).1 = 0
      · have hvx : VX V X = ∅ := by rw [VX, if_neg hnull, if_pos hp0]
        rw [hvx]
        exact Set.finite_empty
      · have hvx : VX V X = setOfList (truncateSimplex ((cellParams V X).1 - 1)
          (cellParams V X).2) := by
          rw [VX, if_neg hnull, if_neg hp0]
        rw [hvx]
        refine Set.Finite.ofFinset
          (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset ?_
        intro x
        simp [setOfList]
  have hn := p15w1_vx_card_le4 V X hm
  have hsub : (edgeX V X : Set (Set V3)) ⊆
      (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' (VX V X ×ˢ VX V X) := by
    rintro e ⟨u, v, rfl, hu, hv, -⟩
    exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  have himg : ((fun p : V3 × V3 => ({p.1, p.2} : Set V3)) ''
      (VX V X ×ˢ VX V X)).Finite := Set.Finite.image _ (hfin.prod hfin)
  have he : (edgeX V X).Finite := himg.subset hsub
  have h1 : Nat.card (edgeX V X) ≤
      Nat.card ((fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' (VX V X ×ˢ VX V X)) :=
    by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_le_ncard hsub himg
  have h2 : Nat.card ((fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' (VX V X ×ˢ VX V X))
      ≤ Nat.card (VX V X ×ˢ VX V X) := Nat.card_image_le (hfin.prod hfin)
  have hprod : Nat.card (VX V X ×ˢ VX V X) = Nat.card (VX V X) * Nat.card (VX V X) := by
    rw [Nat.card_congr (Equiv.Set.prod (VX V X) (VX V X)), Nat.card_prod]
  calc Nat.card (edgeX V X)
      ≤ Nat.card (VX V X) * Nat.card (VX V X) := h1.trans (h2.trans hprod.le)
    _ ≤ 16 := by
        have := Nat.mul_le_mul hn hn
        simpa using this


/-- marchal3.hl:6518 `CARD_EDGEX_LE_16`. -/
theorem CARD_EDGEX_LE_16 (V : Set V3) (X : Set V3) (hp : Packing V) (hs : saturated V)
    (hm : X ∈ mcellSet V) : Nat.card (edgeX V X) ≤ 16 := by
  exact p15w1_card_edgex_le16 V X hm


/-- marchal3.hl:6616 `gamma_y_lmfun_bound2`. -/
theorem gamma_y_lmfun_bound2 :
    ∃ d : ℝ, ∀ (V : Set V3) (X : Set V3) (e : Set V3), Packing V → saturated V →
      X ∈ mcellSet V → e ∈ edgeX V X → gammaY V X lmfun e ≤ d := by
  refine ⟨Real.pi * (h0 / (h0 - 1)), ?_⟩
  intro V X e _ _ _ he
  unfold gammaY
  by_cases hX : e ∈ edgeX V X
  · simp only [if_pos hX]
    have h1 : dihX V X (pairOf e) ≤ Real.pi := DIHX_LE_PI V X _ _
    have h2 : lmfun (hl [(pairOf e).1, (pairOf e).2]) ≤ h0 / (h0 - 1) := by
      refine lmfun_bounded ?_
      rw [HL_2]
      positivity
    exact mul_le_mul h1 h2 (lmfun_pos_le _) Real.pi_pos.le
  · simp only [if_neg hX]
    exact mul_nonneg Real.pi_pos.le (by norm_num [h0])

/-! ### pa15-residual-w1 kit C: gammaX constant bound

Closes `BOUND_GAMMA_X_lmfun`. The kit below is a verbatim copy of PA18's
proven `p18_BOUND_GAMMA_X_lmfun` support kit (:9399-:9705, `p18_` ->
`p15w1_`); the assembly reuses the (now proven, above) `CARD_EDGEX_LE_16`
in place of PA18's private copy.
-/

private theorem p15w1_sol0_nonneg : 0 ≤ sol0 := by
  have h1 : (1 / 3 : ℝ) ≤ 1 / 2 := by norm_num
  have h2 : Real.arccos (1 / 2) ≤ Real.arccos (1 / 3) := Real.arccos_le_arccos h1
  have h3 : Real.arccos (1 / 2) = Real.pi / 3 :=
    Real.arccos_eq_of_eq_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      Real.cos_pi_div_three.symm
  unfold sol0
  linarith

private theorem p15w1_sol0_lt_pi_div_five : sol0 < Real.pi / 5 := by
  have hcos5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hcos2 : Real.cos (2 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    have hshape : (2 : ℝ) * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
    rw [hshape]; exact Real.cos_two_mul _
  have hsqrt5 : (Real.sqrt 5 : ℝ) < 7 / 3 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hsq : ((1 + Real.sqrt 5) / 4) ^ 2 = (3 + Real.sqrt 5) / 8 := by
    have hs25 : (1 + Real.sqrt 5) ^ 2 = 6 + 2 * Real.sqrt 5 := by
      have h25 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      nlinarith [h25]
    rw [div_pow, hs25]
    ring
  have hval : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [hcos2, hcos5, hsq]
    ring
  have hlt : Real.cos (2 * Real.pi / 5) < 1 / 3 := by
    rw [hval]; linarith [hsqrt5]
  have hkey : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
    calc Real.arccos (1 / 3)
        < Real.arccos (Real.cos (2 * Real.pi / 5)) :=
          Real.arccos_lt_arccos (Real.neg_one_le_cos _) hlt (by norm_num)
      _ = 2 * Real.pi / 5 :=
          Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  unfold sol0
  linarith

private theorem p15w1_tau0_pos : 0 < tau0 := by
  have h := p15w1_sol0_lt_pi_div_five
  unfold tau0
  linarith [h, Real.pi_pos]

private theorem p15w1_mm1_nonneg : 0 ≤ mm1 := by
  unfold mm1
  exact div_nonneg (mul_nonneg p15w1_sol0_nonneg (Real.sqrt_nonneg 8))
    (le_of_lt p15w1_tau0_pos)

private theorem p15w1_mm2_nonneg : 0 ≤ mm2 := by
  have hpos : (0:ℝ) < Real.pi / 9 := by linarith [Real.pi_pos]
  have hlt : Real.pi / 9 < Real.pi := by linarith [Real.pi_pos]
  have hs0 : 0 ≤ Real.sin (Real.pi / 9) :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  have htri : Real.sin (Real.pi / 3)
      = 3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3 := by
    have hshape : Real.pi / 3 = 3 * (Real.pi / 9) := by ring
    rw [hshape, Real.sin_three_mul]
  have hval : Real.sqrt 3 / 2
      = 3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3 := by
    rw [← Real.sin_pi_div_three]; exact htri
  have hsq3 : (23:ℝ) / 27 < Real.sqrt 3 / 2 := by
    have h46sq : ((46:ℝ) / 27) ^ 2 < 3 := by norm_num
    have h46 := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ ((46:ℝ) / 27) ^ 2) h46sq
    rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ (46:ℝ) / 27)] at h46
    linarith
  have hge : (1:ℝ) / 3 ≤ Real.sin (Real.pi / 9) := by
    by_contra hcon
    have hf1 : (0:ℝ) < 1 / 3 - Real.sin (Real.pi / 9) := by linarith
    have hsq : Real.sin (Real.pi / 9) * Real.sin (Real.pi / 9) < 1 / 9 := by
      have h1 : Real.sin (Real.pi / 9) * Real.sin (Real.pi / 9)
          ≤ Real.sin (Real.pi / 9) * (1 / 3) :=
        mul_le_mul_of_nonneg_left (le_of_not_ge hcon) hs0
      have h2 : Real.sin (Real.pi / 9) * (1 / 3) < (1 / 3) * (1 / 3) :=
        mul_lt_mul_of_pos_right (lt_of_not_ge hcon) (by norm_num)
      linarith
    have hfac : 23 / 27 - (3 * Real.sin (Real.pi / 9)
          - 4 * Real.sin (Real.pi / 9) ^ 3)
        = (1 / 3 - Real.sin (Real.pi / 9)) *
            (3 - 4 * (Real.sin (Real.pi / 9) * Real.sin (Real.pi / 9)
              + Real.sin (Real.pi / 9) / 3 + 1 / 9)) := by ring
    have hprod : (0:ℝ) < (1 / 3 - Real.sin (Real.pi / 9)) *
        (3 - 4 * (Real.sin (Real.pi / 9) * Real.sin (Real.pi / 9)
          + Real.sin (Real.pi / 9) / 3 + 1 / 9)) := by
      have h1 : (0:ℝ) < 1 / 3 - Real.sin (Real.pi / 9) := by linarith
      have hT : Real.sin (Real.pi / 9) * Real.sin (Real.pi / 9)
          + Real.sin (Real.pi / 9) / 3 + 1 / 9 < 1 / 3 := by linarith
      have h2 : (0:ℝ) < 3 - 4 * (Real.sin (Real.pi / 9) * Real.sin (Real.pi / 9)
          + Real.sin (Real.pi / 9) / 3 + 1 / 9) := by linarith [hT]
      exact mul_pos h1 h2
    have hlt23 : 3 * Real.sin (Real.pi / 9) - 4 * Real.sin (Real.pi / 9) ^ 3
        < 23 / 27 := by linarith
    linarith [hsq3, hval, hlt23]
  have hshape : 7 * Real.pi / 18 = Real.pi / 2 - Real.pi / 9 := by ring
  have hcos : (1:ℝ) / 3 ≤ Real.cos (7 * Real.pi / 18) := by
    rw [hshape, Real.cos_pi_div_two_sub]
    exact hge
  have hkey : 7 * Real.pi / 18 ≤ Real.arccos (1 / 3) := by
    have h1 := Real.arccos_le_arccos hcos
    rw [Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
    exact h1
  have hkey' : (7:ℝ) * Real.pi / 6 ≤ 3 * Real.arccos (1 / 3) := by
    have h1 : (7:ℝ) * Real.pi / 18 * 3 ≤ Real.arccos (1 / 3) * 3 :=
      mul_le_mul_of_nonneg_right hkey (le_of_lt (by norm_num : (0:ℝ) < 3))
    linarith
  have hsol0 : Real.pi / 6 ≤ sol0 := by
    unfold sol0
    linarith
  have htau : (0:ℝ) < 6 * tau0 := by linarith [p15w1_tau0_pos]
  unfold mm2
  refine div_nonneg (mul_nonneg ?_ (Real.sqrt_nonneg 2)) (le_of_lt htau)
  linarith
private theorem p15w1_setSum_nonneg {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ)
    (h : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ setSum s f := by
  unfold setSum
  rw [dif_pos hs]
  exact Finset.sum_nonneg fun a ha =>
    h a ((Set.Finite.mem_toFinset hs).mp ha)

private theorem p15w1_setSum_le_card_mul {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ)
    (d : ℝ) (h : ∀ a ∈ s, f a ≤ d) :
    setSum s f ≤ (Nat.card s : ℝ) * d := by
  unfold setSum
  rw [dif_pos hs]
  have h1 : ∀ a ∈ hs.toFinset, f a ≤ d := fun a ha =>
    h a ((Set.Finite.mem_toFinset hs).mp ha)
  have h2 := Finset.sum_le_card_nsmul hs.toFinset f d h1
  rw [nsmul_eq_mul] at h2
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card s hs]
  exact h2
private theorem p15w1_sol_nonneg (x : V3) (C : Set V3) : 0 ≤ sol x C := by
  unfold sol
  split
  · rename_i h
    have h1 : 0 ≤ MeasureTheory.volume.real (C ∩ Metric.ball x (Classical.choose h)) :=
      MeasureTheory.measureReal_nonneg
    exact div_nonneg (mul_nonneg (by norm_num) h1)
      (pow_nonneg (le_of_lt (Classical.choose_spec h).1) 3)
  · exact le_refl 0

private theorem p15w1_totalSolid_nonneg (V X : Set V3) (hp : Packing V) (hs : saturated V)
    (hm : X ∈ mcellSet V) : 0 ≤ totalSolid V X := by
  refine p15w1_setSum_nonneg (FINITE_VX V X hp hs hm) _ fun x hx => ?_
  exact p15w1_sol_nonneg x X
private noncomputable def p15w1_gammaE (V X : Set V3) (f : ℝ → ℝ) (e : Set V3) : ℝ :=
  if e ∈ edgeX V X then
    let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
    dihX V X (q.1, q.2) * f (hl [q.1, q.2])
  else 0

private theorem p15w1_gammaE_le (V X : Set V3) (e : Set V3) :
    p15w1_gammaE V X lmfun e ≤ Real.pi * (h0 / (h0 - 1)) := by
  unfold p15w1_gammaE
  split_ifs with he
  · have h1 : dihX V X
        ((Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}).1,
        (Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}).2) ≤ Real.pi :=
      DIHX_LE_PI V X _ _
    have h2 : lmfun
        (hl [(Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}).1,
        (Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}).2])
        ≤ h0 / (h0 - 1) := by
      refine lmfun_bounded ?_
      rw [HL_2]
      positivity
    exact mul_le_mul h1 h2 (lmfun_pos_le _) Real.pi_pos.le
  · exact mul_nonneg Real.pi_pos.le (by norm_num [h0])
private theorem p15w1_edgex_finite (V : Set V3) (X : Set V3) : (edgeX V X).Finite := by
  classical
  have hfin : (VX V X).Finite := by
    by_cases hnull : nullSet X
    · rw [VX, if_pos hnull]
      exact Set.finite_empty
    · by_cases hp0 : (cellParams V X).1 = 0
      · have hvx : VX V X = ∅ := by rw [VX, if_neg hnull, if_pos hp0]
        rw [hvx]
        exact Set.finite_empty
      · have hvx : VX V X = setOfList (truncateSimplex ((cellParams V X).1 - 1)
          (cellParams V X).2) := by
          rw [VX, if_neg hnull, if_neg hp0]
        rw [hvx]
        refine Set.Finite.ofFinset
          (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset ?_
        intro x
        simp [setOfList]
  have hsub : (edgeX V X : Set (Set V3)) ⊆
      (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' (VX V X ×ˢ VX V X) := by
    rintro e ⟨u, v, rfl, hu, hv, -⟩
    exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  have himg : ((fun p : V3 × V3 => ({p.1, p.2} : Set V3)) ''
      (VX V X ×ˢ VX V X)).Finite := Set.Finite.image _ (hfin.prod hfin)
  exact himg.subset hsub


/-- marchal3.hl:6671 `BOUND_GAMMA_X_lmfun`. -/
theorem BOUND_GAMMA_X_lmfun :
    ∃ c : ℝ, ∀ (V : Set V3) (X : Set V3), Packing V → saturated V → X ∈ mcellSet V →
      gammaX V X lmfun ≤ c := by
  classical
  refine ⟨4 / 3 * Real.pi * 8 ^ 3 + (8 * mm2 / Real.pi) *
    (16 * (Real.pi * (h0 / (h0 - 1)))), ?_⟩
  intro V X hp hs hm
  rcases Set.eq_empty_or_nonempty X with hXe | hXne
  · have hnull : nullSet X := by rw [nullSet, hXe]; simp
    have hvx0 : VX V X = ∅ := by rw [VX, if_pos hnull]
    have hts : totalSolid V X = 0 := by
      rw [totalSolid, hvx0]
      simp [setSum]
    have hedg : edgeX V X = (∅ : Set (Set V3)) := by
      ext e
      simp [edgeX, hvx0]
    have hvol : MeasureTheory.volume.real X = 0 := by
      rw [MeasureTheory.Measure.real_def, hnull]
      simp
    have hzero : gammaX V X lmfun = 0 := by
      rw [gammaX, hvol, hts, hedg]
      simp [setSum]
    rw [hzero]
    have h1 : (0:ℝ) < h0 / (h0 - 1) := by norm_num [h0]
    have hc0 : (0:ℝ) ≤ 8 * mm2 / Real.pi :=
      div_nonneg (mul_nonneg (by norm_num) p15w1_mm2_nonneg) Real.pi_pos.le
    have hc1 : (0:ℝ) ≤ 16 * (Real.pi * (h0 / (h0 - 1))) :=
      mul_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le h1.le)
    exact add_nonneg (by positivity) (mul_nonneg hc0 hc1)
  · obtain ⟨p, hpX⟩ := hXne
    have h1 : (0:ℝ) < h0 / (h0 - 1) := by norm_num [h0]
    have hm' : X ∈ mcellSet V := hm
    simp only [mcellSet, Set.mem_setOf_eq] at hm
    obtain ⟨i, ul, hXul, hb⟩ := hm
    have hmeas : MeasurableSet X := by rw [hXul]; exact MEASURABLE_MCELL V ul i hs hp hb
    have hsub8 : X ⊆ Metric.ball p 8 := MCELL_SUBSET_BALL8_2 V X p hp hs hm' hpX
    have hball : MeasureTheory.volume.real (Metric.ball p 8) = 4 / 3 * Real.pi * 8 ^ 3 := by
      rw [MeasureTheory.Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
      ring
    have hvol : MeasureTheory.volume.real X ≤ 4 / 3 * Real.pi * 8 ^ 3 := by
      have hmono : MeasureTheory.volume.real X ≤ MeasureTheory.volume.real (Metric.ball p 8) :=
        MeasureTheory.measureReal_mono hsub8 (by finiteness)
      rw [hball] at hmono
      exact hmono
    have hfin : (edgeX V X).Finite := p15w1_edgex_finite V X
    have hsum : setSum (edgeX V X) (p15w1_gammaE V X lmfun)
        ≤ 16 * (Real.pi * (h0 / (h0 - 1))) := by
      have hbound := p15w1_setSum_le_card_mul hfin (p15w1_gammaE V X lmfun)
        (Real.pi * (h0 / (h0 - 1))) (fun e _ => p15w1_gammaE_le V X e)
      have hcard := CARD_EDGEX_LE_16 V X hp hs hm'
      have h16 : ((Nat.card (edgeX V X) : ℕ) : ℝ) ≤ 16 := by exact_mod_cast hcard
      have hd0 : (0:ℝ) ≤ Real.pi * (h0 / (h0 - 1)) :=
        mul_nonneg Real.pi_pos.le h1.le
      have hcd : ((Nat.card (edgeX V X) : ℕ) : ℝ) * (Real.pi * (h0 / (h0 - 1)))
          ≤ 16 * (Real.pi * (h0 / (h0 - 1))) :=
        mul_le_mul_of_nonneg_right h16 hd0
      linarith
    have hts : 0 ≤ totalSolid V X := p15w1_totalSolid_nonneg V X hp hs hm'
    have hcoef2 : (0:ℝ) ≤ 2 * mm1 / Real.pi :=
      div_nonneg (mul_nonneg (by norm_num) p15w1_mm1_nonneg) Real.pi_pos.le
    have hcoef8 : (0:ℝ) ≤ 8 * mm2 / Real.pi :=
      div_nonneg (mul_nonneg (by norm_num) p15w1_mm2_nonneg) Real.pi_pos.le
    have hexp : gammaX V X lmfun = MeasureTheory.volume.real X - (2 * mm1 / Real.pi) * totalSolid V X
        + (8 * mm2 / Real.pi) * setSum (edgeX V X) (p15w1_gammaE V X lmfun) := rfl
    rw [hexp]
    have hprod : (8 * mm2 / Real.pi) * setSum (edgeX V X) (p15w1_gammaE V X lmfun)
        ≤ (8 * mm2 / Real.pi) * (16 * (Real.pi * (h0 / (h0 - 1)))) :=
      mul_le_mul_of_nonneg_left hsum hcoef8
    have hts2 : (0:ℝ) ≤ (2 * mm1 / Real.pi) * totalSolid V X :=
      mul_nonneg hcoef2 hts
    linarith



end Kepler.Text
