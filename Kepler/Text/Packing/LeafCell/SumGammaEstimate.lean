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
public import Kepler.Text.Packing.LeafCell.AzimControl

@[expose] public section

/-!
# Leaf Cells: Cluster-Sum `gammaX` Lower-Bound Estimate

Flyspeck source: `packing/sum_gamma.hl` (lines 62–1462).

Assembles the `setSum` arithmetic kit, ordered/unordered pair-sum halving, `betaBump`
transfer, and the main cluster-sum lower bound `SUM_GAMMAX_LMFUN_ESTIMATE` supporting
`UPFZBZM`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

/-! ### setSum arithmetic kit (p16-shape copies; PA16's are private) -/

private theorem p18_setSum_union {α : Type*} {s t : Set α} (hs : s.Finite) (ht : t.Finite)
    (hdisj : Disjoint s t) (f : α → ℝ) : setSum (s ∪ t) f = setSum s f + setSum t f := by
  unfold setSum
  rw [dif_pos (hs.union ht), dif_pos hs, dif_pos ht, Set.Finite.toFinset_union hs ht]
  exact Finset.sum_union (Finset.disjoint_left.mpr fun a ha hb =>
    Set.disjoint_left.mp hdisj ((Set.Finite.mem_toFinset hs).mp ha)
      ((Set.Finite.mem_toFinset ht).mp hb))

private theorem p18_setSum_add {α : Type*} {s : Set α} (hs : s.Finite) (f g : α → ℝ) :
    setSum s f + setSum s g = setSum s (fun x => f x + g x) := by
  unfold setSum
  rw [dif_pos hs, dif_pos hs, dif_pos hs]
  rw [Finset.sum_add_distrib]

private theorem p18_setSum_lmul {α : Type*} {s : Set α} (hs : s.Finite) (a : ℝ) (f : α → ℝ) :
    setSum s (fun x => a * f x) = a * setSum s f := by
  unfold setSum
  rw [dif_pos hs, dif_pos hs]
  rw [Finset.mul_sum]

private theorem p18_setSum_eq_zero {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ)
    (h : ∀ a ∈ s, f a = 0) : setSum s f = 0 := by
  unfold setSum
  rw [dif_pos hs, Finset.sum_eq_zero fun a ha => h a ((Set.Finite.mem_toFinset hs).mp ha)]

private theorem p18_setSum_le_of_subset {α : Type*} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) (hsub : s ⊆ t) (f : α → ℝ)
    (hnn : ∀ a ∈ t, 0 ≤ f a) : setSum s f ≤ setSum t f := by
  unfold setSum
  rw [dif_pos hs, dif_pos ht]
  have hss : hs.toFinset ⊆ ht.toFinset := fun a ha =>
    (Set.Finite.mem_toFinset ht).mpr (hsub ((Set.Finite.mem_toFinset hs).mp ha))
  have hsplit : ∑ x ∈ ht.toFinset \ hs.toFinset, f x + ∑ x ∈ hs.toFinset, f x
      = ∑ x ∈ ht.toFinset, f x := Finset.sum_sdiff hss
  have hdiffnn : 0 ≤ ∑ x ∈ ht.toFinset \ hs.toFinset, f x :=
    Finset.sum_nonneg fun x hx => hnn x
      ((Set.Finite.mem_toFinset ht).mp (Finset.mem_sdiff.mp hx).1)
  linarith [hsplit, hdiffnn]

private theorem p18_setSum_const {α : Type*} {s : Set α} (hs : s.Finite) (c : ℝ) :
    setSum s (fun _ => c) = (Nat.card s : ℝ) * c := by
  unfold setSum
  rw [dif_pos hs, Finset.sum_const, nsmul_eq_mul]
  simp [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card s hs]

private theorem p18_setSum_fubini {α β : Type*} {B : Set α} {A : Set β}
    (hB : B.Finite) (hA : A.Finite) (f : α → β → ℝ) :
    setSum B (fun X => setSum A (fun u => f X u))
      = setSum A (fun u => setSum B (fun X => f X u)) := by
  simp only [setSum, dif_pos hB, dif_pos hA]
  exact Finset.sum_comm

private theorem p18_setSum_superset_eq {α : Type*} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) (hsub : s ⊆ t) (f : α → ℝ)
    (hz : ∀ a ∈ t, a ∉ s → f a = 0) : setSum s f = setSum t f := by
  have hsd : ht.toFinset \ hs.toFinset ⊆ ht.toFinset := fun a ha =>
    (Finset.mem_sdiff.mp ha).1
  have hsplit : ∑ x ∈ ht.toFinset \ hs.toFinset, f x + ∑ x ∈ hs.toFinset, f x
      = ∑ x ∈ ht.toFinset, f x := Finset.sum_sdiff
      (fun a ha => (Set.Finite.mem_toFinset ht).mpr
        (hsub ((Set.Finite.mem_toFinset hs).mp ha)))
  have hzero : ∑ x ∈ ht.toFinset \ hs.toFinset, f x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have h1 : x ∈ t := (Set.Finite.mem_toFinset ht).mp (Finset.mem_sdiff.mp hx).1
    have h2 : x ∉ s := by
      intro hcon
      exact (Finset.mem_sdiff.mp hx).2 ((Set.Finite.mem_toFinset hs).mpr hcon)
    rw [hz x h1 h2]
  unfold setSum
  rw [dif_pos hs, dif_pos ht, ← hsplit, hzero]
  linarith

private theorem p18_setSum_filter {α : Type*} {A : Set α} (hA : A.Finite)
    (P : α → Prop) [DecidablePred P] (f : α → ℝ) :
    setSum {u | u ∈ A ∧ P u} f = setSum A (fun u => if P u then f u else 0) := by
  have hfin : ({u | u ∈ A ∧ P u} : Set α).Finite := hA.subset fun u hu => hu.1
  unfold setSum
  rw [dif_pos hfin, dif_pos hA]
  have heq : hfin.toFinset = hA.toFinset.filter P := by
    ext u
    simp [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter,
      Set.Finite.mem_toFinset]
  rw [heq, Finset.sum_filter]

/-! ### ordered/unordered pair halving (marchal3 `SUM_PAIR_2_SET`, closed here) -/

private theorem p18_sum_pair_2_set (f : Set V3 → ℝ) (s : Set V3) (d : ℝ) (hs : s.Finite) :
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

/-! ### betaBump transfer (PA4 `betaBump` = PA2 `betaBumpV1`, same body) -/

private theorem p18_betaBump_eq (V : Set V3) (e X : Set V3) :
    betaBumpV1 V e X = betaBump V e X := rfl


/-! ## sum_gamma.hl: the UPFZBZM support estimate

The supporting kit below closes `BOUND_GAMMA_X_lmfun` (PA15:2086 is still
`sorry` there; this lane may only write PA18, so the proof lives here as the
private `p18_BOUND_GAMMA_X_lmfun` with the PA15 statement shape). Route
(marchal3.hl:6671): split `gammaX` into the volume term (≤ `4/3·π·8³` by
`MCELL_SUBSET_BALL8_2` + `MEASURABLE_MCELL` + ball volume), the `total_solid`
term (`≥ 0`: `sol` is unconditionally nonnegative and `mm1 ≥ 0` via
`sol0 ∈ [π/6, π/5)` ⇒ `tau0 > 0`), and the edge term (the pattern-lambda
`p18_gammaE` bound `≤ π·(h0/(h0-1))` per edge — PA15's `gamma_y_lmfun_bound2`
with the `Classical.epsilon` pair inlined, avoiding the private `pairOf` —
times `CARD_EDGEX_LE_16`, closed here from `Nat.card (VX V X) ≤ 4` via the
`truncateSimplex` length `≤ 4`). The certified `sol0`/`tau0`/`mm2` numerics are
p16-shape copies (PA16's are private); `mm1 ≥ 0` needs only `0 ≤ sol0` and
`tau0 > 0`.

Also closed here (2026-09-30, SUM_GAMMAX wave 1): the marchal3
`SUM_PAIR_2_SET` halving lemma (PA15:1916 is `sorry` there) as the private
`p18_sum_pair_2_set` (fiber = the two orderings of the pair), plus the
setSum arithmetic kit, `betaBumpV1 = betaBump` (PA4) transfer, per-edge
critical-family counting (`p18_crit_family_card`, bound `c2n`) and the
translated-finiteness / endpoint bridges. Continuation map for the
`SUM_GAMMAX_LMFUN_ESTIMATE` assembly: /tmp/sum_gammax_handoff.md
(draft skeleton /tmp/chunk4.lean).

NEEDS (SUM_GAMMAX upstream, not closable from PA18 alone; consumed banked):
-- PA15 `CARD_MCELL_CONTAINS_POINT_klemma` (:2009), `BOUNDS_VGEN_klemma`
-- (:1997), `PACKING_BALL_BOUNDARY` (:495), `FINITE_MCELL_SET_LEMMA_2`
-- (:1148); PA10 `HDTFNFZ` (:246) and `MEASURABLE_MCELL` (:517, via
-- `measurableSet_affGe_wedge_p10` :509) — the two sorried leaves inside
-- `MCELL_SUBSET_BALL8_2`/`MEASURABLE_MCELL` consumed by cc1's kit. -/

private theorem p18_sol0_nonneg : 0 ≤ sol0 := by
  have h1 : (1 / 3 : ℝ) ≤ 1 / 2 := by norm_num
  have h2 : Real.arccos (1 / 2) ≤ Real.arccos (1 / 3) := Real.arccos_le_arccos h1
  have h3 : Real.arccos (1 / 2) = Real.pi / 3 :=
    Real.arccos_eq_of_eq_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      Real.cos_pi_div_three.symm
  unfold sol0
  linarith

private theorem p18_sol0_lt_pi_div_five : sol0 < Real.pi / 5 := by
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

private theorem p18_tau0_pos : 0 < tau0 := by
  have h := p18_sol0_lt_pi_div_five
  unfold tau0
  linarith [h, Real.pi_pos]

private theorem p18_mm1_nonneg : 0 ≤ mm1 := by
  unfold mm1
  exact div_nonneg (mul_nonneg p18_sol0_nonneg (Real.sqrt_nonneg 8))
    (le_of_lt p18_tau0_pos)

private theorem p18_mm2_nonneg : 0 ≤ mm2 := by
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
  have htau : (0:ℝ) < 6 * tau0 := by linarith [p18_tau0_pos]
  unfold mm2
  refine div_nonneg (mul_nonneg ?_ (Real.sqrt_nonneg 2)) (le_of_lt htau)
  linarith

/-! ### setSum micro kit -/

private theorem p18_setSum_nonneg {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ)
    (h : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ setSum s f := by
  unfold setSum
  rw [dif_pos hs]
  exact Finset.sum_nonneg fun a ha =>
    h a ((Set.Finite.mem_toFinset hs).mp ha)

private theorem p18_setSum_le_card_mul {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ)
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

private theorem p18_setSum_congr {α : Type*} {s : Set α} (hs : s.Finite) {f g : α → ℝ}
    (h : ∀ a ∈ s, f a = g a) : setSum s f = setSum s g := by
  unfold setSum
  rw [dif_pos hs, dif_pos hs]
  exact Finset.sum_congr rfl fun a ha =>
    h a ((Set.Finite.mem_toFinset hs).mp ha)

/-! ### sol positivity -/

private theorem p18_sol_nonneg (x : V3) (C : Set V3) : 0 ≤ sol x C := by
  unfold sol
  split
  · rename_i h
    have h1 : 0 ≤ MeasureTheory.volume.real (C ∩ Metric.ball x (Classical.choose h)) :=
      MeasureTheory.measureReal_nonneg
    exact div_nonneg (mul_nonneg (by norm_num) h1)
      (pow_nonneg (le_of_lt (Classical.choose_spec h).1) 3)
  · exact le_refl 0

private theorem p18_totalSolid_nonneg (V X : Set V3) (hp : Packing V) (hs : saturated V)
    (hm : X ∈ mcellSet V) : 0 ≤ totalSolid V X := by
  refine p18_setSum_nonneg (FINITE_VX V X hp hs hm) _ fun x hx => ?_
  exact p18_sol_nonneg x X

/-! ### gammaE (pattern-lambda) bound -/

private noncomputable def p18_gammaE (V X : Set V3) (f : ℝ → ℝ) (e : Set V3) : ℝ :=
  if e ∈ edgeX V X then
    let q := Classical.epsilon fun r : V3 × V3 => e = {r.1, r.2}
    dihX V X (q.1, q.2) * f (hl [q.1, q.2])
  else 0

private theorem p18_gammaE_le (V X : Set V3) (e : Set V3) :
    p18_gammaE V X lmfun e ≤ Real.pi * (h0 / (h0 - 1)) := by
  unfold p18_gammaE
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

/-! ### card edgeX ≤ 16 -/

private theorem p18_cellParams_spec (V : Set V3) (X : Set V3) (hm : X ∈ mcellSet V) :
    (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧ X = mcell (cellParams V X).1 V
      (cellParams V X).2 := by
  obtain ⟨i, ul, rfl, hb⟩ := hm
  have hwit : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ mcell i V ul = mcell p.1 V p.2 := by
    rcases le_or_gt i 4 with h4 | h4
    · exact ⟨(i, ul), h4, hb, rfl⟩
    · exact ⟨(4, ul), le_refl 4, hb, (MCELL_EXPLICIT i V ul).2.2.2.2 (le_of_lt h4)⟩
  exact Classical.epsilon_spec (p := fun p : ℕ × List V3 =>
    p.1 ≤ 4 ∧ barV V 3 p.2 ∧ mcell i V ul = mcell p.1 V p.2) hwit

private theorem p18_vx_card_le4 (V : Set V3) (X : Set V3) (hm : X ∈ mcellSet V) :
    Nat.card (VX V X) ≤ 4 := by
  classical
  by_cases hnull : nullSet X
  · rw [VX, if_pos hnull]
    simp
  · obtain ⟨hk, hbarq, hXq⟩ := p18_cellParams_spec V X hm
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

private theorem p18_card_edgex_le16 (V : Set V3) (X : Set V3) (hm : X ∈ mcellSet V) :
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
  have hn := p18_vx_card_le4 V X hm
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

/-! ### main bound -/

private theorem p18_edgex_finite (V : Set V3) (X : Set V3) : (edgeX V X).Finite := by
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

private theorem p18_BOUND_GAMMA_X_lmfun :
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
      div_nonneg (mul_nonneg (by norm_num) p18_mm2_nonneg) Real.pi_pos.le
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
    have hfin : (edgeX V X).Finite := p18_edgex_finite V X
    have hsum : setSum (edgeX V X) (p18_gammaE V X lmfun)
        ≤ 16 * (Real.pi * (h0 / (h0 - 1))) := by
      have hbound := p18_setSum_le_card_mul hfin (p18_gammaE V X lmfun)
        (Real.pi * (h0 / (h0 - 1))) (fun e _ => p18_gammaE_le V X e)
      have hcard := p18_card_edgex_le16 V X hm'
      have h16 : ((Nat.card (edgeX V X) : ℕ) : ℝ) ≤ 16 := by exact_mod_cast hcard
      have hd0 : (0:ℝ) ≤ Real.pi * (h0 / (h0 - 1)) :=
        mul_nonneg Real.pi_pos.le h1.le
      have hcd : ((Nat.card (edgeX V X) : ℕ) : ℝ) * (Real.pi * (h0 / (h0 - 1)))
          ≤ 16 * (Real.pi * (h0 / (h0 - 1))) :=
        mul_le_mul_of_nonneg_right h16 hd0
      linarith
    have hts : 0 ≤ totalSolid V X := p18_totalSolid_nonneg V X hp hs hm'
    have hcoef2 : (0:ℝ) ≤ 2 * mm1 / Real.pi :=
      div_nonneg (mul_nonneg (by norm_num) p18_mm1_nonneg) Real.pi_pos.le
    have hcoef8 : (0:ℝ) ≤ 8 * mm2 / Real.pi :=
      div_nonneg (mul_nonneg (by norm_num) p18_mm2_nonneg) Real.pi_pos.le
    have hexp : gammaX V X lmfun = MeasureTheory.volume.real X - (2 * mm1 / Real.pi) * totalSolid V X
        + (8 * mm2 / Real.pi) * setSum (edgeX V X) (p18_gammaE V X lmfun) := rfl
    rw [hexp]
    have hprod : (8 * mm2 / Real.pi) * setSum (edgeX V X) (p18_gammaE V X lmfun)
        ≤ (8 * mm2 / Real.pi) * (16 * (Real.pi * (h0 / (h0 - 1)))) :=
      mul_le_mul_of_nonneg_left hsum hcoef8
    have hts2 : (0:ℝ) ≤ (2 * mm1 / Real.pi) * totalSolid V X :=
      mul_nonneg hcoef2 hts
    linarith


/-! ### final kit pieces for the SUM_GAMMAX assembly -/

private theorem p18_setSum_le {α : Type*} {s : Set α} (hs : s.Finite) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) : setSum s f ≤ setSum s g := by
  unfold setSum
  rw [dif_pos hs, dif_pos hs]
  exact Finset.sum_le_sum fun a ha =>
    h a ((Set.Finite.mem_toFinset hs).mp ha)

private theorem p18_criticalEdgeX_finite (V X : Set V3) : (criticalEdgeX V X).Finite :=
  (p18_edgex_finite V X).subset fun e he => by
    simp only [criticalEdgeX, Set.mem_setOf_eq] at he ⊢
    obtain ⟨u, v, rfl, hex, -, -⟩ := he
    exact hex

/-- Banked on PA10 `HDTFNFZ` (still `sorry` there; PA15/PA16 already consume it). -/
private theorem p18_vx_sub_cell (V X : Set V3) (u : V3) (hs : saturated V) (hp : Packing V)
    (hm : X ∈ mcellSet V) (hu : u ∈ VX V X) : u ∈ X := by
  obtain ⟨i, ul, rfl, hb⟩ := hm
  by_cases hnull : nullSet (mcell i V ul)
  · rw [VX, if_pos hnull] at hu
    exact absurd hu (by simp)
  · rw [HDTFNFZ (v := u) hs hp hb rfl hnull] at hu
    exact hu.2

private theorem p18_crit_edge_mem_vx (V X : Set V3) (u v : V3) (hm : X ∈ mcellSet V)
    (he : ({u, v} : Set V3) ∈ criticalEdgeX V X) : u ∈ VX V X := by
  simp only [criticalEdgeX, Set.mem_setOf_eq] at he
  obtain ⟨u', v', hpe, hex, -, -⟩ := he
  rw [edgeX, Set.mem_setOf_eq] at hex
  obtain ⟨u0, v0, hpe2, hu0, hv0, -⟩ := hex
  have hu : u ∈ ({u, v} : Set V3) := by simp
  rw [hpe2] at hu
  rcases Set.mem_insert_iff.mp hu with h | h
  · exact h ▸ hu0
  · exact Set.mem_singleton_iff.mp h ▸ hv0

private theorem p18_crit_family_card (V : Set V3) (u v : V3) (hs : saturated V)
    (hp : Packing V) (hu : u ∈ V) (c2n : ℕ)
    (hc2 : ∀ (W : Set V3) (w : V3), saturated W → Packing W → w ∈ W →
      Nat.card {Y : Set V3 | Y ∈ mcellSet W ∧ w ∈ VX W Y} ≤ c2n) :
    Nat.card {X : Set V3 | X ∈ mcellSet V ∧ ({u, v} : Set V3) ∈ criticalEdgeX V X} ≤ c2n := by
  classical
  have hsub : {X : Set V3 | X ∈ mcellSet V ∧ ({u, v} : Set V3) ∈ criticalEdgeX V X} ⊆
      {X : Set V3 | X ∈ mcellSet V ∧ u ∈ VX V X} := fun X hX =>
    ⟨hX.1, p18_crit_edge_mem_vx V X u v hX.1 hX.2⟩
  have hfin2 : ({X : Set V3 | X ∈ mcellSet V ∧ u ∈ VX V X} : Set (Set V3)).Finite := by
    have hsub2 : {X : Set V3 | X ∈ mcellSet V ∧ u ∈ VX V X} ⊆
        {X : Set V3 | X ⊆ Metric.ball u 8 ∧ X ∈ mcellSet V} := by
      intro X hX
      have huX : u ∈ X := p18_vx_sub_cell V X u hs hp hX.1 hX.2
      exact ⟨MCELL_SUBSET_BALL8_2 V X u hp hs hX.1 huX, hX.1⟩
    exact (FINITE_MCELL_SET_LEMMA_2 V 8 u hp hs).subset hsub2
  have hmono : Nat.card {X : Set V3 | X ∈ mcellSet V ∧ ({u, v} : Set V3) ∈ criticalEdgeX V X} ≤
      Nat.card {X : Set V3 | X ∈ mcellSet V ∧ u ∈ VX V X} := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub hfin2
  exact hmono.trans (hc2 V u hs hp hu)

private theorem p18_vx_sub_V (V X : Set V3) (u : V3) (hm : X ∈ mcellSet V)
    (hu : u ∈ VX V X) : u ∈ V := by
  by_cases hnull : nullSet X
  · rw [VX, if_pos hnull] at hu
    exact absurd hu (by simp)
  · obtain ⟨hk, hbarq, -⟩ := p18_cellParams_spec V X hm
    by_cases hp0 : (cellParams V X).1 = 0
    · rw [VX, if_neg hnull, if_pos hp0] at hu
      exact absurd hu (by simp)
    · rw [VX, if_neg hnull, if_neg hp0] at hu
      have hsub : setOfList (truncateSimplex ((cellParams V X).1 - 1)
          (cellParams V X).2) ⊆ setOfList (cellParams V X).2 :=
        SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET _ _ (by rw [hbarq.1]; omega)
      exact BARV_SUBSET V 3 (cellParams V X).2 hbarq (hsub hu)

private theorem p18_two_hplus_lt_three : (2:ℝ) * hplus < 3 := by norm_num [hplus]

/-! ### product-decomposition helper for the ordered-pair sums -/

private theorem p18_setSum_prod {α β : Type*} {A : Set α} {B : Set β} (ha : A.Finite)
    (hb : B.Finite) (f : α × β → ℝ) :
    setSum (A ×ˢ B) f = setSum A (fun a => setSum B (fun b => f (a, b))) := by
  have hprodfin : (A ×ˢ B).Finite := ha.prod hb
  have hprod : hprodfin.toFinset = ha.toFinset ×ˢ hb.toFinset := by
    ext p
    simp only [Set.Finite.mem_toFinset, Set.mem_prod, Finset.mem_product]
  have hlhs : setSum (A ×ˢ B) f = hprodfin.toFinset.sum f := by
    unfold setSum
    exact dif_pos hprodfin
  have hrhs : setSum A (fun a => setSum B (fun b => f (a, b)))
      = ha.toFinset.sum (fun a => hb.toFinset.sum fun b => f (a, b)) := by
    unfold setSum
    refine Eq.trans (dif_pos ha) (Finset.sum_congr rfl fun a _ => ?_)
    exact dif_pos hb
  rw [hlhs, hrhs, hprod]
  exact Finset.sum_product ha.toFinset hb.toFinset f

/-! ### SUM_GAMMAX_LMFUN_ESTIMATE: the cluster-sum main assembly (sum_gamma.hl:62-1462) -/

private theorem p18_sum_gammax_main (V : Set V3) :
    saturated V → Packing V →
    ∃ c : ℝ, ∀ r : ℝ, saturated V → Packing V → 1 ≤ r → cellClusterInequality V →
      TSKAJXY_statement →
      c * r ^ 2 ≤ setSum {X | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
        (fun X => gammaX V X lmfun) := by
  intro hs hp
  classical
  by_cases hsp : saturated V ∧ Packing V
  · -- constants (independent of r)
    obtain ⟨c1, hc1⟩ := p18_BOUND_GAMMA_X_lmfun
    obtain ⟨c2n, hc2⟩ := CARD_MCELL_CONTAINS_POINT_klemma
    obtain ⟨c3, hc3⟩ := BumpP4.BOUND_BETA_BUMP
    obtain ⟨d1, hd1⟩ := PACKING_BALL_BOUNDARY V 0 0 8 hp
    obtain ⟨d3, hd3⟩ := PACKING_BALL_BOUNDARY V 0 0 16 hp
    simp only [add_zero] at hd1 hd3
    set c2 : ℝ := ((c2n : ℕ) : ℝ) with hc2def
    set cc1 : ℝ := max c1 1 with hcc1def
    set cc3 : ℝ := max c3 1 with hcc3def
    have hc2pos : 0 ≤ c2 := Nat.cast_nonneg _
    have hcc1pos : 0 ≤ cc1 := le_trans (by norm_num : (0:ℝ) ≤ 1) (le_max_right c1 1)
    have hcc3pos : 0 ≤ cc3 := le_trans (by norm_num : (0:ℝ) ≤ 1) (le_max_right c3 1)
    have hcc1ge : ∀ W : Set V3, Packing W → saturated W → ∀ Z ∈ mcellSet W,
        gammaX W Z lmfun ≤ cc1 := fun W hW hW2 Z hZ =>
      le_trans (hc1 W Z hW hW2 hZ) (le_max_left _ _)
    have hcc3ge : ∀ (Z e : Set V3), Z ∈ mcellSet V → e ∈ criticalEdgeX V Z →
        betaBumpV1 V e Z ≤ cc3 := by
      intro Z e hmZ he
      show betaBump V e Z ≤ cc3
      exact le_trans (hc3 V Z e hs hp hmZ he) (le_max_left _ _)
    have hXpos : (0:ℝ) ≤ c2 * cc1 := mul_nonneg hc2pos hcc1pos
    have hXpos3 : (0:ℝ) ≤ c2 * cc3 := mul_nonneg hc2pos hcc3pos
    refine ⟨-((32:ℝ) * (c2 * cc1 * d1) + (32:ℝ) * (c2 * cc3 * d3)), ?_⟩
    intro r hsat hpack hr1 hcc hts
    -- the point sets T1/T3/T3' and the boundary counts
    set T1 : Set V3 := V ∩ Metric.ball 0 r with hT1def
    set T3 : Set V3 := {u : V3 | u ∈ V ∧ u ∈ Metric.ball 0 r ∧ u ∉ Metric.ball 0 (r - 8)}
      with hT3def
    set T3' : Set V3 := {u : V3 | u ∈ V ∧ u ∈ Metric.ball 0 r ∧ u ∉ Metric.ball 0 (r - 16)}
      with hT3'def
    have hT1fin : T1.Finite := hp.finite_inter_ball r
    have hT3fin : T3.Finite := hT1fin.subset fun u hu => by
      simp only [hT3def, Set.mem_setOf_eq] at hu
      exact ⟨hu.1, hu.2.1⟩
    have hT3'fin : T3'.Finite := hT1fin.subset fun u hu => by
      simp only [hT3'def, Set.mem_setOf_eq] at hu
      exact ⟨hu.1, hu.2.1⟩
    have hT3seteq : T3 = (V ∩ Metric.ball 0 r) \ (V ∩ Metric.ball 0 (r - 8)) := by
      ext u
      simp only [hT3def, Set.mem_setOf_eq, Set.mem_diff, Set.mem_inter_iff]
      tauto
    have hT3'seteq : T3' = (V ∩ Metric.ball 0 r) \ (V ∩ Metric.ball 0 (r - 16)) := by
      ext u
      simp only [hT3'def, Set.mem_setOf_eq, Set.mem_diff, Set.mem_inter_iff]
      tauto
    have hT3card : Nat.card T3 = Nat.card ↥((V ∩ Metric.ball 0 r) \
        (V ∩ Metric.ball 0 (r - 8))) := by rw [hT3seteq]
    have hT3'card : Nat.card T3' = Nat.card ↥((V ∩ Metric.ball 0 r) \
        (V ∩ Metric.ball 0 (r - 16))) := by rw [hT3'seteq]
    have hd1r : ((Nat.card T3 : ℕ) : ℝ) ≤ d1 * r ^ 2 := by rw [hT3card]; exact hd1 r hr1
    have hd3r : ((Nat.card T3' : ℕ) : ℝ) ≤ d3 * r ^ 2 := by rw [hT3'card]; exact hd3 r hr1
    -- the cell families B/B0/B1
    set B : Set (Set V3) := {X | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V} with hBdef
    set B0 : Set (Set V3) := {X | X ∈ B ∧ criticalEdgeX V X = ∅} with hB0def
    set B1 : Set (Set V3) := {X | X ∈ B ∧ criticalEdgeX V X ≠ ∅} with hB1def
    have hBfin : B.Finite := FINITE_MCELL_SET_LEMMA V r hp hs
    have hB0fin : B0.Finite := hBfin.subset fun X hX => hX.1
    have hB1fin : B1.Finite := hBfin.subset fun X hX => hX.1
    have hB0pos : 0 ≤ setSum B0 (fun X => gammaX V X lmfun) :=
      p18_setSum_nonneg hB0fin _ fun X hX => hts V X hsat hpack hX.1.2 hX.2
    have hBsplit : B = B0 ∪ B1 := by
      ext X
      simp only [hBdef, hB0def, hB1def, Set.mem_setOf_eq, Set.mem_union]
      tauto
    have hB0B1disj : Disjoint B0 B1 := by
      rw [Set.disjoint_left]
      intro X h1 h2
      simp only [hB0def, hB1def, Set.mem_setOf_eq] at h1 h2
      exact h2.2 h1.2
    -- the edge pair sets T2/T4/T4'
    set T2 : Set (Set V3) := {y | ∃ u, u ∈ T1 ∧ ∃ v, v ∈ T1 ∧ u ≠ v ∧
      y = ({u, v} : Set V3) ∧ hl [u, v] ≤ hplus} with hT2def
    set T4 : Set (Set V3) := {e | ∃ m ∈ T3, ∃ n ∈ T3, m ≠ n ∧
      dist m n ≤ 2 * hplus ∧ e = ({m, n} : Set V3)} with hT4def
    set T4' : Set (Set V3) := {e | ∃ m ∈ T3', ∃ n ∈ T3', m ≠ n ∧
      dist m n ≤ 2 * hplus ∧ e = ({m, n} : Set V3)} with hT4'def
    have hT2fin : T2.Finite := by
      refine ((hT1fin.prod hT1fin).image
        (fun p : V3 × V3 => ({p.1, p.2} : Set V3))).subset ?_
      intro e he
      simp only [hT2def, Set.mem_setOf_eq] at he
      obtain ⟨u, hu, v, hv, hne, rfl, hle⟩ := he
      exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    have hT4fin : T4.Finite := by
      refine ((hT3fin.prod hT3fin).image
        (fun p : V3 × V3 => ({p.1, p.2} : Set V3))).subset ?_
      intro e he
      simp only [hT4def, Set.mem_setOf_eq] at he
      obtain ⟨m, hm, n, hn, hne, hdle, rfl⟩ := he
      exact ⟨(m, n), ⟨hm, hn⟩, rfl⟩
    have hT4'fin : T4'.Finite := by
      refine ((hT3'fin.prod hT3'fin).image
        (fun p : V3 × V3 => ({p.1, p.2} : Set V3))).subset ?_
      intro e he
      simp only [hT4'def, Set.mem_setOf_eq] at he
      obtain ⟨m, hm, n, hn, hne, hdle, rfl⟩ := he
      exact ⟨(m, n), ⟨hm, hn⟩, rfl⟩
    have hT4sub : T4 ⊆ T2 := by
      intro e he
      simp only [hT4def, Set.mem_setOf_eq] at he
      obtain ⟨m, hm, n, hn, hne, hdle, rfl⟩ := he
      simp only [hT3def, Set.mem_setOf_eq] at hm hn
      simp only [hT2def, Set.mem_setOf_eq]
      refine ⟨m, ⟨hm.1, hm.2.1⟩, n, ⟨hn.1, hn.2.1⟩, hne, rfl, ?_⟩
      rw [HL_2]
      linarith
    have hT4'sub : T4' ⊆ T2 := by
      intro e he
      simp only [hT4'def, Set.mem_setOf_eq] at he
      obtain ⟨m, hm, n, hn, hne, hdle, rfl⟩ := he
      simp only [hT3'def, Set.mem_setOf_eq] at hm hn
      simp only [hT2def, Set.mem_setOf_eq]
      refine ⟨m, ⟨hm.1, hm.2.1⟩, n, ⟨hn.1, hn.2.1⟩, hne, rfl, ?_⟩
      rw [HL_2]
      linarith
    -- critical edges of cells in B are T2 pairs
    have hcritT2 : ∀ X ∈ B, ∀ e ∈ criticalEdgeX V X, e ∈ T2 := by
      intro X hX e he
      rw [criticalEdgeX, Set.mem_setOf_eq] at he
      obtain ⟨u, v, rfl, hex, -, hhi⟩ := he
      rw [edgeX, Set.mem_setOf_eq] at hex
      obtain ⟨u0, v0, hpe, hu0, hv0, hne⟩ := hex
      have huVX : u ∈ VX V X ∨ u ∈ VX V X := by
        have h1 : u ∈ ({u, v} : Set V3) := by simp
        rw [hpe] at h1
        rcases Set.mem_insert_iff.mp h1 with h | h
        · exact Or.inl (h ▸ hu0)
        · exact Or.inr (Set.mem_singleton_iff.mp h ▸ hv0)
      have hvVX : v ∈ VX V X ∨ v ∈ VX V X := by
        have h1 : v ∈ ({u, v} : Set V3) := by simp
        rw [hpe] at h1
        rcases Set.mem_insert_iff.mp h1 with h | h
        · exact Or.inl (h ▸ hu0)
        · exact Or.inr (Set.mem_singleton_iff.mp h ▸ hv0)
      have huV : u ∈ V ∧ u ∈ X := by
        rcases huVX with h | h
        · exact ⟨p18_vx_sub_V V X u hX.2 h, p18_vx_sub_cell V X u hs hp hX.2 h⟩
        · exact ⟨p18_vx_sub_V V X u hX.2 h, p18_vx_sub_cell V X u hs hp hX.2 h⟩
      have hvV : v ∈ V ∧ v ∈ X := by
        rcases hvVX with h | h
        · exact ⟨p18_vx_sub_V V X v hX.2 h, p18_vx_sub_cell V X v hs hp hX.2 h⟩
        · exact ⟨p18_vx_sub_V V X v hX.2 h, p18_vx_sub_cell V X v hs hp hX.2 h⟩
      have huv : u ≠ v := by
        by_contra hcon
        have h1 : v0 ∈ ({u0, v0} : Set V3) := by simp
        have h2 : u0 ∈ ({u0, v0} : Set V3) := by simp
        rw [← hpe, ← hcon] at h1 h2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
        rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1
        · exact hne (h2.trans h1.symm)
        · exact hne (h2.trans h1.symm)
        · exact hne (h2.trans h1.symm)
        · exact hne (h2.trans h1.symm)
      simp only [hT2def, Set.mem_setOf_eq, hT1def, Set.mem_inter_iff]
      exact ⟨u, ⟨huV.1, Metric.mem_ball.mpr (hX.1 huV.2)⟩, v,
        ⟨hvV.1, Metric.mem_ball.mpr (hX.1 hvV.2)⟩, huv, rfl, hhi⟩
    have hcritXset : ∀ X ∈ B,
        criticalEdgeX V X = {e : Set V3 | e ∈ T2 ∧ e ∈ criticalEdgeX V X} := by
      intro X hX
      ext e
      simp only [Set.mem_setOf_eq]
      constructor
      · intro he
        exact ⟨hcritT2 X hX e he, he⟩
      · intro he
        exact he.2
    -- criticalWeight bounds
    have hcritWle : ∀ X : Set V3, criticalWeight V X ≤ 1 := by
      intro X
      by_cases h0 : Nat.card (criticalEdgeX V X) = 0
      · unfold criticalWeight
        rw [h0]
        norm_num
      · have hposr : (0:ℝ) < ((Nat.card (criticalEdgeX V X) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have h1le : (1:ℝ) ≤ ((Nat.card (criticalEdgeX V X) : ℕ) : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero h0
        unfold criticalWeight
        exact (div_le_one hposr).mpr h1le
    have hcritWnn : ∀ X : Set V3, 0 ≤ criticalWeight V X := by
      intro X
      unfold criticalWeight
      exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hcardpos : ∀ X : Set V3, criticalEdgeX V X ≠ ∅ →
        1 ≤ (Nat.card (criticalEdgeX V X) : ℕ) := by
      intro X hne
      have hfin := p18_criticalEdgeX_finite V X
      have hnp : (criticalEdgeX V X).Nonempty := (Set.nonempty_iff_ne_empty).mpr hne
      obtain ⟨e, he⟩ := hnp
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
      exact Finset.card_pos.mpr ⟨e, (Set.Finite.mem_toFinset hfin).mpr he⟩
    -- endpoint data and cluster-family finiteness/cardinality for T2 edges
    have hT2pts : ∀ e ∈ T2, ∃ u : V3, ∃ v : V3, e = ({u, v} : Set V3) ∧ u ≠ v ∧
        u ∈ V ∧ u ∈ Metric.ball 0 r ∧ v ∈ V ∧ v ∈ Metric.ball 0 r ∧
        hl [u, v] ≤ hplus ∧ dist u v ≤ 2 * hplus := by
      intro e he
      simp only [hT2def, Set.mem_setOf_eq] at he
      obtain ⟨u, hu, v, hv, hne, rfl, hle⟩ := he
      simp only [hT1def, Set.mem_inter_iff] at hu hv
      refine ⟨u, v, rfl, hne, hu.1, hu.2, hv.1, hv.2, hle, ?_⟩
      rw [HL_2] at hle
      linarith
    have hfamfin : ∀ e ∈ T2, (cellCluster V e).Finite := by
      intro e he
      obtain ⟨u, v, rfl, hne, huV, huB, hvV, hvB, hle, hdle⟩ := hT2pts e he
      have huX : ∀ X ∈ cellCluster V ({u, v} : Set V3), u ∈ X := by
        intro X hX
        simp only [cellCluster, Set.mem_setOf_eq] at hX
        have hsub := CRITICAL_EDGEX_SUBSET_MCELL V X ({u, v} : Set V3) hp hs hX.2 hX.1
        exact hsub (by simp)
      exact (FINITE_MCELL_SET_LEMMA_2 V 8 u hp hs).subset fun X hX =>
        ⟨MCELL_SUBSET_BALL8_2 V X u hp hs hX.2 (huX X hX), hX.2⟩
    have hfameq : ∀ (u v : V3), cellCluster V ({u, v} : Set V3) =
        {X : Set V3 | X ∈ mcellSet V ∧ ({u, v} : Set V3) ∈ criticalEdgeX V X} := by
      intro u v
      ext X
      simp only [cellCluster, Set.mem_setOf_eq]
      tauto
    have hfamcard : ∀ e ∈ T2, ((Nat.card (cellCluster V e) : ℕ) : ℝ) ≤ c2 := by
      intro e he
      obtain ⟨u, v, rfl, hne, huV, huB, hvV, hvB, hle, hdle⟩ := hT2pts e he
      rw [hfameq u v]
      exact Nat.cast_le.mpr (p18_crit_family_card V u v hs hp huV c2n hc2)
    -- inner/outer families of a cluster (w.r.t. ball 0 r and ball 0 (r-8))
    set innr : Set V3 → Set (Set V3) :=
      fun e => {X | X ∈ cellCluster V e ∧ X ⊆ Metric.ball 0 r} with hinnrdef
    set outr : Set V3 → Set (Set V3) :=
      fun e => {X | X ∈ cellCluster V e ∧ ¬(X ⊆ Metric.ball 0 r)} with houtrdef
    set inn8 : Set V3 → Set (Set V3) :=
      fun e => {X | X ∈ cellCluster V e ∧ X ⊆ Metric.ball 0 (r - 8)} with hinn8def
    set ann8 : Set V3 → Set (Set V3) :=
      fun e => {X | X ∈ cellCluster V e ∧ ¬(X ⊆ Metric.ball 0 (r - 8))} with hann8def
    have hinnrfin : ∀ e ∈ T2, (innr e).Finite := fun e he =>
      ((hfamfin e he).subset fun X hX => by obtain ⟨h1, -⟩ := hX; exact h1)
    have houtrfin : ∀ e ∈ T2, (outr e).Finite := fun e he =>
      ((hfamfin e he).subset fun X hX => by obtain ⟨h1, -⟩ := hX; exact h1)
    have hinn8fin : ∀ e ∈ T2, (inn8 e).Finite := fun e he =>
      ((hfamfin e he).subset fun X hX => by obtain ⟨h1, -⟩ := hX; exact h1)
    have hann8fin : ∀ e ∈ T2, (ann8 e).Finite := fun e he =>
      ((hfamfin e he).subset fun X hX => by obtain ⟨h1, -⟩ := hX; exact h1)
    have hfamunion : ∀ e : Set V3, cellCluster V e = innr e ∪ outr e := by
      intro e
      ext X
      show (e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V) ↔
        (X ∈ {q : Set V3 | q ∈ cellCluster V e ∧ q ⊆ Metric.ball 0 r} ∨
         X ∈ {q : Set V3 | q ∈ cellCluster V e ∧ ¬(q ⊆ Metric.ball 0 r)})
      simp only [cellCluster, Set.mem_setOf_eq, Set.mem_union]
      tauto
    have hdisj : ∀ e : Set V3, Disjoint (innr e) (outr e) := by
      intro e
      rw [Set.disjoint_left]
      intro X h1 h2
      obtain ⟨-, h1'⟩ := h1
      obtain ⟨-, h2''⟩ := h2
      exact h2'' h1'
    have hfamunion8 : ∀ e : Set V3, cellCluster V e = inn8 e ∪ ann8 e := by
      intro e
      ext X
      show (e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V) ↔
        (X ∈ {q : Set V3 | q ∈ cellCluster V e ∧ q ⊆ Metric.ball 0 (r - 8)} ∨
         X ∈ {q : Set V3 | q ∈ cellCluster V e ∧ ¬(q ⊆ Metric.ball 0 (r - 8))})
      simp only [cellCluster, Set.mem_setOf_eq, Set.mem_union]
      tauto
    have hdisj8 : ∀ e : Set V3, Disjoint (inn8 e) (ann8 e) := by
      intro e
      rw [Set.disjoint_left]
      intro X h1 h2
      obtain ⟨-, h1'⟩ := h1
      obtain ⟨-, h2''⟩ := h2
      exact h2'' h1'
    -- per-edge cluster inequality (from cellClusterInequality)
    have hcluster : ∀ e ∈ T2,
        setSum (innr e) (fun X => gammaX V X lmfun * criticalWeight V X)
          + setSum (outr e) (fun X => gammaX V X lmfun * criticalWeight V X)
          + setSum (cellCluster V e) (fun X => betaBumpV1 V e X) ≥ 0 := by
      intro e he
      obtain ⟨u, v, rfl, hne, huV, huB, hvV, hvB, hle, hdle⟩ := hT2pts e he
      have h0 : 0 ≤ setSum (cellCluster V ({u, v} : Set V3))
          (fun X => gammaX V X lmfun * criticalWeight V X
            + betaBumpV1 V ({u, v} : Set V3) X) := by
        simpa only [clusterGamma] using hcc ({u, v} : Set V3)
      rw [hfamunion ({u, v} : Set V3), p18_setSum_union (hinnrfin _ he) (houtrfin _ he)
        (hdisj ({u, v} : Set V3)) (fun X => gammaX V X lmfun * criticalWeight V X
          + betaBumpV1 V ({u, v} : Set V3) X),
        ← p18_setSum_add (hinnrfin _ he) (fun X => gammaX V X lmfun * criticalWeight V X)
          (fun X => betaBumpV1 V ({u, v} : Set V3) X),
        ← p18_setSum_add (houtrfin _ he) (fun X => gammaX V X lmfun * criticalWeight V X)
          (fun X => betaBumpV1 V ({u, v} : Set V3) X)] at h0
      have hβ : setSum (cellCluster V ({u, v} : Set V3))
          (fun X => betaBumpV1 V ({u, v} : Set V3) X)
          = setSum (innr ({u, v} : Set V3)) (fun X => betaBumpV1 V ({u, v} : Set V3) X)
            + setSum (outr ({u, v} : Set V3)) (fun X => betaBumpV1 V ({u, v} : Set V3) X) := by
        rw [hfamunion ({u, v} : Set V3), p18_setSum_union (hinnrfin _ he) (houtrfin _ he)
          (hdisj ({u, v} : Set V3)) (fun X => betaBumpV1 V ({u, v} : Set V3) X)]
      linarith
    -- per-edge bounds for the two remainder sums
    have hQ2le : ∀ e ∈ T2,
        setSum (outr e) (fun X => gammaX V X lmfun * criticalWeight V X) ≤ c2 * cc1 := by
      intro e he
      obtain ⟨u, v, rfl, hne, huV, huB, hvV, hvB, hle, hdle⟩ := hT2pts e he
      have hcardmono : ((Nat.card (outr ({u, v} : Set V3)) : ℕ) : ℝ)
          ≤ ((Nat.card (cellCluster V ({u, v} : Set V3)) : ℕ) : ℝ) := by
        refine Nat.cast_le.mpr ?_
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        refine Set.ncard_le_ncard (fun X hX => ?_) (hfamfin ({u, v} : Set V3) he)
        obtain ⟨h1, -⟩ := hX
        exact h1
      calc setSum (outr ({u, v} : Set V3)) (fun X => gammaX V X lmfun * criticalWeight V X)
          ≤ setSum (outr ({u, v} : Set V3)) (fun _ => cc1) := by
            refine p18_setSum_le (houtrfin ({u, v} : Set V3) he) _ _ fun X hX => ?_
            obtain ⟨hfam, -⟩ := hX
            simp only [cellCluster, Set.mem_setOf_eq] at hfam
            have hgm : gammaX V X lmfun ≤ cc1 := hcc1ge V hp hs X hfam.2
            calc gammaX V X lmfun * criticalWeight V X
                ≤ cc1 * criticalWeight V X := mul_le_mul_of_nonneg_right hgm (hcritWnn X)
              _ ≤ cc1 * 1 := mul_le_mul_of_nonneg_left (hcritWle X) hcc1pos
              _ = cc1 := by ring
        _ = ((Nat.card (outr ({u, v} : Set V3)) : ℕ) : ℝ) * cc1 :=
            p18_setSum_const (houtrfin ({u, v} : Set V3) he) cc1
        _ ≤ ((Nat.card (cellCluster V ({u, v} : Set V3)) : ℕ) : ℝ) * cc1 :=
            mul_le_mul_of_nonneg_right hcardmono hcc1pos
        _ ≤ c2 * cc1 := mul_le_mul_of_nonneg_right (hfamcard ({u, v} : Set V3) he) hcc1pos
    have hQ3outle : ∀ e ∈ T2,
        setSum (ann8 e) (fun X => betaBumpV1 V e X) ≤ c2 * cc3 := by
      intro e he
      obtain ⟨u, v, rfl, hne, huV, huB, hvV, hvB, hle, hdle⟩ := hT2pts e he
      have hcardmono : ((Nat.card (ann8 ({u, v} : Set V3)) : ℕ) : ℝ)
          ≤ ((Nat.card (cellCluster V ({u, v} : Set V3)) : ℕ) : ℝ) := by
        refine Nat.cast_le.mpr ?_
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        refine Set.ncard_le_ncard (fun X hX => ?_) (hfamfin ({u, v} : Set V3) he)
        obtain ⟨h1, -⟩ := hX
        exact h1
      calc setSum (ann8 ({u, v} : Set V3)) (fun X => betaBumpV1 V ({u, v} : Set V3) X)
          ≤ setSum (ann8 ({u, v} : Set V3)) (fun _ => cc3) := by
            refine p18_setSum_le (hann8fin ({u, v} : Set V3) he) _ _ fun X hX => ?_
            obtain ⟨hfam, -⟩ := hX
            simp only [cellCluster, Set.mem_setOf_eq] at hfam
            exact hcc3ge X ({u, v} : Set V3) hfam.2 hfam.1
        _ = ((Nat.card (ann8 ({u, v} : Set V3)) : ℕ) : ℝ) * cc3 :=
            p18_setSum_const (hann8fin ({u, v} : Set V3) he) cc3
        _ ≤ ((Nat.card (cellCluster V ({u, v} : Set V3)) : ℕ) : ℝ) * cc3 :=
            mul_le_mul_of_nonneg_right hcardmono hcc3pos
        _ ≤ c2 * cc3 := mul_le_mul_of_nonneg_right (hfamcard ({u, v} : Set V3) he) hcc3pos
    have hbeta3le : ∀ e ∈ T2,
        setSum (cellCluster V e) (fun X => betaBumpV1 V e X) ≤ c2 * cc3 := by
      intro e he
      obtain ⟨u, v, rfl, hne, huV, huB, hvV, hvB, hle, hdle⟩ := hT2pts e he
      calc setSum (cellCluster V ({u, v} : Set V3)) (fun X => betaBumpV1 V ({u, v} : Set V3) X)
          ≤ setSum (cellCluster V ({u, v} : Set V3)) (fun _ => cc3) := by
            refine p18_setSum_le (hfamfin ({u, v} : Set V3) he) _ _ fun X hX => ?_
            simp only [cellCluster, Set.mem_setOf_eq] at hX
            exact hcc3ge X ({u, v} : Set V3) hX.2 hX.1
        _ = ((Nat.card (cellCluster V ({u, v} : Set V3)) : ℕ) : ℝ) * cc3 :=
            p18_setSum_const (hfamfin ({u, v} : Set V3) he) cc3
        _ ≤ c2 * cc3 := mul_le_mul_of_nonneg_right (hfamcard ({u, v} : Set V3) he) hcc3pos
    -- outside families are empty off T4/T4'
    have houtempty : ∀ e ∈ T2, e ∉ T4 → outr e = (∅ : Set (Set V3)) := by
      intro e he hne4
      obtain ⟨u, v, rfl, hne, huV, huB, hvV, hvB, hle, hdle⟩ := hT2pts e he
      refine Set.eq_empty_iff_forall_notMem.mpr fun X hX => ?_
      obtain ⟨hfam, hnotsub⟩ := hX
      simp only [cellCluster, Set.mem_setOf_eq] at hfam
      rw [Set.not_subset] at hnotsub
      obtain ⟨p, hpX, hpball⟩ := hnotsub
      have hmX : X ∈ mcellSet V := hfam.2
      have hsubX := CRITICAL_EDGEX_SUBSET_MCELL V X ({u, v} : Set V3) hp hs hmX hfam.1
      have huX2 : u ∈ X := hsubX (by simp)
      have hvX2 : v ∈ X := hsubX (by simp)
      have hpu : dist p u < 8 := MCELL_SUBSET_BALL8_2 V X u hp hs hmX huX2 hpX
      have hpv : dist p v < 8 := MCELL_SUBSET_BALL8_2 V X v hp hs hmX hvX2 hpX
      have hp0 : r ≤ dist p 0 := not_lt.mp (fun hc => hpball (Metric.mem_ball.mpr hc))
      have hu0 : r - 8 < dist u 0 := by
        have htri : dist p 0 ≤ dist p u + dist u 0 := dist_triangle p u 0
        linarith
      have hv0 : r - 8 < dist v 0 := by
        have htri : dist p 0 ≤ dist p v + dist v 0 := dist_triangle p v 0
        linarith
      exact hne4 ⟨u, ⟨huV, huB, fun hcon => by
        have := Metric.mem_ball.mp hcon; linarith⟩,
        v, ⟨hvV, hvB, fun hcon => by
        have := Metric.mem_ball.mp hcon; linarith⟩, hne,
        by rw [HL_2] at hle; linarith, rfl⟩
    have hann8empty : ∀ e ∈ T2, e ∉ T4' → ann8 e = (∅ : Set (Set V3)) := by
      intro e he hne4
      obtain ⟨u, v, rfl, hne, huV, huB, hvV, hvB, hle, hdle⟩ := hT2pts e he
      refine Set.eq_empty_iff_forall_notMem.mpr fun X hX => ?_
      obtain ⟨hfam, hnotsub⟩ := hX
      simp only [cellCluster, Set.mem_setOf_eq] at hfam
      rw [Set.not_subset] at hnotsub
      obtain ⟨p, hpX, hpball⟩ := hnotsub
      have hmX : X ∈ mcellSet V := hfam.2
      have hsubX := CRITICAL_EDGEX_SUBSET_MCELL V X ({u, v} : Set V3) hp hs hmX hfam.1
      have huX2 : u ∈ X := hsubX (by simp)
      have hvX2 : v ∈ X := hsubX (by simp)
      have hpu : dist p u < 8 := MCELL_SUBSET_BALL8_2 V X u hp hs hmX huX2 hpX
      have hpv : dist p v < 8 := MCELL_SUBSET_BALL8_2 V X v hp hs hmX hvX2 hpX
      have hp08 : r - 8 ≤ dist p 0 := not_lt.mp (fun hc => hpball (Metric.mem_ball.mpr hc))
      have hu0 : r - 16 < dist u 0 := by
        have htri : dist p 0 ≤ dist p u + dist u 0 := dist_triangle p u 0
        linarith
      have hv0 : r - 16 < dist v 0 := by
        have htri : dist p 0 ≤ dist p v + dist v 0 := dist_triangle p v 0
        linarith
      exact hne4 ⟨u, ⟨huV, huB, fun hcon => by
        have := Metric.mem_ball.mp hcon; linarith⟩,
        v, ⟨hvV, hvB, fun hcon => by
        have := Metric.mem_ball.mp hcon; linarith⟩, hne,
        by rw [HL_2] at hle; linarith, rfl⟩
    -- the reweighting on B1: gammaX = gammaX * (card * weight) = sum over critical edges
    have hreweight : setSum B1 (fun X => gammaX V X lmfun)
        = setSum T2 (fun e => setSum B1 (fun X => if e ∈ criticalEdgeX V X
            then gammaX V X lmfun * criticalWeight V X else 0)) := by
      have hstepA : ∀ X ∈ B1, gammaX V X lmfun
          = setSum (criticalEdgeX V X)
              (fun _ => gammaX V X lmfun * criticalWeight V X) := by
        intro X hX
        simp only [hB1def, Set.mem_setOf_eq] at hX
        obtain ⟨hXB, hne⟩ := hX
        have hposr : (0:ℝ) < ((Nat.card (criticalEdgeX V X) : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hcardpos X hne))
        have hcne : ((Nat.card (criticalEdgeX V X) : ℕ) : ℝ) ≠ 0 := ne_of_gt hposr
        have hcard1 : ((Nat.card (criticalEdgeX V X) : ℕ) : ℝ) * criticalWeight V X = 1 := by
          unfold criticalWeight
          rw [mul_comm]
          exact div_mul_cancel₀ (1:ℝ) hcne
        have h1 : setSum (criticalEdgeX V X)
            (fun _ => gammaX V X lmfun * criticalWeight V X)
            = gammaX V X lmfun
              * (((Nat.card (criticalEdgeX V X) : ℕ) : ℝ) * criticalWeight V X) := by
          rw [p18_setSum_lmul (p18_criticalEdgeX_finite V X) (gammaX V X lmfun)
            (fun _ => criticalWeight V X), p18_setSum_const
            (p18_criticalEdgeX_finite V X) (criticalWeight V X)]
        rw [h1, hcard1, mul_one]
      have hstepB : ∀ X ∈ B1, setSum (criticalEdgeX V X)
          (fun _ => gammaX V X lmfun * criticalWeight V X)
          = setSum T2 (fun e => if e ∈ criticalEdgeX V X
              then gammaX V X lmfun * criticalWeight V X else 0) := by
        intro X hX
        have hXB : X ∈ B := by
          simp only [hB1def, Set.mem_setOf_eq] at hX
          exact hX.1
        calc setSum (criticalEdgeX V X) (fun _ => gammaX V X lmfun * criticalWeight V X)
            = setSum {e : Set V3 | e ∈ T2 ∧ e ∈ criticalEdgeX V X}
                (fun _ => gammaX V X lmfun * criticalWeight V X) := by
              conv_lhs => rw [hcritXset X hXB]
          _ = setSum T2 (fun e => if e ∈ criticalEdgeX V X
                then gammaX V X lmfun * criticalWeight V X else 0) :=
              p18_setSum_filter hT2fin (fun e => e ∈ criticalEdgeX V X)
                (fun _ => gammaX V X lmfun * criticalWeight V X)
      rw [p18_setSum_congr hB1fin hstepA, p18_setSum_congr hB1fin hstepB,
        p18_setSum_fubini hB1fin hT2fin (fun (X e : Set V3) => if e ∈ criticalEdgeX V X
          then gammaX V X lmfun * criticalWeight V X else 0)]
    -- the B1 sum dominates the two remainder sums over T2
    have hQ1 : setSum T2 (fun e => setSum B1 (fun X => if e ∈ criticalEdgeX V X
          then gammaX V X lmfun * criticalWeight V X else 0))
        + setSum T2 (fun e => setSum (outr e)
            (fun X => gammaX V X lmfun * criticalWeight V X))
        + setSum T2 (fun e => setSum (cellCluster V e) (fun X => betaBumpV1 V e X)) ≥ 0 := by
      have hsplit : 0 ≤ setSum T2 (fun e => setSum B1 (fun X => if e ∈ criticalEdgeX V X
            then gammaX V X lmfun * criticalWeight V X else 0)
          + setSum (outr e) (fun X => gammaX V X lmfun * criticalWeight V X)
          + setSum (cellCluster V e) (fun X => betaBumpV1 V e X)) := by
        refine p18_setSum_nonneg hT2fin _ fun e he => ?_
        have hB1e : setSum B1 (fun X => if e ∈ criticalEdgeX V X
            then gammaX V X lmfun * criticalWeight V X else 0)
            = setSum (innr e) (fun X => gammaX V X lmfun * criticalWeight V X) := by
          have hkey : ∀ Y : Set V3, e ∈ criticalEdgeX V Y → criticalEdgeX V Y ≠ ∅ :=
            fun Y hh hcon => by rw [hcon] at hh; exact hh
          have hseteq3 : {X : Set V3 | X ∈ B1 ∧ e ∈ criticalEdgeX V X} = innr e := by
            ext Y
            show (((Y ⊆ Metric.ball 0 r ∧ Y ∈ mcellSet V) ∧ criticalEdgeX V Y ≠ ∅) ∧
                e ∈ criticalEdgeX V Y) ↔
              ((e ∈ criticalEdgeX V Y ∧ Y ∈ mcellSet V) ∧ Y ⊆ Metric.ball 0 r)
            refine ⟨fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.1.1⟩,
              fun h => ⟨⟨⟨h.2, h.1.2⟩, hkey Y h.1.1⟩, h.1.1⟩⟩
          rw [← p18_setSum_filter hB1fin (fun X => e ∈ criticalEdgeX V X)
            (fun X => gammaX V X lmfun * criticalWeight V X), hseteq3]
        rw [hB1e]
        exact hcluster e he
      have h2a := p18_setSum_add hT2fin
        (fun e => setSum B1 (fun X => if e ∈ criticalEdgeX V X
          then gammaX V X lmfun * criticalWeight V X else 0))
        (fun e => setSum (outr e) (fun X => gammaX V X lmfun * criticalWeight V X))
      have h2 := p18_setSum_add hT2fin
        (fun e => setSum B1 (fun X => if e ∈ criticalEdgeX V X
          then gammaX V X lmfun * criticalWeight V X else 0)
          + setSum (outr e) (fun X => gammaX V X lmfun * criticalWeight V X))
        (fun e => setSum (cellCluster V e) (fun X => betaBumpV1 V e X))
      rw [h2a, h2]
      exact hsplit
    have hQ3split : setSum T2 (fun e => setSum (cellCluster V e)
          (fun X => betaBumpV1 V e X))
        = setSum T2 (fun e => setSum (inn8 e) (fun X => betaBumpV1 V e X))
          + setSum T2 (fun e => setSum (ann8 e) (fun X => betaBumpV1 V e X)) := by
      refine Eq.trans ?_ (p18_setSum_add hT2fin
        (fun e => setSum (inn8 e) (fun X => betaBumpV1 V e X))
        (fun e => setSum (ann8 e) (fun X => betaBumpV1 V e X))).symm
      refine p18_setSum_congr hT2fin (fun e he => ?_)
      rw [hfamunion8 e, p18_setSum_union (hinn8fin e he) (hann8fin e he) (hdisj8 e)
        (fun X => betaBumpV1 V e X)]
    -- the inner (ball r-8) beta-bump sum vanishes (BumpP4.SUM_BETA_BUMP_LEMMA)
    have hQ3in : setSum T2 (fun e => setSum (inn8 e) (fun X => betaBumpV1 V e X)) = 0 := by
      have htfin : ({X : Set V3 | X ⊆ Metric.ball 0 (r - 8) ∧ X ∈ mcellSet V} :
          Set (Set V3)).Finite := FINITE_MCELL_SET_LEMMA_2 V (r - 8) 0 hp hs
      have hstep : ∀ e : Set V3, setSum (inn8 e) (fun X => betaBumpV1 V e X)
          = setSum {X : Set V3 | X ⊆ Metric.ball 0 (r - 8) ∧ X ∈ mcellSet V}
              (fun X => if e ∈ criticalEdgeX V X then betaBumpV1 V e X else 0) := by
        intro e
        have hseteq2 : (inn8 e : Set (Set V3))
            = {X : Set V3 | X ∈ {X : Set V3 | X ⊆ Metric.ball 0 (r - 8) ∧ X ∈ mcellSet V}
                ∧ e ∈ criticalEdgeX V X} := by
          ext X
          show ((e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V) ∧
              X ⊆ Metric.ball 0 (r - 8)) ↔
            ((X ⊆ Metric.ball 0 (r - 8) ∧ X ∈ mcellSet V) ∧ e ∈ criticalEdgeX V X)
          tauto
        rw [hseteq2, p18_setSum_filter htfin (fun X => e ∈ criticalEdgeX V X)
          (fun X => betaBumpV1 V e X)]
      have hzero : ∀ X ∈ {X : Set V3 | X ⊆ Metric.ball 0 (r - 8) ∧ X ∈ mcellSet V},
          setSum T2 (fun e => if e ∈ criticalEdgeX V X then betaBumpV1 V e X else 0) = 0 := by
        intro X hX
        obtain ⟨hsubt, hmX⟩ := hX
        have hXB : X ∈ B :=
          ⟨Set.Subset.trans hsubt (Metric.ball_subset_ball (by linarith)), hmX⟩
        calc setSum T2 (fun e => if e ∈ criticalEdgeX V X then betaBumpV1 V e X else 0)
            = setSum {e : Set V3 | e ∈ T2 ∧ e ∈ criticalEdgeX V X}
                (fun e => betaBumpV1 V e X) :=
              (p18_setSum_filter hT2fin (fun e => e ∈ criticalEdgeX V X)
                (fun e => betaBumpV1 V e X)).symm
          _ = setSum (criticalEdgeX V X) (fun e => betaBumpV1 V e X) := by
              conv_rhs => rw [hcritXset X hXB]
          _ = setSum (criticalEdgeX V X) (fun e => betaBump V e X) :=
              p18_setSum_congr (p18_criticalEdgeX_finite V X)
                (fun e _ => p18_betaBump_eq V e X)
          _ = 0 := BumpP4.SUM_BETA_BUMP_LEMMA V X hs hp hmX
      have hfub := p18_setSum_fubini hT2fin htfin (fun (e X : Set V3) =>
        if e ∈ criticalEdgeX V X then betaBumpV1 V e X else 0)
      simp only [hstep]
      exact hfub.trans (p18_setSum_eq_zero htfin _ hzero)
    -- ordered-pair halving bounds (p18_sum_pair_2_set + fiber count 4^3)
    have hpair' : setSum {p : V3 × V3 | p.1 ∈ T3 ∧ p.2 ∈ T3 ∧ p.1 ≠ p.2 ∧
        dist p.1 p.2 ≤ 2 * hplus} (fun _ => c2 * cc1)
        = 2 * setSum T4 (fun _ => c2 * cc1) := by
      have hp2 := p18_sum_pair_2_set (fun _ => c2 * cc1) T3 (2 * hplus) hT3fin
      simpa using hp2
    have hO4bound : setSum {p : V3 × V3 | p.1 ∈ T3 ∧ p.2 ∈ T3 ∧ p.1 ≠ p.2 ∧
        dist p.1 p.2 ≤ 2 * hplus} (fun _ => c2 * cc1)
        ≤ (64:ℝ) * (d1 * r ^ 2 * (c2 * cc1)) := by
      have hseteq : {p : V3 × V3 | p.1 ∈ T3 ∧ p.2 ∈ T3 ∧ p.1 ≠ p.2 ∧
          dist p.1 p.2 ≤ 2 * hplus}
          = {p : V3 × V3 | p ∈ T3 ×ˢ T3 ∧ (p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * hplus)} := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_prod]
        tauto
      rw [hseteq, p18_setSum_filter (hT3fin.prod hT3fin)
        (fun p : V3 × V3 => p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * hplus) (fun _ => c2 * cc1),
        p18_setSum_prod hT3fin hT3fin (fun p : V3 × V3 =>
          if p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * hplus then (c2 * cc1 : ℝ) else 0)]
      have hinner : ∀ m ∈ T3,
          setSum T3 (fun n : V3 => if m ≠ n ∧ dist m n ≤ 2 * hplus
            then (c2 * cc1 : ℝ) else 0)
          ≤ (4:ℝ) ^ 3 * (c2 * cc1) := by
        intro m hm
        simp only [hT3def, Set.mem_setOf_eq] at hm
        have hfin3 : (V ∩ Metric.ball m 3).Finite :=
          (hp.finite_inter_ball (r + 3)).subset fun a ha => by
            refine ⟨ha.1, Metric.mem_ball.mpr ?_⟩
            have ha2 : dist a m < 3 := Metric.mem_ball.mp ha.2
            have hm2 : dist m 0 < r := Metric.mem_ball.mp hm.2.1
            have htri : dist a 0 ≤ dist a m + dist m 0 := dist_triangle a m 0
            linarith
        have hfin : ({n : V3 | n ∈ T3 ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : Set V3).Finite :=
          hT3fin.subset fun n hn => hn.1
        have hfil : setSum T3 (fun n : V3 => if m ≠ n ∧ dist m n ≤ 2 * hplus
            then (c2 * cc1 : ℝ) else 0)
            = setSum {n : V3 | n ∈ T3 ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)}
                (fun _ => c2 * cc1) :=
          (p18_setSum_filter hT3fin (fun n : V3 => m ≠ n ∧ dist m n ≤ 2 * hplus)
            (fun _ => c2 * cc1)).symm
        rw [hfil, p18_setSum_const hfin (c2 * cc1)]
        have hsub : ({n : V3 | n ∈ T3 ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : Set V3) ⊆
            V ∩ Metric.ball m 3 := by
          rintro n ⟨hn, -, hdle⟩
          exact ⟨hn.1, Metric.mem_ball.mpr
            (by rw [dist_comm]; exact lt_of_le_of_lt hdle p18_two_hplus_lt_three)⟩
        have hcardle : ((Nat.card {n : V3 | n ∈ T3 ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : ℕ) : ℝ)
            ≤ ((Nat.card ↥(V ∩ Metric.ball m 3) : ℕ) : ℝ) := by
          refine Nat.cast_le.mpr ?_
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
          exact Set.ncard_le_ncard hsub hfin3
        have h64 := BOUNDS_VGEN_klemma m V 3 (by norm_num) hp
        calc ((Nat.card {n : V3 | n ∈ T3 ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : ℕ) : ℝ)
              * (c2 * cc1)
            ≤ ((Nat.card ↥(V ∩ Metric.ball m 3) : ℕ) : ℝ) * (c2 * cc1) :=
              mul_le_mul_of_nonneg_right hcardle hXpos
          _ ≤ ((3:ℝ) + 1) ^ 3 * (c2 * cc1) := mul_le_mul_of_nonneg_right h64 hXpos
          _ ≤ (4:ℝ) ^ 3 * (c2 * cc1) := by norm_num
      have hXpos64 : (0:ℝ) ≤ (4:ℝ) ^ 3 * (c2 * cc1) := mul_nonneg (by norm_num) hXpos
      refine le_trans (p18_setSum_le hT3fin _ _ hinner) ?_
      rw [p18_setSum_const hT3fin ((4:ℝ) ^ 3 * (c2 * cc1))]
      refine le_trans (mul_le_mul_of_nonneg_right hd1r hXpos64) (le_of_eq ?_)
      ring
    have hpair'' : setSum {p : V3 × V3 | p.1 ∈ T3' ∧ p.2 ∈ T3' ∧ p.1 ≠ p.2 ∧
        dist p.1 p.2 ≤ 2 * hplus} (fun _ => c2 * cc3)
        = 2 * setSum T4' (fun _ => c2 * cc3) := by
      have hp2 := p18_sum_pair_2_set (fun _ => c2 * cc3) T3' (2 * hplus) hT3'fin
      simpa using hp2
    have hO4'bound : setSum {p : V3 × V3 | p.1 ∈ T3' ∧ p.2 ∈ T3' ∧ p.1 ≠ p.2 ∧
        dist p.1 p.2 ≤ 2 * hplus} (fun _ => c2 * cc3)
        ≤ (64:ℝ) * (d3 * r ^ 2 * (c2 * cc3)) := by
      have hseteq : {p : V3 × V3 | p.1 ∈ T3' ∧ p.2 ∈ T3' ∧ p.1 ≠ p.2 ∧
          dist p.1 p.2 ≤ 2 * hplus}
          = {p : V3 × V3 | p ∈ T3' ×ˢ T3' ∧ (p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * hplus)} := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_prod]
        tauto
      rw [hseteq, p18_setSum_filter (hT3'fin.prod hT3'fin)
        (fun p : V3 × V3 => p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * hplus) (fun _ => c2 * cc3),
        p18_setSum_prod hT3'fin hT3'fin (fun p : V3 × V3 =>
          if p.1 ≠ p.2 ∧ dist p.1 p.2 ≤ 2 * hplus then (c2 * cc3 : ℝ) else 0)]
      have hinner : ∀ m ∈ T3',
          setSum T3' (fun n : V3 => if m ≠ n ∧ dist m n ≤ 2 * hplus
            then (c2 * cc3 : ℝ) else 0)
          ≤ (4:ℝ) ^ 3 * (c2 * cc3) := by
        intro m hm
        simp only [hT3'def, Set.mem_setOf_eq] at hm
        have hfin3 : (V ∩ Metric.ball m 3).Finite :=
          (hp.finite_inter_ball (r + 3)).subset fun a ha => by
            refine ⟨ha.1, Metric.mem_ball.mpr ?_⟩
            have ha2 : dist a m < 3 := Metric.mem_ball.mp ha.2
            have hm2 : dist m 0 < r := Metric.mem_ball.mp hm.2.1
            have htri : dist a 0 ≤ dist a m + dist m 0 := dist_triangle a m 0
            linarith
        have hfin : ({n : V3 | n ∈ T3' ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : Set V3).Finite :=
          hT3'fin.subset fun n hn => hn.1
        have hfil : setSum T3' (fun n : V3 => if m ≠ n ∧ dist m n ≤ 2 * hplus
            then (c2 * cc3 : ℝ) else 0)
            = setSum {n : V3 | n ∈ T3' ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)}
                (fun _ => c2 * cc3) :=
          (p18_setSum_filter hT3'fin (fun n : V3 => m ≠ n ∧ dist m n ≤ 2 * hplus)
            (fun _ => c2 * cc3)).symm
        rw [hfil, p18_setSum_const hfin (c2 * cc3)]
        have hsub : ({n : V3 | n ∈ T3' ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : Set V3) ⊆
            V ∩ Metric.ball m 3 := by
          rintro n ⟨hn, -, hdle⟩
          exact ⟨hn.1, Metric.mem_ball.mpr
            (by rw [dist_comm]; exact lt_of_le_of_lt hdle p18_two_hplus_lt_three)⟩
        have hcardle : ((Nat.card {n : V3 | n ∈ T3' ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : ℕ) : ℝ)
            ≤ ((Nat.card ↥(V ∩ Metric.ball m 3) : ℕ) : ℝ) := by
          refine Nat.cast_le.mpr ?_
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
          exact Set.ncard_le_ncard hsub hfin3
        have h64 := BOUNDS_VGEN_klemma m V 3 (by norm_num) hp
        calc ((Nat.card {n : V3 | n ∈ T3' ∧ (m ≠ n ∧ dist m n ≤ 2 * hplus)} : ℕ) : ℝ)
              * (c2 * cc3)
            ≤ ((Nat.card ↥(V ∩ Metric.ball m 3) : ℕ) : ℝ) * (c2 * cc3) :=
              mul_le_mul_of_nonneg_right hcardle hXpos3
          _ ≤ ((3:ℝ) + 1) ^ 3 * (c2 * cc3) := mul_le_mul_of_nonneg_right h64 hXpos3
          _ ≤ (4:ℝ) ^ 3 * (c2 * cc3) := by norm_num
      have hXpos64 : (0:ℝ) ≤ (4:ℝ) ^ 3 * (c2 * cc3) := mul_nonneg (by norm_num) hXpos3
      refine le_trans (p18_setSum_le hT3'fin _ _ hinner) ?_
      rw [p18_setSum_const hT3'fin ((4:ℝ) ^ 3 * (c2 * cc3))]
      refine le_trans (mul_le_mul_of_nonneg_right hd3r hXpos64) (le_of_eq ?_)
      ring
    -- the two T2-level bounds
    have hT2Q2 : setSum T2 (fun e => setSum (outr e)
        (fun X => gammaX V X lmfun * criticalWeight V X))
        ≤ (32:ℝ) * (c2 * cc1 * d1) * r ^ 2 := by
      have hstep := p18_setSum_superset_eq hT4fin hT2fin hT4sub
        (fun e => setSum (outr e) (fun X => gammaX V X lmfun * criticalWeight V X))
        (fun e he hne4 => by
          rw [houtempty e he hne4]
          exact p18_setSum_eq_zero Set.finite_empty _
            (fun a ha => absurd ha (by simp)))
      rw [← hstep]
      refine le_trans (p18_setSum_le hT4fin _ _
        (fun e he => hQ2le e (hT4sub he))) ?_
      rw [p18_setSum_const hT4fin (c2 * cc1)]
      have hrw : (32:ℝ) * (c2 * cc1 * d1) * r ^ 2
          = 32 * (d1 * r ^ 2 * (c2 * cc1)) := by ring
      rw [hrw]
      have hA : ((Nat.card T4 : ℕ) : ℝ) * (c2 * cc1) = setSum T4 (fun _ => c2 * cc1) :=
        (p18_setSum_const hT4fin (c2 * cc1)).symm
      linarith [hA, hpair', hO4bound]
    have hT2Q3 : setSum T2 (fun e => setSum (cellCluster V e)
        (fun X => betaBumpV1 V e X)) ≤ (32:ℝ) * (c2 * cc3 * d3) * r ^ 2 := by
      rw [hQ3split, hQ3in, zero_add]
      have hstep := p18_setSum_superset_eq hT4'fin hT2fin hT4'sub
        (fun e => setSum (ann8 e) (fun X => betaBumpV1 V e X))
        (fun e he hne4 => by
          rw [hann8empty e he hne4]
          exact p18_setSum_eq_zero Set.finite_empty _
            (fun a ha => absurd ha (by simp)))
      rw [← hstep]
      refine le_trans (p18_setSum_le hT4'fin _ _
        (fun e he => hQ3outle e (hT4'sub he))) ?_
      rw [p18_setSum_const hT4'fin (c2 * cc3)]
      have hrw : (32:ℝ) * (c2 * cc3 * d3) * r ^ 2
          = 32 * (d3 * r ^ 2 * (c2 * cc3)) := by ring
      rw [hrw]
      have hA : ((Nat.card T4' : ℕ) : ℝ) * (c2 * cc3) = setSum T4' (fun _ => c2 * cc3) :=
        (p18_setSum_const hT4'fin (c2 * cc3)).symm
      linarith [hA, hpair'', hO4'bound]
    -- assembly
    have hring : ((32:ℝ) * (c2 * cc1 * d1) + (32:ℝ) * (c2 * cc3 * d3)) * r ^ 2
        = (32:ℝ) * (c2 * cc1 * d1) * r ^ 2 + (32:ℝ) * (c2 * cc3 * d3) * r ^ 2 := by ring
    rw [neg_mul, hring, hBsplit, p18_setSum_union hB0fin hB1fin hB0B1disj
      (fun X => gammaX V X lmfun)]
    have hsplit2 : setSum T2 (fun e => setSum B1 (fun X => if e ∈ criticalEdgeX V X
        then gammaX V X lmfun * criticalWeight V X else 0))
        ≥ -(32:ℝ) * (c2 * cc1 * d1) * r ^ 2
          - (32:ℝ) * (c2 * cc3 * d3) * r ^ 2 := by linarith
    linarith
  · exact absurd ⟨hs, hp⟩ hsp

/-- HOL `SUM_GAMMAX_LMFUN_ESTIMATE` (sum_gamma.hl:62-1465): proved via the
private `p18_sum_gammax_main` cluster-sum assembly. Note the DISCHARGE
convention vs PackingAuto2 concl theorems: this is only a *support lemma* for
UPFZBZM — it matches neither `UPFZBZM_concl`, `RDWKARC_concl`, `GOTCJAH_concl`
nor `TIWWFYQ_concl`, which therefore remain `sorry` in PackingAuto2.
`TSKAJXY_statement` itself is byte-identical to PackingAuto2's encoding and is
reused, not redefined. -/
theorem SUM_GAMMAX_LMFUN_ESTIMATE : SUM_GAMMAX_LMFUN_ESTIMATE_concl := by
  intro V
  have hkey : ∃ c : ℝ, saturated V → Packing V → ∀ r : ℝ, saturated V → Packing V →
      1 ≤ r → cellClusterInequality V → TSKAJXY_statement →
      c * r ^ 2 ≤ setSum {X | X ⊆ Metric.ball 0 r ∧ X ∈ mcellSet V}
        (fun X => gammaX V X lmfun) := by
    by_cases hsp : saturated V ∧ Packing V
    · obtain ⟨c, hc⟩ := p18_sum_gammax_main V hsp.1 hsp.2
      exact ⟨c, fun _ _ r hsat' hpack' hr1 hcc hts =>
        hc r hsat' hpack' hr1 hcc hts⟩
    · exact ⟨0, fun hsat hpack _ _ hpack' _ _ _ => absurd ⟨hsat, hpack'⟩ hsp⟩
  obtain ⟨c, hc⟩ := hkey
  exact ⟨c, fun r hsat hpack hr1 hcc hts => hc hsat hpack r hsat hpack hr1 hcc hts⟩


end

end Kepler.Text
