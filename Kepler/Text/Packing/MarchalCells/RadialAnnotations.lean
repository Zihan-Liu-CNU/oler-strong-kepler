module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.Symmetry
public import Kepler.Text.Packing.MarchalCells.Measurability
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.Analysis.Convex.StrictCombination
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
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
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

/-!
# Marchal Cells: Radial Annotations, Cone Convexity, and Closedness (`marchal2.hl`, Part 1)

Port of Flyspeck `packing/marchal2.hl` (lines 57–608):
* Reconstructed radial annotations (`radial_p12`, `radialNorm_p12`, `eventuallyRadial_p12`)
  and orthogonal projection `projHL`.
* `AFF_GE_2_2`, `MEASURABLE_ROGERS`, `CONVEX_RCONE_GE`, `FINITE_PERMUTE_3/4`,
  `DIHV_SYM`, `RCONE_GT_SUBSET_RCONE_GE`, `MCELL_EXPLICIT`.
* Closedness of Rogers simplices, radial cones, and polyhedral `affGe` cones
  (`CLOSED_ROGERS`, `CLOSED_RCONE_GE`, `SEGMENT_INTER_CBALL_LEMMA`,
  `BARV_IMP_HL_1_POS_LT`, `p12_isClosed_affGe_pair_pair`).
-/

set_option maxHeartbeats 5000000

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Reconstructed radial annotations (defining file absent from export) -/

/-- HOL `radial r x C` (reconstruction; see file header). -/
def radial_p12 (r : ℝ) (x : V3) (C : Set V3) : Prop :=
  0 ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∃ u : V3, r ≤ dist u x ∧ dist u x ≤ r + ε ∧ u ∉ C

/-- HOL `radial_norm r x C` (reconstruction; see file header). -/
def radialNorm_p12 (r : ℝ) (x : V3) (C : Set V3) : Prop :=
  0 ≤ r ∧ ∀ ε : ℝ, 0 < ε → ∃ u : V3, dist u x ∈ Icc r (r + ε) ∧ u ∉ C

/-- HOL `eventually_radial x C` (reconstruction; see file header). -/
def eventuallyRadial_p12 (x : V3) (C : Set V3) : Prop := ∃ r, radial_p12 r x C

/-! ## Private helper kit -/

/-- HOL `projection e x` reconstruction (see file header). -/
def projHL (e x : V3) : V3 := projection x e

/-- `convex hull {a, b} = segment ℝ a b`. -/
theorem p12_hull_pair (a b : V3) : convexHull ℝ {a, b} = segment ℝ a b := by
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
private theorem p12_finite_toFinset_eq {S : Set V3} {hS : S.Finite} {T : Finset V3}
    (h : S = (T : Set V3)) : hS.toFinset = T := by
  refine Finset.coe_inj.1 ?_
  rw [hS.coe_toFinset, h]

/-- A vertex of `s` lies in `affGe s t` (finite `s ∪ t`). -/
theorem p12_mem_affGe_vertex {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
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

/-- A vertex of `t` lies in `affGe s t` (finite `s ∪ t`). -/
theorem p12_mem_affGe_vertex_t {s t : Set V3} (hfin : (s ∪ t).Finite) {v : V3}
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
    have heq : ∀ p ∈ hfin.toFinset, p ≠ v →
        (if p = v then (1:ℝ) else 0) = 0 := by
      intro p _ hpv
      simp [hpv]
    rw [Finset.sum_eq_single v heq (fun h => absurd hvF h)]
    simp

/-- `affGe s t` is convex for finite `s ∪ t` (blends of admissible weight
functions are admissible). -/
theorem p12_convex_affGe {s t : Set V3} (hfin : (s ∪ t).Finite) :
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
    simp
    linarith

/-! ## marchal2.hl:57 AFF_GE_2_2 -/

/-- HOL `AFF_GE_2_2` (marchal2.hl:57): explicit weight characterization of
`aff_ge {x,v} {w,z}` under disjointness of the two pairs. -/
theorem AFF_GE_2_2 (x v w z : V3) (hdis : Disjoint ({x, v} : Set V3) ({w, z} : Set V3)) :
    affGe {x, v} {w, z} =
      {y : V3 | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t3 ∧ 0 ≤ t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • x + t2 • v + t3 • w + t4 • z} := by
  have hxd : x ≠ w := by
    intro e
    have h1 : (x : V3) ∈ ({x, v} : Set V3) := by simp
    have h2 : (x : V3) ∈ ({w, z} : Set V3) := by rw [e]; simp
    exact Set.disjoint_left.1 hdis h1 h2
  have hxz : x ≠ z := by
    intro e
    have h1 : (x : V3) ∈ ({x, v} : Set V3) := by simp
    have h2 : (x : V3) ∈ ({w, z} : Set V3) := by rw [e]; simp
    exact Set.disjoint_left.1 hdis h1 h2
  have hvd : v ≠ w := by
    intro e
    have h1 : (v : V3) ∈ ({x, v} : Set V3) := by simp
    have h2 : (v : V3) ∈ ({w, z} : Set V3) := by rw [e]; simp
    exact Set.disjoint_left.1 hdis h1 h2
  have hvz : v ≠ z := by
    intro e
    have h1 : (v : V3) ∈ ({x, v} : Set V3) := by simp
    have h2 : (v : V3) ∈ ({w, z} : Set V3) := by rw [e]; simp
    exact Set.disjoint_left.1 hdis h1 h2
  have hf1 : ({x, v} : Set V3).Finite := by simp
  have hf2 : ({w, z} : Set V3).Finite := by simp
  have hfinUV : (({x, v} : Set V3) ∪ {w, z}).Finite := hf1.union hf2
  ext y
  simp only [affGe, Affsign, Set.mem_setOf_eq, Set.mem_setOf_eq]
  constructor
  · rintro ⟨f, hfin, hy, hneg, hsum⟩
    rcases eq_or_ne x v with rfl | hxv
    · rcases eq_or_ne w z with rfl | hwz
      · -- x = v, w = z : F = {x, w}
        have hF' : hfin.toFinset = insert x (insert w (∅ : Finset V3)) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxw : x ∉ (insert w (∅ : Finset V3)) := by simp [hxz]
        rw [hy, hF', Finset.sum_insert hxw,
          Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
        refine ⟨f x, 0, f w, 0, hneg w (by simp), by simp, ?_, ?_⟩
        · rw [← hsum, hF', Finset.sum_insert hxw,
            Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
          simp
        · simp [add_assoc]
      · -- x = v, w ≠ z : F = {x, w, z}
        have hF' : hfin.toFinset = insert x (insert w (insert z (∅ : Finset V3))) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxw' : x ∉ (insert w (insert z (∅ : Finset V3))) := by simp [hxd, hxz, hwz]
        have hwz' : w ∉ (insert z (∅ : Finset V3)) := by simp [hwz]
        rw [hy, hF', Finset.sum_insert hxw', Finset.sum_insert hwz',
          Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
        refine ⟨f x, 0, f w, f z, hneg w (by simp), hneg z (by simp), ?_, ?_⟩
        · rw [← hsum, hF', Finset.sum_insert hxw', Finset.sum_insert hwz',
            Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
          simp
          linarith
        · simp [add_assoc]
    · rcases eq_or_ne w z with rfl | hwz
      · -- x ≠ v, w = z : F = {x, v, z}
        have hF' : hfin.toFinset = insert x (insert v (insert w (∅ : Finset V3))) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxv' : x ∉ (insert v (insert w (∅ : Finset V3))) := by
          simp [hxv, hxz, hvz]
        have hvw' : v ∉ (insert w (∅ : Finset V3)) := by simp [hvd]
        rw [hy, hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
          Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
        refine ⟨f x, f v, f w, 0, hneg w (by simp), by simp, ?_, ?_⟩
        · rw [← hsum, hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
            Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
          simp
          linarith
        · simp [add_assoc]
      · -- all four distinct : F = {x, v, w, z}
        have hF' : hfin.toFinset =
            insert x (insert v (insert w (insert z (∅ : Finset V3)))) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxv' : x ∉ (insert v (insert w (insert z (∅ : Finset V3)))) := by
          simp [hxd, hxv, hxz, hvz]
        have hvw' : v ∉ (insert w (insert z (∅ : Finset V3))) := by simp [hvd, hvz]
        have hwz' : w ∉ (insert z (∅ : Finset V3)) := by simp [hwz]
        rw [hy, hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
          Finset.sum_insert hwz', Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
        refine ⟨f x, f v, f w, f z, hneg w (by simp), hneg z (by simp), ?_, ?_⟩
        · rw [← hsum, hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
            Finset.sum_insert hwz', Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
          simp
          linarith
        · simp [add_assoc]
  · rintro ⟨t1, t2, t3, t4, ht3, ht4, htsum, hty⟩
    rcases eq_or_ne x v with rfl | hxv
    · rcases eq_or_ne w z with rfl | hwz
      · -- x = v, w = z : F = {x, w}
        have hF' : hfinUV.toFinset = insert x (insert w (∅ : Finset V3)) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxw : x ∉ (insert w (∅ : Finset V3)) := by simp [hxz]
        refine ⟨fun p => if p = x then t1 + t2 else if p = w then t3 + t4 else 0,
          hfinUV, ?_, ?_, ?_⟩
        · rw [hty, hF', Finset.sum_insert hxw,
            Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
          simp [add_assoc, add_smul, hxd.symm]
        · intro p hp
          have hpw : p = w := by simpa using hp
          rw [hpw]
          simp [hxd.symm]
          exact add_nonneg ht3 ht4
        · rw [hF', Finset.sum_insert hxw,
            Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
          simp [hxd.symm]
          linarith
      · -- x = v, w ≠ z : F = {x, w, z}
        have hF' : hfinUV.toFinset = insert x (insert w (insert z (∅ : Finset V3))) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxw' : x ∉ (insert w (insert z (∅ : Finset V3))) := by simp [hxd, hxz, hwz]
        have hwz' : w ∉ (insert z (∅ : Finset V3)) := by simp [hwz]
        refine ⟨fun p => if p = x then t1 + t2 else if p = w then t3 else
          if p = z then t4 else 0, hfinUV, ?_, ?_, ?_⟩
        · rw [hty, hF', Finset.sum_insert hxw', Finset.sum_insert hwz',
            Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
          simp [add_assoc, add_smul, hxd.symm, hxz.symm, hwz.symm, hvd.symm,
            hvz.symm]
        · intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at hp
          rcases hp with rfl | rfl <;>
            simp [hxd.symm, hwz.symm, hxz.symm, hvz.symm, hvd.symm, ht3, ht4,
              add_nonneg]
        · rw [hF', Finset.sum_insert hxw', Finset.sum_insert hwz',
            Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
          simp [hxd.symm, hxz.symm, hwz.symm, hvd.symm, hvz.symm]
          linarith
    · rcases eq_or_ne w z with rfl | hwz
      · -- x ≠ v, w = z : F = {x, v, w}
        have hF' : hfinUV.toFinset = insert x (insert v (insert w (∅ : Finset V3))) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxv' : x ∉ (insert v (insert w (∅ : Finset V3))) := by
          simp [hxv, hxz, hvz]
        have hvw' : v ∉ (insert w (∅ : Finset V3)) := by simp [hvd]
        refine ⟨fun p => if p = x then t1 else if p = v then t2 else
          if p = w then t3 + t4 else 0, hfinUV, ?_, ?_, ?_⟩
        · rw [hty, hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
            Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
          simp [add_assoc, add_smul, hxd.symm, hxv.symm, hxz.symm, hvd.symm,
            hvz.symm]
        · intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at hp
          rcases hp with rfl | rfl <;>
            simp [hxd.symm, hxv.symm, hxz.symm, hvz.symm, hvd.symm, ht3, ht4,
              add_nonneg]
        · rw [hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
            Finset.sum_insert (by simp : w ∉ (∅ : Finset V3))]
          simp [hxd.symm, hxv.symm, hxz.symm, hvz.symm, hvd.symm]
          linarith
      · -- all four distinct : F = {x, v, w, z}
        have hF' : hfinUV.toFinset =
            insert x (insert v (insert w (insert z (∅ : Finset V3)))) :=
          p12_finite_toFinset_eq (by ext a; simp only [Set.mem_union,
            Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]; tauto)
        have hxv' : x ∉ (insert v (insert w (insert z (∅ : Finset V3)))) := by
          simp [hxd, hxv, hxz, hvz]
        have hvw' : v ∉ (insert w (insert z (∅ : Finset V3))) := by simp [hvd, hvz]
        have hwz' : w ∉ (insert z (∅ : Finset V3)) := by simp [hwz]
        refine ⟨fun p => if p = x then t1 else if p = v then t2 else
          if p = w then t3 else if p = z then t4 else 0, hfinUV, ?_, ?_, ?_⟩
        · rw [hty, hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
            Finset.sum_insert hwz', Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
          simp [add_assoc, add_smul, hxd.symm, hxv.symm, hxz.symm, hvz.symm,
            hwz.symm, hvd.symm]
        · intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe] at hp
          rcases hp with rfl | rfl <;>
            simp [hxd.symm, hxv.symm, hwz.symm, hxz.symm, hvz.symm, hvd.symm,
              ht3, ht4]
        · rw [hF', Finset.sum_insert hxv', Finset.sum_insert hvw',
            Finset.sum_insert hwz', Finset.sum_insert (by simp : z ∉ (∅ : Finset V3))]
          simp [hxd.symm, hxv.symm, hxz.symm, hvz.symm, hwz.symm, hvd.symm]
          linarith

/-! ## marchal2.hl:68 MEASURABLE_ROGERS -/

/-- A `barV` list's Rogers simplex is a hull of finitely many points. -/
private theorem p12_rogers_finite (V : Set V3) (ul : List V3) (hb : barV V 3 ul) :
    (omegaListN V ul '' {j : ℕ | j < ul.length}).Finite := by
  have h4 : ul.length = 4 := hb.1
  have hset : {j : ℕ | j < ul.length} = {0, 1, 2, 3} := by
    ext j
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  refine Set.Finite.image _ ?_
  rw [hset]
  exact by simp

/-- HOL `MEASURABLE_ROGERS` (marchal2.hl:68): `measurable (rogers V ul)`,
rendered as `MeasurableSet`. -/
theorem MEASURABLE_ROGERS (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) :
    MeasurableSet (rogers V ul) := by
  have hc : IsClosed (convexHull ℝ (omegaListN V ul '' {j : ℕ | j < ul.length})) :=
    (Set.Finite.isCompact_convexHull ℝ (p12_rogers_finite V ul hb)).isClosed
  rw [rogers]
  exact IsClosed.measurableSet hc

/-! ## marchal2.hl:90 CONVEX_RCONE_GE -/

/-- HOL `CONVEX_RCONE_GE` (marchal2.hl:90; stated for `real^N` in HOL,
restricted to `V3` per the Kepler `rconeGe` API). -/
theorem CONVEX_RCONE_GE (a : V3) (b : V3) (r : ℝ) (hr : 0 ≤ r) :
    Convex ℝ (rconeGe a b r) := by
  intro x hx y hy u v hu hv huv
  simp only [rconeGe, Set.mem_setOf_eq] at hx hy ⊢
  have hdba : 0 ≤ dist b a := dist_nonneg
  have hsub : u • x + v • y - a = u • (x - a) + v • (y - a) := by
    rw [smul_sub, smul_sub]
    have h1 : a = u • a + v • a := by rw [← add_smul, huv, one_smul]
    conv_lhs => rw [h1]
    abel
  have hdist : dist (u • x + v • y) a ≤ u * dist x a + v * dist y a := by
    have key : dist (u • x + v • y) a = ‖u • (x - a) + v • (y - a)‖ := by
      rw [dist_eq_norm, hsub]
    rw [key]
    calc ‖u • (x - a) + v • (y - a)‖
        ≤ ‖u • (x - a)‖ + ‖v • (y - a)‖ := norm_add_le _ _
      _ = u * dist x a + v * dist y a := by
          simp [norm_smul, Real.norm_eq_abs, dist_eq_norm, abs_of_nonneg hu,
            abs_of_nonneg hv]
  show dist (u • x + v • y) a * dist b a * r ≤ (u • x + v • y - a) ⬝ᵥ (b - a)
  have hxN : x ⬝ᵥ b - a ⬝ᵥ b - (x ⬝ᵥ a - a ⬝ᵥ a) ≥ dist x a * dist b a * r := by
    simpa [inner_sub_left] using hx
  have hyN : y ⬝ᵥ b - a ⬝ᵥ b - (y ⬝ᵥ a - a ⬝ᵥ a) ≥ dist y a * dist b a * r := by
    simpa [inner_sub_left] using hy
  calc (u • x + v • y - a) ⬝ᵥ (b - a)
      = u * (x ⬝ᵥ b - a ⬝ᵥ b - (x ⬝ᵥ a - a ⬝ᵥ a))
        + v * (y ⬝ᵥ b - a ⬝ᵥ b - (y ⬝ᵥ a - a ⬝ᵥ a)) := by simp [hsub]; ring
    _ ≥ u * (dist x a * dist b a * r) + v * (dist y a * dist b a * r) := by
          have e1 : u * (x ⬝ᵥ b - a ⬝ᵥ b - (x ⬝ᵥ a - a ⬝ᵥ a))
              ≥ u * (dist x a * dist b a * r) :=
                mul_le_mul_of_nonneg_left hxN hu
          have e2 : v * (y ⬝ᵥ b - a ⬝ᵥ b - (y ⬝ᵥ a - a ⬝ᵥ a))
              ≥ v * (dist y a * dist b a * r) :=
                mul_le_mul_of_nonneg_left hyN hv
          linarith
    _ = (u * dist x a + v * dist y a) * (dist b a * r) := by ring
    _ ≥ dist (u • x + v • y) a * (dist b a * r) := by
          have h := mul_le_mul_of_nonneg_left hdist (mul_nonneg hdba hr)
          linarith [h, mul_comm (dist b a * r) (u * dist x a + v * dist y a),
            mul_comm (dist b a * r) (dist (u • x + v • y) a)]
    _ = dist (u • x + v • y) a * dist b a * r := by ring

/-! ## marchal2.hl:163 / :166 FINITE_PERMUTE_3 / FINITE_PERMUTE_4 -/

/-- HOL `FINITE_PERMUTE_3` (marchal2.hl:163): finiteness of the symmetric
group on `{0,1,2}`. FIDELITY-FIX 2026-09-19: HOL `permutes` (Library/perms.ml)
is complement-fixing, so the faithful set-builder is the tail-fixed
permutations `∀ j ≥ 3, p j = j` (the old pointwise-`permutes` set-builder
was infinite, hence false as encoded). -/
theorem FINITE_PERMUTE_3 :
    Set.Finite {p : Equiv.Perm ℕ | ∀ j : ℕ, 3 ≤ j → p j = j} := by
  classical
  set S0 : Set ℕ := ({0, 1, 2} : Set ℕ) with hS0
  have hin : ∀ p : Equiv.Perm ℕ, (∀ j : ℕ, 3 ≤ j → p j = j) →
      ∀ i : ℕ, i ≤ 2 → p i ∈ S0 := by
    intro p hp i hi
    by_contra hcon
    simp only [hS0, Set.mem_insert_iff, Set.mem_singleton_iff] at hcon
    have h3 : 3 ≤ p i := by omega
    have hfix : p i = p (p i) := (hp (p i) h3).symm
    have hij : i = p i := Equiv.injective p hfix
    omega
  have hf2 : S0.Finite := by simp [hS0]
  have hfp : ((S0 ×ˢ S0) ×ˢ S0).Finite := (hf2.prod hf2).prod hf2
  haveI := hfp.to_subtype
  have hmem : ∀ p : Equiv.Perm ℕ, (∀ j : ℕ, 3 ≤ j → p j = j) →
      ((⟨⟨p 0, p 1⟩, p 2⟩ : (ℕ × ℕ) × ℕ) ∈ ((S0 ×ˢ S0) ×ˢ S0)) :=
    fun p hp => Set.mem_prod.mpr (And.intro
      (Set.mem_prod.mpr (And.intro (hin p hp 0 (by omega)) (hin p hp 1 (by omega))))
      (hin p hp 2 (by omega)))
  refine Finite.of_injective
    (f := fun p : {p : Equiv.Perm ℕ | ∀ j : ℕ, 3 ≤ j → p j = j} =>
      (⟨⟨⟨p.1 0, p.1 1⟩, p.1 2⟩, hmem p.1 p.2⟩ :
        ↥((S0 ×ˢ S0) ×ˢ S0))) ?_
  rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
  have hval : (⟨⟨p.1 0, p.1 1⟩, p.1 2⟩ : (ℕ × ℕ) × ℕ)
      = (⟨⟨q.1 0, q.1 1⟩, q.1 2⟩ : (ℕ × ℕ) × ℕ) :=
    congrArg Subtype.val heq
  have h0 : p.1 0 = q.1 0 := congrArg (fun t : (ℕ × ℕ) × ℕ => t.1.1) hval
  have h1e : p.1 1 = q.1 1 := congrArg (fun t : (ℕ × ℕ) × ℕ => t.1.2) hval
  have h2e : p.1 2 = q.1 2 := congrArg (fun t : (ℕ × ℕ) × ℕ => t.2) hval
  have hext : p = q := Equiv.ext (fun j => by
    rcases Nat.lt_or_ge j 3 with hlt | hge
    · interval_cases j
      · exact h0
      · exact h1e
      · exact h2e
    · exact (hp j hge).trans (hq j hge).symm)
  exact Subtype.ext hext

/-- HOL `FINITE_PERMUTE_4` (marchal2.hl:166): finiteness of the symmetric
group on `{0,1,2,3}`. Same FIDELITY-FIX as `FINITE_PERMUTE_3`. -/
theorem FINITE_PERMUTE_4 :
    Set.Finite {p : Equiv.Perm ℕ | ∀ j : ℕ, 4 ≤ j → p j = j} := by
  classical
  set S0 : Set ℕ := ({0, 1, 2, 3} : Set ℕ) with hS0
  have hin : ∀ p : Equiv.Perm ℕ, (∀ j : ℕ, 4 ≤ j → p j = j) →
      ∀ i : ℕ, i ≤ 3 → p i ∈ S0 := by
    intro p hp i hi
    by_contra hcon
    simp only [hS0, Set.mem_insert_iff, Set.mem_singleton_iff] at hcon
    have h4 : 4 ≤ p i := by omega
    have hfix : p i = p (p i) := (hp (p i) h4).symm
    have hij : i = p i := Equiv.injective p hfix
    omega
  have hf2 : S0.Finite := by simp [hS0]
  have hfp : (((S0 ×ˢ S0) ×ˢ S0) ×ˢ S0).Finite :=
    ((hf2.prod hf2).prod hf2).prod hf2
  haveI := hfp.to_subtype
  have hmem : ∀ p : Equiv.Perm ℕ, (∀ j : ℕ, 4 ≤ j → p j = j) →
      ((⟨⟨⟨p 0, p 1⟩, p 2⟩, p 3⟩ : ((ℕ × ℕ) × ℕ) × ℕ) ∈
        (((S0 ×ˢ S0) ×ˢ S0) ×ˢ S0)) :=
    fun p hp => Set.mem_prod.mpr (And.intro
      (Set.mem_prod.mpr (And.intro (Set.mem_prod.mpr
        (And.intro (hin p hp 0 (by omega)) (hin p hp 1 (by omega))))
        (hin p hp 2 (by omega))))
      (hin p hp 3 (by omega)))
  refine Finite.of_injective
    (f := fun p : {p : Equiv.Perm ℕ | ∀ j : ℕ, 4 ≤ j → p j = j} =>
      (⟨⟨⟨⟨p.1 0, p.1 1⟩, p.1 2⟩, p.1 3⟩, hmem p.1 p.2⟩ :
        ↥(((S0 ×ˢ S0) ×ˢ S0) ×ˢ S0))) ?_
  rintro ⟨p, hp⟩ ⟨q, hq⟩ heq
  have hval : (⟨⟨⟨p.1 0, p.1 1⟩, p.1 2⟩, p.1 3⟩ :
      ((ℕ × ℕ) × ℕ) × ℕ)
      = (⟨⟨⟨q.1 0, q.1 1⟩, q.1 2⟩, q.1 3⟩ :
      ((ℕ × ℕ) × ℕ) × ℕ) :=
    congrArg Subtype.val heq
  have h0 : p.1 0 = q.1 0 := congrArg
    (fun t : ((ℕ × ℕ) × ℕ) × ℕ => t.1.1.1) hval
  have h1e : p.1 1 = q.1 1 := congrArg
    (fun t : ((ℕ × ℕ) × ℕ) × ℕ => t.1.1.2) hval
  have h2e : p.1 2 = q.1 2 := congrArg
    (fun t : ((ℕ × ℕ) × ℕ) × ℕ => t.1.2) hval
  have h3e : p.1 3 = q.1 3 := congrArg
    (fun t : ((ℕ × ℕ) × ℕ) × ℕ => t.2) hval
  have hext : p = q := Equiv.ext (fun j => by
    rcases Nat.lt_or_ge j 4 with hlt | hge
    · interval_cases j
      · exact h0
      · exact h1e
      · exact h2e
      · exact h3e
    · exact (hp j hge).trans (hq j hge).symm)
  exact Subtype.ext hext

/-! ## marchal2.hl:194 DIHV_SYM -/

/-- HOL `DIHV_SYM` (marchal2.hl:194): `dihV x y z t = dihV y x z t`.
Direct projection algebra (no collinearity hypotheses needed): with `c = y - x`,
swapping the edge endpoints replaces `(va, vc) := (z - x, y - x)` by
`(va - c, -c)`, and the `vap` vector is unchanged since
`((-c)⬝ᵥ(-c)) • (va - c) - ((va - c)⬝ᵥ(-c)) • (-c) = (c⬝ᵥc) • va - (va⬝ᵥc) • c`;
the same holds for `vbp`. Proved componentwise on `Fin 3` (the `WithLp`
wrapper blocks direct rewrites on the dot-product arguments). -/
theorem DIHV_SYM (x y z t : V3) : dihV x y z t = dihV y x z t := by
  simp only [dihV]
  congr 1
  · ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_three]
    ring
  · ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, dotProduct,
      Fin.sum_univ_three]
    ring

/-! ## marchal2.hl:255 RCONE_GT_SUBSET_RCONE_GE -/

/-- HOL `RCONE_GT_SUBSET_RCONE_GE` (marchal2.hl:255). -/
theorem RCONE_GT_SUBSET_RCONE_GE (z w : V3) (h : ℝ) :
    rconeGt z w h ⊆ rconeGe z w h := by
  intro x hx
  simp only [rconeGt, Set.mem_setOf_eq] at hx
  simp only [rconeGe, Set.mem_setOf_eq]
  exact le_of_lt hx

/-! ## marchal2.hl:262 MCELL_EXPLICIT -/

/-- HOL `MCELL_EXPLICIT` (marchal2.hl:262): the `mcell` dispatch on `i`. -/
theorem MCELL_EXPLICIT (k : ℕ) (V : Set V3) (ul : List V3) :
    mcell 0 V ul = mcell0 V ul ∧
    mcell 1 V ul = mcell1 V ul ∧
    mcell 2 V ul = mcell2 V ul ∧
    mcell 3 V ul = mcell3 V ul ∧
    (4 ≤ k → mcell k V ul = mcell4 V ul) := by
  refine ⟨rfl, rfl, rfl, rfl, fun hk => ?_⟩
  rw [mcell, if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

/-! ## marchal2.hl:291 EVENTUALLY_RADIAL_EMPTY -/

/-- HOL `EVENTUALLY_RADIAL_EMPTY` (marchal2.hl:291), for the reconstructed
`eventuallyRadial_p12`. -/
theorem EVENTUALLY_RADIAL_EMPTY (v : V3) : eventuallyRadial_p12 v ∅ :=
  ⟨0, by norm_num, fun ε hε => ⟨v, by simp, by simpa using hε.le, by simp⟩⟩

/-! ## marchal2.hl:306 EVENTUALLY_RADIAL_NOT_IN_CLOSED_SET -/

/-- HOL `EVENTUALLY_RADIAL_NOT_IN_CLOSED_SET` (marchal2.hl:306): points off a
closed set see it escaped at every radius. -/
theorem EVENTUALLY_RADIAL_NOT_IN_CLOSED_SET (v : V3) (S : Set V3) (hS : v ∉ S)
    (hc : IsClosed S) : eventuallyRadial_p12 v S := by
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 (hc.isOpen_compl) v
    (by simpa using hS : (v : V3) ∈ (Sᶜ : Set V3))
  refine ⟨0, by norm_num, ?_⟩
  intro ε hε
  have hpos : 0 ≤ min e ε / 2 := by positivity
  have hdist : dist (v + (min e ε / 2) • (EuclideanSpace.single (0 : Fin 3) (1:ℝ))) v
      = min e ε / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hpos]
    have h1 : ‖(EuclideanSpace.single (0 : Fin 3) (1:ℝ) : V3)‖ = 1 := by simp
    rw [h1]
    simp
  refine ⟨v + (min e ε / 2) • (EuclideanSpace.single (0 : Fin 3) (1:ℝ)), by simp, ?_, ?_⟩
  · rw [hdist]
    linarith [min_le_right e ε]
  · intro hu
    have hlt : dist (v + (min e ε / 2) • (EuclideanSpace.single (0 : Fin 3) (1:ℝ))) v < e := by
      rw [hdist]
      linarith [min_le_left e ε]
    exact hsub (by simpa using hlt) hu

/-! ## marchal2.hl:349 CLOSED_CONVEX_HULL_FINITE -/

/-- HOL `CLOSED_CONVEX_HULL_FINITE` (marchal2.hl:349). -/
theorem CLOSED_CONVEX_HULL_FINITE (s : Set V3) (hs : s.Finite) :
    IsClosed (convexHull ℝ s) :=
  (Set.Finite.isCompact_convexHull ℝ hs).isClosed

/-! ## marchal2.hl:355 CLOSED_ROGERS -/

/-- HOL `CLOSED_ROGERS` (marchal2.hl:355). -/
theorem CLOSED_ROGERS (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) :
    IsClosed (rogers V ul) := by
  have hc : IsClosed (convexHull ℝ (omegaListN V ul '' {j : ℕ | j < ul.length})) :=
    (Set.Finite.isCompact_convexHull ℝ (p12_rogers_finite V ul hb)).isClosed
  rw [rogers]
  exact hc

/-! ## marchal2.hl:376 CLOSED_SET_OF_LIST_KY_LEMMA_1 -/

/-- The point-set of a list is finite. -/
theorem p12_setOfList_finite (l : List V3) : (setOfList l).Finite := by
  have h : setOfList l = (l.toFinset : Set V3) := by
    ext a
    simp [setOfList]
  rw [h]
  exact l.toFinset.finite_toSet

/-- HOL `CLOSED_SET_OF_LIST_KY_LEMMA_1` (marchal2.hl:376). -/
theorem CLOSED_SET_OF_LIST_KY_LEMMA_1 (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    IsClosed (convexHull ℝ (setOfList (truncateSimplex 2 ul) ∪ {mxi V ul})) := by
  have hfin : (setOfList (truncateSimplex 2 ul) ∪ {mxi V ul}).Finite :=
    Set.Finite.union (p12_setOfList_finite _) (Set.finite_singleton (mxi V ul))
  exact (Set.Finite.isCompact_convexHull ℝ hfin).isClosed

/-- HOL `CLOSED_SET_OF_LIST_KY_LEMMA_2` (marchal2.hl:396). -/
theorem CLOSED_SET_OF_LIST_KY_LEMMA_2 (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    IsClosed (convexHull ℝ (setOfList ul)) :=
  (Set.Finite.isCompact_convexHull ℝ (p12_setOfList_finite ul)).isClosed

/-! ## marchal2.hl:413 CLOSED_RCONE_GE -/

/-- HOL `CLOSED_RCONE_GE` (marchal2.hl:413). -/
theorem CLOSED_RCONE_GE (v0 v1 : V3) (a : ℝ) (_ha : 0 < a) : IsClosed (rconeGe v0 v1 a) := by
  have hset : rconeGe v0 v1 a
      = {x : V3 | dist x v0 * dist v1 v0 * a ≤ (x - v0) ⬝ᵥ (v1 - v0)} := by
    ext x
    simp only [rconeGe, Set.mem_setOf_eq, ge_iff_le]
  rw [hset]
  have hc1 : Continuous fun x : V3 => dist x v0 * dist v1 v0 * a :=
    Continuous.mul (Continuous.mul (continuous_id.dist continuous_const)
      continuous_const) continuous_const
  have hc2 : Continuous fun x : V3 => (x - v0) ⬝ᵥ (v1 - v0) := by
    fun_prop
  exact isClosed_le hc1 hc2

/-! ## marchal2.hl:481 SEGMENT_INTER_CBALL_LEMMA -/

/-- HOL `SEGMENT_INTER_CBALL_LEMMA` (marchal2.hl:2481): a segment whose
endpoint distances straddle `r` crosses the sphere of radius `r`. -/
theorem SEGMENT_INTER_CBALL_LEMMA (x : V3) (r : ℝ) (a b : V3)
    (h1 : dist x a ≤ r) (h2 : r ≤ dist x b) :
    ∃ c : V3, c ∈ segment ℝ a b ∧ dist x c = r := by
  have hcont : ContinuousOn (fun t : ℝ => dist x (AffineMap.lineMap a b t))
      (uIcc (0:ℝ) 1) :=
    (Continuous.dist continuous_const AffineMap.lineMap_continuous).continuousOn
  have h0 : dist x (AffineMap.lineMap a b (0:ℝ)) = dist x a := by
    simp [AffineMap.lineMap_apply]
  have h1v : dist x (AffineMap.lineMap a b (1:ℝ)) = dist x b := by
    simp [AffineMap.lineMap_apply]
  have key : r ∈ uIcc (dist x (AffineMap.lineMap a b (0:ℝ)))
      (dist x (AffineMap.lineMap a b (1:ℝ))) := by
    rw [h0, h1v]
    exact mem_uIcc_of_le h1 h2
  obtain ⟨t, ht, hval⟩ := intermediate_value_uIcc hcont key
  have hI : t ∈ Icc (0:ℝ) 1 := by
    rwa [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  exact ⟨AffineMap.lineMap a b t, lineMap_mem_segment ℝ a b hI, hval⟩

/-! ## marchal2.hl:487 BARV_IMP_HL_1_POS_LT -/

/-- HOL `BARV_IMP_HL_1_POS_LT` (marchal2.hl:487): `0 < hl (truncate 1 ul)`
for a `barV V 3` list. `truncate 1 ul = [u0; u1]` and
`hl [u0; u1] = dist u0 u1 / 2` (re-derivation of PackingAuto11's PRIVATE
`hlPair` from the public Rogers `HL_EQ_DIST0` + `CIRCUMCENTER_2`);
`u0 ≠ u1` because the nondg conditions force `affDim (voronoiList V [u0])`
to equal both `3` (from the singleton sublist) and `2` (from the pair
sublist) if `u0 = u1`. -/
theorem BARV_IMP_HL_1_POS_LT (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) :
    0 < hl (truncateSimplex 1 ul) := by
  obtain ⟨u0, u1, u2, u3, hul⟩ : ∃ a b c d : V3, ul = [a, b, c, d] :=
    BARV_3_EXPLICIT V ul hb
  subst hul
  have hv1 : voronoiNondg V [u0, u1] := hb.2 [u0, u1] ⟨⟨[u2, u3], rfl⟩, by simp⟩
  have hv0 : voronoiNondg V [u0] := hb.2 [u0] ⟨⟨[u1, u2, u3], rfl⟩, by simp⟩
  have hne : u0 ≠ u1 := by
    intro he
    subst he
    have hset : setOfList [u0, u0] = setOfList [u0] := by simp [setOfList]
    have h1 : affDim (voronoiSet V (setOfList [u0, u0])) + 2 = 4 := hv1.2.2
    have h0 : affDim (voronoiSet V (setOfList [u0])) + 1 = 4 := hv0.2.2
    rw [hset] at h1
    omega
  have hb1 : barV V 1 [u0, u1] := by
    refine ⟨rfl, fun vl hv => hb.2 vl ⟨?_, hv.2⟩⟩
    obtain ⟨yl, hy⟩ := hv.1
    refine ⟨yl ++ [u2, u3], ?_⟩
    show [u0, u1] ++ [u2, u3] = vl ++ (yl ++ [u2, u3])
    rw [hy, List.append_assoc]
  have hhl : hl [u0, u1] = dist u0 u1 / 2 := by
    have hhd : hdV [u0, u1] = u0 := rfl
    have hc : setOfList [u0, u1] = {u0, u1} := by
      ext x
      simp [setOfList]
    rw [HL_EQ_DIST0 V 1 [u0, u1] _hp hb1, hc, CIRCUMCENTER_2, hhd, dist_midpoint_left,
      Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    ring
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, hhl]
  exact div_pos (dist_pos.mpr hne) (by norm_num)

/-! ### Closure kit for the `CLOSED_MCELL` `k = 2` wedge `affGe`
(all private, PA12-internal)

HOL `CLOSED_MCELL`'s `k = 2` case consumed Geomdetail's `CLOSED_AFF_GE`; here
the wedge `affGe {a,b} {c,d}` is closed by a direct finite-dimensional
argument (`p12_isClosed_affGe_pair_pair`): after `AFF_GE_2_2` reparametrizes
the wedge as the translate of the image of the closed slab
`K = {r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2}` under the linear map sending
coordinates to `(b - a, c - a, d - a)`-combinations, a linear right-inverse
section lifts convergent sequences, and closedness of `K + ker` is checked
coordinate-wise (`p12_closed_slab_add_subspace`: a subspace of `ℝ²` plus the
closed orthant is the orthant, a closed half-plane, or all of `ℝ²`,
`p12_closed_orthant_add_line`'s nine sign cases). No Geom/Aff change. -/

section
open scoped Pointwise

private theorem p12_sub_mul_le_of_ge_div {a t x : ℝ} (ha : a < 0) (h : x / a ≤ t) :
    0 ≤ x - t * a := by
  have h2 : (t - x / a) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) ha.le
  have e : (t - x / a) * a = t * a - x := by
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_lt ha)]
  have h3 : t * a - x ≤ 0 := by rwa [e] at h2
  linarith

private theorem p12_sub_mul_le_of_le_div {a t x : ℝ} (ha : 0 < a) (h : t ≤ x / a) :
    0 ≤ x - t * a := by
  have h2 : 0 ≤ (x / a - t) * a := mul_nonneg (sub_nonneg.2 h) ha.le
  have e : (x / a - t) * a = x - t * a := by
    rw [sub_mul, div_mul_cancel₀ _ ha.ne']
  rwa [e] at h2

private theorem p12_orthant_span_mem {a b x y : ℝ} {t : ℝ}
    (hx : 0 ≤ x - t * a) (hy : 0 ≤ y - t * b) :
    (x, y) ∈ (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
      (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) :=
  ⟨(x - t * a, y - t * b), ⟨hx, hy⟩, t • (a, b),
    Submodule.mem_span_singleton.2 ⟨t, rfl⟩, by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul] <;> ring⟩
/-- 9-case: the closed plane orthant stays closed after adding any line. -/
private theorem p12_closed_orthant_add_line (a b : ℝ) :
    IsClosed (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
      (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) := by
  rcases lt_trichotomy a 0 with han | haz | hap
  · rcases lt_trichotomy b 0 with hbn | hbz | hbp
    · -- a < 0, b < 0 : whole plane
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = Set.univ := by
        ext ⟨x, y⟩
        simp only [Set.mem_univ, iff_true]
        apply p12_orthant_span_mem
        · exact p12_sub_mul_le_of_ge_div han (le_max_left (x / a) (y / b))
        · exact p12_sub_mul_le_of_ge_div hbn (le_max_right (x / a) (y / b))
      rw [hset]; exact isClosed_univ
    · -- a < 0, b = 0 : the upper half-plane {0 ≤ q.2}
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.2} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, q, hqspan, hpq⟩
          obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
          have hq2 : q.2 = 0 := by
            have e := congrArg Prod.snd htq
            simpa [Prod.smul_mk, smul_eq_mul, hbz] using e.symm
          have e2 : p.2 + q.2 = y := by
            have e := congrArg Prod.snd hpq
            simpa using e
          rw [← e2, hq2, add_zero]; exact hp2
        · intro hy
          apply p12_orthant_span_mem (t := x / a)
          · exact p12_sub_mul_le_of_ge_div han le_rfl
          · rw [hbz, mul_zero, sub_zero]; exact hy
      rw [hset]; exact isClosed_Ici.preimage continuous_snd
    · -- a < 0, b > 0 : the half-plane {-b*q.1 + a*q.2 ≤ 0}
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | -b * q.1 + a * q.2 ≤ 0} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, q, hqspan, hpq⟩
          obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
          have hq1 : q.1 = t * a := by
            have e := congrArg Prod.fst htq
            simpa [Prod.smul_mk, smul_eq_mul] using e.symm
          have hq2 : q.2 = t * b := by
            have e := congrArg Prod.snd htq
            simpa [Prod.smul_mk, smul_eq_mul] using e.symm
          have e1 : p.1 + q.1 = x := by
            have e := congrArg Prod.fst hpq
            simpa using e
          have e2 : p.2 + q.2 = y := by
            have e := congrArg Prod.snd hpq
            simpa using e
          have key : -b * x + a * y = -b * p.1 + a * p.2 := by
            rw [← e1, ← e2, hq1, hq2]; ring
          rw [key]
          have h1 : 0 ≤ p.1 * b := mul_nonneg hp1 hbp.le
          have e1' : -b * p.1 = -(p.1 * b) := by ring
          have h2 : a * p.2 ≤ 0 := by nlinarith
          rw [e1']; exact add_nonpos (neg_nonpos.2 h1) h2
        · intro hxy
          apply p12_orthant_span_mem (t := x / a)
          · exact p12_sub_mul_le_of_ge_div han le_rfl
          · have h' : a * y ≤ b * x := by linarith
            have e : y - (x / a) * b = (a * y - b * x) / a := by
              field_simp [ne_of_lt han]
            rw [e]
            exact div_nonneg_of_nonpos (sub_nonpos.2 h') han.le
      rw [hset]
      exact isClosed_Iic.preimage
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  · rcases lt_trichotomy b 0 with hbn | hbz | hbp
    · -- a = 0, b < 0 : the right half-plane {0 ≤ q.1}
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.1} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, q, hqspan, hpq⟩
          obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
          have hq1 : q.1 = 0 := by
            have e := congrArg Prod.fst htq
            simpa [Prod.smul_mk, smul_eq_mul, haz] using e.symm
          have e1 : p.1 + q.1 = x := by
            have e := congrArg Prod.fst hpq
            simpa using e
          rw [← e1, hq1, add_zero]; exact hp1
        · intro hx
          apply p12_orthant_span_mem (t := y / b)
          · rw [haz, mul_zero, sub_zero]; exact hx
          · exact p12_sub_mul_le_of_ge_div hbn le_rfl
      rw [hset]; exact isClosed_Ici.preimage continuous_fst
    · -- a = 0, b = 0 : the orthant itself
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, hp, q, hqspan, hpq⟩
          have hq : q = (0, 0) := by
            obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
            rw [← htq]
            simp [Prod.smul_mk, smul_eq_mul, haz, hbz]
          have e1 : p.1 = x := by
            have e := congrArg Prod.fst hpq
            simpa [hq] using e
          have e2 : p.2 = y := by
            have e := congrArg Prod.snd hpq
            simpa [hq] using e
          rw [← e1, ← e2]; exact hp
        · intro hy
          refine ⟨(x, y), hy, (0, 0), Submodule.mem_span_singleton.2 ⟨0, zero_smul _ _⟩,
            add_zero _⟩
      rw [hset]
      exact (isClosed_Ici.preimage continuous_fst).inter (isClosed_Ici.preimage continuous_snd)
    · -- a = 0, b > 0 : the right half-plane {0 ≤ q.1}
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.1} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, q, hqspan, hpq⟩
          obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
          have hq1 : q.1 = 0 := by
            have e := congrArg Prod.fst htq
            simpa [Prod.smul_mk, smul_eq_mul, haz] using e.symm
          have e1 : p.1 + q.1 = x := by
            have e := congrArg Prod.fst hpq
            simpa using e
          rw [← e1, hq1, add_zero]; exact hp1
        · intro hx
          apply p12_orthant_span_mem (t := y / b)
          · rw [haz, mul_zero, sub_zero]; exact hx
          · exact p12_sub_mul_le_of_le_div hbp le_rfl
      rw [hset]; exact isClosed_Ici.preimage continuous_fst
  · rcases lt_trichotomy b 0 with hbn | hbz | hbp
    · -- a > 0, b < 0 : the half-plane {-b*q.1 + a*q.2 ≥ 0}
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ -b * q.1 + a * q.2} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, q, hqspan, hpq⟩
          obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
          have hq1 : q.1 = t * a := by
            have e := congrArg Prod.fst htq
            simpa [Prod.smul_mk, smul_eq_mul] using e.symm
          have hq2 : q.2 = t * b := by
            have e := congrArg Prod.snd htq
            simpa [Prod.smul_mk, smul_eq_mul] using e.symm
          have e1 : p.1 + q.1 = x := by
            have e := congrArg Prod.fst hpq
            simpa using e
          have e2 : p.2 + q.2 = y := by
            have e := congrArg Prod.snd hpq
            simpa using e
          have key : -b * x + a * y = -b * p.1 + a * p.2 := by
            rw [← e1, ← e2, hq1, hq2]; ring
          rw [key]
          have h1 : 0 ≤ -b * p.1 := mul_nonneg (by linarith) hp1
          have h2 : 0 ≤ a * p.2 := mul_nonneg hap.le hp2
          linarith
        · intro hxy
          apply p12_orthant_span_mem (t := y / b)
          · have h' : b * x ≤ a * y := by linarith
            have e : x - (y / b) * a = (b * x - a * y) / b := by
              field_simp [ne_of_lt hbn]
            rw [e]
            exact div_nonneg_of_nonpos (sub_nonpos.2 h') hbn.le
          · exact p12_sub_mul_le_of_ge_div hbn le_rfl
      rw [hset]
      exact isClosed_Ici.preimage
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
    · -- a > 0, b = 0 : the upper half-plane {0 ≤ q.2}
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.2} := by
        ext ⟨x, y⟩
        simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, ⟨hp1, hp2⟩, q, hqspan, hpq⟩
          obtain ⟨t, htq⟩ := Submodule.mem_span_singleton.1 hqspan
          have hq2 : q.2 = 0 := by
            have e := congrArg Prod.snd htq
            simpa [Prod.smul_mk, smul_eq_mul, hbz] using e.symm
          have e2 : p.2 + q.2 = y := by
            have e := congrArg Prod.snd hpq
            simpa using e
          rw [← e2, hq2, add_zero]; exact hp2
        · intro hy
          apply p12_orthant_span_mem (t := x / a)
          · exact p12_sub_mul_le_of_le_div hap le_rfl
          · rw [hbz, mul_zero, sub_zero]; exact hy
      rw [hset]; exact isClosed_Ici.preimage continuous_snd
    · -- a > 0, b > 0 : whole plane
      have hset : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          (Submodule.span ℝ {(a, b)} : Set (ℝ × ℝ))) = Set.univ := by
        ext ⟨x, y⟩
        simp only [Set.mem_univ, iff_true]
        apply p12_orthant_span_mem
        · exact p12_sub_mul_le_of_le_div hap (min_le_left (x / a) (y / b))
        · exact p12_sub_mul_le_of_le_div hbp (min_le_right (x / a) (y / b))
      rw [hset]; exact isClosed_univ



/-! ### Slab + subspace in ℝ³, and the affGe closedness helper -/

private theorem p12_closed_slab_add_subspace (T : Submodule ℝ (ℝ × ℝ × ℝ)) :
    IsClosed (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
      (T : Set (ℝ × ℝ × ℝ))) := by
  let π₀ : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun r => (r.2.1, r.2.2)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  have hcont : Continuous π₀ := π₀.continuous_of_finiteDimensional
  set W := Submodule.map π₀ T with hWdef
  have hbase : (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
      (T : Set (ℝ × ℝ × ℝ)))
      = π₀ ⁻¹' (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) + (W : Set (ℝ × ℝ))) := by
    ext z
    simp only [Set.mem_add, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, t, ht, rfl⟩
      exact ⟨(k.2.1, k.2.2), ⟨hk1, hk2⟩, π₀ t, ⟨t, ht, rfl⟩, map_add π₀ k t⟩
    · rintro ⟨p, ⟨hp1, hp2⟩, w, ⟨t, ht, hwt⟩, hzp⟩
      have h2 : z.2.1 = p.1 + t.2.1 := by
        have e := congrArg Prod.fst hzp
        have e2 := congrArg Prod.fst hwt
        have e3 : p.1 + w.1 = z.2.1 := by simpa [π₀] using e
        have e4 : w.1 = t.2.1 := by simpa [π₀] using e2.symm
        linarith
      have h3 : z.2.2 = p.2 + t.2.2 := by
        have e := congrArg Prod.snd hzp
        have e2 := congrArg Prod.snd hwt
        have e3 : p.2 + w.2 = z.2.2 := by simpa [π₀] using e
        have e4 : w.2 = t.2.2 := by simpa [π₀] using e2.symm
        linarith
      exact ⟨(z.1 - t.1, (p.1, p.2)), ⟨hp1, hp2⟩, t, ht,
        Prod.ext_iff.2 ⟨sub_add_cancel _ _, Prod.ext_iff.2 ⟨h2.symm, h3.symm⟩⟩⟩
  rw [hbase]
  have hWcl : IsClosed (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
      (W : Set (ℝ × ℝ))) := by
    rcases eq_or_ne W ⊥ with hbot | hne
    · rw [hbot]
      have hsb : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
          ((⊥ : Submodule ℝ (ℝ × ℝ)) : Set (ℝ × ℝ))) = {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} := by
        ext z
        simp only [Set.mem_add, Set.mem_setOf_eq]
        constructor
        · rintro ⟨p, hp, q, hq, hpq⟩
          simp only [SetLike.mem_coe, Submodule.mem_bot] at hq
          rw [← hpq, hq, add_zero]
          exact hp
        · intro hp
          exact ⟨z, hp, 0, Submodule.zero_mem _, add_zero z⟩
      rw [hsb]
      exact (isClosed_Ici.preimage continuous_fst).inter (isClosed_Ici.preimage continuous_snd)
    · rcases eq_or_ne W ⊤ with htop | hne2
      · rw [htop]
        have hsb : (({q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2} : Set (ℝ × ℝ)) +
            ((⊤ : Submodule ℝ (ℝ × ℝ)) : Set (ℝ × ℝ))) = Set.univ := by
          ext z
          constructor
          · intro _
            exact Set.mem_univ _
          · intro _
            exact ⟨0, ⟨le_rfl, le_rfl⟩, z, Submodule.mem_top, zero_add z⟩
        rw [hsb]
        exact isClosed_univ
      · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have hspan : W = Submodule.span ℝ {v} := by
          have hle : Submodule.span ℝ {v} ≤ W := Submodule.span_le.2 (Set.singleton_subset_iff.2 hvW)
          apply le_antisymm
          · by_contra hcon
            have hlt : Submodule.span ℝ {v} < W := lt_of_le_of_ne hle (fun e ↦ hcon (e.symm ▸ le_refl _))
            have hf1 : Module.finrank ℝ ↥(Submodule.span ℝ {v}) = 1 := finrank_span_singleton hv0
            have hf2 := Submodule.finrank_lt_finrank_of_lt hlt
            have hf3 : Module.finrank ℝ ↥W ≤ Module.finrank ℝ (ℝ × ℝ) := Submodule.finrank_le W
            have hf4 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
            have htop' : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hf4]; omega)
            exact hne2 htop'
          · exact hle
        rw [hspan]
        have hvv : ((Submodule.span ℝ {(v.1, v.2)} : Submodule ℝ (ℝ × ℝ)) : Set (ℝ × ℝ))
            = ((Submodule.span ℝ {v}) : Set (ℝ × ℝ)) := by
          rw [show ((v.1, v.2) : ℝ × ℝ) = v from Prod.eta v]
        rw [hvv]
        exact p12_closed_orthant_add_line v.1 v.2
  exact hWcl.preimage hcont

private def p12_affGeLin (a b c d : V3) : (ℝ × ℝ × ℝ) →ₗ[ℝ] V3 where
  toFun r := r.1 • (b - a) + r.2.1 • (c - a) + r.2.2 • (d - a)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' c x := by
    simp [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_eq_mul]

private theorem p12_Ψ_image_closed (a b c d : V3) :
    IsClosed ((p12_affGeLin a b c d) ''
      ({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ))) := by
  set Ψ := p12_affGeLin a b c d with hΨdef
  have hKcl : IsClosed (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
      (LinearMap.ker Ψ : Set _)) := p12_closed_slab_add_subspace (LinearMap.ker Ψ)
  have hGcl : IsClosed ((LinearMap.range Ψ : Submodule ℝ V3) : Set V3) :=
    Submodule.closed_of_finiteDimensional _
  have hseq : IsSeqClosed (Ψ '' {r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2}) := by
    intro x y hxy hx
    choose z hz using fun n ↦ (Set.mem_image _ _ _).1 (hxy n)
    have hxmem : ∀ n, x n ∈ (LinearMap.range Ψ : Submodule ℝ V3) := fun n ↦ by
      rw [LinearMap.mem_range]
      exact ⟨z n, (hz n).2⟩
    have hy : y ∈ (LinearMap.range Ψ : Submodule ℝ V3) :=
      hGcl.isSeqClosed hxmem hx
    obtain ⟨σ, hσ⟩ : ∃ σ : (LinearMap.range Ψ) →ₗ[ℝ] (ℝ × ℝ × ℝ),
        Ψ.rangeRestrict ∘ₗ σ = LinearMap.id := by
      apply LinearMap.exists_rightInverse_of_surjective
      exact LinearMap.range_rangeRestrict Ψ
    have hσkey : ∀ w : (LinearMap.range Ψ), Ψ (σ w) = w.1 := fun w ↦ by
      have hw := LinearMap.congr_fun hσ w
      exact congrArg Subtype.val hw
    have hσcont : Continuous σ := σ.continuous_of_finiteDimensional
    have hsub : ∀ n, σ ⟨x n, hxmem n⟩ ∈
        (({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ)) +
          (LinearMap.ker Ψ : Set _)) := by
      intro n
      have hk : Ψ (σ ⟨x n, hxmem n⟩ - z n) = 0 := by
        rw [map_sub, hσkey, (hz n).2, sub_self]
      refine ⟨z n, (hz n).1, σ ⟨x n, hxmem n⟩ - z n, ?_, by abel⟩
      exact hk
    have hlim : Filter.Tendsto (fun n ↦ σ ⟨x n, hxmem n⟩) Filter.atTop
        (nhds (σ ⟨y, hy⟩)) := hσcont.tendsto _ |>.comp (tendsto_subtype_rng.2 hx)
    obtain ⟨k, hk, t, ht, heq⟩ := hKcl.isSeqClosed hsub hlim
    have heq' : k + t = σ ⟨y, hy⟩ := heq
    refine ⟨k, hk, ?_⟩
    have hy' : y = Ψ (σ ⟨y, hy⟩) := (hσkey ⟨y, hy⟩).symm
    have e1 : Ψ (σ ⟨y, hy⟩) = Ψ (k + t) := by rw [heq']
    rw [map_add, LinearMap.mem_ker.1 ht, add_zero] at e1
    exact (hy'.trans e1).symm
  exact hseq.isClosed

theorem p12_isClosed_affGe_pair_pair {a b c d : V3}
    (hdis : Disjoint ({a, b} : Set V3) ({c, d} : Set V3)) :
    IsClosed (affGe {a, b} {c, d}) := by
  have hrep : affGe {a, b} {c, d}
      = (a + ·) '' ((p12_affGeLin a b c d) ''
        ({r : ℝ × ℝ × ℝ | 0 ≤ r.2.1 ∧ 0 ≤ r.2.2} : Set (ℝ × ℝ × ℝ))) := by
    rw [AFF_GE_2_2 a b c d hdis]
    ext y
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨t1, t2, t3, t4, ht3, ht4, hsum, hty⟩
      refine ⟨p12_affGeLin a b c d (t2, t3, t4), ⟨(t2, t3, t4), ⟨ht3, ht4⟩, rfl⟩, ?_⟩
      have ht1 : (1:ℝ) - t2 - t3 - t4 = t1 := by linarith
      rw [← ht1] at hty
      rw [hty]
      show a + (t2 • (b - a) + t3 • (c - a) + t4 • (d - a))
          = (1 - t2 - t3 - t4) • a + t2 • b + t3 • c + t4 • d
      module
    · rintro ⟨z, ⟨r, ⟨hr1, hr2⟩, hΨ⟩, hzy⟩
      refine ⟨1 - r.1 - r.2.1 - r.2.2, r.1, r.2.1, r.2.2, hr1, hr2, by ring, ?_⟩
      rw [← hzy, ← hΨ]
      show a + (r.1 • (b - a) + r.2.1 • (c - a) + r.2.2 • (d - a))
          = (1 - r.1 - r.2.1 - r.2.2) • a + r.1 • b + r.2.1 • c + r.2.2 • d
      module
  rw [hrep]
  exact (Homeomorph.addLeft a).isClosed_image.2 (p12_Ψ_image_closed a b c d)


/-! ### Scratch 2: disjointness + the two kit theorems -/
theorem p12_sqrt2_lt_two : Real.sqrt 2 < 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

theorem p12_barV_head_tail_ne {V : Set V3} {u0 u1 u2 u3 : V3}
    (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3]) : u0 ≠ u1 := by
  have hbar1 : barV V 1 [u0, u1] := by
    have h := TRUNCATE_SIMPLEX_BARV V 1 3 [u0, u1, u2, u3] hb (by norm_num)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2] at h
  have haff := MHFTTZN1 V [u0, u1] 1 hp hbar1
  intro he
  rw [he, show setOfList [u1, u1] = ({u1} : Set V3) by ext x; simp [setOfList]] at haff
  rw [affDim_singleton] at haff
  omega

end

end Kepler.Text
end
