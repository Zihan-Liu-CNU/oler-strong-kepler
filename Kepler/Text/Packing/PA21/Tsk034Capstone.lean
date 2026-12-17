/-
Cohesive submodule `Kepler.Text.Packing.PA21.Tsk034Capstone` (split from `PackingAuto21`).
-/
module

public import Kepler.Text.Packing.PA21.Mcell2VolSol
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Data.SetLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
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

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Matrix


namespace TSKAJXY034W2

/-- `setOfList` ↔ set-literal bridge for triples. -/
private theorem p21h_set3 {α : Type*} (a b c : α) :
    setOfList [a, b, c] = ({a, b, c} : Set α) := by
  ext z
  simp [setOfList]

/-- `etaX` is invariant under swapping the outer arguments (`upsX` is
symmetric in its first and last slot). -/
private theorem p21h_etaX_swap (a b c : ℝ) : etaX a b c = etaX c b a := by
  have hu : upsX a b c = upsX c b a := by
    simp only [upsX]
    ring
  simp only [etaX]
  rw [hu]
  exact congrArg Real.sqrt (by ring)

/-- `eta_y` is invariant under reversing its arguments. -/
private theorem p21h_eta_y_swap (a b c : ℝ) : eta_y a b c = eta_y c b a := by
  show etaY a b c = etaY c b a
  simp only [etaY]
  rw [p21h_etaX_swap]

/-- Triangle circumradius in Heron form — reinstall of PA25
`p25_radv_etay_core` (:999, private there; PA25 imports this file so no
import edge is possible).  Adaptation: the original's non-collinearity
hypothesis is used exactly once, to rule out parallelism of the two edge
vectors `u1 - u0`, `u2 - u0`; we take that non-parallelism directly as `hnp`
(the span-membership form `u2 - u0 = t • (u1 - u0)` is refuted for every
`t`).  The explicit circumcenter witness
`q = (α•a + β•b) +ᵥ u0` is certified equidistant from the three points via
the Gram relations and recognized as `circumcenter` by `OAPVION3_concl`;
`OAPVION2_concl` then gives `radV = dist q u0` and the squared-norm
computation closes. -/
private theorem p21h_radv_sqrt (u0 u1 u2 : V3)
    (haff : ¬ affineDependent ({u0, u1, u2} : Set V3))
    (hnp : ∀ t : ℝ, (u2 - u0 : V3) ≠ t • (u1 - u0))
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) :
    radV ({u0, u1, u2} : Set V3) =
      Real.sqrt ((dist u0 u1 * dist u0 u1) * (dist u0 u2 * dist u0 u2)
          * (dist u1 u2 * dist u1 u2)
        / upsX (dist u0 u1 * dist u0 u1) (dist u0 u2 * dist u0 u2)
          (dist u1 u2 * dist u1 u2)) := by
  -- inner-product algebra helpers (atomic args; no vector collapse)
  have hgram : ∀ x y : V3, inner ℝ (x - y) (x - y)
      = inner ℝ x x + inner ℝ y y - 2 * inner ℝ x y := by
    intro x y
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]
    ring
  have hgram2 : ∀ (x y : V3) (t : ℝ), inner ℝ (x - t • y) (x - t • y)
      = inner ℝ x x - 2 * t * inner ℝ x y + t * t * inner ℝ y y := by
    intro x y t
    have e : (x - t • y : V3) = x + (-t) • y := by
      rw [neg_smul]; abel
    rw [e]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm y x]
    ring
  have hexpI : ∀ (r s : ℝ) (x y : V3),
      inner ℝ (r • x + s • y) (r • x + s • y)
        = r * r * inner ℝ x x + 2 * r * s * inner ℝ x y + s * s * inner ℝ y y := by
    intro r s x y
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm y x]
    ring
  -- Gram atoms
  obtain ⟨gaa, hga⟩ : ∃ x, x = inner ℝ (u1 - u0) (u1 - u0) := ⟨_, rfl⟩
  obtain ⟨gbb, hgb⟩ : ∃ x, x = inner ℝ (u2 - u0) (u2 - u0) := ⟨_, rfl⟩
  obtain ⟨gab, hgc⟩ : ∃ x, x = inner ℝ (u1 - u0) (u2 - u0) := ⟨_, rfl⟩
  obtain ⟨gde, hgd⟩ : ∃ x, x = gaa * gbb - gab * gab := ⟨_, rfl⟩
  -- links to distances
  have dA : gaa = dist u0 u1 * dist u0 u1 := by
    rw [hga, real_inner_self_eq_norm_sq, dist_eq_norm u0 u1,
      show (u0 : V3) - u1 = -(u1 - u0) from by abel, norm_neg, pow_two]
  have dB : gbb = dist u0 u2 * dist u0 u2 := by
    rw [hgb, real_inner_self_eq_norm_sq, dist_eq_norm u0 u2,
      show (u0 : V3) - u2 = -(u2 - u0) from by abel, norm_neg, pow_two]
  have hCc : dist u1 u2 * dist u1 u2 = gaa + gbb - 2 * gab := by
    have h1 : dist u1 u2 * dist u1 u2
        = inner ℝ ((u1 - u0) - (u2 - u0)) ((u1 - u0) - (u2 - u0)) := by
      rw [real_inner_self_eq_norm_sq, dist_eq_norm u1 u2,
        show (u1 : V3) - u2 = (u1 - u0) - (u2 - u0) from by abel, pow_two]
    rw [h1, hgram, ← hga, ← hgb, ← hgc]
  -- positivity of the Gram determinant
  have hApos : 0 < gaa := by
    rw [dA]; exact mul_pos (dist_pos.2 h01) (dist_pos.2 h01)
  have hDpos : 0 < gde := by
    have hbna : ((u2 - u0 : V3) - (gab / gaa) • (u1 - u0)) ≠ 0 := fun hz =>
      hnp (gab / gaa) (sub_eq_zero.mp hz)
    have hpos : 0 < inner ℝ ((u2 - u0) - (gab / gaa) • (u1 - u0))
        ((u2 - u0) - (gab / gaa) • (u1 - u0)) := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_iff.2 (norm_ne_zero_iff.mpr hbna)
    have hexpD : inner ℝ ((u2 - u0) - (gab / gaa) • (u1 - u0))
        ((u2 - u0) - (gab / gaa) • (u1 - u0)) = gbb - gab * gab / gaa := by
      rw [hgram2, real_inner_comm (u1 - u0) (u2 - u0), ← hgb, ← hgc, ← hga]
      field_simp
      ring
    rw [hexpD] at hpos
    have h2 : gab * gab / gaa < gbb := by linarith
    have h3 : gab * gab < gaa * gbb := by
      have h3' : gab * gab < gbb * gaa := (div_lt_iff₀ hApos).mp h2
      rwa [mul_comm gbb gaa] at h3'
    rw [hgd]; linarith
  have hDne : gde ≠ 0 := ne_of_gt hDpos
  -- explicit circumcenter witness: q = (al•a + be•b) +ᵥ u0
  obtain ⟨al, hal⟩ : ∃ x, x = gbb * (gaa - gab) / (2 * gde) := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ x, x = gaa * (gbb - gab) / (2 * gde) := ⟨_, rfl⟩
  have k1 : 2 * (gaa * al + gab * be) = gaa := by
    rw [hal, hbe]; field_simp; rw [hgd]; ring
  have k2 : 2 * (gab * al + gbb * be) = gbb := by
    rw [hal, hbe]; field_simp; rw [hgd]; ring
  set q : V3 := (al • (u1 - u0) + be • (u2 - u0)) +ᵥ u0 with hqdef
  -- q is on the affine hull
  have hdir : (affineSpan ℝ ({u0, u1, u2} : Set V3)).direction
      = Submodule.span ℝ ({u1 - u0, u2 - u0} : Set V3) := by
    rw [direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ (show u0 ∈ ({u0, u1, u2} : Set V3) from by simp)]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro p ⟨z, hz, rfl⟩
      rcases hz with rfl | rfl | rfl
      · simp
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    · rw [Submodule.span_le]
      rintro p (rfl | rfl)
      · exact Submodule.subset_span ⟨u1, by simp, rfl⟩
      · exact Submodule.subset_span ⟨u2, by simp, rfl⟩
  have hxmem : al • (u1 - u0) + be • (u2 - u0)
      ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3)).direction := by
    rw [hdir]
    exact Submodule.mem_span_pair.mpr ⟨al, be, by abel⟩
  have hqmem : q ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    AffineSubspace.vadd_mem_of_mem_direction hxmem
      (subset_affineSpan ℝ ({u0, u1, u2} : Set V3) (by simp))
  -- key distances
  have hx0 : (q : V3) - u0 = al • (u1 - u0) + be • (u2 - u0) := by
    rw [hqdef, vadd_eq_add]; abel
  have hx1 : (q : V3) - u1 = (al - 1) • (u1 - u0) + be • (u2 - u0) := by
    have hu1 : (u1 : V3) = (u1 - u0) + u0 := by abel
    rw [hqdef, vadd_eq_add, hu1]
    module
  have hx2 : (q : V3) - u2 = al • (u1 - u0) + (be - 1) • (u2 - u0) := by
    have hu2 : (u2 : V3) = (u2 - u0) + u0 := by abel
    rw [hqdef, vadd_eq_add, hu2]
    module
  have n0 : ‖(q : V3) - u0‖ ^ 2
      = al * (gaa * al + gab * be) + be * (gab * al + gbb * be) := by
    rw [hx0, ← real_inner_self_eq_norm_sq, hexpI, ← hga, ← hgb, ← hgc]
    ring
  have n1 : ‖(q : V3) - u1‖ ^ 2
      = al * (gaa * al + gab * be) + be * (gab * al + gbb * be) := by
    rw [hx1, ← real_inner_self_eq_norm_sq, hexpI, ← hga, ← hgb, ← hgc]
    have hstep : ((al - 1) * (al - 1) * gaa + 2 * (al - 1) * be * gab
          + be * be * gbb)
        = al * (gaa * al + gab * be) + be * (gab * al + gbb * be)
          - (2 * (gaa * al + gab * be) - gaa) := by ring
    rw [hstep, k1]; ring
  have n2 : ‖(q : V3) - u2‖ ^ 2
      = al * (gaa * al + gab * be) + be * (gab * al + gbb * be) := by
    rw [hx2, ← real_inner_self_eq_norm_sq, hexpI, ← hga, ← hgb, ← hgc]
    have hstep : (al * al * gaa + 2 * al * (be - 1) * gab
          + (be - 1) * (be - 1) * gbb)
        = al * (gaa * al + gab * be) + be * (gab * al + gbb * be)
          - (2 * (gab * al + gbb * be) - gbb) := by ring
    rw [hstep, k2]; ring
  have d01 : dist q u0 = dist q u1 := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [n0, n1])
  have d02 : dist q u0 = dist q u2 := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [n0, n2])
  -- q is THE circumcenter
  have hcd : ∃ c : ℝ, ∀ w ∈ ({u0, u1, u2} : Set V3), dist q w = c := by
    refine ⟨dist q u0, ?_⟩
    rintro w (rfl | rfl | rfl)
    · rfl
    · exact d01.symm
    · exact d02.symm
  have hqcc : q = circumcenter ({u0, u1, u2} : Set V3) :=
    OAPVION3_concl _ haff q hqmem hcd
  have hR := OAPVION2_concl ({u0, u1, u2} : Set V3) haff u0 (by simp)
  rw [← hqcc] at hR
  -- final computation
  have hups : upsX gaa gbb (gaa + gbb - 2 * gab) = 4 * gde := by
    simp only [upsX]
    rw [hgd]
    ring
  have hfin : ‖(q : V3) - u0‖ ^ 2
      = (gaa * gbb * (gaa + gbb - 2 * gab)) / (4 * gde) := by
    rw [n0, hal, hbe]
    field_simp
    rw [hgd]
    ring
  rw [hR, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [← dA, ← dB, hCc, hups, hfin]

/-- The eta bridge: `eta_y` of the three base edges of a triangle equals the
circumradius `hl [u0,u1,u2]` (D5 of the wave plan). -/
private theorem p21h_eta_bridge (u0 u1 u2 : V3)
    (haff : ¬ affineDependent ({u0, u1, u2} : Set V3))
    (hnp : ∀ t : ℝ, (u2 - u0 : V3) ≠ t • (u1 - u0))
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) :
    eta_y (dist u1 u2) (dist u0 u2) (dist u0 u1) = hl [u0, u1, u2] := by
  have hcore := p21h_radv_sqrt u0 u1 u2 haff hnp h01 h02
  rw [p21h_eta_y_swap (dist u1 u2) (dist u0 u2) (dist u0 u1), eta_y, etaY,
    etaX, ← hcore]
  exact congrArg radV (p21h_set3 u0 u1 u2).symm

/-- HOL `TSKAJXY_034` 3-cell case (TSKAJXY2.hl within :92-722).  W2
capstone, same statement shape as W1's `p21g_cell0_branch`: from the mcell3
premise bundle the cell's gamma is nonnegative.  The analytic leaf
`cell3_from_ineq` (the certified `gamma3f ≥ 0` dispatcher of the merge-ineq
channel) enters as an explicit hypothesis — precisely the `tsk_hyp_new.2.1`
slot at the `TSKAJXY_034` capstone; the geometry-to-inequality reduction
performed here is complete. -/
theorem p21h_cell3_branch {V X : Set V3} (hs : saturated V) (hp : Packing V)
    (hc3 : cell3_from_ineq)
    {ul : List V3} (hb : barV V 3 ul) {i : ℕ} (hi : i = 3)
    (hX : X = mcell i V ul) : gammaX V X lmfun ≥ 0 := by
  by_cases hnull : nullSet X
  · exact TSKAJXY034W1.p21g_null_branch hnull
  · have hX3 : X = mcell 3 V ul := by rw [hX, hi]
    have hne3 : mcell 3 V ul ≠ ∅ := by
      rw [← hX3]
      exact TSKAJXY034W1.p21g_ne_empty hnull
    have hbody : mcell 3 V ul =
        if hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul then
          convexHull ℝ (setOfList (truncateSimplex 2 ul) ∪ {mxi V ul})
        else (∅ : Set V3) := rfl
    rw [hbody] at hne3
    split_ifs at hne3 with hcond
    · -- nonempty branch: decompose the bar list into four points
      obtain ⟨u0, u1, u2, u3, hul⟩ : ∃ a b c d : V3, ul = [a, b, c, d] := by
        have hlen : ul.length = 4 := hb.1
        cases ul with
        | nil => exact absurd hlen (by simp)
        | cons a t1 =>
          cases t1 with
          | nil => exact absurd hlen (by simp)
          | cons b t2 =>
            cases t2 with
            | nil => exact absurd hlen (by simp)
            | cons c t3 =>
              cases t3 with
              | nil => exact absurd hlen (by simp)
              | cons d t4 =>
                cases t4 with
                | nil => exact ⟨a, b, c, d, rfl⟩
                | cons e t5 => exact absurd hlen (by simp)
      subst hul
      -- the base triangle and its bar structure
      have hT2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
        (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
      rw [hT2] at hcond
      have hRlt : hl [u0, u1, u2] < Real.sqrt 2 := hcond.1
      have hbar2 : barV V 2 [u0, u1, u2] := by
        have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by omega)
        rwa [hT2] at h
      have hsettri : ({u0, u1, u2} : Set V3) = setOfList [u0, u1, u2] := by
        ext x; simp [setOfList]
      have haff3 : ¬ affineDependent ({u0, u1, u2} : Set V3) := by
        have h := BARV_AFFINE_INDEPENDENT V [u0, u1, u2] 2 hp hbar2
        rwa [hsettri]
      have hdis := TSKAJXY034W1.p21g_barV_distinct hb
      have h01 := hdis.1
      have h02 := hdis.2.1
      have h12 := hdis.2.2.2.1
      -- linear independence of the two edge vectors (W1 rewrite chain)
      have hdiff : (({u0, u1, u2} : Set V3) \ {u0}) = ({u1, u2} : Set V3) := by
        ext z
        by_cases hz : z = u0
        · subst hz; simp [h01, h02]
        · simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
            hz, not_false_iff]
          tauto
      have himg : ((fun p : V3 => (p -ᵥ u0)) '' ({u1, u2} : Set V3))
          = ({u1 - u0, u2 - u0} : Set V3) := by
        rw [Set.image_insert_eq, Set.image_singleton]
        rfl
      have hLI : LinearIndepOn ℝ id ({u1 - u0, u2 - u0} : Set V3) := by
        have hAI : AffineIndependent ℝ
            (fun x : ({u0, u1, u2} : Set V3) => (x : V3)) := by
          by_contra hcc0
          exact haff3 (fun hAI' => hcc0 hAI')
        rw [affineIndependent_set_iff_linearIndependent_vsub (k := ℝ)
          (show (u0 : V3) ∈ ({u0, u1, u2} : Set V3) from by simp), hdiff,
          himg] at hAI
        exact hAI
      -- non-parallelism of the two edge vectors
      have hnp : ∀ t : ℝ, (u2 - u0 : V3) ≠ t • (u1 - u0) := by
        intro t ht
        by_cases ht0 : t = 0
        · rw [ht0, zero_smul] at ht
          exact h02 (sub_eq_zero.mp ht).symm
        · have hns : (u1 - u0 : V3) ∉ Submodule.span ℝ ({u2 - u0} : Set V3) :=
            (linearIndepOn_id_insert (K := ℝ) (x := (u1 - u0 : V3))
              (s := ({u2 - u0} : Set V3))
              (fun hmem => by
                have he : u1 - u0 = u2 - u0 := Set.mem_singleton_iff.mp hmem
                exact h12 (by
                  have h1 : u1 - u0 + u0 = u2 - u0 + u0 := by rw [he]
                  simpa using h1))).mp hLI |>.2
          refine hns (Submodule.mem_span_singleton.mpr ⟨t⁻¹, ?_⟩)
          rw [ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
      -- eta bridge: eta_y of the three edges = the triangle circumradius
      have heta : eta_y (dist u1 u2) (dist u0 u2) (dist u0 u1)
          = hl [u0, u1, u2] :=
        p21h_eta_bridge u0 u1 u2 haff3 hnp h01 h02
      -- circumcenter chord bound: every triangle edge < 2 sqrt 2
      have hrad : radV ({u0, u1, u2} : Set V3) = hl [u0, u1, u2] :=
        congrArg radV (p21h_set3 u0 u1 u2).symm
      have hcc : ∀ w ∈ ({u0, u1, u2} : Set V3),
          dist (circumcenter ({u0, u1, u2} : Set V3)) w = hl [u0, u1, u2] := by
        intro w hw
        rw [← hrad]
        exact (OAPVION2 ({u0, u1, u2} : Set V3) haff3 w hw).symm
      have hup : ∀ a b : V3, a ∈ ({u0, u1, u2} : Set V3) →
          b ∈ ({u0, u1, u2} : Set V3) → dist a b ≤ 2 * Real.sqrt 2 := by
        intro a b ha hbb
        have ht : dist a b ≤ dist (circumcenter ({u0, u1, u2} : Set V3)) a
            + dist (circumcenter ({u0, u1, u2} : Set V3)) b := by
          have h := dist_triangle a (circumcenter ({u0, u1, u2} : Set V3)) b
          rwa [dist_comm a (circumcenter ({u0, u1, u2} : Set V3))] at h
        rw [hcc a ha, hcc b hbb] at ht
        calc dist a b ≤ hl [u0, u1, u2] + hl [u0, u1, u2] := ht
          _ ≤ 2 * Real.sqrt 2 := by linarith [hRlt]
      -- membership in V and the packing lower bounds
      have hmem : ({u0, u1, u2} : Set V3) ⊆ V := by
        rw [hsettri]
        have hvn : voronoiNondg V [u0, u1, u2] := hbar2.2 _ ⟨⟨[], rfl⟩, by simp⟩
        exact hvn.2.1
      have m0 : (u0 : V3) ∈ ({u0, u1, u2} : Set V3) := by simp
      have m1 : (u1 : V3) ∈ ({u0, u1, u2} : Set V3) := by simp
      have m2 : (u2 : V3) ∈ ({u0, u1, u2} : Set V3) := by simp
      have hlo01 : 2 ≤ dist u0 u1 := Packing.dist_ge_two hp (hmem m0) (hmem m1) h01
      have hlo02 : 2 ≤ dist u0 u2 := Packing.dist_ge_two hp (hmem m0) (hmem m2) h02
      have hlo12 : 2 ≤ dist u1 u2 := Packing.dist_ge_two hp (hmem m1) (hmem m2) h12
      -- the PA20 giant reads the cell's gamma at the three base edges
      have hgam := gammaX_gamma3f V X [u0, u1, u2, u3] u0 u1 u2 u3 (dist u1 u2)
        (dist u0 u2) (dist u0 u1) hs hp hb hX3 hnull rfl rfl rfl rfl
      rw [hgam.2.2.2.2.2.2.2]
      exact hc3 (dist u1 u2) (dist u0 u2) (dist u0 u1) hlo12 hlo02 hlo01
        (hup u1 u2 m1 m2) (hup u0 u2 m0 m2) (hup u0 u1 m0 m1)
        (by rw [heta]; exact hRlt)
    · -- empty branch: the if-condition failed, so mcell 3 V ul is empty
      exact absurd rfl hne3

end TSKAJXY034W2

namespace TSKAJXY034W3

/-- HOL `TSKAJXY-DERIVED` leaf (ineq.hl:94), the 4-cell sibling of
`cell3_from_ineq` (PA21:154): a Marchal 4-cell without critical edges has
nonnegative compensation, from the y-space edge data.  Downstream discharge
(face `cell4_from_ineq_thm : tsk_bank → cell4_from_ineq`, the port of
merge_ineq.hl:1674) is a recorded analytic debt, mirroring how
`cell3_from_ineq_thm` discharges the 3-cell leaf from `cell3_bank`.  The
rad2 slot sits at the canonical `rad2X`-at-squared-lengths form, matching
the W1 bundle. -/
def cell4_from_ineq : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    2 ≤ y1 → y1 ≤ Real.sqrt 8 → 2 ≤ y2 → y2 ≤ Real.sqrt 8 →
    2 ≤ y3 → y3 ≤ Real.sqrt 8 → 2 ≤ y4 → y4 ≤ Real.sqrt 8 →
    2 ≤ y5 → y5 ≤ Real.sqrt 8 → 2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    ¬ criticalEdgeY y1 → ¬ criticalEdgeY y2 → ¬ criticalEdgeY y3 →
    ¬ criticalEdgeY y4 → ¬ criticalEdgeY y5 → ¬ criticalEdgeY y6 →
    0 < deltaY y1 y2 y3 y4 y5 y6 →
    rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2 →
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun

/-- W3 capstone: the analytic step of the `i ≥ 4` arm.  Statement shape =
the exact antecedent bundle of W1's `p21g_cell4_antecedents` (read at
`y1 = dist u0 u1, …, y6 = dist u1 u2`, the `gammaX_gamm4fgcy` convention)
plus the analytic leaf slot `h4 : cell4_from_ineq`; conclusion =
`0 ≤ gamma4fgcy …`.  W4 wiring (per the W1 delivery sketch, after
`p21g_cell4_split.2` rewires the goal and `p21g_cell4_antecedents` gives
`Hant`): `exact TSKAJXY034W3.p21i_derived4 y1 … y6 h4 Hant`, then
`rw [← hgamma.2]` closes the arm.  Downstream, `h4` is fed from
`tsk_hyp_new.2.2 : tsk_bank` (named projection `proj_tsk_bank`) by the
future `cell4_from_ineq_thm` — the W2 pattern with the gap kept explicit. -/
theorem p21i_derived4 (y1 y2 y3 y4 y5 y6 : ℝ) (h4 : cell4_from_ineq)
    (Hant : (2 ≤ y1 ∧ y1 ≤ Real.sqrt 8) ∧ (2 ≤ y2 ∧ y2 ≤ Real.sqrt 8) ∧
      (2 ≤ y3 ∧ y3 ≤ Real.sqrt 8) ∧ (2 ≤ y4 ∧ y4 ≤ Real.sqrt 8) ∧
      (2 ≤ y5 ∧ y5 ≤ Real.sqrt 8) ∧ (2 ≤ y6 ∧ y6 ≤ Real.sqrt 8) ∧
      ¬ criticalEdgeY y1 ∧ ¬ criticalEdgeY y2 ∧ ¬ criticalEdgeY y3 ∧
      ¬ criticalEdgeY y4 ∧ ¬ criticalEdgeY y5 ∧ ¬ criticalEdgeY y6 ∧
      0 < deltaY y1 y2 y3 y4 y5 y6 ∧
      rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2) :
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  obtain ⟨b1, b2, b3, b4, b5, b6, nc1, nc2, nc3, nc4, nc5, nc6, hd, hr⟩ := Hant
  exact h4 y1 y2 y3 y4 y5 y6 b1.1 b1.2 b2.1 b2.2 b3.1 b3.2 b4.1 b4.2 b5.1
    b5.2 b6.1 b6.2 nc1 nc2 nc3 nc4 nc5 nc6 hd hr

/-- merge_ineq.hl:1620 `ineq_critical_edge` kernel: an edge length in
`[2, √8]` outside the critical band lies in one of the two outer critical
sub-boxes (`criticalEdgeY y = 2*hminus ≤ y ≤ 2*hplus`, PA2:496). -/
private theorem p21i_not_critEdgeY_dichotomy {y : ℝ} (hnc : ¬ criticalEdgeY y)
    (hlo : 2 ≤ y) (hhi : y ≤ Real.sqrt 8) : y ≤ 2 * hminus ∨ 2 * hplus ≤ y := by
  by_cases h : 2 * hminus ≤ y
  · right
    by_cases h2 : y ≤ 2 * hplus
    · exact absurd ⟨h, h2⟩ hnc
    · exact le_of_lt (not_le.mp h2)
  · exact Or.inl (le_of_lt (not_le.mp h))

/-- merge_ineq.hl:1620 `ineq_critical_edge` at full strength: an inequality
known on the two outer critical sub-boxes of `[2, √8]` holds on the whole
box once the critical band is excluded — the glue the future
`cell4_from_ineq_thm` interval bash runs on. -/
private theorem p21i_critEdge_glue {Q : ℝ → Prop}
    (h1 : ∀ z, 2 ≤ z → z ≤ 2 * hminus → Q z)
    (h2 : ∀ z, 2 * hplus ≤ z → z ≤ Real.sqrt 8 → Q z)
    {y : ℝ} (hnc : ¬ criticalEdgeY y) (hlo : 2 ≤ y) (hhi : y ≤ Real.sqrt 8) :
    Q y := by
  rcases p21i_not_critEdgeY_dichotomy hnc hlo hhi with h | h
  · exact h1 y hlo h
  · exact h2 y h hhi

/-! ### The y-space symmetry kit (WLOG engines; merge_ineq.hl:1247-1370)

All identities are ring-level on the paired-slot polynomial bodies of
`deltaX`/`deltaX4`/`rhoX` (reinstalling the PA25 `gamma4fgcy_sym26`
template, whose two invariance maps are the `sym23` entries below).  The
three relabelings are those of the HOL WLOG:
`sym12 = (1 2)(4 5)`, `sym23 = (2 3)(5 6)`, `sym03 = (1 5)(2 4)`. -/

private theorem p21i_deltaX_sym12 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x2 x1 x3 x5 x4 x6 := by
  unfold deltaX; ring

private theorem p21i_deltaX_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := by
  unfold deltaX; ring

private theorem p21i_deltaX_sym03 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x5 x4 x3 x2 x1 x6 := by
  unfold deltaX; ring

/-- PA25 `hD1` kernel: the opposite-pair reversal `(2 6)(3 5)`. -/
private theorem p21i_deltaX_sym26 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x6 x5 x4 x3 x2 := by
  unfold deltaX; ring

private theorem p21i_deltaX4_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x3 x2 x4 x6 x5 := by
  unfold deltaX4; ring

/-- PA25 `hD3` kernel: the opposite-pair reversal `(2 6)(3 5)`. -/
private theorem p21i_deltaX4_sym26 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x6 x5 x4 x3 x2 := by
  unfold deltaX4; ring

private theorem p21i_rhoX_sym12 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x2 x1 x3 x5 x4 x6 := by
  unfold rhoX; ring

private theorem p21i_rhoX_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x3 x2 x4 x6 x5 := by
  unfold rhoX; ring

private theorem p21i_rhoX_sym03 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x5 x4 x3 x2 x1 x6 := by
  unfold rhoX; ring

private theorem p21i_rad2X_sym12 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rad2X x1 x2 x3 x4 x5 x6 = rad2X x2 x1 x3 x5 x4 x6 := by
  unfold rad2X
  rw [p21i_deltaX_sym12, p21i_rhoX_sym12]

private theorem p21i_rad2X_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rad2X x1 x2 x3 x4 x5 x6 = rad2X x1 x3 x2 x4 x6 x5 := by
  unfold rad2X
  rw [p21i_deltaX_sym23, p21i_rhoX_sym23]

private theorem p21i_rad2X_sym03 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rad2X x1 x2 x3 x4 x5 x6 = rad2X x5 x4 x3 x2 x1 x6 := by
  unfold rad2X
  rw [p21i_deltaX_sym03, p21i_rhoX_sym03]

private theorem p21i_deltaY_sym12 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y1 y2 y3 y4 y5 y6 = deltaY y2 y1 y3 y5 y4 y6 :=
  p21i_deltaX_sym12 _ _ _ _ _ _

private theorem p21i_deltaY_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y1 y2 y3 y4 y5 y6 = deltaY y1 y3 y2 y4 y6 y5 :=
  p21i_deltaX_sym23 _ _ _ _ _ _

private theorem p21i_deltaY_sym03 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y1 y2 y3 y4 y5 y6 = deltaY y5 y4 y3 y2 y1 y6 :=
  p21i_deltaX_sym03 _ _ _ _ _ _

/-- `dihY` face swap: invariance under `(2 3)(5 6)` on slots 2,3,5,6
(PA25 `hdy23`). -/
private theorem p21i_dihY_symA (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a c b d g e := by
  unfold dihY dihXf
  rw [p21i_deltaX_sym23, p21i_deltaX4_sym23]

/-- `dihY` double face reversal: invariance under `(2 6)(3 5)` on slots
2,3,5,6 (PA25 `hdy26`). -/
private theorem p21i_dihY_symB (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a g e d c b := by
  unfold dihY dihXf
  rw [p21i_deltaX_sym26, p21i_deltaX4_sym26]

/-- `dihY` composition kernel `(2 5)(3 6)`: `symB ∘ symA`. -/
private theorem p21i_dihY_symC (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a e g d b c :=
  (p21i_dihY_symB a b c d e g).trans (p21i_dihY_symA a g e d c b)

/-- merge_ineq.hl:1247 `gamma4fgcy_sym12`: the relabeling `(1 2)(4 5)` —
the volume term through the `deltaX` invariance, the solid-angle 4-sum and
the six weighted dihedral terms by slot matching (`symA`/`symB` kernels).
The sol matching below is the 12-atom pairwise reduction; every `rw`
instance maps one new-tuple atom onto its original-tuple partner and
`ring` closes the four `π` constants. -/
private theorem p21i_gamma4fgcy_sym12 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 f = gamma4fgcy y2 y1 y3 y5 y4 y6 f := by
  have hV : volY y1 y2 y3 y4 y5 y6 = volY y2 y1 y3 y5 y4 y6 := by
    unfold volY volXf
    rw [p21i_deltaX_sym12]
  have hS : solY y2 y1 y3 y5 y4 y6 + solY y2 y4 y6 y5 y1 y3 +
      solY y5 y4 y3 y2 y1 y6 + solY y5 y1 y6 y2 y4 y3 =
    solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3 := by
    unfold solY
    rw [p21i_dihY_symA y2 y1 y3 y5 y4 y6, p21i_dihY_symA y1 y3 y2 y4 y6 y5,
      p21i_dihY_symA y3 y2 y1 y6 y5 y4, p21i_dihY_symA y2 y4 y6 y5 y1 y3,
      p21i_dihY_symA y4 y6 y2 y1 y3 y5, p21i_dihY_symB y6 y2 y4 y3 y5 y1,
      p21i_dihY_symA y5 y4 y3 y2 y1 y6, p21i_dihY_symA y4 y3 y5 y1 y6 y2,
      p21i_dihY_symA y3 y5 y4 y6 y2 y1, p21i_dihY_symA y5 y1 y6 y2 y4 y3,
      p21i_dihY_symA y1 y6 y5 y4 y3 y2, p21i_dihY_symB y6 y5 y1 y3 y2 y4]
    ring
  unfold gamma4fgcy vol4f
  rw [hV, hS, p21i_dihY_symA y1 y2 y3 y4 y5 y6, p21i_dihY_symA y2 y3 y1 y5 y6 y4,
    p21i_dihY_symA y3 y1 y2 y6 y4 y5, p21i_dihY_symB y4 y3 y5 y1 y6 y2,
    p21i_dihY_symB y5 y1 y6 y2 y4 y3, p21i_dihY_symB y6 y1 y5 y3 y4 y2]
  ring

/-- merge_ineq.hl:1268 `gamma4fgcy_sym23`: the vertex relabeling `(2 3)`
— five of the six dihedral terms match through `symA`, the sixth is
fixed. -/
private theorem p21i_gamma4fgcy_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 f = gamma4fgcy y1 y3 y2 y4 y6 y5 f := by
  have hV : volY y1 y2 y3 y4 y5 y6 = volY y1 y3 y2 y4 y6 y5 := by
    unfold volY volXf
    rw [p21i_deltaX_sym23]
  have hS : solY y1 y3 y2 y4 y6 y5 + solY y1 y6 y5 y4 y3 y2 +
      solY y4 y6 y2 y1 y3 y5 + solY y4 y3 y5 y1 y6 y2 =
    solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3 := by
    unfold solY
    rw [p21i_dihY_symA y1 y3 y2 y4 y6 y5, p21i_dihY_symA y3 y2 y1 y6 y5 y4,
      p21i_dihY_symA y2 y1 y3 y5 y4 y6, p21i_dihY_symA y1 y6 y5 y4 y3 y2,
      p21i_dihY_symA y6 y5 y1 y3 y2 y4, p21i_dihY_symA y5 y1 y6 y2 y4 y3,
      p21i_dihY_symA y4 y6 y2 y1 y3 y5, p21i_dihY_symA y6 y2 y4 y3 y5 y1,
      p21i_dihY_symA y2 y4 y6 y5 y1 y3, p21i_dihY_symA y4 y3 y5 y1 y6 y2,
      p21i_dihY_symA y3 y5 y4 y6 y2 y1, p21i_dihY_symA y5 y4 y3 y2 y1 y6]
    ring
  unfold gamma4fgcy vol4f
  rw [hV, hS, p21i_dihY_symA y1 y2 y3 y4 y5 y6, p21i_dihY_symA y2 y3 y1 y5 y6 y4,
    p21i_dihY_symA y3 y1 y2 y6 y4 y5, p21i_dihY_symB y4 y3 y5 y1 y6 y2]
  ring

/-- merge_ineq.hl:1290 `gamma4fgcy_sym03`: the vertex relabeling `(1 3)`
— the `(1 5)(2 4)` slot map on the tuple. -/
private theorem p21i_gamma4fgcy_sym03 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 f = gamma4fgcy y5 y4 y3 y2 y1 y6 f := by
  have hV : volY y1 y2 y3 y4 y5 y6 = volY y5 y4 y3 y2 y1 y6 := by
    unfold volY volXf
    rw [p21i_deltaX_sym03]
  have hS : solY y5 y4 y3 y2 y1 y6 + solY y5 y1 y6 y2 y4 y3 +
      solY y2 y1 y3 y5 y4 y6 + solY y2 y4 y6 y5 y1 y3 =
    solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3 := by
    unfold solY
    rw [p21i_dihY_symA y5 y4 y3 y2 y1 y6, p21i_dihY_symA y4 y3 y5 y1 y6 y2,
      p21i_dihY_symA y3 y5 y4 y6 y2 y1, p21i_dihY_symA y5 y1 y6 y2 y4 y3,
      p21i_dihY_symA y1 y6 y5 y4 y3 y2, p21i_dihY_symA y6 y5 y1 y3 y2 y4,
      p21i_dihY_symA y2 y1 y3 y5 y4 y6, p21i_dihY_symA y1 y3 y2 y4 y6 y5,
      p21i_dihY_symA y3 y2 y1 y6 y5 y4, p21i_dihY_symA y2 y4 y6 y5 y1 y3,
      p21i_dihY_symA y4 y6 y2 y1 y3 y5, p21i_dihY_symA y6 y2 y4 y3 y5 y1]
    ring
  unfold gamma4fgcy vol4f
  rw [hV, hS, p21i_dihY_symC y1 y2 y3 y4 y5 y6, p21i_dihY_symB y3 y1 y2 y6 y4 y5,
    p21i_dihY_symC y5 y1 y6 y2 y4 y3, p21i_dihY_symA y6 y1 y5 y3 y4 y2]
  ring

end TSKAJXY034W3

/-! ## TSKAJXY034W4: the `TSKAJXY_034` final assembly (three branches)

Wave-4 deliverable (lane TSKAJXY, wave W4).  This block is the pure
first-order assembly of the `TSKAJXY_034` capstone out of the three wave
blocks: the `i = 0` arm (W1 `p21g_cell0_branch`), the `i = 3` arm (W2
`p21h_cell3_branch` fed at the `tsk_hyp_new.2.1` slot), the `i = 1` /
`i = 2` arms (excluded by the `TSKAJXY_statement_special_case` hypothesis)
and the `i ≥ 4` arm (W1 `p21g_cell4_split` normalisation + W1
`p21g_cell4_antecedents` bundle + W3 `p21i_derived4` analytic core).

The assembly runs on one explicit analytic slot `h4 : cell4_from_ineq` —
the W2/W3 explicit-premise pattern.  Its discharge face
`cell4_from_ineq_thm : tsk_bank → cell4_from_ineq` (the port of
merge_ineq.hl:1674; the recorded analytic debt of the W3 delivery, absent
from the tree at assembly time) applies to the frozen `TSKAJXY_034`
hypothesis bundle directly, since `tsk_hyp_new.2.2 : tsk_hyp` is by
definition `tsk_bank`; the flip of the `TSKAJXY_034` body is then the
one-liner recorded here for the analytic lane:

`exact TSKAJXY034W4.p21j_tskajxy034 hyp (cell4_from_ineq_thm hyp.2.2)`
-/

namespace TSKAJXY034W4

/-- Wave-4 capstone: the complete three-branch `TSKAJXY_034` assembly,
modulo the single explicit analytic slot `h4` (see the block header). -/
theorem p21j_tskajxy034 (hyp : tsk_hyp_new)
    (h4 : TSKAJXY034W3.cell4_from_ineq) : TSKAJXY_statement_special_case := by
  intro V X hs hp hm h12 hcrit
  obtain ⟨i, ul, hX, hb⟩ := hm
  by_cases hi4 : 4 ≤ i
  · -- —— the `i ≥ 4` arm: W1 normalisation + antecedent bundle, W3 core
    by_cases hn : nullSet X
    · exact TSKAJXY034W1.p21g_null_branch hn
    · obtain ⟨u0, u1, u2, u3, hul⟩ : ∃ a b c d : V3, ul = [a, b, c, d] := by
        have hlen : ul.length = 4 := hb.1
        cases ul with
        | nil => exact absurd hlen (by simp)
        | cons a t1 =>
          cases t1 with
          | nil => exact absurd hlen (by simp)
          | cons b t2 =>
            cases t2 with
            | nil => exact absurd hlen (by simp)
            | cons c t3 =>
              cases t3 with
              | nil => exact absurd hlen (by simp)
              | cons d t4 =>
                cases t4 with
                | nil => exact ⟨a, b, c, d, rfl⟩
                | cons e t5 => exact absurd hlen (by simp)
      obtain ⟨-, hgamma⟩ := TSKAJXY034W1.p21g_cell4_split V X ul u0 u1 u2 u3 i
        (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3) (dist u1 u3)
        (dist u1 u2) hs hp hb hi4 hX hn hul rfl rfl rfl rfl rfl rfl
      have Hant := TSKAJXY034W1.p21g_cell4_antecedents hs hp hb hi4 hX hn hcrit hul
      rw [hgamma]
      exact TSKAJXY034W3.p21i_derived4 (dist u0 u1) (dist u0 u2) (dist u0 u3)
        (dist u2 u3) (dist u1 u3) (dist u1 u2) h4 Hant
  · by_cases hi0 : i = 0
    · -- —— the `i = 0` arm (W1 step C)
      exact TSKAJXY034W1.p21g_cell0_branch hs hp hb hi0 hX
    · by_cases hi3 : i = 3
      · -- —— the `i = 3` arm (W2 capstone at the `tsk_hyp_new.2.1` slot)
        exact TSKAJXY034W2.p21h_cell3_branch hs hp hyp.2.1 hb hi3 hX
      · -- —— the `i = 1` / `i = 2` arms are excluded by the hypothesis
        exact absurd (⟨i, ul, hb, by omega, hX⟩ : ∃ i ul, barV V 3 ul ∧
          (i = 1 ∨ i = 2) ∧ X = mcell i V ul) h12

end TSKAJXY034W4

namespace TSKAJXY034W5

/-! ### §1: the `lmfun` branch kernels (Nonlinear_lemma.hl:753-771) -/

/-- HOL `Nonlinear_lemma.lmfun0`: past the `h0` cut the weight vanishes
(both `y/2 = h0` and `y/2 > h0` die the same way). -/
private theorem p21k_lmfun_big {y : ℝ} (h : 2 * h0 ≤ y) : lmfun (y / 2) = 0 := by
  unfold lmfun
  by_cases hy : y / 2 ≤ h0
  · rw [if_pos hy, le_antisymm hy (by linarith), sub_self, zero_div]
  · rw [if_neg hy]

/-- HOL `Nonlinear_lemma.lmfun_lfun`: below the cut `lmfun` is `lfun`. -/
private theorem p21k_lmfun_small {y : ℝ} (h : y ≤ 2 * h0) : lmfun (y / 2) = lfun (y / 2) := by
  unfold lmfun
  rw [if_pos (by linarith)]
  rfl

/-! ### §2: box arithmetic kernels -/

private theorem p21k_sq_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x * x ≤ y * y := by
  have hp : 0 ≤ (y - x) * (y + x) := mul_nonneg (by linarith) (by linarith)
  have hrw : (y - x) * (y + x) = y * y - x * x := by ring
  linarith [hrw ▸ hp]

private theorem p21k_sq_mono2 {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [pow_two, pow_two]
  exact p21k_sq_mono hx hxy

/-- `ups_x` is symmetric in all three arguments (Gram-form). -/
private theorem p21k_upsX_swap (a b c : ℝ) : upsX a b c = upsX a c b := by
  simp only [upsX]; ring

private theorem p21k_upsX_rot (a b c : ℝ) : upsX a b c = upsX c a b := by
  simp only [upsX]; ring

private theorem p21k_upsX_rot' (a b c : ℝ) : upsX a b c = upsX b c a := by
  simp only [upsX]; ring

/-- HOL `ups_x_pos24` (merge_ineq.hl:651 via `TRI_UPS_X_STRICT_POS`): on
`[2, 4)³` the Gram minor is positive (Heron factorization; each factor is
positive since every component lies in `[2, 4)`). -/
private theorem p21k_upsX_pos {a b c : ℝ} (h2 : 2 ≤ a) (h4 : a < 4) (h2' : 2 ≤ b)
    (h4' : b < 4) (h2'' : 2 ≤ c) (h4'' : c < 4) : 0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c)
      = (a + b + c) * (b + c - a) * (a + c - b) * (a + b - c) := by
    unfold upsX; ring
  rw [hfac]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    (by linarith)

private theorem p21k_sqrt8_lt_four : Real.sqrt 8 < 4 := by
  by_contra h
  push_neg at h
  have hkey := mul_le_mul h h (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg 8)
  rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8), show (4 : ℝ) * 4 = 16 from by norm_num] at hkey
  norm_num at hkey

/-! ### §3: permutation ring kernels at the shapes the bridges consume -/

private theorem p21k_deltaX_S2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x6 x1 x5 x3 x4 x2 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

private theorem p21k_deltaX_S3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x5 x3 x4 x2 x6 x1 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

private theorem p21k_deltaX_S4 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x4 x2 x6 x1 x5 x3 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

private theorem p21k_deltaX_U2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

private theorem p21k_deltaX_U3 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

private theorem p21k_deltaX_U6 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x6 x1 x5 x3 x4 x2 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

/-- The `sol_x` vertex 3-cycle: pure summand permutation (the three
`dih_x` summands are exactly the `rotate2`/`rotate3` orbit). -/
private theorem p21k_solX_c (x1 x2 x3 x4 x5 x6 : ℝ) :
    solX x1 x2 x3 x4 x5 x6 = solX x2 x3 x1 x5 x6 x4 := by
  simp only [solX]; ring

/-- `eulerA_x` ring kernel, the `(1 3)(4 6)` slot swap of the HOL discharge
(merge_ineq.hl:1438): the apex polynomial is invariant under the face
relabeling. -/
private theorem p21k_eulerAX_e13 (x1 x2 x3 x4 x5 x6 : ℝ) :
    eulerAX x1 x2 x3 x4 x5 x6 = eulerAX x3 x2 x1 x6 x5 x4 := by
  unfold eulerAX; ring

/-- `eulerA_x` ring kernel, the apex 3-cycle (`rotate2` shape). -/
private theorem p21k_eulerAX_rot2 (x1 x2 x3 x4 x5 x6 : ℝ) :
    eulerAX x1 x2 x3 x4 x5 x6 = eulerAX x2 x3 x1 x5 x6 x4 := by
  unfold eulerAX; ring

/-! ### §4: the sqrt-rescaling bridges -/

private theorem p21k_dihY_sqrt {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2)
    (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6) :
    dihY (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4) (Real.sqrt x5)
        (Real.sqrt x6) = dihXf x1 x2 x3 x4 x5 x6 := by
  unfold dihY
  rw [Real.mul_self_sqrt (le_of_lt h1), Real.mul_self_sqrt (le_of_lt h2),
    Real.mul_self_sqrt (le_of_lt h3), Real.mul_self_sqrt (le_of_lt h4),
    Real.mul_self_sqrt (le_of_lt h5), Real.mul_self_sqrt (le_of_lt h6)]

private theorem p21k_solY_sqrt {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1) (h2 : 0 < x2)
    (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6) :
    solY (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4) (Real.sqrt x5)
        (Real.sqrt x6) = solX x1 x2 x3 x4 x5 x6 := by
  unfold solY
  rw [p21k_dihY_sqrt h1 h2 h3 h4 h5 h6, p21k_dihY_sqrt h2 h3 h1 h5 h6 h4,
    p21k_dihY_sqrt h3 h1 h2 h6 h4 h5]
  unfold solX
  rfl

/-- Generic dihedral bridge (merge_ineq.hl:920
`dih_x_dih_x_div_sqrtdelta_posbranch`): on the `delta_x4 > 0` branch,
`dih_x = sqrt(delta_x) * dih_x_div_sqrtdelta_posbranch`.  Assembled from the
wave-2a kernels `mi_p21e_dih_atn` (the `atn2` half-angle form) and
`mi_p21e_dihalg` (the `matan`/`arctan` algebra). -/
private theorem p21k_dih_bridge (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) (hd4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6
      = Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * dihXDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
  rw [mi_p21e_dih_atn x1 x2 x3 x4 x5 x6 hx1 hd]
  unfold dihXDivSqrtdeltaPosbranch
  dsimp only
  exact mi_p21e_dihalg x1 (deltaX x1 x2 x3 x4 x5 x6) (deltaX4 x1 x2 x3 x4 x5 x6)
    (deltaX x1 x2 x3 x4 x5 x6) hx1 hd hd4 rfl

/-! ### §5: the external anchor (the one recorded gap of this wave) -/

/-- **The Euler solid-angle anchor** (the recorded external anchor of the
TSKAJXY discharge; NOT proved in this wave — explicit-hypothesis pattern).
Combined form of merge_ineq.hl:841 `sol_x_sol_euler_x` (Euler's closed form
for the solid angle of a tetrahedron vertex from the six edge-squared data,
backed by `Euler_main_theorem.EULER_TRIANGLE`, euler_main_theorem.hl:514)
and merge_ineq.hl:1060 `sol_x_sol_x_sqrtdelta` (the `atn2`-to-`matan`
rescaling).  The tree's only coverage is the wave-2a
`(u^2, v^2, 2, 2, 2, w^2)`-pinned specialization `mi_p21e_euler` +
`mi_p21e_sol_bridge` (the 3-cell slice); the six-argument form is absent
from the module closure, so it enters here as an explicit hypothesis and is
threaded through `p21k_gamma4fgcy_div_sqrtdelta` and everything above it. -/
def p21k_euler_anchor : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    0 < x1 → 0 < upsX x1 x2 x6 → 0 < upsX x2 x3 x4 → 0 < upsX x1 x3 x5 →
    0 < eulerAX x1 x2 x3 x4 x5 x6 → 0 < deltaX x1 x2 x3 x4 x5 x6 →
    solX x1 x2 x3 x4 x5 x6 =
      Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) * solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6

/-- The HOL-faithful `TSKAJXY-GXSABWC DIV` leaf (ineq.hl:359): the bracket
`1/12 - ((2*mm1/pi)*sols - (8*mm2/pi)*ldihs)` keeps the ldih block **inside**
the inner parenthesis, i.e. distributed it is `1/12 - (2*mm1/pi)*sols +
(8*mm2/pi)*ldihs`.  RECORDED STATEMENT DEFECT (SF channel, this wave): the
in-tree `bank_TSKAJXYGXSA` (PA21:267) transcribed the leaf with the inner
parenthesis dropped (`1/12 - (2*mm1/pi)*sols - (8*mm2/pi)*ldihs`), flipping
the sign of the ldih block against the HOL original — corroborated by the
3-cell precedent `mi_gamma3fXDivSqrtdelta_unfold` (PA21, same bracket shape,
ldih block added).  Statements are frozen, so the corrected leaf enters this
wave as the explicit premise `p21k_glsa_correct` next to the Euler anchor;
`bank_TSKAJXYGXSA` itself is untouched. -/
def p21k_glsa_correct : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    (2.8 : ℝ) ^ 2 ≤ x1 → x1 ≤ 8 → 4 ≤ x2 → x2 ≤ 2.01 ^ 2 → 4 ≤ x3 → x3 ≤ 2.01 ^ 2 →
    (2.8 : ℝ) ^ 2 ≤ x4 → x4 ≤ 8 → 4 ≤ x5 → x5 ≤ 2.01 ^ 2 → 4 ≤ x6 → x6 ≤ 2.01 ^ 2 →
    1 / 12 - (2 * mm1 / Real.pi) *
        (solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler345XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler156XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler246XDivSqrtdelta x1 x2 x3 x4 x5 x6) +
      (8 * mm2 / Real.pi) *
        (ldih2XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih3XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih5XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih6XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6) ≥ 0 ∨
      deltaX x1 x2 x3 x4 x5 x6 < 0

/-! ### §6: `gamma4fgcy_div_sqrtdelta` (merge_ineq.hl:1160-1233) -/

/-- HOL `gamma4fgcy_div_sqrtdelta`: on the narrow-type box (with the two
`2*h0` slots pushed up and the four small slots pulled under `2*h0`), the
4-cell compensation unpacks as `sqrt(delta_x)` times the GXSA kernel —
the four solid-angle terms via the Euler anchor (after `sol_x` 3-cycle
pre-rewrites landing on the `identity`/`rotate6`/`rotate5`/`rotate4`
shapes) and the four surviving dihedral terms via the generic dihedral
bridge (slots `1`/`4` die by `lmfun0`). -/
private theorem p21k_gamma4fgcy_div_sqrtdelta (hE : p21k_euler_anchor)
    (x1 x2 x3 x4 x5 x6 : ℝ) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3)
    (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6)
    (hb1 : 2 * h0 ≤ Real.sqrt x1) (hb4 : 2 * h0 ≤ Real.sqrt x4)
    (hb2 : Real.sqrt x2 ≤ 2 * h0) (hb3 : Real.sqrt x3 ≤ 2 * h0)
    (hb5 : Real.sqrt x5 ≤ 2 * h0) (hb6 : Real.sqrt x6 ≤ 2 * h0)
    (hu1 : 0 < upsX x1 x2 x6) (hu2 : 0 < upsX x2 x3 x4)
    (hu3 : 0 < upsX x1 x3 x5) (hu4 : 0 < upsX x4 x5 x6)
    (he1 : 0 < eulerAX x1 x2 x3 x4 x5 x6) (he2 : 0 < eulerAX x4 x2 x6 x1 x5 x3)
    (he3 : 0 < eulerAX x5 x3 x4 x2 x6 x1) (he4 : 0 < eulerAX x6 x1 x5 x3 x4 x2)
    (hw1 : 0 < deltaX4 x5 x3 x4 x2 x6 x1) (hw2 : 0 < deltaX4 x3 x2 x1 x6 x5 x4)
    (hw3 : 0 < deltaX4 x2 x3 x1 x5 x6 x4) (hw4 : 0 < deltaX4 x6 x5 x1 x3 x2 x4)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    gamma4fgcy (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3) (Real.sqrt x4)
        (Real.sqrt x5) (Real.sqrt x6) lmfun
      = Real.sqrt (deltaX x1 x2 x3 x4 x5 x6) *
          (1 / 12 - (2 * mm1 / Real.pi) *
              (solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6 +
                solEuler345XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
                solEuler156XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
                solEuler246XDivSqrtdelta x1 x2 x3 x4 x5 x6) +
            (8 * mm2 / Real.pi) *
              (ldih2XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
                ldih3XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
                ldih5XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
                ldih6XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6)) := by
  -- the four `deltaX`-at-permutation facts for the dihedral bridge
  have hdU2 : 0 < deltaX x2 x3 x1 x5 x6 x4 := by rw [p21k_deltaX_U2]; exact hd
  have hdU3 : 0 < deltaX x3 x1 x2 x6 x4 x5 := by rw [p21k_deltaX_U3]; exact hd
  have hdU6 : 0 < deltaX x6 x1 x5 x3 x4 x2 := by rw [p21k_deltaX_U6]; exact hd
  -- the `delta_x4` facts at the bridge shapes, via the W3 ring kernels
  have hwU3 : 0 < deltaX4 x3 x1 x2 x6 x4 x5 := by
    rw [← TSKAJXY034W3.p21i_deltaX4_sym23 x3 x2 x1 x6 x5 x4]; exact hw2
  have hwU6 : 0 < deltaX4 x6 x1 x5 x3 x4 x2 := by
    rw [← TSKAJXY034W3.p21i_deltaX4_sym23 x6 x5 x1 x3 x2 x4]; exact hw4
  -- anchor side-conditions at the three rotated shapes
  have huS2a : 0 < upsX x6 x1 x2 := by rw [← p21k_upsX_rot x1 x2 x6]; exact hu1
  have huS2b : 0 < upsX x1 x5 x3 := by rw [← p21k_upsX_swap x1 x3 x5]; exact hu3
  have huS2c : 0 < upsX x6 x5 x4 := by
    rw [← p21k_upsX_rot' x4 x6 x5, ← p21k_upsX_swap x4 x5 x6]; exact hu4
  have huS3a : 0 < upsX x5 x3 x1 := by
    rw [← p21k_upsX_swap x5 x1 x3, ← p21k_upsX_rot x1 x3 x5]; exact hu3
  have huS3b : 0 < upsX x3 x4 x2 := by rw [← p21k_upsX_rot' x2 x3 x4]; exact hu2
  have huS3c : 0 < upsX x5 x4 x6 := by
    rw [← p21k_upsX_swap x5 x6 x4, ← p21k_upsX_rot' x4 x5 x6]; exact hu4
  have huS4a : 0 < upsX x4 x2 x3 := by rw [← p21k_upsX_rot x2 x3 x4]; exact hu2
  have huS4b : 0 < upsX x2 x6 x1 := by rw [← p21k_upsX_rot' x1 x2 x6]; exact hu1
  have huS4c : 0 < upsX x4 x6 x5 := by rw [← p21k_upsX_swap x4 x5 x6]; exact hu4
  have hdS2 : 0 < deltaX x6 x1 x5 x3 x4 x2 := by rw [p21k_deltaX_S2]; exact hd
  have hdS3 : 0 < deltaX x5 x3 x4 x2 x6 x1 := by rw [p21k_deltaX_S3]; exact hd
  have hdS4 : 0 < deltaX x4 x2 x6 x1 x5 x3 := by rw [p21k_deltaX_S4]; exact hd
  unfold gamma4fgcy volY vol4f
  simp only [volXf]
  rw [Real.mul_self_sqrt (le_of_lt h1), Real.mul_self_sqrt (le_of_lt h2),
    Real.mul_self_sqrt (le_of_lt h3), Real.mul_self_sqrt (le_of_lt h4),
    Real.mul_self_sqrt (le_of_lt h5), Real.mul_self_sqrt (le_of_lt h6)]
  rw [p21k_solY_sqrt h1 h2 h3 h4 h5 h6, p21k_solY_sqrt h1 h5 h6 h4 h2 h3,
    p21k_solY_sqrt h4 h5 h3 h1 h2 h6, p21k_solY_sqrt h4 h2 h6 h1 h5 h3]
  -- slot 5: the vol4f face order `(x5,x1,x6,x2,x4,x3)` meets the GXSA
  -- `rotate5` shape through the W3 `dihY_symB` face swap
  rw [TSKAJXY034W3.p21i_dihY_symB (Real.sqrt x5) (Real.sqrt x1) (Real.sqrt x6)
    (Real.sqrt x2) (Real.sqrt x4) (Real.sqrt x3)]
  rw [p21k_dihY_sqrt h1 h2 h3 h4 h5 h6, p21k_dihY_sqrt h2 h3 h1 h5 h6 h4,
    p21k_dihY_sqrt h3 h1 h2 h6 h4 h5, p21k_dihY_sqrt h4 h3 h5 h1 h6 h2,
    p21k_dihY_sqrt h5 h3 h4 h2 h6 h1, p21k_dihY_sqrt h6 h1 h5 h3 h4 h2]
  rw [(p21k_lmfun_big (y := Real.sqrt x1) hb1), (p21k_lmfun_big (y := Real.sqrt x4) hb4),
    (p21k_lmfun_small (y := Real.sqrt x2) hb2), (p21k_lmfun_small (y := Real.sqrt x3) hb3),
    (p21k_lmfun_small (y := Real.sqrt x5) hb5), (p21k_lmfun_small (y := Real.sqrt x6) hb6)]
  simp only [zero_mul, zero_add, add_zero]
  -- the four solid-angle terms through the anchor
  rw [hE x1 x2 x3 x4 x5 x6 h1 hu1 hu2 hu3 he1 hd]
  rw [p21k_solX_c x1 x5 x6 x4 x2 x3, p21k_solX_c x5 x6 x1 x2 x3 x4,
    hE x6 x1 x5 x3 x4 x2 h6 huS2a huS2b huS2c he4 hdS2]
  rw [p21k_solX_c x4 x5 x3 x1 x2 x6,
    hE x5 x3 x4 x2 x6 x1 h5 huS3a huS3b huS3c he3 hdS3]
  rw [hE x4 x2 x6 x1 x5 x3 h4 huS4a huS4b huS4c he2 hdS4]
  -- the four surviving dihedral terms through the generic bridge
  rw [p21k_dih_bridge x2 x3 x1 x5 x6 x4 h2 hdU2 hw3,
    p21k_dih_bridge x3 x1 x2 x6 x4 x5 h3 hdU3 hwU3,
    p21k_dih_bridge x5 x3 x4 x2 x6 x1 h5 hdS3 hw1,
    p21k_dih_bridge x6 x1 x5 x3 x4 x2 h6 hdU6 hwU6]
  simp only [solEuler345XDivSqrtdelta, rotate5, solEuler156XDivSqrtdelta, rotate6,
    solEuler246XDivSqrtdelta, rotate4, ldih2XDivSqrtdeltaPosbranch, rotate2,
    ldih3XDivSqrtdeltaPosbranch, rotate3, ldih5XDivSqrtdeltaPosbranch, rotate5,
    ldih6XDivSqrtdeltaPosbranch, rotate6, ldihXDivSqrtdeltaPosbranch]
  -- normalize the six bridge sqrt-arguments to the identity shape (the
  -- `S2` instance also covers `U6`, whose LHS is the same concrete term)
  rw [p21k_deltaX_S2 x1 x2 x3 x4 x5 x6, p21k_deltaX_S3 x1 x2 x3 x4 x5 x6,
    p21k_deltaX_S4 x1 x2 x3 x4 x5 x6, p21k_deltaX_U2 x1 x2 x3 x4 x5 x6,
    p21k_deltaX_U3 x1 x2 x3 x4 x5 x6]
  ring

/-! ### §7: `tsk_lemma1` (merge_ineq.hl:1383-1457) -/

/-- HOL `tsk_lemma1`: the narrow-box face
`[2.8,√8]×[2,2.01]²×[2.8,√8]×[2,2.01]²` of the 4-cell compensation, from
the bank entries `TSKAJXY-GXSABWC DIV` (at the identity shape, with its
`delta_x < 0` disjunct killed by the antecedent), `TSKAJXY-delta_x4` and
`TSKAJXY-eulerA` (at the four box-matching permutations) plus the
`ups_x_pos24` kernel — through `p21k_gamma4fgcy_div_sqrtdelta`. -/
private theorem p21k_tsk_lemma1 (hE : p21k_euler_anchor) (hg : p21k_glsa_correct)
    (bank : tsk_bank) (y1 y2 y3 y4 y5 y6 : ℝ) (ha1 : (2.8 : ℝ) ≤ y1) (ha1' : y1 ≤ Real.sqrt 8)
    (hb1 : 2 ≤ y2) (hb1' : y2 ≤ 2.01) (hc1 : 2 ≤ y3) (hc1' : y3 ≤ 2.01)
    (hd1 : (2.8 : ℝ) ≤ y4) (hd1' : y4 ≤ Real.sqrt 8)
    (he1 : 2 ≤ y5) (he1' : y5 ≤ 2.01) (hf1 : 2 ≤ y6) (hf1' : y6 ≤ 2.01)
    (hdel : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  obtain ⟨-, -, -, -, -, -, -, -, hdx4, heul⟩ := bank
  have hp1 : 0 < y1 := by linarith
  have hp2 : 0 < y2 := by linarith
  have hp3 : 0 < y3 := by linarith
  have hp4 : 0 < y4 := by linarith
  have hp5 : 0 < y5 := by linarith
  have hp6 : 0 < y6 := by linarith
  have q1 : (2.8 : ℝ) ^ 2 ≤ y1 * y1 := by
    have h := p21k_sq_mono2 (x := 2.8) (by norm_num) ha1
    rwa [show y1 ^ 2 = y1 * y1 from by ring] at h
  have q1' : y1 * y1 ≤ 8 := by
    have h := p21k_sq_mono2 hp1.le ha1'
    rwa [show y1 ^ 2 = y1 * y1 from by ring, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at h
  have q2 : (4 : ℝ) ≤ y2 * y2 := by
    have h := p21k_sq_mono2 (x := 2) (by norm_num) hb1
    rwa [show y2 ^ 2 = y2 * y2 from by ring, show (2 : ℝ) ^ 2 = 4 from by norm_num] at h
  have q2' : y2 * y2 ≤ 2.01 ^ 2 := by
    have h := p21k_sq_mono2 hp2.le hb1'
    rwa [show y2 ^ 2 = y2 * y2 from by ring] at h
  have q3 : (4 : ℝ) ≤ y3 * y3 := by
    have h := p21k_sq_mono2 (x := 2) (by norm_num) hc1
    rwa [show y3 ^ 2 = y3 * y3 from by ring, show (2 : ℝ) ^ 2 = 4 from by norm_num] at h
  have q3' : y3 * y3 ≤ 2.01 ^ 2 := by
    have h := p21k_sq_mono2 hp3.le hc1'
    rwa [show y3 ^ 2 = y3 * y3 from by ring] at h
  have q4 : (2.8 : ℝ) ^ 2 ≤ y4 * y4 := by
    have h := p21k_sq_mono2 (x := 2.8) (by norm_num) hd1
    rwa [show y4 ^ 2 = y4 * y4 from by ring] at h
  have q4' : y4 * y4 ≤ 8 := by
    have h := p21k_sq_mono2 hp4.le hd1'
    rwa [show y4 ^ 2 = y4 * y4 from by ring, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at h
  have q5 : (4 : ℝ) ≤ y5 * y5 := by
    have h := p21k_sq_mono2 (x := 2) (by norm_num) he1
    rwa [show y5 ^ 2 = y5 * y5 from by ring, show (2 : ℝ) ^ 2 = 4 from by norm_num] at h
  have q5' : y5 * y5 ≤ 2.01 ^ 2 := by
    have h := p21k_sq_mono2 hp5.le he1'
    rwa [show y5 ^ 2 = y5 * y5 from by ring] at h
  have q6 : (4 : ℝ) ≤ y6 * y6 := by
    have h := p21k_sq_mono2 (x := 2) (by norm_num) hf1
    rwa [show y6 ^ 2 = y6 * y6 from by ring, show (2 : ℝ) ^ 2 = 4 from by norm_num] at h
  have q6' : y6 * y6 ≤ 2.01 ^ 2 := by
    have h := p21k_sq_mono2 hp6.le hf1'
    rwa [show y6 ^ 2 = y6 * y6 from by ring] at h
  have sq1 : Real.sqrt (y1 * y1) = y1 := by
    rw [show y1 * y1 = y1 ^ 2 by ring]; exact Real.sqrt_sq hp1.le
  have sq2 : Real.sqrt (y2 * y2) = y2 := by
    rw [show y2 * y2 = y2 ^ 2 by ring]; exact Real.sqrt_sq hp2.le
  have sq3 : Real.sqrt (y3 * y3) = y3 := by
    rw [show y3 * y3 = y3 ^ 2 by ring]; exact Real.sqrt_sq hp3.le
  have sq4 : Real.sqrt (y4 * y4) = y4 := by
    rw [show y4 * y4 = y4 ^ 2 by ring]; exact Real.sqrt_sq hp4.le
  have sq5 : Real.sqrt (y5 * y5) = y5 := by
    rw [show y5 * y5 = y5 ^ 2 by ring]; exact Real.sqrt_sq hp5.le
  have sq6 : Real.sqrt (y6 * y6) = y6 := by
    rw [show y6 * y6 = y6 ^ 2 by ring]; exact Real.sqrt_sq hp6.le
  have h2h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  have t1 : 2 * h0 ≤ Real.sqrt (y1 * y1) := by rw [sq1]; linarith
  have t4 : 2 * h0 ≤ Real.sqrt (y4 * y4) := by rw [sq4]; linarith
  have t2 : Real.sqrt (y2 * y2) ≤ 2 * h0 := by rw [sq2]; linarith
  have t3 : Real.sqrt (y3 * y3) ≤ 2 * h0 := by rw [sq3]; linarith
  have t5 : Real.sqrt (y5 * y5) ≤ 2 * h0 := by rw [sq5]; linarith
  have t6 : Real.sqrt (y6 * y6) ≤ 2 * h0 := by rw [sq6]; linarith
  have u1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    p21k_upsX_pos (by linarith) (by linarith [p21k_sqrt8_lt_four, hb1'])
      hb1 (by linarith) hf1 (by linarith)
  have u2 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4) :=
    p21k_upsX_pos hb1 (by linarith) hc1 (by linarith)
      (by linarith) (by linarith [p21k_sqrt8_lt_four, hd1'])
  have u3 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
    p21k_upsX_pos (by linarith) (by linarith [p21k_sqrt8_lt_four, hb1'])
      hc1 (by linarith) he1 (by linarith)
  have u4 : 0 < upsX (y4 * y4) (y5 * y5) (y6 * y6) :=
    p21k_upsX_pos (by linarith) (by linarith [p21k_sqrt8_lt_four, hd1'])
      he1 (by linarith) hf1 (by linarith)
  have e1 : 0 < eulerAX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    heul (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      q1 q1' q2 q2' q3 q3' q4 q4' q5 q5' q6 q6'
  have e2 : 0 < eulerAX (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) :=
    heul (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3)
      q4 q4' q2 q2' q6 q6' q1 q1' q5 q5' q3 q3'
  have e3 : 0 < eulerAX (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) := by
    rw [p21k_eulerAX_e13]
    exact heul (y4 * y4) (y3 * y3) (y5 * y5) (y1 * y1) (y6 * y6) (y2 * y2)
      q4 q4' q3 q3' q5 q5' q1 q1' q6 q6' q2 q2'
  have e4 : 0 < eulerAX (y6 * y6) (y1 * y1) (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) := by
    rw [p21k_eulerAX_rot2]
    exact heul (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) (y2 * y2) (y3 * y3)
      q1 q1' q5 q5' q6 q6' q4 q4' q2 q2' q3 q3'
  have w1 : 0 < deltaX4 (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1) :=
    hdx4 (y5 * y5) (y3 * y3) (y4 * y4) (y2 * y2) (y6 * y6) (y1 * y1)
      q5 q5' q3 q3' q4 q4' q2 q2' q6 q6' q1 q1'
  have w2 : 0 < deltaX4 (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) :=
    hdx4 (y3 * y3) (y2 * y2) (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4)
      q3 q3' q2 q2' q1 q1' q6 q6' q5 q5' q4 q4'
  have w3 : 0 < deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) :=
    hdx4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4)
      q2 q2' q3 q3' q1 q1' q5 q5' q6 q6' q4 q4'
  have w4 : 0 < deltaX4 (y6 * y6) (y5 * y5) (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) :=
    hdx4 (y6 * y6) (y5 * y5) (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4)
      q6 q6' q5 q5' q1 q1' q3 q3' q2 q2' q4 q4'
  have dd : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
    hdel
  obtain hgx | hgx := hg (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    q1 q1' q2 q2' q3 q3' q4 q4' q5 q5' q6 q6'
  · have step := p21k_gamma4fgcy_div_sqrtdelta hE (y1 * y1) (y2 * y2) (y3 * y3)
      (y4 * y4) (y5 * y5) (y6 * y6) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) t1 t4 t2 t3 t5 t6
      u1 u2 u3 u4 e1 e2 e3 e4 w1 w2 w3 w4 dd
    rw [sq1, sq2, sq3, sq4, sq5, sq6] at step
    rw [step]
    exact mul_nonneg (Real.sqrt_nonneg _) hgx
  · exact absurd hgx (not_lt.mpr dd.le)


/-! ### §8: the package `P` and its invariance Iffs -/

/-- The per-tuple face of `TSKAJXY034W3.cell4_from_ineq` (the HOL
`TSKAJXY-DERIVED` package, Ineq.hl:94 — boxes, critical-edge exclusions,
`delta_y` / `rad2` conditions, compensation nonnegativity). -/
private def p21k_P (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  2 ≤ y1 → y1 ≤ Real.sqrt 8 → 2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 → 2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    ¬ criticalEdgeY y1 → ¬ criticalEdgeY y2 → ¬ criticalEdgeY y3 →
    ¬ criticalEdgeY y4 → ¬ criticalEdgeY y5 → ¬ criticalEdgeY y6 →
    0 < deltaY y1 y2 y3 y4 y5 y6 →
    rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2 →
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun

/-- The relabeling `(1 2)(4 5)` invariance of the package (boxes and
critical-edge conjuncts permute slotwise; `deltaY`/`rad2X`/`gamma4fgcy`
through the W3 symmetry kit). -/
private theorem p21k_P_sym12 (y1 y2 y3 y4 y5 y6 : ℝ) :
    p21k_P y1 y2 y3 y4 y5 y6 ↔ p21k_P y2 y1 y3 y5 y4 y6 := by
  constructor
  · intro H b2 b2' b1 b1' b3 b3' b5 b5' b4 b4' b6 b6' j2 j1 j3 j5 j4 j6 hdel hrad
    have hdel' : 0 < deltaY y1 y2 y3 y4 y5 y6 := by
      rw [← TSKAJXY034W3.p21i_deltaY_sym12 y2 y1 y3 y5 y4 y6]; exact hdel
    have hrad' : rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2 := by
      rw [← TSKAJXY034W3.p21i_rad2X_sym12 (y2 ^ 2) (y1 ^ 2) (y3 ^ 2) (y5 ^ 2) (y4 ^ 2)
        (y6 ^ 2)]
      exact hrad
    rw [TSKAJXY034W3.p21i_gamma4fgcy_sym12 y2 y1 y3 y5 y4 y6]
    exact H b1 b1' b2 b2' b3 b3' b4 b4' b5 b5' b6 b6' j1 j2 j3 j4 j5 j6 hdel' hrad'
  · intro H o1 o1' o2 o2' o3 o3' o4 o4' o5 o5' o6 o6' k1 k2 k3 k4 k5 k6 hdel hrad
    have hdel' : 0 < deltaY y2 y1 y3 y5 y4 y6 := by
      rw [TSKAJXY034W3.p21i_deltaY_sym12]; exact hdel
    have hrad' : rad2X (y2 ^ 2) (y1 ^ 2) (y3 ^ 2) (y5 ^ 2) (y4 ^ 2) (y6 ^ 2) < 2 := by
      rw [TSKAJXY034W3.p21i_rad2X_sym12]; exact hrad
    rw [TSKAJXY034W3.p21i_gamma4fgcy_sym12]
    exact H o2 o2' o1 o1' o3 o3' o5 o5' o4 o4' o6 o6' k2 k1 k3 k5 k4 k6 hdel' hrad'

/-- The relabeling `(2 3)(5 6)` invariance. -/
private theorem p21k_P_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    p21k_P y1 y2 y3 y4 y5 y6 ↔ p21k_P y1 y3 y2 y4 y6 y5 := by
  constructor
  · intro H b1 b1' b3 b3' b2 b2' b4 b4' b6 b6' b5 b5' j1 j3 j2 j4 j6 j5 hdel hrad
    have hdel' : 0 < deltaY y1 y2 y3 y4 y5 y6 := by
      rw [← TSKAJXY034W3.p21i_deltaY_sym23 y1 y3 y2 y4 y6 y5]; exact hdel
    have hrad' : rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2 := by
      rw [← TSKAJXY034W3.p21i_rad2X_sym23 (y1 ^ 2) (y3 ^ 2) (y2 ^ 2) (y4 ^ 2) (y6 ^ 2)
        (y5 ^ 2)]
      exact hrad
    rw [TSKAJXY034W3.p21i_gamma4fgcy_sym23 y1 y3 y2 y4 y6 y5]
    exact H b1 b1' b2 b2' b3 b3' b4 b4' b5 b5' b6 b6' j1 j2 j3 j4 j5 j6 hdel' hrad'
  · intro H o1 o1' o2 o2' o3 o3' o4 o4' o5 o5' o6 o6' k1 k2 k3 k4 k5 k6 hdel hrad
    have hdel' : 0 < deltaY y1 y3 y2 y4 y6 y5 := by
      rw [TSKAJXY034W3.p21i_deltaY_sym23]; exact hdel
    have hrad' : rad2X (y1 ^ 2) (y3 ^ 2) (y2 ^ 2) (y4 ^ 2) (y6 ^ 2) (y5 ^ 2) < 2 := by
      rw [TSKAJXY034W3.p21i_rad2X_sym23]; exact hrad
    rw [TSKAJXY034W3.p21i_gamma4fgcy_sym23]
    exact H o1 o1' o3 o3' o2 o2' o4 o4' o6 o6' o5 o5' k1 k3 k2 k4 k6 k5 hdel' hrad'

/-- The relabeling `(1 5)(2 4)` invariance. -/
private theorem p21k_P_sym03 (y1 y2 y3 y4 y5 y6 : ℝ) :
    p21k_P y1 y2 y3 y4 y5 y6 ↔ p21k_P y5 y4 y3 y2 y1 y6 := by
  constructor
  · intro H b5 b5' b4 b4' b3 b3' b2 b2' b1 b1' b6 b6' j5 j4 j3 j2 j1 j6 hdel hrad
    have hdel' : 0 < deltaY y1 y2 y3 y4 y5 y6 := by
      rw [← TSKAJXY034W3.p21i_deltaY_sym03 y5 y4 y3 y2 y1 y6]; exact hdel
    have hrad' : rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2 := by
      rw [← TSKAJXY034W3.p21i_rad2X_sym03 (y5 ^ 2) (y4 ^ 2) (y3 ^ 2) (y2 ^ 2) (y1 ^ 2)
        (y6 ^ 2)]
      exact hrad
    rw [TSKAJXY034W3.p21i_gamma4fgcy_sym03 y5 y4 y3 y2 y1 y6]
    exact H b1 b1' b2 b2' b3 b3' b4 b4' b5 b5' b6 b6' j1 j2 j3 j4 j5 j6 hdel' hrad'
  · intro H o1 o1' o2 o2' o3 o3' o4 o4' o5 o5' o6 o6' k1 k2 k3 k4 k5 k6 hdel hrad
    have hdel' : 0 < deltaY y5 y4 y3 y2 y1 y6 := by
      rw [TSKAJXY034W3.p21i_deltaY_sym03]; exact hdel
    have hrad' : rad2X (y5 ^ 2) (y4 ^ 2) (y3 ^ 2) (y2 ^ 2) (y1 ^ 2) (y6 ^ 2) < 2 := by
      rw [TSKAJXY034W3.p21i_rad2X_sym03]; exact hrad
    rw [TSKAJXY034W3.p21i_gamma4fgcy_sym03]
    exact H o5 o5' o4 o4' o3 o3' o2 o2' o1 o1' o6 o6' k5 k4 k3 k2 k1 k6 hdel' hrad'

/-- The slot-`{2,3,5,6}` reversal `(2 6)(3 5)` (fixing the apex pair
`{y1, y4}`), derived from the three relabelings by the group word
sym12 sym23 sym03 sym23 sym12 (the `REAL_WLOG_SIMPLEX_SYM` step). -/
private theorem p21k_P_rev (y1 y2 y3 y4 y5 y6 : ℝ) :
    p21k_P y1 y2 y3 y4 y5 y6 ↔ p21k_P y1 y6 y5 y4 y3 y2 := by
  have hdy : deltaY y1 y2 y3 y4 y5 y6 = deltaY y1 y6 y5 y4 y3 y2 :=
    TSKAJXY034W3.p21i_deltaX_sym26 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
      (y6 * y6)
  have hradr : rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2)
      = rad2X (y1 ^ 2) (y6 ^ 2) (y5 ^ 2) (y4 ^ 2) (y3 ^ 2) (y2 ^ 2) := by
    rw [TSKAJXY034W3.p21i_rad2X_sym12 (y1 ^ 2) (y6 ^ 2) (y5 ^ 2) (y4 ^ 2) (y3 ^ 2) (y2 ^ 2),
      TSKAJXY034W3.p21i_rad2X_sym23 (y6 ^ 2) (y1 ^ 2) (y5 ^ 2) (y3 ^ 2) (y4 ^ 2) (y2 ^ 2),
      TSKAJXY034W3.p21i_rad2X_sym03 (y6 ^ 2) (y5 ^ 2) (y1 ^ 2) (y3 ^ 2) (y2 ^ 2) (y4 ^ 2),
      TSKAJXY034W3.p21i_rad2X_sym23 (y2 ^ 2) (y3 ^ 2) (y1 ^ 2) (y5 ^ 2) (y6 ^ 2) (y4 ^ 2),
      TSKAJXY034W3.p21i_rad2X_sym12 (y2 ^ 2) (y1 ^ 2) (y3 ^ 2) (y5 ^ 2) (y4 ^ 2) (y6 ^ 2)]
  have hgamr : gamma4fgcy y1 y6 y5 y4 y3 y2 lmfun = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
    rw [TSKAJXY034W3.p21i_gamma4fgcy_sym12 y1 y6 y5 y4 y3 y2,
      TSKAJXY034W3.p21i_gamma4fgcy_sym23 y6 y1 y5 y3 y4 y2,
      TSKAJXY034W3.p21i_gamma4fgcy_sym03 y6 y5 y1 y3 y2 y4,
      TSKAJXY034W3.p21i_gamma4fgcy_sym23 y2 y3 y1 y5 y6 y4,
      TSKAJXY034W3.p21i_gamma4fgcy_sym12 y2 y1 y3 y5 y4 y6]
  constructor
  · intro H b1 b1' b6 b6' b5 b5' b4 b4' b3 b3' b2 b2' j1 j6 j5 j4 j3 j2 hdel hrad
    have hdel' : 0 < deltaY y1 y2 y3 y4 y5 y6 := by rw [hdy]; exact hdel
    have hrad' : rad2X (y1 ^ 2) (y2 ^ 2) (y3 ^ 2) (y4 ^ 2) (y5 ^ 2) (y6 ^ 2) < 2 := by
      rw [hradr]; exact hrad
    rw [hgamr]
    exact H b1 b1' b2 b2' b3 b3' b4 b4' b5 b5' b6 b6' j1 j2 j3 j4 j5 j6 hdel' hrad'
  · intro H o1 o1' o2 o2' o3 o3' o4 o4' o5 o5' o6 o6' k1 k2 k3 k4 k5 k6 hdel hrad
    have hdel2 : 0 < deltaY y1 y6 y5 y4 y3 y2 := by rw [← hdy]; exact hdel
    have hrad2 : rad2X (y1 ^ 2) (y6 ^ 2) (y5 ^ 2) (y4 ^ 2) (y3 ^ 2) (y2 ^ 2) < 2 := by
      rw [← hradr]; exact hrad
    rw [← hgamr]
    exact H o1 o1' o6 o6' o5 o5' o4 o4' o3 o3' o2 o2' k1 k6 k5 k4 k3 k2 hdel2 hrad2

/-! ### §9: the six-argument WLOG (merge_ineq.hl:1468-1553) -/

/-- HOL `REAL_WLOG_SIMPLEX`: from the three relabeling invariances plus the
slot-`{2,3,5,6}` reversal it suffices to prove `P` on the ordered cone
`y3, y5, y6 ≤ y2` and `y2, y3, y4, y5, y6 ≤ y1` — the two-stage max
argument (`REAL_WLOG_SIMPLEX_LEMMA`/`LEMMA2`): the slot-1 stage moves the
global maximum into slot 1, the slot-2 stage the maximum of
`{y2, y3, y5, y6}` into slot 2. -/
private theorem p21k_wlog {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h1 : ∀ a b c d e g : ℝ, P a b c d e g ↔ P b a c e d g)
    (h2 : ∀ a b c d e g : ℝ, P a b c d e g ↔ P a c b d g e)
    (h3 : ∀ a b c d e g : ℝ, P a b c d e g ↔ P e d c b a g)
    (h4 : ∀ a b c d e g : ℝ, P a b c d e g ↔ P a g e d c b)
    (hord : ∀ a b c d e g : ℝ, c ≤ b → e ≤ b → g ≤ b →
      b ≤ a → c ≤ a → d ≤ a → e ≤ a → g ≤ a → P a b c d e g)
    (y1 y2 y3 y4 y5 y6 : ℝ) : P y1 y2 y3 y4 y5 y6 := by
  have key2 : (∀ a b c d e g : ℝ, c ≤ b → e ≤ b → g ≤ b →
      b ≤ a → c ≤ a → d ≤ a → e ≤ a → g ≤ a → P a b c d e g) →
      ∀ a b c d e g : ℝ, b ≤ a → c ≤ a → d ≤ a → e ≤ a → g ≤ a → P a b c d e g := by
    intro hmax a b c d e g hba hca hda hea hga
    rcases le_total c b with hcb | hbc
    · rcases le_total e b with heb | hbe
      · rcases le_total g b with hgb | hbg
        · exact hmax a b c d e g hcb heb hgb hba hca hda hea hga
        · rw [h4]
          exact hmax a g e d c b (le_trans heb hbg) (le_trans hcb hbg) hbg hga hea hda
            hca hba
      · rcases le_total g e with hge | heg
        · rw [h4, h2]
          exact hmax a e g d b c hge hbe (le_trans hcb hbe) hea hga hda hba hca
        · rw [h4]
          exact hmax a g e d c b heg (le_trans (le_trans hcb hbe) heg)
            (le_trans hbe heg) hga hea hda hca hba
    · rcases le_total e c with hec | hce
      · rcases le_total g c with hgc | hcg
        · rw [h2]
          exact hmax a c b d g e hbc hgc hec hca hba hda hga hea
        · rw [h4]
          exact hmax a g e d c b (le_trans hec hcg) hcg (le_trans hbc hcg) hga hea hda
            hca hba
      · rcases le_total g e with hge | heg
        · rw [h4, h2]
          exact hmax a e g d b c hge (le_trans hbc hce) hce hea hga hda hba hca
        · rw [h4]
          exact hmax a g e d c b heg (le_trans hce heg) (le_trans (le_trans hbc hce) heg)
            hga hea hda hca hba
  have key1 : (∀ a b c d e g : ℝ, b ≤ a → c ≤ a → d ≤ a → e ≤ a → g ≤ a → P a b c d e g) →
      ∀ a b c d e g : ℝ, P a b c d e g := by
    intro hmax a b c d e g
    obtain ⟨m, hm, hle⟩ : ∃ m : ℝ, m ∈ ({a, b, c, d, e, g} : Finset ℝ) ∧
        ∀ x ∈ ({a, b, c, d, e, g} : Finset ℝ), x ≤ m := by
      refine ⟨Finset.max' _ (by simp), Finset.max'_mem _ (by simp), fun x hx => ?_⟩
      exact Finset.le_max' _ x hx
    rcases Finset.mem_insert.mp hm with hm' | hm
    · rw [hm'] at hle
      exact hmax a b c d e g (hle b (by simp)) (hle c (by simp)) (hle d (by simp))
        (hle e (by simp)) (hle g (by simp))
    rcases Finset.mem_insert.mp hm with hm' | hm
    · rw [hm'] at hle
      rw [h1]
      exact hmax b a c e d g (hle a (by simp)) (hle c (by simp)) (hle e (by simp))
        (hle d (by simp)) (hle g (by simp))
    rcases Finset.mem_insert.mp hm with hm' | hm
    · rw [hm'] at hle
      rw [h2, h1]
      exact hmax c a b g d e (hle a (by simp)) (hle b (by simp)) (hle g (by simp))
        (hle d (by simp)) (hle e (by simp))
    rcases Finset.mem_insert.mp hm with hm' | hm
    · rw [hm'] at hle
      rw [h3, h1]
      exact hmax d e c a b g (hle e (by simp)) (hle c (by simp)) (hle a (by simp))
        (hle b (by simp)) (hle g (by simp))
    rcases Finset.mem_insert.mp hm with hm' | hm
    · rw [hm'] at hle
      rw [h3]
      exact hmax e d c b a g (hle d (by simp)) (hle c (by simp)) (hle b (by simp))
        (hle a (by simp)) (hle g (by simp))
    rw [Finset.mem_singleton.mp hm] at hle
    rw [h2, h3]
    exact hmax g d b c a e (hle d (by simp)) (hle b (by simp)) (hle c (by simp))
      (hle a (by simp)) (hle e (by simp))
  exact key1 (key2 hord) y1 y2 y3 y4 y5 y6

/-! ### §10: the ordered-case interval bash (merge_ineq.hl:1606-1809) -/

/-- The CRIT/BRANCH bash on the ordered cone.  Top split: `a` across the
critical band (`p21i_not_critEdgeY_dichotomy`).  Under `a ≤ 2*hminus` all
six edges are subcritical and the `RIBCYXU` pair covers (`sharp` below
2.001, `sym` above, its ordering tail dead).  Over `2*hplus` the
double-big corner `b ≥ 2*hplus` dies against `TADIAMB` (`2 < rad2`),
`d ≥ 2*hplus` splits at `2.01` (WKGUESB above, then `tsk_lemma1` / XLLIPLS
below, split at 2.8), and `d ≤ 2*hminus` splits at `2.001` (IYOUOBF `sym`
above, `sharp v2` below). -/
private theorem p21k_ordered_core (hE : p21k_euler_anchor) (hg : p21k_glsa_correct)
    (hbank : tsk_bank) (a b c d e g : ℝ) (hcb : c ≤ b) (heb : e ≤ b) (hgb : g ≤ b)
    (hba : b ≤ a) (hca : c ≤ a) (hda : d ≤ a) (hea : e ≤ a) (hga : g ≤ a)
    (lo1 : 2 ≤ a) (lo2 : 2 ≤ b) (lo3 : 2 ≤ c) (lo4 : 2 ≤ d) (lo5 : 2 ≤ e) (lo6 : 2 ≤ g)
    (hi1 : a ≤ Real.sqrt 8) (hi2 : b ≤ Real.sqrt 8) (hi3 : c ≤ Real.sqrt 8)
    (hi4 : d ≤ Real.sqrt 8) (hi5 : e ≤ Real.sqrt 8) (hi6 : g ≤ Real.sqrt 8)
    (n1 : ¬ criticalEdgeY a) (n2 : ¬ criticalEdgeY b) (n4 : ¬ criticalEdgeY d)
    (hd : 0 < deltaY a b c d e g)
    (hr : rad2X (a ^ 2) (b ^ 2) (c ^ 2) (d ^ 2) (e ^ 2) (g ^ 2) < 2) :
    0 ≤ gamma4fgcy a b c d e g lmfun := by
  -- the narrow-box face, hoisted before the case bash (and before the bank
  -- unpack below: `obtain … := hbank` consumes the hypothesis)
  have hnarrow : ∀ b' d' : ℝ, (2.8 : ℝ) ≤ a → 2 ≤ b' → b' ≤ 2.01 → 2 ≤ c → c ≤ 2.01 →
      2.8 ≤ d' → d' ≤ Real.sqrt 8 → 2 ≤ e → e ≤ 2.01 → 2 ≤ g → g ≤ 2.01 →
      0 < deltaY a b' c d' e g → 0 ≤ gamma4fgcy a b' c d' e g lmfun := by
    intro b' d' hbig hlo hb201' lo3 hcc' hd28 hi4 lo5 heb' lo6 hgb' hdel'
    obtain ⟨-, -, -, -, -, -, -, -, hdx4, heul⟩ := id hbank
    exact p21k_tsk_lemma1 hE hg hbank a b' c d' e g hbig hi1 hlo hb201'
      lo3 hcc' hd28 hi4 lo5 heb' lo6 hgb' hdel'
  obtain ⟨-, hiyuv2, hiyusym, hrib0, hrib5, htadi, hwkg, hxll, -, -⟩ := hbank
  rcases TSKAJXY034W3.p21i_not_critEdgeY_dichotomy n1 lo1 hi1 with hA1 | hA2
  · -- —— `a ≤ 2*hminus`: the all-subcritical cone
    rcases le_total (2.001 : ℝ) a with ha2001 | ha2001'
    · obtain h | h | h | h | h | h | h | h | h :=
        hrib5 a b c d e g ha2001 hA1 lo2 (le_trans hba hA1) lo3 (le_trans hca hA1) lo4
          (le_trans hda hA1) lo5 (le_trans hea hA1) lo6 (le_trans hga hA1)
      · exact le_of_lt h
      · exact absurd h (not_lt.mpr hba)
      · exact absurd h (not_lt.mpr hca)
      · exact absurd h (not_lt.mpr hda)
      · exact absurd h (not_lt.mpr hea)
      · exact absurd h (not_lt.mpr hga)
      · exact absurd h (not_lt.mpr hcb)
      · exact absurd h (not_lt.mpr heb)
      · exact absurd h (not_lt.mpr hgb)
    · exact hrib0 a b c d e g lo1 ha2001' lo2 (le_trans hba ha2001') lo3
        (le_trans hca ha2001') lo4 (le_trans hda ha2001') lo5 (le_trans hea ha2001')
        lo6 (le_trans hga ha2001')
  · -- —— `a ≥ 2*hplus`
    rcases TSKAJXY034W3.p21i_not_critEdgeY_dichotomy n2 lo2 hi2 with hBsmall | hBbig
    · -- —— `b ≤ 2*hminus`: split d at the critical band
      rcases TSKAJXY034W3.p21i_not_critEdgeY_dichotomy n4 lo4 hi4 with hDsmall | hDbig
      · -- —— `d ≤ 2*hminus`: split b at 2.001
        rcases le_total (2.001 : ℝ) b with hb2001 | hb2001'
        · -- b ≥ 2.001: IYOUOBF sym (tail dead by the ordering)
          obtain h | h | h | h :=
            hiyusym a b c d e g hA2 hi1 hb2001 hBsmall lo3 (le_trans hcb hBsmall) lo4
              hDsmall lo5 (le_trans heb hBsmall) lo6 (le_trans hgb hBsmall)
          · exact h
          · exact absurd h (not_lt.mpr hcb)
          · exact absurd h (not_lt.mpr heb)
          · exact absurd h (not_lt.mpr hgb)
        · -- b ≤ 2.001: IYOUOBF sharp v2
          exact hiyuv2 a b c d e g hA2 hi1 lo2 hb2001' lo3 (le_trans hcb hb2001') lo4
            hDsmall lo5 (le_trans heb hb2001') lo6 (le_trans hgb hb2001')
      · -- —— `d ≥ 2*hplus`
        rcases le_total (2.01 : ℝ) b with hb201 | hb201'
        · -- b ≥ 2.01: WKGUESB (tail dead by the ordering)
          obtain h | h | h | h | h :=
            hwkg a b c d e g hA2 hi1 hb201 hBsmall lo3 (le_trans hcb hBsmall) hDbig hi4
              lo5 (le_trans heb hBsmall) lo6 (le_trans hgb hBsmall)
          · exact le_of_lt h
          · exact absurd h (not_lt.mpr hcb)
          · exact absurd h (not_lt.mpr heb)
          · exact absurd h (not_lt.mpr hgb)
          · exact absurd h (not_lt.mpr hda)
        · -- b ≤ 2.01: split d at 2.8
          rcases le_total (2.8 : ℝ) d with hd28 | hd28'
          · -- d ≥ 2.8 (so a ≥ 2.8): the narrow box — tsk_lemma1
            exact hnarrow b d (le_trans hd28 hda) lo2 hb201' lo3 (le_trans hcb hb201')
              hd28 hi4 lo5 (le_trans heb hb201') lo6 (le_trans hgb hb201') hd
          · -- d ≤ 2.8: XLLIPLS
            exact le_of_lt (hxll a b c d e g hA2 hi1 lo2 hb201' lo3
              (le_trans hcb hb201') hDbig hd28' lo5 (le_trans heb hb201') lo6
              (le_trans hgb hb201'))
    · -- the double-big corner: TADIAMB forces `rad2 ≥ 2`
      have ht : 2 < rad2X (a ^ 2) (b ^ 2) (c ^ 2) (d ^ 2) (e ^ 2) (g ^ 2) := by
        have ht' : 2 < rad2X (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) :=
          htadi a b c d e g hA2 hi1 hBbig hi2 lo3 hi3 lo4 hi4 lo5 hi5 lo6 hi6
        rw [show a * a = a ^ 2 from by ring, show b * b = b ^ 2 from by ring,
          show c * c = c ^ 2 from by ring, show d * d = d ^ 2 from by ring,
          show e * e = e ^ 2 from by ring, show g * g = g ^ 2 from by ring] at ht'
        exact ht'
      exact absurd hr (not_lt.mpr (le_of_lt ht))

/-! ### §11: the assembly -/

/-- **The wave-5 assembly**: the discharge face of the W3 leaf, one Euler
anchor plus one corrected GXSA leaf away from `cell4_from_ineq_thm`.
Consumes the corrected GXSA leaf (`p21k_glsa_correct`, see the recorded
statement defect) and the remaining bank slots through the bash.  When the
general Euler solid-angle port (merge_ineq.hl:841, backed by
`Euler_main_theorem.EULER_TRIANGLE`) and the GXSA sign fix land, the flip
is `cell4_from_ineq_thm bank := p21k_cell4_from_ineq_of_euler <euler_thm>
<glsa_thm> bank`. -/
theorem p21k_cell4_from_ineq_of_euler (hE : p21k_euler_anchor) (hg : p21k_glsa_correct)
    (bank : tsk_bank) : TSKAJXY034W3.cell4_from_ineq := by
  intro y1 y2 y3 y4 y5 y6 o1 o1' o2 o2' o3 o3' o4 o4' o5 o5' o6 o6' k1 k2 k3 k4 k5 k6
    hdel hrad
  exact p21k_wlog (P := p21k_P) p21k_P_sym12 p21k_P_sym23 p21k_P_sym03 p21k_P_rev
    (fun a b c d e g hcb heb hgb hba hca hda hea hga q1 q1' q2 q2' q3 q3' q4 q4' q5 q5'
        q6 q6' j1 j2 j3 j4 j5 j6 hd' hr' =>
      p21k_ordered_core hE hg bank a b c d e g hcb heb hgb hba hca hda hea hga
        q1 q2 q3 q4 q5 q6 q1' q2' q3' q4' q5' q6' j1 j2 j4 hd' hr')
    y1 y2 y3 y4 y5 y6 o1 o1' o2 o2' o3 o3' o4 o4' o5 o5' o6 o6' k1 k2 k3 k4 k5 k6 hdel hrad

end TSKAJXY034W5


/-! ## Euler W5 wiring: the anchor flip + the `TSKAJXY_034`/`TSKAJXY` assembly

`p21k_euler_anchor` (the §5 external anchor above) is the verbatim mirror of
`ea1_euler_anchor6` (EulerAtn2Kit), which the W4 assembly `ea4_euler_anchor6`
(`Kepler.Text.EulerAssembly`) proves; the `eulerAX` (:192) and `ea1_eulerAX`
def bodies are token-identical, so the anchor assignment below typechecks
definitionally.  `bank_TSKAJXYGXSA` was sign-corrected in tree (SF-51) to the
HOL bracket and is now verbatim `p21k_glsa_correct`, so slot 1 of
`hyp.2.2 : tsk_bank` discharges `hg`.

Layout note (Euler W5 lane): `TSKAJXY_034` and the `TSKAJXY` capstone are
relocated here verbatim from their upstream sites (:4168 resp. the end of
`section WedgeClosedForms`) — a single Lean file cannot reference the
TSKAJXY034W4/W5 blocks from above them, and the capstone consumes
`TSKAJXY_034`.  Statements are unchanged; only the former placeholder body
of `TSKAJXY_034` is replaced by the recorded flip line. -/

/-- The Euler anchor, proved: `p21k_euler_anchor` is `ea4_euler_anchor6`
(defeq assignment; the only statement delta is `eulerAX` ↔ `ea1_eulerAX`,
token-identical bodies). -/
theorem p21k_euler_anchor_true : TSKAJXY034W5.p21k_euler_anchor :=
  ea4_euler_anchor6

/-- HOL `TSKAJXY_034` (TSKAJXY2.hl:92-722; giant: 0-cell, 4-cell and
3-cell cases, ~600 refinement steps). -/
theorem TSKAJXY_034 : tsk_hyp_new → TSKAJXY_statement_special_case := by
  intro hyp
  -- SF-51 (in-tree fix): `bank_TSKAJXYGXSA` = `p21k_glsa_correct` verbatim,
  -- so the first conjunct slot of `hyp.2.2 : tsk_bank` discharges `hg`.
  have hg : TSKAJXY034W5.p21k_glsa_correct := hyp.2.2.1
  exact TSKAJXY034W4.p21j_tskajxy034 hyp
    (TSKAJXY034W5.p21k_cell4_from_ineq_of_euler p21k_euler_anchor_true hg hyp.2.2)

/-- HOL `TSKAJXY` (TSKAJXY3.hl:2251): CAPSTONE of the chain. Combines
`TSKAJXY_034` (0/3/4 cells) with `TSKAJXY_1`/`TSKAJXY_2` (1/2 cells).
DISCHARGES: the `pack_nonlinear_non_ox3q1h` antecedent is the Merge_ineq
bank, so the conclusion implies but does not verbatim-match
`Kepler.Text.TSKAJXY_statement` (PackingAuto2.lean:845); no `pack_concl`
interface is discharged here. -/
theorem TSKAJXY (V X : Set V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hs : saturated V) (hp : Packing V) (hm : X ∈ mcellSet V)
    (hcrit : criticalEdgeX V X = ∅) : gammaX V X lmfun ≥ 0 := by
  by_cases hcase : ∃ i ul, barV V 3 ul ∧ (i = 1 ∨ i = 2) ∧ X = mcell i V ul
  · obtain ⟨i, ul, hb, hi12, hX⟩ := hcase
    rcases hi12 with hi | hi
    · cases hi
      have hX' : X = mcell1 V ul := by
        rw [hX]
        unfold mcell
        simp
      rw [hX']
      exact TSKAJXY_1 V ul hs hp hb
    · cases hi
      have hX' : X = mcell2 V ul := by
        rw [hX]
        unfold mcell
        simp
      exact TSKAJXY_2 V X ul hnl hs hp hb hX'
  · -- the 0/3/4-cell arm: the Merge_ineq bank slices (grk/cell3/tsk) feed
    -- TSKAJXY_034 via GRKIBMP (wave 1) and cell3_from_ineq_thm (wave 2b).
    have hgrk : GRKIBMP_concl := GRKIBMP (proj_grk_bank hnl)
    have hc3 : cell3_from_ineq := cell3_from_ineq_thm (proj_cell3_bank hnl)
    exact TSKAJXY_034 ⟨hgrk, hc3, proj_tsk_bank hnl⟩ V X hs hp hm hcase hcrit

end Kepler.Text
