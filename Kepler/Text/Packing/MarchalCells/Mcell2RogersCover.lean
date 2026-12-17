module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Packing.MarchalCells.QzksykgPerm
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Defs
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Two-Rogers Cover of `mcell 2` and `QZKSYKG1` (`QZKSYKG.hl`, Part 2)

Port of Flyspeck `packing/QZKSYKG.hl` (two-Rogers cover of `mcell 2` and `QZKSYKG1`):
* `mcell2_subset_rogers_pair`: every 2-cell `mcell 2 V ul` is covered by the two Rogers
  simplices obtained by swapping the leading pair `(u0, u1)`.
* `QZKSYKG1`: a tail-fixed permutation of `0..k-1` preserves `barV V 3` whenever
  `mcell k V ul ≠ ∅`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ## QZKSYKG2 `k = 2`: the two-Rogers cover (B5b/B5c/B5d)

The HOL proof (`QZKSYKG.hl:325-2251`) reduces `mcell2` to the lens cut out by
the two mutual `rcone_ge`s at `a = hl (truncate_simplex 1 ul) / sqrt 2` and
the wedge towards `mxi`/`omega_3`, then proves the lens sits in
`convex hull {u0,u1,omega_2,omega_3}` and that this tetrahedron is covered by
`rogers V ul ∪ rogers V [u1,u0,u2,u3]`.  The private lemmas below formalize
that route; the key algebraic observation is that the two cone inequalities
bound the coefficients of the `aff_ge` representation in terms of
`|z - omega_1|`, and the Voronoi projection gives
`|z - omega_1| ≥ sqrt (2 - hl [u0,u1]^2)`. -/

/-- Membership in `voronoiList V wl` gives equidistance from any two list
points. -/
private theorem p14_dist_eq_of_voronoiList {V : Set V3} {wl : List V3} {p u0 u1 : V3}
    (hp : p ∈ voronoiList V wl) (h0 : u0 ∈ setOfList wl) (h1 : u1 ∈ setOfList wl)
    (hu0V : u0 ∈ V) (hu1V : u1 ∈ V) : dist p u0 = dist p u1 := by
  rw [voronoiList, voronoiSet, Set.mem_sInter] at hp
  have h0' : p ∈ voronoiClosed V u0 := hp _ (Set.mem_setOf.2 ⟨u0, h0, rfl⟩)
  have h1' : p ∈ voronoiClosed V u1 := hp _ (Set.mem_setOf.2 ⟨u1, h1, rfl⟩)
  exact le_antisymm (h0' u1 hu1V) (h1' u0 hu0V)

/-- The closest point is a distance minimizer (minimality half). -/
private theorem p14_closestPoint_le {K : Set V3} {x : V3} (hne : K.Nonempty)
    (hc : IsClosed K) : ∀ z ∈ K, dist x (closestPoint K x) ≤ dist x z := by
  obtain ⟨k0, hk0⟩ := hne
  have hcomp : IsCompact (K ∩ Metric.closedBall x (dist k0 x)) :=
    IsCompact.inter_left (isCompact_closedBall x (dist k0 x)) hc
  have hne2 : (K ∩ Metric.closedBall x (dist k0 x)).Nonempty :=
    ⟨k0, hk0, Metric.mem_closedBall.2 le_rfl⟩
  obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn hne2
    (Continuous.continuousOn (Continuous.dist continuous_const continuous_id))
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal] at hmin
  have hmin' : ∀ z ∈ K, dist x y ≤ dist x z := by
    intro z hz
    by_cases hz' : z ∈ Metric.closedBall x (dist k0 x)
    · exact hmin z ⟨hz, hz'⟩
    · have hgt : dist k0 x < dist x z := by
        by_contra hc'
        push Not at hc'
        exact hz' (Metric.mem_closedBall.2 (by rwa [dist_comm]))
      have h2 : dist x y ≤ dist x (k0 : V3) :=
        hmin (k0 : V3) ⟨hk0, Metric.mem_closedBall.2 le_rfl⟩
      rw [dist_comm x k0] at h2
      exact h2.trans hgt.le
  have hsat : ∃ w : V3, w ∈ K ∧ ∀ z ∈ K, dist x w ≤ dist x z := ⟨y, hy.1, hmin'⟩
  exact (Classical.epsilon_spec
    (p := fun w : V3 => w ∈ K ∧ ∀ z ∈ K, dist x w ≤ dist x z) hsat).2

/-- Variational inequality for the closest point of a convex closed set. -/
private theorem p14_closestPoint_inner_le {K : Set V3} {x : V3} (hconv : Convex ℝ K)
    (hne : K.Nonempty) (hc : IsClosed K) :
    ∀ z ∈ K, (x - closestPoint K x) ⬝ᵥ (z - closestPoint K x) ≤ 0 := by
  haveI : Nonempty K := hne.to_subtype
  have hmem : closestPoint K x ∈ K := p14_closestPoint_mem hne hc
  have hmin' : ∀ z ∈ K, ‖x - closestPoint K x‖ ≤ ‖x - z‖ := by
    intro z hz
    have h := p14_closestPoint_le (x := x) hne hc z hz
    rwa [dist_eq_norm, dist_eq_norm] at h
  have hiInf : ‖x - closestPoint K x‖ = ⨅ w : K, ‖x - (w : V3)‖ := by
    refine le_antisymm ?_ ?_
    · exact le_ciInf fun w => hmin' w w.2
    · have hbdd : BddBelow (Set.range fun w : K => ‖x - (w : V3)‖) :=
        ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
      exact ciInf_le hbdd ⟨closestPoint K x, hmem⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero hconv hmem).1 hiInf
  intro z hz
  have hz' := h z hz
  rw [inner_eq_dot] at hz'
  exact hz'

/-- Median formula on the triangle `(u0, u1, m)`: equality version. -/
private theorem p14_median_eq {u0 u1 m s1 : V3} (hs1 : s1 = midpoint ℝ u0 u1)
    (h0 : dist m u0 = Real.sqrt 2) (h1 : dist m u1 = Real.sqrt 2)
    (hd : dist u0 u1 = 2 * h) :
    ‖m - s1‖ ^ 2 = 2 - h ^ 2 := by
  have hm0 : ‖m - u0‖ = Real.sqrt 2 := by
    rw [← dist_eq_norm]; exact h0
  have hm1 : ‖m - u1‖ = Real.sqrt 2 := by
    rw [← dist_eq_norm]; exact h1
  have hdu : ‖u1 - u0‖ = 2 * h := by
    rw [← dist_eq_norm, dist_comm]; exact hd
  have hpar := parallelogram_law_with_norm ℝ (m - u0) (m - u1)
  have ha : (m - u0) + (m - u1) = (2:ℝ) • (m - s1) := by
    rw [hs1, midpoint_eq_smul_add]
    norm_num
    module
  have hb : (m - u0) - (m - u1) = u1 - u0 := by abel
  rw [ha, hb, hdu, hm0, hm1] at hpar
  rw [norm_smul, Real.norm_ofNat] at hpar
  rw [Real.sq_sqrt (by norm_num)] at hpar
  nlinarith

/-- Median formula on the triangle `(u0, u1, m)`: inequality version. -/
private theorem p14_median_ge {u0 u1 m s1 : V3} (hs1 : s1 = midpoint ℝ u0 u1)
    (h0 : Real.sqrt 2 ≤ dist m u0) (h1 : Real.sqrt 2 ≤ dist m u1)
    (hd : dist u0 u1 = 2 * h) :
    2 - h ^ 2 ≤ ‖m - s1‖ ^ 2 := by
  have hm0 : Real.sqrt 2 ≤ ‖m - u0‖ := by
    rw [← dist_eq_norm]; exact h0
  have hm1 : Real.sqrt 2 ≤ ‖m - u1‖ := by
    rw [← dist_eq_norm]; exact h1
  have hdu : ‖u1 - u0‖ = 2 * h := by
    rw [← dist_eq_norm, dist_comm]; exact hd
  have hpar := parallelogram_law_with_norm ℝ (m - u0) (m - u1)
  have ha : (m - u0) + (m - u1) = (2:ℝ) • (m - s1) := by
    rw [hs1, midpoint_eq_smul_add]
    norm_num
    module
  have hb : (m - u0) - (m - u1) = u1 - u0 := by abel
  rw [ha, hb, hdu] at hpar
  rw [norm_smul, Real.norm_ofNat] at hpar
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : (0:ℝ) ≤ Real.sqrt 2 := le_of_lt (Real.sqrt_pos.2 (by norm_num))
  have h0' : 2 ≤ ‖m - u0‖ ^ 2 := by
    have := mul_self_le_mul_self hspos hm0
    nlinarith [hsq]
  have h1' : 2 ≤ ‖m - u1‖ ^ 2 := by
    have := mul_self_le_mul_self hspos hm1
    nlinarith [hsq]
  nlinarith

/-- The norm from `x` is monotone along the ray `s2 + t (s3 - s2)` under the
variational inequality at `s2`. -/
private theorem p14_norm_mono_segment {x s2 s3 : V3}
    (hvar : (x - s2) ⬝ᵥ (s3 - s2) ≤ 0) {μ ν : ℝ}
    (hμ0 : 0 ≤ μ) (hμν : μ ≤ ν) :
    ‖x - (s2 + μ • (s3 - s2))‖ ≤ ‖x - (s2 + ν • (s3 - s2))‖ := by
  have e1 : x - (s2 + μ • (s3 - s2)) = (x - s2) - μ • (s3 - s2) := by abel
  have e2 : x - (s2 + ν • (s3 - s2)) = (x - s2) - ν • (s3 - s2) := by abel
  rw [e1, e2]
  have hsq : ‖(x - s2) - μ • (s3 - s2)‖ ^ 2 ≤
      ‖(x - s2) - ν • (s3 - s2)‖ ^ 2 := by
    have h1 := norm_sub_sq_real (x - s2) (μ • (s3 - s2))
    have h2 := norm_sub_sq_real (x - s2) (ν • (s3 - s2))
    rw [h1, h2]
    have hi : ∀ r : ℝ, inner ℝ (x - s2) (r • (s3 - s2))
        = r * ((x - s2) ⬝ᵥ (s3 - s2)) := by
      intro r
      rw [real_inner_smul_right, inner_eq_dot]
      simp only [WithLp.ofLp_sub]
    rw [hi μ, hi ν, norm_smul, norm_smul]
    have h1' : (‖μ‖ * ‖s3 - s2‖) ^ 2 = μ ^ 2 * ‖s3 - s2‖ ^ 2 := by
      rw [mul_pow, Real.norm_eq_abs, sq_abs]
    have h2' : (‖ν‖ * ‖s3 - s2‖) ^ 2 = ν ^ 2 * ‖s3 - s2‖ ^ 2 := by
      rw [mul_pow, Real.norm_eq_abs, sq_abs]
    rw [h1', h2']
    have hfac : ν ^ 2 - μ ^ 2 = (ν - μ) * (ν + μ) := by ring
    have h1 : 0 ≤ (ν - μ) * (-2 * ((x - s2) ⬝ᵥ (s3 - s2))) :=
      mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (ν - μ) * (ν + μ) * ‖s3 - s2‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    nlinarith [hfac]
  have h1 : 0 ≤ ‖(x - s2) - μ • (s3 - s2)‖ := norm_nonneg _
  have h2 : 0 ≤ ‖(x - s2) - ν • (s3 - s2)‖ := norm_nonneg _
  rw [sq_le_sq, abs_of_nonneg h1, abs_of_nonneg h2] at hsq
  exact hsq

/-- Coefficient bound at one endpoint: the `rcone_ge` inequality at `u0`
forces the `u1`-coefficient of the `aff_ge` representation to be nonnegative,
using `|z - s1| ≥ sqrt (2 - h^2)`. -/
private theorem p14_rcone_coeff {u0 u1 s1 z x : V3} {t1 t2 t5 h : ℝ}
    (hs1 : s1 = midpoint ℝ u0 u1)
    (hh : h = ‖s1 - u0‖) (hhpos : 0 < h) (hhlt : h ^ 2 < 2)
    (horth : (z - s1) ⬝ᵥ (u1 - u0) = 0)
    (hsum : t1 + t2 + t5 = 1) (ht5 : 0 ≤ t5)
    (hx : x = t1 • u0 + t2 • u1 + t5 • z)
    (hcone : (x - u0) ⬝ᵥ (u1 - u0) ≥
      ‖x - u0‖ * ‖u1 - u0‖ * (h / Real.sqrt 2))
    (hw : 2 - h ^ 2 ≤ ‖z - s1‖ ^ 2) :
    0 ≤ t2 := by
  have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    rw [← sq]
    exact Real.sq_sqrt (by norm_num)
  have hsqrt2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have ht1 : t1 = 1 - t2 - t5 := by linarith
  have hmid : s1 = (1/2 : ℝ) • (u0 + u1) := by
    rw [hs1, midpoint_eq_smul_add]
    norm_num
  have he : u1 - u0 = (2:ℝ) • (s1 - u0) := by
    rw [hmid]
    module
  have hen : ‖u1 - u0‖ = 2 * h := by
    rw [he, norm_smul, hh, Real.norm_ofNat]
  have hxde : x - u0 =
      ((2 * t2 + t5) / 2) • (u1 - u0) + t5 • (z - s1) := by
    rw [hx, ht1, hmid]
    module
  have hdot : (x - u0) ⬝ᵥ (u1 - u0) =
      ((2 * t2 + t5) / 2) * ‖u1 - u0‖ ^ 2 := by
    rw [hxde]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul]
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, horth]
    simp only [smul_eq_mul, mul_zero, add_zero]
    rw [p14_norm_sq_dot (u1 - u0)]
    simp only [WithLp.ofLp_sub]
  have hcone' : ((2 * t2 + t5) / 2) * ‖u1 - u0‖ ^ 2 ≥
      ‖x - u0‖ * ‖u1 - u0‖ * (h / Real.sqrt 2) := by
    rwa [← hdot]
  set B : ℝ := 2 * t2 + t5 with hBdef
  have hconeB : ‖x - u0‖ * 2 * h ^ 2 / Real.sqrt 2 ≤ 2 * B * h ^ 2 := by
    have hdiv : 2 * h * (h / Real.sqrt 2) = 2 * h ^ 2 / Real.sqrt 2 := by
      field_simp
    have := hcone'
    rw [hen] at this
    calc ‖x - u0‖ * 2 * h ^ 2 / Real.sqrt 2
        = ‖x - u0‖ * (2 * h) * (h / Real.sqrt 2) := by ring_nf
      _ ≤ B / 2 * (2 * h) ^ 2 := this
      _ = 2 * B * h ^ 2 := by ring
  have hB0 : 0 ≤ B := by
    have hrhs : 0 ≤ ‖x - u0‖ * 2 * h ^ 2 / Real.sqrt 2 :=
      div_nonneg (by positivity) hsqrt2pos.le
    have h2h : 0 < 2 * h ^ 2 := by nlinarith [hhpos]
    have hprod : 0 ≤ 2 * B * h ^ 2 := le_trans hrhs hconeB
    nlinarith [hprod, h2h]
  have hxub : ‖x - u0‖ ≤ Real.sqrt 2 * B := by
    have hmul : ‖x - u0‖ * (2 * h ^ 2) ≤ (Real.sqrt 2 * B) * (2 * h ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hconeB hsqrt2pos.le
      have hleft : (‖x - u0‖ * 2 * h ^ 2 / Real.sqrt 2) * Real.sqrt 2
          = ‖x - u0‖ * 2 * h ^ 2 := by
        field_simp
      have hright : (2 * B * h ^ 2) * Real.sqrt 2
          = (Real.sqrt 2 * B) * (2 * h ^ 2) := by ring
      rw [hleft, hright] at hm
      nlinarith [hm]
    exact le_of_mul_le_mul_right hmul (by nlinarith [hhpos])
  have horth' : (u1 - u0) ⬝ᵥ (z - s1) = 0 := by
    rw [dotProduct_comm]
    exact horth
  have hpyth' : ((B / 2) • (u1 - u0)) ⬝ᵥ (t5 • (z - s1)) = 0 := by
    simp only [WithLp.ofLp_smul, WithLp.ofLp_sub]
    rw [smul_dotProduct, dotProduct_smul]
    simp only [WithLp.ofLp_sub] at horth' ⊢
    rw [horth']
    simp
  have hnsq : ‖x - u0‖ ^ 2 = B ^ 2 * h ^ 2 + t5 ^ 2 * ‖z - s1‖ ^ 2 := by
    rw [hxde]
    have hzero : inner ℝ ((B / 2) • (u1 - u0)) (t5 • (z - s1)) = 0 := by
      rw [inner_eq_dot]
      simpa only [WithLp.ofLp_smul, WithLp.ofLp_sub] using hpyth'
    rw [norm_add_sq_real, hzero, norm_smul, norm_smul, hen, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have e1 : (|B / 2| * (2 * h)) ^ 2 = B ^ 2 * h ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      ring
    have e2 : (|t5| * ‖z - s1‖) ^ 2 = t5 ^ 2 * ‖z - s1‖ ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [e1, e2]
    ring
  have hupper : ‖x - u0‖ ^ 2 ≤ 2 * B ^ 2 := by
    have hxl : 0 ≤ ‖x - u0‖ := norm_nonneg _
    have hsB : 0 ≤ Real.sqrt 2 * B := mul_nonneg hsqrt2pos.le hB0
    have hs := mul_self_le_mul_self hxl hxub
    nlinarith [hs, hsqrt2]
  have hkey : t5 ^ 2 * (2 - h ^ 2) ≤ B ^ 2 * (2 - h ^ 2) := by
    have h1 : t5 ^ 2 * (2 - h ^ 2) ≤ t5 ^ 2 * ‖z - s1‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hw (sq_nonneg t5)
    nlinarith [hnsq, hupper, h1]
  have hpos : 0 < 2 - h ^ 2 := by linarith
  have hsq : t5 ^ 2 ≤ B ^ 2 := le_of_mul_le_mul_right hkey hpos
  have ht5le : t5 ≤ B := by
    nlinarith [hsq, ht5, hB0]
  linarith

/-- Orthogonality of a point of `voronoiList V [u0,u1]` to the edge: the
median from the circumcenter is perpendicular to the edge. -/
private theorem p14_orth_of_voronoi {V : Set V3} {u0 u1 z s1 : V3}
    (hs1 : s1 = midpoint ℝ u0 u1) (hb1 : barV V 1 [u0, u1]) (hp : Packing V)
    (hz : z ∈ voronoiList V [u0, u1]) :
    (z - s1) ⬝ᵥ (u1 - u0) = 0 := by
  have hz_aff : z ∈ (affineSpan ℝ (voronoiList V [u0, u1]) : Set V3) :=
    subset_affineSpan ℝ _ hz
  have hu0_aff : u0 ∈ (affineSpan ℝ (setOfList [u0, u1]) : Set V3) :=
    subset_affineSpan ℝ _ (by simp [setOfList])
  have hcc := MHFTTZN4 V [u0, u1] 1 z u0 hp hb1 hz_aff hu0_aff
  have hsetpair : setOfList [u0, u1] = ({u0, u1} : Set V3) := by
    ext y; simp [setOfList]
  rw [hsetpair, CIRCUMCENTER_2, ← hs1] at hcc
  have hmid : (u0 : V3) - s1 = (1/2 : ℝ) • (u0 - u1) := by
    rw [hs1, midpoint_eq_smul_add]
    norm_num
    module
  have hmidc : (u0 : Fin 3 → ℝ) - s1.ofLp
      = (1/2 : ℝ) • ((u0 : Fin 3 → ℝ) - u1.ofLp) := by
    have h := congrArg (fun v : V3 => (v : Fin 3 → ℝ)) hmid
    simpa only [WithLp.ofLp_sub, WithLp.ofLp_smul] using h
  rw [hmidc, dotProduct_smul] at hcc
  have h3 : (z - s1).ofLp ⬝ᵥ ((u0 : Fin 3 → ℝ) - u1.ofLp) = 0 := by
    rcases smul_eq_zero.mp hcc with h | h
    · norm_num at h
    · exact h
  have hneg : (u1 : Fin 3 → ℝ) - u0.ofLp
      = -((u0 : Fin 3 → ℝ) - u1.ofLp) := by abel
  rw [hneg, dotProduct_neg, h3, neg_zero]

/-- `mcell2` is covered by the two Rogers simplices of the identity and the
`{0,1}`-swap (QZKSYKG.hl:325-2251, `k = 2` case). -/
theorem mcell2_subset_rogers_pair {V : Set V3}
    {u0 u1 u2 u3 s1 s2 s3 m : V3}
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3])
    (hs1eq : s1 = omegaListN V [u0, u1, u2, u3] 1)
    (hs2eq : s2 = omegaListN V [u0, u1, u2, u3] 2)
    (hs3eq : s3 = omegaListN V [u0, u1, u2, u3] 3)
    (hmeq : m = mxi V [u0, u1, u2, u3]) :
    mcell2 V [u0, u1, u2, u3] ⊆
      rogers V [u0, u1, u2, u3] ∪ rogers V [u1, u0, u2, u3] := by
  intro x hx
  have htr1 : truncateSimplex 1 [u0, u1, u2, u3] = [u0, u1] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2
  have htr2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hhl : hl [u0, u1] < Real.sqrt 2 := by
    rw [← htr1]
    exact hcond.1
  have hsq : Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := hcond.2
  obtain ⟨hu0V, hu1V, hu2V, hu3V⟩ := p14_mem_V_of_barV hb
  have hb1 : barV V 1 [u0, u1] := by
    have h := TRUNCATE_SIMPLEX_BARV V 1 3 [u0, u1, u2, u3] hb (by omega)
    rwa [htr1] at h
  have hb2 : barV V 2 [u0, u1, u2] := by
    have h := TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by omega)
    rwa [htr2] at h
  have hhpos : 0 < hl [u0, u1] := by
    have h := BARV_IMP_HL_1_POS_LT V [u0, u1, u2, u3] hs hp hb
    rwa [htr1] at h
  have hhlt : (hl [u0, u1]) ^ 2 < 2 := by
    have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hspos := Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)
    have hmul := mul_pos (sub_pos.mpr hhl) (by linarith : 0 < Real.sqrt 2 + hl [u0, u1])
    nlinarith
  have hs1c : s1 = circumcenter ({u0, u1} : Set V3) := by
    rw [hs1eq]
    exact OMEGA_LIST_1_EXPLICIT_NEW u0 u1 u2 u3 V [u0, u1, u2, u3] hs hp hb rfl hhl
  have hs1m : s1 = midpoint ℝ u0 u1 := by
    rw [hs1c, CIRCUMCENTER_2]
  have hh : hl [u0, u1] = ‖s1 - u0‖ := by
    have hd := HL_EQ_DIST0 V 1 [u0, u1] hp hb1
    have hsetpair : setOfList [u0, u1] = ({u0, u1} : Set V3) := by
      ext y; simp [setOfList]
    rw [hsetpair, CIRCUMCENTER_2, ← hs1m] at hd
    rw [hd, dist_eq_norm]
    simp [hdV]
  have hd2 : dist u0 u1 = 2 * hl [u0, u1] := by
    have h := dist_midpoint_left (𝕜 := ℝ) u0 u1
    rw [← hs1m, Real.norm_ofNat] at h
    have hdist : dist s1 u0 = hl [u0, u1] := by rw [dist_eq_norm, ← hh]
    rw [hdist] at h
    norm_num at h
    linarith
  have hu01 : u0 ≠ u1 := by
    intro e
    have h := hd2
    rw [e, dist_self] at h
    have hp' : 0 < hl [u1, u1] := by simpa [e] using hhpos
    linarith
  have hposdist : 0 < dist u0 u1 := by rw [hd2]; linarith
  have hs2K : s2 ∈ voronoiList V [u0, u1, u2] := by
    rw [hs2eq]
    have h := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 2 2 hp hs hb le_rfl (by norm_num)
    rwa [htr2] at h
  have hs3K : s3 ∈ voronoiList V [u0, u1, u2] := by
    rw [hs3eq]
    have h := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 2 3 hp hs hb (by norm_num) (by norm_num)
    rwa [htr2] at h
  have hs2K1 : s2 ∈ voronoiList V [u0, u1] := by
    rw [hs2eq]
    have h := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 1 2 hp hs hb (by norm_num) (by norm_num)
    rwa [htr1] at h
  have hs3K1 : s3 ∈ voronoiList V [u0, u1] := by
    rw [hs3eq]
    have h := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 1 3 hp hs hb (by norm_num) (by norm_num)
    rwa [htr1] at h
  have hmsegS23 : m ∈ segment ℝ s2 s3 := by
    by_cases h2 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2
    · obtain ⟨s, hseg, hdist, hms⟩ :=
        MXI_EXPLICIT V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl h2 hsq
      rw [hmeq, ← hms]
      simpa only [← hs2eq, ← hs3eq] using hseg
    · have hge : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3]) := not_lt.mp h2
      have hm : m = s2 := by
        rw [hmeq, mxi, if_pos hge, ← hs2eq]
      rw [hm]
      exact left_mem_segment ℝ s2 s3
  have hmK1 : m ∈ voronoiList V [u0, u1] := by
    by_cases h2 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2
    · exact (CONVEX_VORONOI_LIST V [u0, u1]).segment_subset hs2K1 hs3K1 hmsegS23
    · have hge : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3]) := not_lt.mp h2
      have hm : m = s2 := by
        rw [hmeq, mxi, if_pos hge, ← hs2eq]
      rw [hm]
      exact hs2K1
  have hw_m : 2 - (hl [u0, u1]) ^ 2 ≤ ‖m - s1‖ ^ 2 := by
    by_cases h2 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2
    · obtain ⟨s, hseg, hdist, hms⟩ :=
        MXI_EXPLICIT V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl h2 hsq
      have hmd : dist m u0 = Real.sqrt 2 := by
        rw [hmeq, ← hms]
        have hdVu : hdV [u0, u1, u2, u3] = u0 := rfl
        rw [hdVu, dist_comm] at hdist
        exact hdist
      have hmu1 : dist m u1 = dist m u0 :=
        (p14_dist_eq_of_voronoiList (V := V) (wl := [u0, u1]) (p := m)
          (u0 := u0) (u1 := u1) hmK1
          (by simp [setOfList]) (by simp [setOfList]) hu0V hu1V).symm
      rw [hmd] at hmu1
      exact (p14_median_eq (h := hl [u0, u1]) hs1m hmd hmu1 hd2).ge
    · have hge : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3]) := not_lt.mp h2
      have hge2 : Real.sqrt 2 ≤ hl [u0, u1, u2] := by rwa [← htr2]
      have hm : m = s2 := by
        rw [hmeq, mxi, if_pos hge, ← hs2eq]
      have hom : omegaList V [u0, u1, u2] = s2 := by
        rw [← OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3, ← hs2eq]
      have hw1 := WAUFCHE1 V [u0, u1, u2] 2 hp hb2
      rw [hom, show hdV [u0, u1, u2] = u0 from rfl] at hw1
      have hdu0 : Real.sqrt 2 ≤ dist s2 u0 := le_trans hge2 hw1
      have hdu1 : dist s2 u1 = dist s2 u0 :=
        (p14_dist_eq_of_voronoiList (V := V) (wl := [u0, u1]) (p := s2) (u0 := u0) (u1 := u1) hs2K1 (by simp [setOfList]) (by simp [setOfList]) hu0V hu1V).symm
      rw [hm]
      exact p14_median_ge (h := hl [u0, u1]) hs1m hdu0 (by rwa [hdu1]) hd2
  have hconvK : Convex ℝ (voronoiList V [u0, u1, u2]) := CONVEX_VORONOI_LIST V _
  have hclosedK : IsClosed (voronoiList V [u0, u1, u2]) := CLOSED_VORONOI_LIST V _
  have hneK : (voronoiList V [u0, u1, u2]).Nonempty := ⟨s2, hs2K⟩
  have hs2cp : s2 = closestPoint (voronoiList V [u0, u1, u2]) s1 := by
    rw [hs2eq, hs1eq]
    show closestPoint (voronoiList V (truncateSimplex 2 [u0, u1, u2, u3]))
        (omegaListN V [u0, u1, u2, u3] 1) =
      closestPoint (voronoiList V [u0, u1, u2]) (omegaListN V [u0, u1, u2, u3] 1)
    rw [htr2]
  have hvar : (s1 - s2) ⬝ᵥ (s3 - s2) ≤ 0 := by
    have h := p14_closestPoint_inner_le (x := s1) hconvK hneK hclosedK s3 hs3K
    rwa [← hs2cp] at h
  rw [mcell2, if_pos hcond] at hx
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq] at hx
  obtain ⟨⟨hxr0, hxr1⟩, hxaff⟩ := hx
  have hxr0' : (x - u0) ⬝ᵥ (u1 - u0) ≥
      dist x u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2) := by
    have h := hxr0
    rw [rconeGe, Set.mem_setOf_eq] at h
    simpa [hdV, htr1] using h
  have hxr1' : (x - u1) ⬝ᵥ (u0 - u1) ≥
      dist x u1 * dist u0 u1 * (hl [u0, u1] / Real.sqrt 2) := by
    have h := hxr1
    rw [rconeGe, Set.mem_setOf_eq] at h
    simpa [hdV, htr1] using h
  have hxaff' : x ∈ affGe ({u0, u1} : Set V3) ({m, s3} : Set V3) := by
    simpa [hdV, ← hmeq, ← hs3eq] using hxaff
  have hmne0 : m ≠ u0 := by
    intro e
    have h := p14_dist_eq_of_voronoiList (V := V) (wl := [u0, u1]) (p := m) (u0 := u0) (u1 := u1) hmK1 (by simp [setOfList]) (by simp [setOfList]) hu0V hu1V
    rw [e, dist_self] at h
    linarith [hposdist]
  have hmne1 : m ≠ u1 := by
    intro e
    have h := p14_dist_eq_of_voronoiList (V := V) (wl := [u0, u1]) (p := m) (u0 := u0) (u1 := u1) hmK1 (by simp [setOfList]) (by simp [setOfList]) hu0V hu1V
    rw [e, dist_self, dist_comm] at h
    linarith [hposdist]
  have hs3ne0 : s3 ≠ u0 := by
    intro e
    have h := p14_dist_eq_of_voronoiList (V := V) (wl := [u0, u1]) (p := s3) (u0 := u0) (u1 := u1) hs3K1 (by simp [setOfList]) (by simp [setOfList]) hu0V hu1V
    rw [e, dist_self] at h
    linarith [hposdist]
  have hs3ne1 : s3 ≠ u1 := by
    intro e
    have h := p14_dist_eq_of_voronoiList (V := V) (wl := [u0, u1]) (p := s3) (u0 := u0) (u1 := u1) hs3K1 (by simp [setOfList]) (by simp [setOfList]) hu0V hu1V
    rw [e, dist_self, dist_comm] at h
    linarith [hposdist]
  have hdis : Disjoint ({u0, u1} : Set V3) ({m, s3} : Set V3) := by
    rw [Set.disjoint_left]
    intro a ha
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases ha with rfl | rfl
    · intro h
      rcases h with h | h
      · exact hmne0 h.symm
      · exact hs3ne0 h.symm
    · intro h
      rcases h with h | h
      · exact hmne1 h.symm
      · exact hs3ne1 h.symm
  obtain ⟨t1, t2, t3, t4, ht3, ht4, hsum, hxrep⟩ := by
    have := hxaff'
    rw [AFF_GE_2_2 u0 u1 m s3 hdis] at this
    simpa only [Set.mem_setOf_eq] using this
  have hsum5 : t1 + t2 + (t3 + t4) = 1 := by linarith
  have ht5nonneg : 0 ≤ t3 + t4 := add_nonneg ht3 ht4
  obtain ⟨z, hxrep_z, hzsegS23, hw_z⟩ : ∃ z : V3,
      x = t1 • u0 + t2 • u1 + (t3 + t4) • z ∧
      z ∈ segment ℝ s2 s3 ∧
      2 - (hl [u0, u1]) ^ 2 ≤ ‖z - s1‖ ^ 2 := by
    by_cases ht5z : t3 + t4 = 0
    · have ht3z : t3 = 0 := by linarith
      have ht4z : t4 = 0 := by linarith
      refine ⟨m, ?_, hmsegS23, hw_m⟩
      rw [hxrep, ht3z, ht4z]
      simp
    · have ht5pos : 0 < t3 + t4 := lt_of_le_of_ne ht5nonneg (Ne.symm ht5z)
      have hzseg_m : (t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3
          ∈ segment ℝ m s3 := by
        refine ⟨t3 / (t3 + t4), t4 / (t3 + t4), div_nonneg ht3 ht5pos.le,
          div_nonneg ht4 ht5pos.le, ?_, rfl⟩
        field_simp
      have hzsegS23' : (t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3
          ∈ segment ℝ s2 s3 := by
        obtain ⟨a, b, ha, hb, hab, hzexp⟩ := hzseg_m
        obtain ⟨c, d, hc, hd, hcd, hmexp⟩ := hmsegS23
        refine ⟨a * c, a * d + b, mul_nonneg ha hc,
          add_nonneg (mul_nonneg ha hd) hb, ?_, ?_⟩
        · nlinarith
        · calc (a * c) • s2 + (a * d + b) • s3
              = a • (c • s2 + d • s3) + b • s3 := by module
            _ = a • m + b • s3 := by rw [← hmexp]
            _ = (t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3 := hzexp
      have hw_z' : 2 - (hl [u0, u1]) ^ 2
          ≤ ‖(t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3 - s1‖ ^ 2 := by
        by_cases h2 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2
        · obtain ⟨c, d, hc, hd, hcd, hmexp⟩ := hmsegS23
          obtain ⟨a, b, ha, hb, hab, hzexp⟩ := hzseg_m
          have hmv : m = s2 + d • (s3 - s2) := by
            rw [← hmexp]
            have hc1 : c = 1 - d := by linarith
            rw [hc1]
            module
          have hab1 : a = 1 - b := by linarith
          have hzv : (t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3
              = s2 + (a * d + b) • (s3 - s2) := by
            rw [← hzexp, hmv, hab1]
            module
          have hdlam : d ≤ a * d + b := by nlinarith
          have hmono := p14_norm_mono_segment (x := s1) (s2 := s2) (s3 := s3) hvar
            (μ := d) (ν := a * d + b) hd hdlam
          rw [← hmv, ← hzv] at hmono
          have hsqle : ‖s1 - m‖ ^ 2 ≤
              ‖s1 - ((t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3)‖ ^ 2 := by
            have := mul_self_le_mul_self (norm_nonneg (s1 - m)) hmono
            nlinarith
          calc 2 - (hl [u0, u1]) ^ 2 ≤ ‖m - s1‖ ^ 2 := hw_m
            _ = ‖s1 - m‖ ^ 2 := by rw [norm_sub_rev]
            _ ≤ ‖s1 - ((t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3)‖ ^ 2 := hsqle
            _ = ‖((t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3) - s1‖ ^ 2 := by
                rw [norm_sub_rev]
        · have hge : Real.sqrt 2 ≤ hl (truncateSimplex 2 [u0, u1, u2, u3]) := not_lt.mp h2
          have hm : m = s2 := by
            rw [hmeq, mxi, if_pos hge, ← hs2eq]
          obtain ⟨a, b, ha, hb, hab, hzexp⟩ := hzseg_m
          have hab1 : a = 1 - b := by linarith
          have hzv : (t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3
              = s2 + b • (s3 - s2) := by
            rw [← hzexp, hm, hab1]
            module
          have hmono := p14_norm_mono_segment (x := s1) (s2 := s2) (s3 := s3) hvar
            (μ := 0) (ν := b) (le_refl 0) hb
          have hmono' : ‖s1 - s2‖ ≤
              ‖s1 - ((t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3)‖ := by
            rw [← hzv] at hmono
            simpa using hmono
          have hsqle : ‖s1 - s2‖ ^ 2 ≤
              ‖s1 - ((t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3)‖ ^ 2 := by
            have := mul_self_le_mul_self (norm_nonneg (s1 - s2)) hmono'
            nlinarith
          have hw2 : 2 - (hl [u0, u1]) ^ 2 ≤ ‖s2 - s1‖ ^ 2 := by
            rw [← hm]; exact hw_m
          calc 2 - (hl [u0, u1]) ^ 2 ≤ ‖s2 - s1‖ ^ 2 := hw2
            _ = ‖s1 - s2‖ ^ 2 := by rw [norm_sub_rev]
            _ ≤ ‖s1 - ((t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3)‖ ^ 2 := hsqle
            _ = ‖((t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3) - s1‖ ^ 2 := by
                rw [norm_sub_rev]
      refine ⟨(t3 / (t3 + t4)) • m + (t4 / (t3 + t4)) • s3, ?_, hzsegS23', hw_z'⟩
      rw [hxrep, smul_add, smul_smul, smul_smul]
      field_simp
      module
  have hzK1 : z ∈ voronoiList V [u0, u1] :=
    (CONVEX_VORONOI_LIST V [u0, u1]).segment_subset hs2K1 hs3K1 hzsegS23
  have horth_z : (z - s1) ⬝ᵥ (u1 - u0) = 0 :=
    p14_orth_of_voronoi hs1m hb1 hp hzK1
  have hcone0 : (x - u0) ⬝ᵥ (u1 - u0) ≥
      ‖x - u0‖ * ‖u1 - u0‖ * (hl [u0, u1] / Real.sqrt 2) := by
    rw [dist_eq_norm, dist_eq_norm] at hxr0'
    exact hxr0'
  have ht2 : 0 ≤ t2 := p14_rcone_coeff hs1m hh hhpos hhlt horth_z hsum5 ht5nonneg
    hxrep_z hcone0 hw_z
  have horth_z1 : (z - s1) ⬝ᵥ (u0 - u1) = 0 := by
    have hneg : (u0 : Fin 3 → ℝ) - u1.ofLp
        = -((u1 : Fin 3 → ℝ) - u0.ofLp) := by abel
    rw [hneg, dotProduct_neg, horth_z, neg_zero]
  have hs1m1 : s1 = midpoint ℝ u1 u0 := by
    rw [hs1m, midpoint_comm]
  have hh1 : hl [u0, u1] = ‖s1 - u1‖ := by
    rw [hh]
    have hneg : s1 - u1 = -(s1 - u0) := by
      rw [hs1m, midpoint_eq_smul_add]
      norm_num
      module
    rw [hneg, norm_neg]
  have hcone1 : (x - u1) ⬝ᵥ (u0 - u1) ≥
      ‖x - u1‖ * ‖u0 - u1‖ * (hl [u0, u1] / Real.sqrt 2) := by
    rw [dist_eq_norm, dist_eq_norm] at hxr1'
    exact hxr1'
  have hxrep_z1 : x = t2 • u1 + t1 • u0 + (t3 + t4) • z := by
    rw [hxrep_z]; module
  have ht1 : 0 ≤ t1 := p14_rcone_coeff hs1m1 hh1 hhpos hhlt horth_z1
    (by linarith [hsum5]) ht5nonneg hxrep_z1 hcone1 hw_z
  -- the two Rogers simplices in explicit form
  have hrog : rogers V [u0, u1, u2, u3] = convexHull ℝ ({u0, s1, s2, s3} : Set V3) := by
    have h := ROGERS_EXPLICIT V [u0, u1, u2, u3] hs hp hb
    rw [h, show ({hdV [u0, u1, u2, u3], omegaListN V [u0, u1, u2, u3] 1,
        omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3} : Set V3)
        = {u0, s1, s2, s3} from by
      simp [hdV, hs1eq, hs2eq, hs3eq]]
  obtain ⟨hbswap, hsw1, hsw2, hsw3, -⟩ := p14_swap_pack hs hp hb hhl hsq
  have hrogswap : rogers V [u1, u0, u2, u3] = convexHull ℝ ({u1, s1, s2, s3} : Set V3) := by
    have h := ROGERS_EXPLICIT V [u1, u0, u2, u3] hs hp hbswap
    rw [h, show ({hdV [u1, u0, u2, u3], omegaListN V [u1, u0, u2, u3] 1,
        omegaListN V [u1, u0, u2, u3] 2, omegaListN V [u1, u0, u2, u3] 3} : Set V3)
        = {u1, s1, s2, s3} from by
      simp [hdV, hsw1, hsw2, hsw3, hs1eq, hs2eq, hs3eq]]
  have hzconv : z ∈ convexHull ℝ ({s2, s3} : Set V3) :=
    segment_subset_convexHull (by simp) (by simp) hzsegS23
  have hzrog : z ∈ rogers V [u0, u1, u2, u3] := by
    rw [hrog]
    exact convexHull_mono (by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      tauto) hzconv
  have hzrogswap : z ∈ rogers V [u1, u0, u2, u3] := by
    rw [hrogswap]
    exact convexHull_mono (by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
      tauto) hzconv
  have hsum3 : t1 + t2 + (t3 + t4) = 1 := hsum5
  rcases le_total t2 t1 with hle | hle
  · left
    rw [hrog]
    have hsplit : x = (t1 - t2) • u0 + (2 * t2) • s1 + (t3 + t4) • z := by
      rw [hxrep_z, hs1m, midpoint_eq_smul_add]
      norm_num
      module
    rw [hsplit]
    have hc := convex_convexHull (𝕜 := ℝ) ({u0, s1, s2, s3} : Set V3)
    have hmem := hc.sum_mem (t := Finset.univ)
      (w := fun i : Fin 3 => ![t1 - t2, 2 * t2, t3 + t4] i)
      (z := fun i : Fin 3 => ![u0, s1, z] i)
      (by
        intro i _
        fin_cases i
        · simp; linarith
        · simp; linarith
        · simp; linarith)
      (by simp [Fin.sum_univ_three]; linarith)
      (by
        intro i _
        fin_cases i
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact convexHull_mono (by
            intro y hy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
            tauto) hzconv)
    simpa [Fin.sum_univ_three] using hmem
  · right
    rw [hrogswap]
    have hsplit : x = (t2 - t1) • u1 + (2 * t1) • s1 + (t3 + t4) • z := by
      rw [hxrep_z, hs1m, midpoint_eq_smul_add]
      norm_num
      module
    rw [hsplit]
    have hc := convex_convexHull (𝕜 := ℝ) ({u1, s1, s2, s3} : Set V3)
    have hmem := hc.sum_mem (t := Finset.univ)
      (w := fun i : Fin 3 => ![t2 - t1, 2 * t1, t3 + t4] i)
      (z := fun i : Fin 3 => ![u1, s1, z] i)
      (by
        intro i _
        fin_cases i
        · simp; linarith
        · simp; linarith
        · simp; linarith)
      (by simp [Fin.sum_univ_three]; linarith)
      (by
        intro i _
        fin_cases i
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact convexHull_mono (by
            intro y hy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
            tauto) hzconv)
    simpa [Fin.sum_univ_three] using hmem

/-! ## The two QZKSYKG capstones (QZKSYKG.hl:266-2251) -/

/-- HOL `QZKSYKG1` (QZKSYKG.hl:244-253 concl, proof 266-320): a left action
of a permutation of `0..k-1` on a `barV V 3` list keeps it `barV`, provided
the cell `mcell k V ul` is nonempty.

HL proof shape: `k = 0, 1` — `PERMUTES_TRIVIAL` (`p = id`) +
`LEFT_ACTION_LIST_I`; `k = 4` — `mcell4` unfolding + `YIFVQDV_1`
(itself `sorry`ed in PackingAuto7); `k = 2, 3` — `mcell2`/`mcell3`
unfoldings + `YNHYJIT` (`ynhyjit_p14` above; its i = 2 case is closed by
the 01-swap bridge, i = 3 open).

Status 2026-09-30: still `sorry`ed. The k ≤ 3 cases are unprovable as
encoded (weak `permutes` lets p move tail indices into `getD`-junk slots),
so the frozen statement would need the PA10-style tail-fixedness side
condition; the k = 4 case is the `YIFVQDV_1` giant (full rearrangement
invariance of `barV`).
DISCHARGES: none (`QZKSYKG` has no `pack_concl` interface; the results feed
marchal3/KIZHLTL downstream). -/
theorem QZKSYKG1 {V : Set V3} {ul vl : List V3} {k : ℕ} {p : Equiv.Perm ℕ}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hk : k ∈ ({0, 1, 2, 3, 4} : Set ℕ)) (hne : mcell k V ul ≠ ∅)
    (hperm : permutes p (Set.Icc 0 (k - 1)))
    (hfix : ∀ j : ℕ, k ≤ j → p j = j) (hvl : vl = leftActionList p ul) :
    barV V 3 vl := by
  subst hvl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · -- k = 0: `hfix` forces the identity permutation
    have hp : p = Equiv.refl ℕ :=
      Equiv.ext fun j => hfix j (Nat.zero_le j)
    subst hp
    rw [p14_leftActionList_refl]
    exact hbar
  · -- k = 1: `hperm` fixes 0 and `hfix` fixes the tail
    have h0 : p 0 = 0 := by
      have hmem : (0:ℕ) ∈ Set.Icc 0 (1 - 1) :=
        Set.mem_Icc.mpr ⟨Nat.zero_le _, by norm_num⟩
      have h := (hperm 0).mp hmem
      simpa [Set.mem_Icc] using h
    have hp : p = Equiv.refl ℕ :=
      p14_eqRefl_of_fix h0 (fun j hj => hfix j (by omega))
    subst hp
    rw [p14_leftActionList_refl]
    exact hbar
  · -- k = 2: the 01-swap bridge
    have hm : mcell 2 V ul = mcell2 V ul := (MCELL_EXPLICIT 2 V ul).2.2.1
    rw [hm, mcell2] at hne
    have hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl ul := by
      by_contra hc
      rw [if_neg hc] at hne
      exact hne rfl
    have hperm' : permutes p ({0, 1} : Set ℕ) := by
      intro x
      have hx := hperm x
      simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      omega
    have hfix' : ∀ j : ℕ, 2 ≤ j → p j = j := fun j hj => hfix j (by omega)
    exact (LEFT_ACTION_LIST_1_PROPERTIES_ALT V ul (leftActionList p ul) p hpack hsat
      hbar hperm' hfix' hcond.1 hcond.2 rfl).1
  · -- k = 3: the S₃ left-action kit
    have hm : mcell 3 V ul = mcell3 V ul := (MCELL_EXPLICIT 3 V ul).2.2.2.1
    rw [hm, mcell3] at hne
    have hcond : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl ul := by
      by_contra hc
      rw [if_neg hc] at hne
      exact hne rfl
    have hperm' : permutes p (Set.Icc 0 2) := by simpa using hperm
    have hfix' : ∀ j : ℕ, 3 ≤ j → p j = j := fun j hj => hfix j (by omega)
    exact (LEFT_ACTION_LIST_PROPERTIES hpack hsat hbar hcond.1 hcond.2
      hperm' hfix' rfl).1
  · -- k = 4: nonemptiness of `mcell4` gives `hl ul < sqrt 2`; `YIFVQDV_1`
    have hm : mcell 4 V ul = mcell4 V ul :=
      (MCELL_EXPLICIT 4 V ul).2.2.2.2 (by norm_num)
    rw [hm, mcell4] at hne
    have hhl : hl ul < Real.sqrt 2 := by
      by_contra hc
      rw [if_neg hc] at hne
      exact hne rfl
    have hperm' : permutes p (Set.Icc 0 3) := by simpa using hperm
    exact YIFVQDV_1 V ul 3 p hpack hbar hhl hperm'



end Kepler.Text
