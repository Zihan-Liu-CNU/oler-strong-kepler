module

public import Kepler.Text.Packing.PackDefs.PolytopeGltvhum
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
public import Kepler.Text.Packing.MarchalCells.RadialAnnotations

@[expose] public section

/-!
# Marchal Cells: Radial Cones and Singleton `voronoiList` of Length 3 (`marchal2.hl`, Part 2)

Port of Flyspeck `packing/marchal2.hl` (lines 609–2444):
* Packing-point intersections and 4-point convex hull radiality (`BARV_IMP_u0_IN_V`,
  `ROGERS_INTER_V_LEMMA`, `CONVEX_HULL_4`, `EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1`,
  `U0_NOT_IN_CONVEX_HULL_FROM_ROGERS`).
* Radial-cone containment inside Voronoi cells (`RCONE_GE_TRANS`,
  `RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA`,
  `RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE`).
* Convex hull splitting, affine independence of `barV`, singleton `voronoiList` for
  4-point lists, and furthest-point distance bounds (`CONVEX_HULL_BREAK_KY_LEMMA`,
  `AFF_INDEPENDENT_SET_OF_LIST_BARV`, `VORONOI_LIST_3_SINGLETON_EXPLICIT`,
  `SIMPLEX_FURTHEST_LT_2`, `DIST_BETWEEN_FURTHEST_LT`).
-/

set_option maxHeartbeats 5000000

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## marchal2.hl:609 BARV_IMP_u0_IN_V -/

/-- HOL `BARV_IMP_u0_IN_V` (marchal2.hl:609). -/
theorem BARV_IMP_u0_IN_V (V : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul) (hul : ul = [u0, u1, u2, u3]) :
    u0 ∈ V := by
  have hv : voronoiNondg V ul := hb.2 ul
    ⟨⟨[], by rw [List.append_nil]⟩, by rw [hul]; exact Nat.succ_pos 3⟩
  have hsub : setOfList ul ⊆ V := hv.2.1
  have hmem : u0 ∈ setOfList ul := by rw [hul]; simp [setOfList]
  exact hsub hmem

/-! ## marchal2.hl:626 ROGERS_INTER_V_LEMMA -/

/-- HOL `ROGERS_INTER_V_LEMMA` (marchal2.hl:626): `v ∈ V` inside the Rogers
simplex forces `v = HD ul`.

FILLED (B6c, 2026-10-22), following the HOL proof: `ul = [u0,u1,u2,u3]` with
`u0 = HD ul`; `GLTVHUM_concl` (PA2, `→` direction, applied to `ul` itself)
puts the whole Rogers simplex inside `voronoiClosed V u0`, so for `v ∈ V` we
get `dist v u0 ≤ dist v v = 0`, hence `v = u0`. -/
theorem ROGERS_INTER_V_LEMMA (V : Set V3) (ul : List V3) (v : V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul)
    (_hv : v ∈ V) (_hr : v ∈ rogers V ul) : v = hdV ul := by
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul _hb
  have hu0 : u0 ∈ V := BARV_IMP_u0_IN_V V ul u0 u1 u2 u3 _hs _hp _hb hul
  have htr : truncateSimplex 0 ul = [u0] := by
    rw [hul]; exact (TRUNCATE_SIMPLEX_EXPLICIT_0 u0 u1 u2 u3).2.2.2
  have hgl := (GLTVHUM_concl V u0 v ⟨_hp, _hs⟩ hu0).2 ⟨ul, _hb, _hr, htr⟩
  have hle : dist v u0 ≤ dist v v := hgl v _hv
  rw [dist_self] at hle
  have hdist : dist v u0 = 0 := le_antisymm hle dist_nonneg
  have hveq : v = u0 := dist_eq_zero.mp hdist
  rw [hveq, hul]
  rfl

/-! ## marchal2.hl:669 CONVEX_HULL_4 -/

/-- HOL `CONVEX_HULL_4` (marchal2.hl:669): the four-point hull as the set of
convex weights. -/
theorem CONVEX_HULL_4 (a b c d : V3) :
    convexHull ℝ {a, b, c, d} =
      {z | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧
        t1 + t2 + t3 + t4 = 1 ∧ z = t1 • a + t2 • b + t3 • c + t4 • d} := by
  have hvsub : ({a, b, c, d} : Set V3) ⊆ {z : V3 | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t1 ∧
      0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
      z = t1 • a + t2 • b + t3 • c + t4 • d} := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw ⊢
    rcases hw with rfl | hw
    · exact ⟨1, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, by norm_num, by simp⟩
    rcases hw with rfl | hw
    · exact ⟨0, 1, 0, 0, le_rfl, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
    rcases hw with rfl | hw
    · exact ⟨0, 0, 1, 0, le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
    rcases hw with rfl
    exact ⟨0, 0, 0, 1, le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
  have hvconv : Convex ℝ {z : V3 | ∃ t1 t2 t3 t4 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧
      0 ≤ t4 ∧ t1 + t2 + t3 + t4 = 1 ∧ z = t1 • a + t2 • b + t3 • c + t4 • d} := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    obtain ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, hxsum, rfl⟩ := hx
    obtain ⟨y1, y2, y3, y4, hy1, hy2, hy3, hy4, hysum, rfl⟩ := hy
    have e1 : u * (x1 + x2 + x3 + x4) = u := by rw [hxsum, mul_one]
    have e2 : v * (y1 + y2 + y3 + y4) = v := by rw [hysum, mul_one]
    have e3 : (u * x1 + v * y1) + (u * x2 + v * y2) + (u * x3 + v * y3)
        + (u * x4 + v * y4)
        = u * (x1 + x2 + x3 + x4) + v * (y1 + y2 + y3 + y4) := by ring
    refine ⟨u * x1 + v * y1, u * x2 + v * y2, u * x3 + v * y3, u * x4 + v * y4,
      add_nonneg (mul_nonneg hu hx1) (mul_nonneg hv hy1),
      add_nonneg (mul_nonneg hu hx2) (mul_nonneg hv hy2),
      add_nonneg (mul_nonneg hu hx3) (mul_nonneg hv hy3),
      add_nonneg (mul_nonneg hu hx4) (mul_nonneg hv hy4),
      by rw [e3, e1, e2]; exact huv,
      by simp only [add_smul, smul_add, smul_smul]; abel⟩
  have hconv := convex_convexHull (𝕜 := ℝ) (s := ({a, b, c, d} : Set V3))
  have ha_mem : a ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hb_mem : b ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hc_mem : c ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  have hd_mem : d ∈ convexHull ℝ {a, b, c, d} := subset_convexHull ℝ _ (by simp)
  refine Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · simp only [Set.mem_setOf_eq] at hz ⊢
    exact convexHull_min hvsub hvconv hz
  · simp only [Set.mem_setOf_eq] at hz ⊢
    obtain ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, rfl⟩ := hz
    rcases eq_or_ne (t3 + t4) 0 with h0 | h0
    · have h3 : t3 = 0 := by linarith [h0, ht4]
      have h4 : t4 = 0 := by linarith [h0, ht3]
      rw [h3, h4, add_zero, add_zero] at htsum
      rw [h3, h4, zero_smul, zero_smul, add_zero, add_zero]
      exact hconv ha_mem hb_mem ht1 ht2 htsum
    · have hS : 0 < t3 + t4 := by positivity
      have hn_mem : (t3 / (t3 + t4)) • c + (t4 / (t3 + t4)) • d
          ∈ convexHull ℝ {a, b, c, d} :=
        hconv hc_mem hd_mem (div_nonneg ht3 hS.le) (div_nonneg ht4 hS.le)
          (by field_simp)
      have hm_mem : (t2 / (t2 + t3 + t4)) • b
            + ((t3 + t4) / (t2 + t3 + t4)) •
              ((t3 / (t3 + t4)) • c + (t4 / (t3 + t4)) • d)
          ∈ convexHull ℝ {a, b, c, d} :=
        hconv hb_mem hn_mem (div_nonneg ht2 (by linarith)) (by positivity)
          (by field_simp [show (t2 + t3 + t4 : ℝ) ≠ 0 by linarith]; ring)
      have hz2 : t1 • a + (t2 • b + t3 • c + t4 • d)
          = t1 • a + (t2 + t3 + t4) • ((t2 / (t2 + t3 + t4)) • b
            + ((t3 + t4) / (t2 + t3 + t4)) •
              ((t3 / (t3 + t4)) • c + (t4 / (t3 + t4)) • d)) := by
        congr 1
        simp only [smul_add, smul_smul]
        field_simp [show (t2 + t3 + t4 : ℝ) ≠ 0 by linarith]
        abel
      have hz3 : t1 • a + t2 • b + t3 • c + t4 • d
          = t1 • a + (t2 • b + t3 • c + t4 • d) := by abel
      rw [hz3, hz2]
      exact hconv ha_mem hm_mem ht1 (by positivity) (by linarith)

/-! ## marchal2.hl:681 REAL_LE_DIV_SIMPLIFY_KY_LEMMA -/

/-- HOL `REAL_LE_DIV_SIMPLIFY_KY_LEMMA` (marchal2.hl:681). -/
theorem REAL_LE_DIV_SIMPLIFY_KY_LEMMA (a b c : ℝ) (ha : 0 < a) (hb : b ≤ c / a) :
    a * b ≤ c := by
  have h := (le_div_iff₀ ha).mp hb
  linarith [h, mul_comm a b]

/-! ## marchal2.hl:697 EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1 -/

/-- HOL `EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1` (marchal2.hl:697): `a` off the
face `{b,c,d}` sees the tetrahedron escaped at every radius (separation
functional + outward ray). -/
theorem EVENTUALLY_RADIAL_CONVEX_HULL_4_sub1 (a b c d : V3)
    (ha : a ∉ convexHull ℝ {b, c, d}) :
    eventuallyRadial_p12 a (convexHull ℝ {a, b, c, d}) := by
  have hfin : ({b, c, d} : Set V3).Finite := by
    refine Set.Finite.insert b ?_
    refine Set.Finite.insert c ?_
    exact by simp
  have hc : IsClosed (convexHull ℝ {b, c, d}) :=
    (Set.Finite.isCompact_convexHull ℝ hfin).isClosed
  obtain ⟨f, u, hseple, hfau⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (s := ({b, c, d} : Set V3))) hc ha
  -- hseple : ∀ a ∈ hull{b,c,d}, f a < u;  hfau : f a < u
  have hfb : f b < u := hseple b (subset_convexHull ℝ _ (by simp))
  have hfc : f c < u := hseple c (subset_convexHull ℝ _ (by simp))
  have hfd : f d < u := hseple d (subset_convexHull ℝ _ (by simp))
  have hfab : f (a - b) = f a - f b := by rw [map_sub]
  have hw : 0 < f (a - b) := by rw [hfab]; linarith
  have hsep : ∀ z ∈ convexHull ℝ ({a, b, c, d} : Set V3), f z ≤ f a := by
    intro z hz
    rw [CONVEX_HULL_4 a b c d] at hz
    simp only [Set.mem_setOf_eq] at hz
    obtain ⟨t1, t2, t3, t4, m1, m2, m3, m4, msum, rfl⟩ := hz
    have hv : f (t1 • a + t2 • b + t3 • c + t4 • d)
        = t1 * f a + t2 * f b + t3 * f c + t4 * f d := by simp
    have key : 0 ≤ t2 * (f a - f b) + t3 * (f a - f c) + t4 * (f a - f d) := by
      have e1 := mul_nonneg m2 (by linarith : 0 ≤ f a - f b)
      have e2 := mul_nonneg m3 (by linarith : 0 ≤ f a - f c)
      have e3 := mul_nonneg m4 (by linarith : 0 ≤ f a - f d)
      linarith
    have hrew : t1 * f a + t2 * f b + t3 * f c + t4 * f d
        = f a - (t2 * (f a - f b) + t3 * (f a - f c) + t4 * (f a - f d)) := by
      have ht1' : t1 = 1 - t2 - t3 - t4 := by linarith
      rw [ht1']
      ring
    rw [hv, hrew]
    linarith [key]
  refine ⟨0, by norm_num, ?_⟩
  intro ε hε
  have hab_ne : a ≠ b := by
    intro e
    apply ha
    rw [e]
    exact subset_convexHull ℝ _ (by simp : (b : V3) ∈ ({b, c, d} : Set V3))
  have hnorm : 0 < ‖a - b‖ := by
    by_contra h0
    push_neg at h0
    have h0' : a - b = 0 := norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _))
    exact hab_ne (sub_eq_zero.1 h0')
  have hδpos : 0 < min ε 1 / (2 * ‖a - b‖) := by positivity
  refine ⟨a + (min ε 1 / (2 * ‖a - b‖)) • (a - b), by simp, ?_, ?_⟩
  · have hdd : dist (a + (min ε 1 / (2 * ‖a - b‖)) • (a - b)) a
        = min ε 1 / (2 * ‖a - b‖) * ‖a - b‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδpos]
    rw [hdd]
    have hsum2 : min ε 1 / (2 * ‖a - b‖) * ‖a - b‖ = min ε 1 / 2 := by
      field_simp [hnorm.ne]
    have hdiv : min ε 1 / 2 ≤ min ε 1 :=
      div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)
    rw [hsum2]
    exact le_trans (le_trans hdiv (min_le_left ε 1)) (by linarith)
  · intro hin
    have hvout : f (a + (min ε 1 / (2 * ‖a - b‖)) • (a - b))
        = f a + min ε 1 / (2 * ‖a - b‖) * f (a - b) := by
      rw [map_add, map_smul]; ring
    have hbound : f (a + (min ε 1 / (2 * ‖a - b‖)) • (a - b)) ≤ f a := hsep _ hin
    rw [hvout] at hbound
    have hpos : 0 < min ε 1 / (2 * ‖a - b‖) * f (a - b) := mul_pos hδpos hw
    linarith [hpos]

/-! ## marchal2.hl:1014 U0_NOT_IN_CONVEX_HULL_FROM_ROGERS -/

/-- HOL `U0_NOT_IN_CONVEX_HULL_FROM_ROGERS` (marchal2.hl:1014): the first
vertex is not in the hull of the three omega points. Follows the HOL route:
each omega point lies in the convex cell `voronoiList V (truncate 1 ul)`
(`OMEGA_LIST_N_IN_VORONOI_LIST_GEN`), so the hull does too
(`Convex.convexHull_eq`); head membership would put `u0` in
`voronoiClosed V u1`, forcing `dist u0 u1 = 0` and contradicting the
1-truncation dimension `MHFTTZN1` (`p12_barV_head_tail_ne`). -/
theorem U0_NOT_IN_CONVEX_HULL_FROM_ROGERS (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul) :
    hdV ul ∉ convexHull ℝ {omegaListN V ul 1, omegaListN V ul 2,
      omegaListN V ul 3} := by
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul _hb
  subst hul
  have hu0V : u0 ∈ V := BARV_IMP_u0_IN_V V [u0, u1, u2, u3] u0 u1 u2 u3 _hs _hp _hb rfl
  have hu01 : u0 ≠ u1 := p12_barV_head_tail_ne _hp _hb
  have hω1 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 1 1 _hp _hs _hb
    (by norm_num) (by norm_num)
  have hω2 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 1 2 _hp _hs _hb
    (by norm_num) (by norm_num)
  have hω3 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN V [u0, u1, u2, u3] 3 1 3 _hp _hs _hb
    (by norm_num) (by norm_num)
  have hVL : convexHull ℝ (voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]))
      = voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]) :=
    (CONVEX_VORONOI_LIST _ _).convexHull_eq
  have hsub : {omegaListN V [u0, u1, u2, u3] 1, omegaListN V [u0, u1, u2, u3] 2,
        omegaListN V [u0, u1, u2, u3] 3}
      ⊆ voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hω1
    · exact hω2
    · exact hω3
  have hhull : convexHull ℝ {omegaListN V [u0, u1, u2, u3] 1,
        omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3}
      ⊆ voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]) := by
    rw [← hVL]
    exact convexHull_mono hsub
  intro hcon
  have hu0mem : u0 ∈ voronoiList V (truncateSimplex 1 [u0, u1, u2, u3]) :=
    hhull hcon
  have hu0vc : u0 ∈ voronoiClosed V u1 := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2, voronoiList, voronoiSet,
      Set.mem_sInter] at hu0mem
    exact hu0mem _ ⟨u1, by simp [setOfList], rfl⟩
  have h0 := hu0vc u0 hu0V
  rw [dist_self] at h0
  exact hu01 (dist_eq_zero.1 (le_antisymm h0 dist_nonneg))

/-! ## marchal2.hl:1151 RADIAL_VS_RADIAL_NORM -/

/-- HOL `RADIAL_VS_RADIAL_NORM` (marchal2.hl:1151), for the reconstructed
radial annotations. -/
theorem RADIAL_VS_RADIAL_NORM (r : ℝ) (x : V3) (C : Set V3) :
    radial_p12 r x C ↔ radialNorm_p12 r x C := by
  constructor <;> rintro ⟨hr0, h⟩
  · refine ⟨hr0, fun ε hε => ?_⟩
    obtain ⟨u, hu1, hu2, hu3⟩ := h ε hε
    exact ⟨u, ⟨hu1, hu2⟩, hu3⟩
  · refine ⟨hr0, fun ε hε => ?_⟩
    obtain ⟨u, hu, hu3⟩ := h ε hε
    exact ⟨u, hu.1, hu.2, hu3⟩

/-! ## marchal2.hl:1161 EVENTUALLY_RADIAL_INTER -/

/-- HOL `EVENTUALLY_RADIAL_INTER` (marchal2.hl:1161): the witness for `C`
already witnesses `C ∩ C'`. -/
theorem EVENTUALLY_RADIAL_INTER (x : V3) (C C' : Set V3)
    (h : eventuallyRadial_p12 x C) (_h' : eventuallyRadial_p12 x C') :
    eventuallyRadial_p12 x (C ∩ C') := by
  obtain ⟨r, hr0, hr⟩ := h
  refine ⟨r, hr0, fun ε hε => ?_⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := hr ε hε
  exact ⟨u, hu1, hu2, fun hmem => hu3 hmem.1⟩

/-! ## marchal2.hl:1242 SET_EQ_LEMMA -/

/-- HOL `SET_EQ_LEMMA` (marchal2.hl:1242). -/
theorem SET_EQ_LEMMA (A B : Set V3) :
    A = B ↔ ∀ x, (x ∈ A → x ∈ B) ∧ (x ∈ B → x ∈ A) := by
  constructor
  · intro h x
    subst h
    exact ⟨fun mm => mm, fun mm => mm⟩
  · intro h
    exact Set.ext fun x => ⟨fun m => (h x).1 m, fun m => (h x).2 m⟩

/-! ## marchal2.hl:1245 SET_OF_0_TO_3 -/

/-- HOL `SET_OF_0_TO_3` (marchal2.hl:1245). -/
theorem SET_OF_0_TO_3 : {j : ℕ | j < 4} = {0, 1, 2, 3} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-! ## marchal2.hl:1260 SET_OF_0_TO_2 -/

/-- HOL `SET_OF_0_TO_2` (marchal2.hl:1260). -/
theorem SET_OF_0_TO_2 : {j : ℕ | j ≤ 2} = {0, 1, 2} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-! ## marchal2.hl:1273 ZERO_LT_SQRT_2 -/

/-- HOL `ZERO_LT_SQRT_2` (marchal2.hl:1273). -/
theorem ZERO_LT_SQRT_2 : (1 : ℝ) < Real.sqrt 2 := by
  have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
  rw [h1]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)

/-! ## marchal2.hl:1284 RCONE_GE_TRANS -/

/-- HOL `RCONE_GE_TRANS` (marchal2.hl:1284): membership persists along the
ray `a + t • r`. -/
theorem RCONE_GE_TRANS (a b : V3) (r : ℝ) (x : V3) (t : ℝ) (h0 : 0 ≤ t)
    (hx : a + x ∈ rconeGe a b r) : a + t • x ∈ rconeGe a b r := by
  simp only [rconeGe, Set.mem_setOf_eq] at hx ⊢
  have hdx : dist (a + x) a = ‖x‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hdx2 : dist (a + t • x) a = t * ‖x‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg h0]
  have hx' : x ⬝ᵥ (b - a) ≥ ‖x‖ * dist b a * r := by
    have h := hx
    simp only [add_sub_cancel_left] at h
    rw [hdx] at h
    exact h
  have hdot : (a + t • x - a) ⬝ᵥ (b - a) = t * (x ⬝ᵥ (b - a)) := by
    simp
    ring
  have e1 : t * (x ⬝ᵥ (b - a)) ≥ t * (‖x‖ * dist b a * r) :=
    mul_le_mul_of_nonneg_left hx' h0
  have hrs : t * ‖x‖ * dist b a * r = t * (‖x‖ * dist b a * r) := by ring
  rw [hdot, hdx2, hrs]
  exact e1

/-! ### Private inner-algebra kit for the two rcone/voronoi giants

The `⬝ᵥ` dot on `V3` coerces through `WithLp`, so rewriting inside dot
arguments is shape-fragile; all algebra below is carried out in `inner ℝ`
(native `V3` arguments) and bridged back with `inner_eq_dot`. -/

/-- Pythagoras on the inner product. -/
private theorem p12_pythI {u v : V3} (h : inner ℝ u v = 0) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, h]
  ring

/-- Real-linearity of `inner ℝ` in the left argument. -/
private theorem p12_hsmL (t : ℝ) (u v : V3) : inner ℝ (t • u) v = t * inner ℝ u v :=
  (inner_smul_real_left u v t).trans (smul_eq_mul t (inner ℝ u v))

/-- Real-linearity of `inner ℝ` in the right argument. -/
private theorem p12_hsmR (t : ℝ) (u v : V3) : inner ℝ u (t • v) = t * inner ℝ u v :=
  (inner_smul_real_right u v t).trans (smul_eq_mul t (inner ℝ u v))

/-! ## marchal2.hl:1302 RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA -/

/-- HOL `RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA` (marchal2.hl:1302).
CLOSED 2026-09-30 (PA12 lane): the foot of the perpendicular from `x` to the
line `affineSpan {a, b}` is `a + t • (b - a)` with
`t = ((x - a) ⬝ᵥ (b - a)) / ((b - a) ⬝ᵥ (b - a))`; `t < 0` contradicts the cone
bound, `t > 1` contradicts the Voronoi cell (`‖x - a‖ ≤ ‖x - b‖` vs
Pythagoras). -/
theorem RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA (a b : V3) (r : ℝ)
    (x : V3) (V : Set V3) (hr : 0 < r) (hab : a ≠ b) (ha : a ∈ V) (hb : b ∈ V)
    (hx : x ∈ rconeGe a b r ∩ voronoiClosed V a) :
    ∃ s, s ∈ convexHull ℝ {a, b} ∧ (x - s) ⬝ᵥ (a - b) = 0 := by
  obtain ⟨hcone0, hcell0⟩ := hx
  have hcone : (x - a) ⬝ᵥ (b - a) ≥ dist x a * dist b a * r := hcone0
  have hcell : ∀ w ∈ V, dist x a ≤ dist x w := hcell0
  -- inner kit
  have hconeI : inner ℝ (x - a) (b - a) ≥ dist x a * dist b a * r := by
    rw [inner_eq_dot]; exact hcone
  have hDposI : (0 : ℝ) < inner ℝ (b - a) (b - a) := by
    have h := real_inner_self_eq_norm_sq (b - a)
    rw [h]
    have h2 : ((b - a : V3)) ≠ 0 := by
      intro h0
      exact hab (sub_eq_zero.mp h0).symm
    exact pow_pos (norm_pos_iff.mpr h2) 2
  have hnum : (0 : ℝ) ≤ inner ℝ (x - a) (b - a) :=
    le_trans (by positivity) hconeI
  set t : ℝ := inner ℝ (x - a) (b - a) / inner ℝ (b - a) (b - a) with htdef
  have htkeyI : inner ℝ (x - a) (b - a) = t * inner ℝ (b - a) (b - a) := by
    rw [htdef]
    field_simp
  have ht0 : (0 : ℝ) ≤ t := div_nonneg hnum hDposI.le
  by_cases htn : t < 0
  · -- t < 0 contradicts the cone bound
    exfalso
    have hneg : inner ℝ (x - a) (b - a) < 0 := by
      rw [htkeyI]
      exact mul_neg_of_neg_of_pos htn hDposI
    linarith
  by_cases htt : t < 1
  · -- 0 ≤ t ≤ 1: the segment membership goes through
    refine ⟨a + t • (b - a), ?_, ?_⟩
    · rw [p12_hull_pair]
      refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
      module
    · -- orthogonality
      have horthI : inner ℝ (x - (a + t • (b - a))) (b - a) = 0 := by
        have hdec : x - (a + t • (b - a)) = (x - a) - t • (b - a) := by abel
        rw [hdec, inner_sub_left, p12_hsmL t, htkeyI]
        ring
      have hb := inner_eq_dot (x - (a + t • (b - a))) (a - b)
      have hAB : inner ℝ (x - (a + t • (b - a))) (a - b) = 0 := by
        rw [show (a - b : V3) = -(b - a) from (neg_sub b a).symm, inner_neg_right,
          horthI, neg_zero]
      exact hb.symm.trans hAB
  · -- t ≥ 1: the Voronoi cell gives ‖x-a‖ ≤ ‖x-b‖, Pythagoras gives the opposite
    exfalso
    have hle : dist x a ≤ dist x b := hcell b hb
    have hle2 : ‖x - a‖ ^ 2 ≤ ‖x - b‖ ^ 2 := by
      have h3 := hle
      rw [dist_eq_norm x a, dist_eq_norm x b] at h3
      refine sq_le_sq.2 ?_
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact h3
    have hxsd : inner ℝ (x - (a + t • (b - a))) (b - a) = 0 := by
      have hdec : x - (a + t • (b - a)) = (x - a) - t • (b - a) := by abel
      rw [hdec, inner_sub_left, p12_hsmL t, htkeyI]
      ring
    have hsqA : ‖x - a‖ ^ 2
        = ‖x - (a + t • (b - a))‖ ^ 2 + t ^ 2 * inner ℝ (b - a) (b - a) := by
      have h1 := p12_pythI (u := x - (a + t • (b - a))) (v := t • (b - a))
        (by rw [p12_hsmR t, hxsd, mul_zero])
      have h2 : ‖t • (b - a)‖ ^ 2 = t ^ 2 * inner ℝ (b - a) (b - a) := by
        rw [← real_inner_self_eq_norm_sq, p12_hsmR t, p12_hsmL t]
        ring
      rw [show x - a = (x - (a + t • (b - a))) + t • (b - a) from by abel]
      rw [h1, h2]
    have hsqB : ‖x - b‖ ^ 2
        = ‖x - (a + t • (b - a))‖ ^ 2 + (1 - t) ^ 2 * inner ℝ (b - a) (b - a) := by
      have h3 : ((a + t • (b - a)) - b : V3) = -((1 - t) • (b - a)) := by
        simp only [sub_smul, one_smul]
        abel
      have hvec : x - b = (x - (a + t • (b - a))) + ((a + t • (b - a)) - b) := by abel
      have hside : inner ℝ (x - (a + t • (b - a))) ((a + t • (b - a)) - b) = 0 := by
        rw [h3, inner_neg_right, p12_hsmR (1 - t), hxsd, mul_zero, neg_zero]
      have h1 := p12_pythI (u := x - (a + t • (b - a))) (v := (a + t • (b - a)) - b) hside
      have h2 : ‖(a + t • (b - a)) - b‖ ^ 2
          = (1 - t) ^ 2 * inner ℝ (b - a) (b - a) := by
        rw [h3, norm_neg, ← real_inner_self_eq_norm_sq, p12_hsmR (1 - t),
          p12_hsmL (1 - t)]
        ring
      rw [hvec, h1, h2]
    have hsq : t ^ 2 * inner ℝ (b - a) (b - a)
        ≤ (1 - t) ^ 2 * inner ℝ (b - a) (b - a) := by
      rw [hsqA, hsqB] at hle2
      linarith
    nlinarith [mul_pos hDposI (show (0:ℝ) < 2 * t - 1 by linarith)]

/-! ## marchal2.hl:1440 RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE -/

/-- HOL `RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE` (marchal2.hl:1440).
CLOSED 2026-09-30 (PA12 lane): with the projection point `s` of the
`RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA` written as
`s = (1 - t) • a + t • b` (`t ∈ [0,1]`), the orthogonality `(x - s) ⬝ᵥ (a - b) = 0`
gives `(x - a) ⬝ᵥ (b - a) = t ‖b - a‖²`, `(x - b) ⬝ᵥ (a - b) = (1 - t) ‖b - a‖²`
and the Pythagorean splits `‖x - a‖² = ‖x - s‖² + t²‖b - a‖²`,
`‖x - b‖² = ‖x - s‖² + (1 - t)²‖b - a‖²`; the Voronoi cell membership
(`dist x a ≤ dist x b`, i.e. `t ≤ 1 - t`) then yields
`t ‖x - b‖ ≤ (1 - t) ‖x - a‖`, and chaining with the `rconeGe a b r` bound
finishes (degenerate cases `t = 0` forcing `x = a`, and `x = b` forcing
`a = b`, handled separately). -/
theorem RCONEGE_INTER_VORONOI_CLOSED_IMP_RCONEGE (V : Set V3) (a b : V3) (r : ℝ)
    (x : V3) (hp : Packing V) (hs : saturated V) (ha : a ∈ V) (hb : b ∈ V)
    (hab : a ≠ b) (hr : 0 < r) (hrle : r ≤ 1)
    (hx1 : x ∈ rconeGe a b r) (hx2 : x ∈ voronoiClosed V a) :
    x ∈ rconeGe b a r := by
  suffices key : (x - b) ⬝ᵥ (a - b) ≥ dist x b * dist a b * r by
    simpa only [rconeGe, Set.mem_setOf_eq] using key
  obtain ⟨s, hs_seg, hs_orth0⟩ := RCONE_GE_INTER_VORONOI_CLOSED_PROJECTION_KY_LEMMA
    a b r x V hr hab ha hb ⟨hx1, hx2⟩
  rw [p12_hull_pair] at hs_seg
  obtain ⟨u, t, hu, ht0, huw, hs_vec⟩ := hs_seg
  have hu' : u = 1 - t := by linarith
  have hcell : ∀ w ∈ V, dist x a ≤ dist x w := hx2
  -- inner kit
  have hsI : inner ℝ (x - s) (b - a) = 0 := by
    have h1 : inner ℝ (x - s) (b - a) = -inner ℝ (x - s) (a - b) := by
      rw [show (b - a : V3) = -(a - b) from (neg_sub a b).symm, inner_neg_right]
    have h2 : inner ℝ (x - s) (a - b) = 0 :=
      (inner_eq_dot (x - s) (a - b)).trans hs_orth0
    rw [h1, h2, neg_zero]
  have hconeI : inner ℝ (x - a) (b - a) ≥ dist x a * dist b a * r := by
    rw [inner_eq_dot]; exact hx1
  have hDposI : (0 : ℝ) < inner ℝ (b - a) (b - a) := by
    have h := real_inner_self_eq_norm_sq (b - a)
    rw [h]
    have h2 : ((b - a : V3)) ≠ 0 := by
      intro h0
      exact hab (sub_eq_zero.mp h0).symm
    exact pow_pos (norm_pos_iff.mpr h2) 2
  have hsa : s - a = t • (b - a) := by
    rw [← hs_vec, hu']
    module
  have hsb : s - b = -(u • (b - a)) := by
    rw [← hs_vec, hu']
    module
  -- F1 : inner (x - a) (b - a) = t * inner (b - a) (b - a)
  have hF1I : inner ℝ (x - a) (b - a) = t * inner ℝ (b - a) (b - a) := by
    have hdec : x - a = (x - s) + (s - a) := by abel
    rw [hdec, inner_add_left, hsI, hsa, p12_hsmL t]
    ring
  -- Pythagoras squares
  have hpytA : ‖x - a‖ ^ 2 = ‖x - s‖ ^ 2 + t ^ 2 * inner ℝ (b - a) (b - a) := by
    have hside : inner ℝ (x - s) (s - a) = 0 := by
      rw [hsa, p12_hsmR t, hsI, mul_zero]
    have h1 := p12_pythI (u := x - s) (v := s - a) hside
    have h2 : ‖t • (b - a)‖ ^ 2 = t ^ 2 * inner ℝ (b - a) (b - a) := by
      rw [← real_inner_self_eq_norm_sq, p12_hsmR t, p12_hsmL t]
      ring
    rw [show x - a = (x - s) + (s - a) from by abel]
    rw [h1, hsa, h2]
  have hpytB : ‖x - b‖ ^ 2 = ‖x - s‖ ^ 2 + u ^ 2 * inner ℝ (b - a) (b - a) := by
    have hside : inner ℝ (x - s) (s - b) = 0 := by
      rw [hsb, inner_neg_right, p12_hsmR u, hsI, mul_zero, neg_zero]
    have h1 := p12_pythI (u := x - s) (v := s - b) hside
    have h2 : ‖-(u • (b - a))‖ ^ 2 = u ^ 2 * inner ℝ (b - a) (b - a) := by
      rw [norm_neg, ← real_inner_self_eq_norm_sq, p12_hsmR u, p12_hsmL u]
      ring
    rw [show x - b = (x - s) + (s - b) from by abel]
    rw [h1, hsb, h2]
  -- the cell gives t ≤ u
  have htu : t ≤ u := by
    have h3 := hcell b hb
    rw [dist_eq_norm x a, dist_eq_norm x b] at h3
    have h6 : ‖x - a‖ ^ 2 ≤ ‖x - b‖ ^ 2 := by
      refine sq_le_sq.2 ?_
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact h3
    rw [hpytA, hpytB] at h6
    by_contra hcon
    push_neg at hcon
    have h8 : u ^ 2 < t ^ 2 := sq_lt_sq' (by linarith [hu, ht0]) hcon
    have h9 : u ^ 2 * inner ℝ (b - a) (b - a)
        < t ^ 2 * inner ℝ (b - a) (b - a) :=
      mul_lt_mul_of_pos_right h8 hDposI
    linarith
  -- eliminate x = b
  have hxb : (x : V3) ≠ b := by
    intro he
    have h := hcell b hb
    rw [he, dist_self] at h
    exact hab (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm
  rcases eq_or_ne t 0 with htz | htnz
  · -- t = 0 → x = a; the key is then just r ≤ 1
    have h1 : inner ℝ (x - a) (b - a) = 0 := by rw [hF1I, htz, zero_mul]
    have hxa : x = a := by
      have h2 : dist x a = 0 := by
        by_contra hc
        have h3 : (0:ℝ) < dist x a * dist b a * r := by
          refine mul_pos (mul_pos (lt_of_le_of_ne dist_nonneg ?_)
            (dist_pos.mpr (fun he => hab he.symm))) hr
          intro he
          exact hc he.symm
        linarith
      exact dist_eq_zero.mp h2
    rw [hxa, dist_eq_norm a b]
    -- goal: (a - b) ⬝ᵥ (a - b) ≥ ‖a - b‖ * ‖a - b‖ * r
    have hfin : ‖a - b‖ * ‖a - b‖ * r ≤ inner ℝ (a - b) (a - b) := by
      have hd : inner ℝ (a - b) (a - b) = ‖a - b‖ * ‖a - b‖ := by
        rw [show (a - b : V3) = -(b - a) from (neg_sub b a).symm, inner_neg_right,
          inner_neg_left, neg_neg, real_inner_self_eq_norm_sq, norm_neg,
          norm_sub_rev b a, pow_two]
      have h11 : ‖a - b‖ * ‖a - b‖ * r ≤ ‖a - b‖ * ‖a - b‖ := by
        nlinarith [hrle, sq_nonneg ‖a - b‖]
      exact le_trans h11 (le_of_eq hd.symm)
    exact hfin.trans (inner_eq_dot (a - b) (a - b)).le
  · -- main chain
    have htp : (0 : ℝ) < t := lt_of_le_of_ne ht0 (Ne.symm htnz)
    have hsq2 : (t * ‖x - b‖) ^ 2 ≤ (u * ‖x - a‖) ^ 2 := by
      rw [mul_pow, mul_pow, hpytB, hpytA]
      nlinarith [htu, sq_nonneg t, sq_nonneg u, sq_nonneg ‖x - s‖,
        mul_nonneg (sub_nonneg.mpr htu) (add_nonneg hu ht0)]
    have hkey2 : t * ‖x - b‖ ≤ u * ‖x - a‖ :=
      le_of_sq_le_sq hsq2 (mul_nonneg hu (norm_nonneg _))
    have hrpos : (0:ℝ) ≤ ‖b - a‖ * r := mul_nonneg (norm_nonneg _) hr.le
    have h8I : ‖x - a‖ * ‖b - a‖ * r ≤ t * inner ℝ (b - a) (b - a) := by
      have hd1 : dist x a = ‖x - a‖ := dist_eq_norm x a
      have hd2 : dist b a = ‖b - a‖ := dist_eq_norm b a
      have hc := hconeI.le
      rw [hd1, hd2] at hc
      exact hc.trans hF1I.le
    have hstep1 : t * ‖x - b‖ * (‖b - a‖ * r) ≤ u * ‖x - a‖ * (‖b - a‖ * r) :=
      mul_le_mul_of_nonneg_right hkey2 hrpos
    have hstep2 : u * ‖x - a‖ * (‖b - a‖ * r) ≤ u * (t * inner ℝ (b - a) (b - a)) := by
      have h2d : u * ‖x - a‖ * (‖b - a‖ * r)
          = u * (‖x - a‖ * ‖b - a‖ * r) := by ring
      rw [h2d]
      exact mul_le_mul_of_nonneg_left h8I hu
    have hstep3 : t * ‖x - b‖ * (‖b - a‖ * r) ≤ u * (t * inner ℝ (b - a) (b - a)) :=
      le_trans hstep1 hstep2
    have hgoalI : ‖x - b‖ * (‖b - a‖ * r) ≤ u * inner ℝ (b - a) (b - a) := by
      nlinarith [hstep3, htp, hu, ht0]
    have hgoalI' : dist x b * dist a b * r ≤ u * inner ℝ (b - a) (b - a) := by
      rw [dist_eq_norm x b, dist_eq_norm a b, norm_sub_rev a b, mul_assoc]
      exact hgoalI
    have hsI2 : inner ℝ (x - s) (a - b) = 0 := by
      rw [show (a - b : V3) = -(b - a) from (neg_sub b a).symm, inner_neg_right, hsI,
        neg_zero]
    have h1 : inner ℝ (x - b) (a - b) = u * inner ℝ (b - a) (b - a) := by
      have hdec : x - b = (x - s) + (s - b) := by abel
      rw [hdec, inner_add_left, hsI2, hsb, inner_neg_left, p12_hsmL u]
      rw [show (a - b : V3) = -(b - a) from (neg_sub b a).symm, inner_neg_right]
      ring
    have hA : inner ℝ (x - b) (a - b) = u * inner ℝ (b - a) (b - a) := h1
    have hKeyLHS : (x - b) ⬝ᵥ (a - b) = u * ((b - a) ⬝ᵥ (b - a)) :=
      (inner_eq_dot (x - b) (a - b)).symm.trans
        (hA.trans (congrArg (fun r => u * r) (inner_eq_dot (b - a) (b - a)).symm))
    have hmid : dist x b * dist a b * r ≤ u * ((b - a) ⬝ᵥ (b - a)) :=
      hgoalI'.trans (mul_le_mul_of_nonneg_left (inner_eq_dot (b - a) (b - a)).le hu)
    have hgoalD : dist x b * dist a b * r ≤ (x - b) ⬝ᵥ (a - b) :=
      hmid.trans hKeyLHS.symm.le
    exact hgoalD

/-! ## marchal2.hl:1693 OMEGA_LIST_1_EXPLICIT_NEW -/

/-- HOL `OMEGA_LIST_1_EXPLICIT_NEW` (marchal2.hl:1693): explicit circumcenter
formula for `omegaListN V ul 1` under the sharp bound `hl [a, b] < √2`,
discharged directly via `XNHPWAB1`. -/
theorem OMEGA_LIST_1_EXPLICIT_NEW (a b c d : V3) (V : Set V3) (ul : List V3)
    (_hs : saturated V) (_hp : Packing V) (hb : barV V 3 ul)
    (hul : ul = [a, b, c, d]) (hh : hl [a, b] < Real.sqrt 2) :
    omegaListN V ul 1 = circumcenter {a, b} := by
  rw [hul] at hb ⊢
  have hb1 : barV V 1 [a, b] := by
    simpa using BARV_INITIAL_SUBLIST V 3 [a, b, c, d] [a, b] hb
      (INITIAL_SUBLIST_APPEND [a, b] [c, d]) (by simp)
  have h1 : omegaListN V [a, b, c, d] 1 = omegaList V [a, b] := by
    show closestPoint (voronoiList V (truncateSimplex 1 [a, b, c, d])) (hdV [a, b, c, d])
        = closestPoint (voronoiList V (truncateSimplex 1 [a, b])) (hdV [a, b])
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 a b c d).2.2,
      (TRUNCATE_SIMPLEX_EXPLICIT_1 a b c d).1]
    rfl
  have hcen : omegaList V [a, b] = circumcenter (setOfList [a, b]) :=
    XNHPWAB1 V [a, b] 1 _hp hb1 hh
  rw [h1, hcen]
  exact congrArg circumcenter (by ext x; simp [setOfList])

/-! ## marchal2.hl:1724 IN_SET_IMP_IN_CONVEX_HULL_SET -/

/-- HOL `IN_SET_IMP_IN_CONVEX_HULL_SET` (marchal2.hl:1724). -/
theorem IN_SET_IMP_IN_CONVEX_HULL_SET (a : V3) (S : Set V3) (ha : a ∈ S) :
    a ∈ convexHull ℝ S := subset_convexHull ℝ S ha

/-! ## marchal2.hl:1737 CONVEX_HULL_BREAK_KY_LEMMA -/

/-- HOL `CONVEX_HULL_BREAK_KY_LEMMA` (marchal2.hl:1737): splitting a 4-point
convex hull along a segment point `x ∈ [a, b]` via coefficient algebra on `CONVEX_HULL_4`. -/
theorem CONVEX_HULL_BREAK_KY_LEMMA (a b c d x : V3) (hx : x ∈ segment ℝ a b) :
    convexHull ℝ {a, b, c, d} =
      convexHull ℝ {a, x, c, d} ∪ convexHull ℝ {x, b, c, d} := by
  classical
  have hxco : ∃ q k : ℝ, 0 ≤ q ∧ 0 ≤ k ∧ q + k = 1 ∧ x = q • a + k • b := by
    rw [mem_segment_iff_div] at hx
    obtain ⟨α, β, hα, hβ, hsum, hse⟩ := hx
    refine ⟨α / (α + β), β / (α + β), div_nonneg hα (le_of_lt hsum),
      div_nonneg hβ (le_of_lt hsum), ?_, hse.symm⟩
    rw [← add_div, div_self hsum.ne']
  obtain ⟨q, k, hq, hk, hqk, hxL⟩ := hxco
  have hxh : x ∈ convexHull ℝ ({a, b} : Set V3) := by
    rw [hxL]
    have hset4 : convexHull ℝ ({a, b} : Set V3) = convexHull ℝ {a, b, b, b} := by
      congr 1
      ext y
      simp
    rw [hset4, CONVEX_HULL_4]
    refine ⟨q, k, 0, 0, hq, hk, by norm_num, by norm_num, by linarith, ?_⟩
    simp
  have hmono1 : convexHull ℝ {a, x, c, d} ⊆ convexHull ℝ {a, b, c, d} := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz | hz
    · rw [hz]; exact subset_convexHull ℝ _ (by simp)
    · rw [hz]; exact convexHull_mono (by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
        tauto) hxh
    · rw [hz]; exact subset_convexHull ℝ _ (by simp)
    · rw [hz]; exact subset_convexHull ℝ _ (by simp)
  have hmono2 : convexHull ℝ {x, b, c, d} ⊆ convexHull ℝ {a, b, c, d} := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz | hz
    · rw [hz]; exact convexHull_mono (by
        intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
        tauto) hxh
    · rw [hz]; exact subset_convexHull ℝ _ (by simp)
    · rw [hz]; exact subset_convexHull ℝ _ (by simp)
    · rw [hz]; exact subset_convexHull ℝ _ (by simp)
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    rw [CONVEX_HULL_4] at hz
    obtain ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, hzvec⟩ := hz
    by_cases hk0 : k = 0
    · -- x = a
      have hxa : x = a := by
        rw [hxL, hk0, zero_smul, add_zero]
        have hq1 : q = 1 := by linarith
        rw [hq1, one_smul]
      refine Set.mem_union_right _ ?_
      rw [CONVEX_HULL_4]
      refine ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, ?_⟩
      rw [hzvec, hxa]
    by_cases hq0 : q = 0
    · -- x = b
      have hxb : x = b := by
        rw [hxL, hq0, zero_smul, zero_add]
        have hk1 : k = 1 := by linarith
        rw [hk1, one_smul]
      refine Set.mem_union_left _ ?_
      rw [CONVEX_HULL_4]
      refine ⟨t1, t2, t3, t4, ht1, ht2, ht3, ht4, htsum, ?_⟩
      rw [hzvec, hxb]
    have hqnz : q ≠ 0 := hq0
    have hknz : k ≠ 0 := hk0
    have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hqnz)
    have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hknz)
    by_cases h2 : t2 = 0
    · -- t2 = 0: zero weight on b
      refine Set.mem_union_left _ ?_
      rw [CONVEX_HULL_4]
      refine ⟨t1, 0, t3, t4, ht1, by norm_num, ht3, ht4, ?_, ?_⟩
      · linarith
      · rw [hzvec, h2]
        module
    have ht2p : 0 < t2 := by
      refine lt_of_le_of_ne ht2 ?_
      intro hcon
      exact h2 hcon.symm
    set S := t1 + t2 with hSdef
    have hSp : 0 < S := by rw [hSdef]; linarith
    rcases le_or_gt (t2 / S) k with htle | hgt
    · -- p ∈ hull {a, x, c, d}: split at k
      refine Set.mem_union_left _ ?_
      rw [CONVEX_HULL_4]
      have hkey1 : t2 ≤ S * k := by
        have h1 := (div_le_iff₀ hSp).mp htle
        rw [mul_comm] at h1
        exact h1
      have hac2 : (t2 / k) * k = t2 := by field_simp
      have hac1 : S - t2 / k + (t2 / k) * q = t1 := by
        have h1 : (t2 / k) * (q + k) = (t2 / k) * q + (t2 / k) * k := mul_add _ _ _
        rw [hqk, mul_one, hac2] at h1
        linarith
      have hvec : t1 • a + t2 • b + t3 • c + t4 • d
          = (S - t2 / k) • a + (t2 / k) • x + t3 • c + t4 • d := by
        rw [hxL, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hac1, hac2]
      refine ⟨S - t2 / k, t2 / k, t3, t4, sub_nonneg.mpr ((div_le_iff₀ hkpos).mpr hkey1),
        div_nonneg ht2 hkpos.le, ht3, ht4, ?_, ?_⟩
      · linarith
      · rw [hzvec, hvec]
    · -- p ∈ hull {x, b, c, d}: split at q
      refine Set.mem_union_right _ ?_
      rw [CONVEX_HULL_4]
      have hkey2 : S * k ≤ t2 := by
        have h1 : k * S < t2 := (lt_div_iff₀ hSp).mp hgt
        rw [mul_comm]
        exact le_of_lt h1
      have hac1' : (t1 / q) * q = t1 := by field_simp
      have key2 : (t1 / q) * k + (S - t1 / q) = t2 := by
        have h1 : (t1 / q) * (k + q) = (t1 / q) * k + (t1 / q) * q := mul_add _ _ _
        rw [add_comm k q, hqk, mul_one, hac1'] at h1
        linarith
      have hν2 : 0 ≤ S - t1 / q := by
        rw [sub_nonneg, div_le_iff₀ hqpos]
        have h4 : t1 = t1 * q + t1 * k := by rw [← mul_add, hqk, mul_one]
        have h5 : S * q = t1 * q + t2 * q := by rw [hSdef, add_mul]
        have hA : t1 * k + t2 * k = S * k := by rw [← add_mul, ← hSdef]
        have hB : t2 * q + t2 * k = t2 := by rw [← mul_add, hqk, mul_one]
        linarith
      have hvec2 : t1 • a + t2 • b + t3 • c + t4 • d
          = (t1 / q) • x + (S - t1 / q) • b + t3 • c + t4 • d := by
        rw [hxL, smul_add, smul_smul, smul_smul, hac1']
        rw [add_assoc (t1 • a) ((t1 / q * k) • b) ((S - t1 / q) • b), ← add_smul, key2]
      refine ⟨t1 / q, S - t1 / q, t3, t4, div_nonneg ht1 hqpos.le, hν2, ht3, ht4, ?_, ?_⟩
      · linarith
      · rw [hzvec, hvec2]
  · intro z hz
    rcases hz with h | h
    · exact hmono1 h
    · exact hmono2 h

/-! ## marchal2.hl:2002 CONVEX_HULL_4_SUBSET_AFF_GE_2_2 -/

/-- HOL `CONVEX_HULL_4_SUBSET_AFF_GE_2_2` (marchal2.hl:2002). -/
theorem CONVEX_HULL_4_SUBSET_AFF_GE_2_2 (a b c d : V3) :
    convexHull ℝ {a, b, c, d} ⊆ affGe {a, b} {c, d} := by
  have hfin : (({a, b} : Set V3) ∪ {c, d}).Finite := by simp
  have hverts : ({a, b, c, d} : Set V3) ⊆ affGe {a, b} {c, d} := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    have ha : a ∈ ({a, b} : Set V3) := by simp
    have hb' : b ∈ ({a, b} : Set V3) := by simp
    have hc' : c ∈ ({c, d} : Set V3) := by simp
    have hd' : d ∈ ({c, d} : Set V3) := by simp
    rcases hw with rfl | rfl | rfl | rfl
    · exact p12_mem_affGe_vertex hfin ha
    · exact p12_mem_affGe_vertex hfin hb'
    · exact p12_mem_affGe_vertex_t hfin hc'
    · exact p12_mem_affGe_vertex_t hfin hd'
  exact convexHull_min hverts (p12_convex_affGe hfin)

/-! ## marchal2.hl:2117 AFF_INDEPENDENT_SET_OF_LIST_BARV -/

/-- HOL `AFF_INDEPENDENT_SET_OF_LIST_BARV` (marchal2.hl:2117). CLOSED 2026-09-30
(PA12 lane): `MHFTTZN1` (PackingAuto6) gives `affDim (setOfList ul) = 3` and the
list bound `Nat.card (setOfList ul) ≤ 4` feeds PA6's `p6_affdep_of_dim`
(Rogers `AFFINE_INDEPENDENT_IFF_CARD` content). -/
theorem AFF_INDEPENDENT_SET_OF_LIST_BARV (V : Set V3) (ul : List V3)
    (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul) :
    ¬affineDependent (setOfList ul) := by
  have hE : (setOfList ul : Set V3) = (ul.toFinset : Set V3) := by ext x; simp [setOfList]
  have hfin : (setOfList ul).Finite := by rw [hE]; exact ul.toFinset.finite_toSet
  have hcard : ((Nat.card (setOfList ul) : ℕ) : ℤ) ≤ 4 := by
    have h2 : Nat.card (setOfList ul) = ul.toFinset.card := by
      rw [hE, Nat.card_coe_set_eq, ncard_coe_finset]
    have h3 : ul.toFinset.card ≤ ul.length := List.toFinset_card_le ul
    have h4 : ul.length = 4 := _hb.1
    omega
  have hdim : affDim (setOfList ul) = 3 := MHFTTZN1 V ul 3 _hp _hb
  exact p6_affdep_of_dim (setOfList ul) hfin (by omega)

/-- HOL `AFF_DIM_EQ_0` (set theory): a set of affine dimension `0` is a
singleton (`∅ ↦ -1` forces nonemptiness). -/
private theorem p12_affDim_eq_zero (S : Set V3) (h : affDim S = 0) :
    ∃ a : V3, S = {a} := by
  have hne : S ≠ ∅ := by
    intro he
    rw [he, affDim_empty] at h
    norm_num at h
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hne
  refine ⟨a, ?_⟩
  have hd : affDim S = ((Module.finrank ℝ (vectorSpan ℝ S) : ℕ) : ℤ) := if_neg hne
  have hfr : (Module.finrank ℝ (vectorSpan ℝ S) : ℕ) = 0 := by omega
  have hbot : vectorSpan ℝ S = ⊥ := (Submodule.finrank_eq_zero).mp hfr
  ext b
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hb
    have hdir : (b - a : V3) ∈ vectorSpan ℝ S := by
      rw [vectorSpan_def]
      exact Submodule.subset_span (Set.mem_vsub.2 ⟨b, hb, a, ha, rfl⟩)
    rw [hbot] at hdir
    have h0 : (b - a : V3) = 0 := Submodule.mem_bot ℝ |>.mp hdir
    exact sub_eq_zero.mp h0
  · intro hb
    rw [hb]
    exact ha

/-! ## marchal2.hl:2231 VORONOI_LIST_3_SINGLETON_EXPLICIT -/

/-- HOL `VORONOI_LIST_3_SINGLETON_EXPLICIT` (marchal2.hl:2231). CLOSED
2026-09-30 (PA12 lane), HL proof translated: `barV`'s `voronoi_nondg` clause on
`ul` itself gives `affDim (voronoiList V ul) = 0`, whence the cell is a
singleton `{a}` (`p12_affDim_eq_zero`); the cell membership plus
`setOfList ul ⊆ V` makes `a` equidistant from the four vertices; `affDim
(setOfList ul) = 3` (`MHFTTZN1`) turns the affine span into the whole space, so
`OAPVION3` identifies `a` with the circumcenter, and `OAPVION2` reads off
`hl ul`. -/
theorem VORONOI_LIST_3_SINGLETON_EXPLICIT (V : Set V3) (ul : List V3)
    (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul) :
    ∃ a, voronoiList V ul = {a} ∧ a = circumcenter (setOfList ul) ∧
      hl ul = dist (hdV ul) a := by
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul _hb
  subst hul
  have hinit : initialSublist [u0, u1, u2, u3] [u0, u1, u2, u3] :=
    ⟨[], (List.append_nil _).symm⟩
  have hvn : voronoiNondg V [u0, u1, u2, u3] := _hb.2 [u0, u1, u2, u3] ⟨hinit, by simp⟩
  have hsubV : setOfList [u0, u1, u2, u3] ⊆ V := hvn.2.1
  have hd0 : affDim (voronoiList V [u0, u1, u2, u3])
      + ((([u0, u1, u2, u3] : List V3).length : ℕ) : ℤ) = 4 := hvn.2.2
  have hdim0 : affDim (voronoiList V [u0, u1, u2, u3]) = 0 := by norm_num at hd0; omega
  obtain ⟨a, ha⟩ := p12_affDim_eq_zero _ hdim0
  have hamem : a ∈ voronoiList V [u0, u1, u2, u3] := ha ▸ rfl
  have hcell : ∀ u ∈ setOfList [u0, u1, u2, u3], ∀ w ∈ V, dist a u ≤ dist a w := by
    intro u hu w hw
    have h1 : a ∈ ⋂₀ {voronoiClosed V v | v ∈ setOfList [u0, u1, u2, u3]} := by
      rw [voronoiList, voronoiSet] at hamem
      exact hamem
    rw [Set.mem_sInter] at h1
    exact h1 (voronoiClosed V u) ⟨u, hu, rfl⟩ w hw
  have hu0 : u0 ∈ setOfList [u0, u1, u2, u3] := by simp [setOfList]
  have hcell' : ∀ u ∈ setOfList [u0, u1, u2, u3], dist a u = dist a u0 := by
    intro u hu
    exact le_antisymm (hcell u hu u0 (hsubV hu0)) (hcell u0 hu0 u (hsubV hu))
  have hdep : ¬affineDependent (setOfList [u0, u1, u2, u3]) :=
    AFF_INDEPENDENT_SET_OF_LIST_BARV V [u0, u1, u2, u3] _hp _hs _hb
  have hSne : (setOfList [u0, u1, u2, u3]).Nonempty := ⟨u0, hu0⟩
  have hne : setOfList [u0, u1, u2, u3] ≠ ∅ := Set.nonempty_iff_ne_empty.mp hSne
  have hdim3 : affDim (setOfList [u0, u1, u2, u3]) = 3 :=
    MHFTTZN1 V [u0, u1, u2, u3] 3 _hp _hb
  have hfr3 : Module.finrank ℝ (vectorSpan ℝ (setOfList [u0, u1, u2, u3]))
      = Module.finrank ℝ V3 := by
    have hkey : affDim (setOfList [u0, u1, u2, u3])
        = ((Module.finrank ℝ (vectorSpan ℝ (setOfList [u0, u1, u2, u3])) : ℕ) : ℤ) := if_neg hne
    rw [hdim3] at hkey
    rw [finrank_euclideanSpace_fin]
    omega
  have hdir : vectorSpan ℝ (setOfList [u0, u1, u2, u3]) = ⊤ :=
    Submodule.eq_top_of_finrank_eq hfr3
  have hspanmem : ∀ p : V3, p ∈ (affineSpan ℝ (setOfList [u0, u1, u2, u3]) : Set V3) := by
    intro p
    have hq : u0 ∈ (affineSpan ℝ (setOfList [u0, u1, u2, u3]) : Set V3) :=
      subset_affineSpan ℝ _ hu0
    have hdir2 : (p - u0 : V3) ∈ (affineSpan ℝ (setOfList [u0, u1, u2, u3])).direction := by
      rw [direction_affineSpan]
      rw [hdir]
      simp
    have hpv : (p : V3) = (p - u0) +ᵥ u0 := by
      rw [vadd_eq_add]
      abel
    rw [hpv]
    exact AffineSubspace.vadd_mem_of_mem_direction hdir2 hq
  have hac : a = circumcenter (setOfList [u0, u1, u2, u3]) :=
    OAPVION3 (setOfList [u0, u1, u2, u3]) hdep a (hspanmem a) ⟨dist a u0, hcell'⟩
  refine ⟨a, ha, hac, ?_⟩
  have hO2 := OAPVION2 (setOfList [u0, u1, u2, u3]) hdep u0 hu0
  show radV (setOfList [u0, u1, u2, u3]) = dist (hdV [u0, u1, u2, u3]) a
  rw [hO2, ← hac, dist_comm]
  rfl

/-! ## marchal2.hl:2393 SIMPLEX_FURTHEST_LT_2 -/

/-- HOL `SIMPLEX_FURTHEST_LT_2` (marchal2.hl:2393): a hull point outside the
set is strictly closer to `a` than some set point. Strict convexity of the
Euclidean ball: `x` is a convex combination over `hs.toFinset`; its support
holds two distinct points (else `x` would be a vertex, i.e. `x ∈ s`), so
`norm_sum_lt_of_strictConvexSpace` bounds `x` strictly inside the ball of the
max-distance vertex `ystar`. Matches `PackingAuto11.simplexFurthestLt2`. -/
theorem SIMPLEX_FURTHEST_LT_2 (a : V3) (s : Set V3) (hs : s.Finite)
    (hx : x ∈ convexHull ℝ s) (hxs : x ∉ s) :
    ∃ y, y ∈ s ∧ ‖x - a‖ < ‖y - a‖ := by
  classical
  let T := hs.toFinset
  have hxT : x ∈ convexHull ℝ (T : Set V3) := by
    simpa [T, hs.coe_toFinset] using hx
  rw [Finset.convexHull_eq] at hxT
  simp only [Set.mem_setOf_eq] at hxT
  obtain ⟨w, hw0, hw1, hcm⟩ := hxT
  have hxsum : (∑ y ∈ T, w y • y) = x := by
    calc
      (∑ y ∈ T, w y • y) = T.centerMass w id := (Finset.centerMass_eq_of_sum_1 T id hw1).symm
      _ = x := hcm
  have hsumn0 : (∑ y ∈ T, w y) ≠ 0 := by
    rw [hw1]
    norm_num
  have hsup : ∃ y ∈ T, w y ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero hsumn0
  have h2pts : ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0 := by
    by_contra hc
    rcases hsup with ⟨q, hqT, hqw⟩
    have hzall : ∀ y ∈ T, y ≠ q → w y = 0 := by
      intro y hyT hyneQ
      by_contra hwy
      have hyq : y = q := by
        by_contra hyneq
        exact hc ⟨y, hyT, q, hqT, hyneq, hwy, hqw⟩
      exact hyneQ hyq
    have hsum : (∑ y ∈ T, w y • y) = w q • q := by
      exact Finset.sum_eq_single (s := T) (f := fun y => w y • y) (a := q)
        (fun y hyT hyq => by
          rw [hzall y hyT hyq, zero_smul])
        (fun h => False.elim (h hqT))
    have hwq1 : w q = 1 := by
      have hsumW : (∑ y ∈ T, w y) = w q :=
        Finset.sum_eq_single (s := T) (f := w) (a := q)
          (fun y hyT hyq => hzall y hyT hyq)
          (fun h => False.elim (h hqT))
      rw [hw1] at hsumW
      exact hsumW.symm
    have hxeq : x = q := by
      rw [← hxsum, hsum, hwq1, one_smul]
    have hqm : q ∈ s := (Set.Finite.mem_toFinset hs).mp hqT
    exact hxs (by simpa [hxeq] using hqm)
  rcases h2pts with ⟨i, hiT, j, hjT, hij, hwi, hwj⟩
  have hTne : T.Nonempty := ⟨i, hiT⟩
  have hIm : (T.image fun y => dist y a).Nonempty := Finset.image_nonempty.2 hTne
  let r : ℝ := (T.image fun y => dist y a).max' hIm
  have hle_r : ∀ y ∈ T, dist y a ≤ r := by
    intro y hy
    exact Finset.le_max' (T.image fun z => dist z a) (dist y a) (by
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  have hrmem : r ∈ T.image fun y => dist y a := Finset.max'_mem _ _
  obtain ⟨ystar, hyt, hrdist⟩ := Finset.mem_image.mp hrmem
  have hzlt : (∑ y ∈ T, w y • (y - a)) = x - a := by
    calc
      (∑ y ∈ T, w y • (y - a))
          = ∑ y ∈ T, (w y • y + w y • (-a : V3)) := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [sub_eq_add_neg, smul_add]
      _ = (∑ y ∈ T, w y • y) + (∑ y ∈ T, w y) • (-a : V3) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_smul]
      _ = x - a := by
            rw [hxsum, hw1]
            ext i
            rw [sub_eq_add_neg]
            simp
  have hznorm : ∀ y ∈ T, ‖y - a‖ ≤ r := by
    intro y hy
    rw [← dist_eq_norm]
    exact hle_r y hy
  have hmain := norm_sum_lt_of_strictConvexSpace (t := T) (w := w) (r := r)
    (z := fun y : V3 => y - a) hw0 hw1 hiT hjT (by
      intro hneq
      exact hij (sub_left_inj.mp hneq)) hwi hwj hznorm
  have hnorm_lt : ‖x - a‖ < r := by
    rw [hzlt] at hmain
    exact hmain
  have hfinal : ‖x - a‖ < ‖ystar - a‖ := by
    calc
      ‖x - a‖ < r := hnorm_lt
      _ = dist ystar a := hrdist.symm
      _ = ‖ystar - a‖ := dist_eq_norm _ _
  exact ⟨ystar, (Set.Finite.mem_toFinset hs).mp hyt, hfinal⟩

/-! ## marchal2.hl:2424 DIST_BETWEEN_FURTHEST_LT -/

/-- Squared distance to a segment point (variance identity). -/
private theorem p12_norm_sq_convex (u v : V3) (t : ℝ) :
    ‖((1 - t) • u + t • v : V3)‖ ^ 2
      = (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖u - v‖ ^ 2 := by
  have hnorm : ∀ w : V3, ‖w‖ ^ 2 = @inner ℝ _ _ w w :=
    fun w => (real_inner_self_eq_norm_sq w).symm
  simp only [hnorm, inner_sub_right, inner_sub_left, inner_add_left, inner_add_right,
    real_inner_smul_right, real_inner_comm]
  ring

/-- HOL `DIST_BETWEEN_FURTHEST_LT` (marchal2.hl:2424): an interior point `s`
of the segment `[a, b]` is strictly closer to `x` than `a` whenever `b` is.
Squared-distance variance identity along the segment
(36-line HOL case analysis collapses to one strict inequality). -/
theorem DIST_BETWEEN_FURTHEST_LT (x a b s : V3) (hs : s ∈ segment ℝ a b)
    (hsa : s ≠ a) (hsb : s ≠ b) (hab : a ≠ b)
    (hd : dist x b ≤ dist x a) : dist x s < dist x a := by
  rw [mem_segment_iff_div] at hs
  obtain ⟨α, β, hα, hβ, hsum, hse⟩ := hs
  have h1 : α / (α + β) + β / (α + β) = 1 := by
    rw [← add_div, div_self hsum.ne']
  set t := β / (α + β) with htdef
  have htge : 0 ≤ t := div_nonneg hβ (le_of_lt hsum)
  have ht1 : t ≤ 1 := by
    have hα0 : 0 ≤ α / (α + β) := div_nonneg hα hsum.le
    linarith
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le htge with h | h
    · rw [← h] at h1
      simp at h1
      rw [← hse, ← h, h1] at hsa
      simp at hsa
    · exact h
  have htl1 : t < 1 := by
    rcases eq_or_lt_of_le ht1 with h | h
    · rw [← h] at h1
      have h1' : α / (α + β) = 0 := by linarith
      rw [← hse, h, h1'] at hsb
      simp at hsb
    · exact h
  have hbA : ((x - a : V3) - (x - b)) = (b - a : V3) := by abel
  have hids : (x : V3) - s = (1 - t) • (x - a) + t • (x - b) := by
    rw [← hse, show (α / (α + β) : ℝ) = 1 - t from by linarith]
    module
  have hsq : ‖x - s‖ ^ 2
      = (1 - t) * ‖x - a‖ ^ 2 + t * ‖x - b‖ ^ 2 - t * (1 - t) * ‖b - a‖ ^ 2 := by
    rw [hids]
    have h2 := p12_norm_sq_convex (x - a) (x - b) t
    rw [hbA] at h2
    exact h2
  have hdb : ‖x - b‖ ^ 2 ≤ ‖x - a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hlt2 : ‖x - s‖ ^ 2 < ‖x - a‖ ^ 2 := by
    have hmul : t * ‖x - b‖ ^ 2 ≤ t * ‖x - a‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hdb htge
    have hpos : 0 < t * (1 - t) * ‖b - a‖ ^ 2 :=
      mul_pos (mul_pos ht0 (by linarith))
        (pow_pos (norm_pos_iff.mpr (fun e => hab (sub_eq_zero.mp e).symm)) 2)
    rw [hsq]
    linarith
  have hlt : ‖x - s‖ < ‖x - a‖ := (abs_lt_of_sq_lt_sq' hlt2 (norm_nonneg _)).2
  rwa [dist_eq_norm, dist_eq_norm]


end Kepler.Text
end
