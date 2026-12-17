/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Production bridge from `Kepler.Text.Fan.GaussBonnet.DiscreteGaussBonnet` to the
legacy `Conforming*` / `PlanarityComponent` / `PlanarityAuto12..14` contracts
(`conformingFan`, `PIIJBJK`, `SRPRNPL`, `GGRLKHP`, `WGVWSKE`,
`SUM_SOL_IN_FACE_SET_EQ_4PI`, `SUM_SOL_IN_TOPOLOGICAL_COMPONENET_EQ_IN_FACE_SET`,
`SUM_AZIM_FAN_OF_NODE_EQ_2PI_I_FAN`, `DARTSET_LEADS_INTO_FAN`,
`DARTSET_LEADS_INTO_SUBSET_WDART_FAN`, `PROPERTIES_TRIANGLE_FAN`,
`aff_gt_1_3_subset_dart_leads_into_fan`) for arbitrary base point `x : V3`.
-/
module

public import Kepler.Text.Fan.GaussBonnet.DiscreteGaussBonnet
public import Kepler.Text.Fan.GaussBonnet.PolyCutHelpers
public import Kepler.Text.Fan.TopologyFan

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Kepler.Text

open Kepler.Geom
open Kepler.Text.Fan
open Kepler.Text.Fan.GaussBonnet
open MeasureTheory
open Classical
open scoped Topology BigOperators

/-! ## 1. Canonical Conforming Definitions (exact signatures from `ConformingDefs`) -/

/-- Next dart along a face in the pair-dart encoding (`(v, w) ↦ (w, σ⁻¹_w v)`). -/
noncomputable def f1Fan (x : V3) (V : Set V3) (E : Set (Set V3))
    (d : V3 × V3) : V3 × V3 :=
  (d.2, inverse1SigmaFan x V E d.2 d.1)

/-- The connected component of `yfan x V E` that every dart in `ds` leads into. -/
noncomputable def dartsetLeadsIntoFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (ds : Set (V3 × V3)) : Set V3 :=
  Classical.epsilon (fun s => ∀ y ∈ ds, s = dartLeadsInto x V E y.1 y.2)

/-- Bijection between `topologicalComponentYfan` and `(hypermapOfFan).faceSet`. -/
def conformingBijectionFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  ∀ s ∈ topologicalComponentYfan x V E,
    ∃! f, f ∈ (hypermapOfFan x V E hfan).faceSet ∧
      s = dartsetLeadsIntoFan x V E f

/-- Half-space intersection characterization of each face component. -/
def conformingHalfSpaceFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  ∀ f ∈ (hypermapOfFan x V E hfan).faceSet,
    dartsetLeadsIntoFan x V E f =
      ⋂ y ∈ f, affGt ({x, y.1, y.2} : Set V3) {(f1Fan x V E y).2}

/-- Girard solid-angle formula for each face component. -/
def conformingSolidAngleFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  ∀ f ∈ (hypermapOfFan x V E hfan).faceSet,
    let U := dartsetLeadsIntoFan x V E f
    (∀ r : ℝ, MeasurableSet (Metric.ball x r ∩ U)) ∧
      EventuallyRadial x U ∧
      sol x U = 2 * Real.pi +
        ∑ᶠ y ∈ f, (azimFan x V E y.1 y.2 - Real.pi)

/-- Convexity of diagonals inside each face component. -/
def conformingDiagonalFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  ∀ f ∈ (hypermapOfFan x V E hfan).faceSet, ∀ y ∈ f, ∀ z ∈ f, y ≠ z →
    ¬ Collinear3 x y.1 z.1 ∧
      (y = f1Fan x V E z ∨ z = f1Fan x V E y ∨
        affGt ({x} : Set V3) {y.1, z.1} ⊆ dartsetLeadsIntoFan x V E f)

/-- Full conforming-fan predicate (`Conforming.hl:43`). -/
def conformingFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Prop :=
  (∀ v ∈ V, 1 < (setOfEdge v V E).ncard) ∧
    fan80 x V E ∧
    conformingBijectionFan x V E hfan ∧
    conformingHalfSpaceFan x V E hfan ∧
    conformingSolidAngleFan x V E hfan ∧
    conformingDiagonalFan x V E hfan

/-- Non-triangular face excess counter `N_FAN`. -/
noncomputable def nFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : ℕ :=
  ∑ᶠ f ∈ (hypermapOfFan x V E hfan).faceSet, (f.ncard - 3)

/-! ## 2. Origin (`x = 0`) Bridge from `DiscreteGaussBonnet` -/

private theorem fan_ne_zero {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v : V3} (hv : v ∈ V) : v ≠ 0 :=
  fun h => hfan.2.2.2.1 (h ▸ hv)

private theorem fan6_edge {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (he : {v, w} ∈ E) : ¬ Collinear3 0 v w :=
  hfan.2.2.2.2.1 {v, w} he

private theorem azim_refl_zero (v w : V3) : azim 0 v w w = 0 := by
  by_cases h : Collinear3 0 v w
  · unfold azim; simp [h]
  · exact (azim_eq_zero_iff h h).mpr (by
      have h0v : (0 : V3) ≠ v := fun he => h (collinear3_of_eq he.symm)
      have hw0 : w ≠ 0 := fun he => h (collinear3_pair_left he)
      have hwv : w ≠ v := fun he => h (collinear3_pair_right he)
      exact (affGt_pair_iff h0v hw0 hwv).mpr ⟨1, one_pos, 0, by simp⟩)

private theorem hypermapOfFan_edgeMap_eq {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) :
    (hypermapOfFan x V E hfan).edgeMap d = eFanPair V E d := by
  unfold hypermapOfFan; dsimp only
  exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

private theorem hypermapOfFan_nodeMap_eq {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) :
    (hypermapOfFan x V E hfan).nodeMap d = nFanPair x V E d := by
  unfold hypermapOfFan; dsimp only
  exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

private theorem hypermapOfFan_faceMap_eq {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) :
    (hypermapOfFan x V E hfan).faceMap d = fFanPair x V E d := by
  unfold hypermapOfFan; dsimp only
  exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

private theorem f1Fan_eq_faceMap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    f1Fan x V E d = (hypermapOfFan x V E hfan).faceMap d := by
  have hdH : d ∈ (hypermapOfFan x V E hfan).darts :=
    (finite_dart1_fan hfan).mem_toFinset.mpr hd
  rw [hypermapOfFan_faceMap_eq hfan hdH]
  have h21 : {d.2, d.1} ∈ E := by rw [Set.pair_comm]; exact hd
  unfold f1Fan fFanPair
  congr 1
  exact inverse_sigma_fan_eq_inverse1 hfan h21

private theorem dart1_of_mem_face {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {f : Set (V3 × V3)}
    (hf : f ∈ (hypermapOfFan x V E hfan).faceSet) {d : V3 × V3} (hd : d ∈ f) :
    d ∈ dart1OfFan V E := by
  obtain ⟨d0, hd0, rfl⟩ := hf
  have hperm := (hypermapOfFan x V E hfan).faceMap_permutes
  obtain ⟨n, rfl⟩ := hd
  exact (finite_dart1_fan hfan).mem_toFinset.mp (hperm.pow_apply_mem n hd0)

private theorem face_nonempty {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {f : Set (V3 × V3)}
    (hf : f ∈ (hypermapOfFan x V E hfan).faceSet) : f.Nonempty := by
  obtain ⟨d0, _, rfl⟩ := hf
  exact ⟨d0, 0, by simp⟩

private theorem face_finite {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {f : Set (V3 × V3)}
    (hf : f ∈ (hypermapOfFan x V E hfan).faceSet) : f.Finite := by
  obtain ⟨d0, _, rfl⟩ := hf
  exact Hypermap.face_finite (hypermapOfFan x V E hfan) d0

private theorem wedge_zero_scale {v w z y : V3}
    (hvw : ¬ Collinear3 0 v w) (hvz : ¬ Collinear3 0 v z)
    (h0 : 0 < azim 0 v w z) (hpi : azim 0 v w z < Real.pi)
    {c : ℝ} (hc : 0 < c) (hy : y ∈ wedge 0 v w z) : c • y ∈ wedge 0 v w z := by
  rw [wedge_eq_inter_halfSpaces hvw hvz h0 hpi] at hy ⊢
  exact ⟨by rw [dotV_smul_right]; exact mul_pos hc hy.1,
    by rw [dotV_smul_right]; exact mul_pos hc hy.2⟩

private theorem dartLeadsInto_zero_eq_compOfDart {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {v u : V3} (hvu : {v, u} ∈ E) :
    dartLeadsInto 0 V E v u = compOfDart hfan (v, u) := by
  have hvV : v ∈ V := (fan_mem_of_edge hfan hvu).1
  have hv0 : v ≠ 0 := fan_ne_zero hfan hvV
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hcv : 1 < (setOfEdge v V E).ncard := hcard v hvV
  set z := sigmaFan 0 V E v u
  have hvz : {v, z} ∈ E := by
    have huS : u ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v u hfan).mp hvu
    have hne : setOfEdge v V E ≠ {u} := by
      intro he; rw [he, Set.ncard_singleton] at hcv; omega
    exact (properties_of_setOfEdge_fan 0 V E v z hfan).mpr (SIGMA_FAN hne hfan huS).1
  have hnc_vu : ¬ Collinear3 0 v u := fan6_edge hfan hvu
  have hnc_vz : ¬ Collinear3 0 v z := fan6_edge hfan hvz
  obtain ⟨h0_az, hpi_az⟩ := h80 v u hvu
  obtain ⟨r, hr0, hball, _⟩ := vertex_wedge_subset_compOfDart hfan hcard h80 hvu
  obtain ⟨h, hh0, hspec⟩ := dartLeadsInto_spec hfan hvu
  have hEM := (jgiydle hfan hvu).1
  -- Pick `s > 0` small enough that `s < min h (π/3)` and `2 ‖v‖² (1 - cos s) < r²`.
  have hcos_tend : Filter.Tendsto (fun s : ℝ => 2 * ‖v‖ ^ 2 * (1 - Real.cos s))
      (nhds 0) (nhds 0) := by
    have h1 : Filter.Tendsto (fun s : ℝ => 1 - Real.cos s) (nhds 0) (nhds (1 - Real.cos 0)) :=
      tendsto_const_nhds.sub Real.continuous_cos.continuousAt
    simpa [Real.cos_zero] using h1.const_mul (2 * ‖v‖ ^ 2)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp
    (hcos_tend.eventually (gt_mem_nhds (sq_pos_of_pos hr0)))
  set s : ℝ := min (min (h / 2) (Real.pi / 3)) (δ / 2)
  have hs0 : 0 < s := lt_min (lt_min (half_pos hh0) (by positivity)) (half_pos hδ0)
  have hsh : s < h := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hh0)
  have hspi : s < Real.pi / 2 :=
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith [Real.pi_pos])
  have hsδ : 2 * ‖v‖ ^ 2 * (1 - Real.cos s) < r ^ 2 := by
    apply hδ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ0)
  obtain ⟨y, hy⟩ := hEM s hs0 hspi
  have hy_w : y ∈ wedge 0 v u z := by
    have hw := hy.1
    unfold wDartFan at hw
    simpa [hcv] using hw
  have hy_rc : ((y - 0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v - 0 : V3) : Fin 3 → ℝ) >
      dist y 0 * dist v 0 * Real.cos s := hy.2
  simp only [sub_zero, dist_zero_right] at hy_rc
  have hy0 : y ≠ 0 := by
    intro hyeq; subst hyeq
    exact hy_w.1 (collinear3_pair_left rfl)
  have hyn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  set c : ℝ := ‖v‖ / ‖y‖
  have hc_pos : 0 < c := div_pos hvn_pos hyn_pos
  set y' : V3 := c • y
  have hy'_norm : ‖y'‖ = ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, div_mul_cancel₀ _ hyn_pos.ne']
  have hy'_w : y' ∈ wedge 0 v u z := wedge_zero_scale hnc_vu hnc_vz h0_az hpi_az hc_pos hy_w
  have hy'_rc : y' ∈ rconeFan 0 v (Real.cos s) := by
    change ((y' - 0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v - 0 : V3) : Fin 3 → ℝ) >
      dist y' 0 * dist v 0 * Real.cos s
    simp only [sub_zero, dist_zero_right, dotV_eq_dotProduct]
    rw [dotV_smul_left, hy'_norm]
    have hrc' : dotV y v > ‖y‖ * ‖v‖ * Real.cos s := by rwa [← dotV_eq_dotProduct]
    have hmul := mul_lt_mul_of_pos_left hrc' hc_pos
    have hcancel : c * (‖y‖ * ‖v‖ * Real.cos s) = ‖v‖ * ‖v‖ * Real.cos s := by
      simp only [c]; field_simp [hyn_pos.ne']
    linarith
  have hy'_rw : y' ∈ rwDartFan 0 V E (0, v, u, z) (Real.cos s) := by
    refine ⟨?_, hy'_rc⟩
    unfold wDartFan; simpa [hcv] using hy'_w
  have hy'_ball : y' ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖y' - v‖ ^ 2 < r ^ 2 := by
      have hdot_gt : dotV y' v > ‖v‖ ^ 2 * Real.cos s := by
        have hrc'' : ((y' - 0 : V3) : Fin 3 → ℝ) ⬝ᵥ ((v - 0 : V3) : Fin 3 → ℝ) >
            dist y' 0 * dist v 0 * Real.cos s := hy'_rc
        simp only [sub_zero, dist_zero_right, dotV_eq_dotProduct] at hrc''
        rw [hy'_norm] at hrc''
        linarith
      have hexp : ‖y' - v‖ ^ 2 = 2 * ‖v‖ ^ 2 - 2 * dotV y' v := by
        rw [← dotV_self_eq_norm_sq, dotV_sub_left, dotV_sub_right, dotV_sub_right,
          dotV_self_eq_norm_sq, dotV_self_eq_norm_sq, hy'_norm, dotV_comm v y']
        ring
      nlinarith
    nlinarith [norm_nonneg (y' - v)]
  have hy'_hs : y' ∈ halfSpace (v, u) ∩ halfSpace (z, v) := by
    have hw_eq := wedge_eq_inter_halfSpaces hnc_vu hnc_vz h0_az hpi_az
    rw [hw_eq] at hy'_w
    exact hy'_w
  have hy'_comp : y' ∈ compOfDart hfan (v, u) := hball ⟨hy'_ball, hy'_hs⟩
  have hcomp_eq : connectedComponentIn (yfan 0 V E) y' = dartLeadsInto 0 V E v u :=
    (hspec s y' hs0 hsh hy'_rw).2
  obtain ⟨b0, _, hb0⟩ := compOfDart_mem_components hfan (d := (v, u)) hvu
  rw [← hcomp_eq, ← hb0]
  rw [← hb0] at hy'_comp
  exact (connectedComponentIn_eq hy'_comp).symm

private theorem dartsetLeadsIntoFan_zero_eq_faceCone {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet) :
    dartsetLeadsIntoFan 0 V E f = faceCone f ∧
    ∀ y ∈ f, dartsetLeadsIntoFan 0 V E f = dartLeadsInto 0 V E y.1 y.2 := by
  have hbij := (faceCone_bijection_components hfan hcard h80).1 f hf
  have hex : ∃ s : Set V3, ∀ y ∈ f, s = dartLeadsInto 0 V E y.1 y.2 := by
    refine ⟨faceCone f, fun y hy => ?_⟩
    have hy1 : y ∈ dart1OfFan V E := dart1_of_mem_face hfan hf hy
    rw [dartLeadsInto_zero_eq_compOfDart hfan hcard h80 hy1, hbij.2 y hy]
  have hspec : ∀ y ∈ f, dartsetLeadsIntoFan 0 V E f = dartLeadsInto 0 V E y.1 y.2 :=
    Classical.epsilon_spec hex
  obtain ⟨y0, hy0⟩ := face_nonempty hfan hf
  have hy01 : y0 ∈ dart1OfFan V E := dart1_of_mem_face hfan hf hy0
  have heq : dartsetLeadsIntoFan 0 V E f = faceCone f := by
    rw [hspec y0 hy0, dartLeadsInto_zero_eq_compOfDart hfan hcard h80 hy01, hbij.2 y0 hy0]
  exact ⟨heq, hspec⟩

private theorem halfSpace_eq_affGt_f1Fan_zero {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (h80 : fan80 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    affGt ({(0 : V3), d.1, d.2} : Set V3) {(f1Fan 0 V E d).2} = halfSpace d := by
  set v := d.1
  set w := d.2
  set z := (f1Fan 0 V E d).2
  have hvw : {v, w} ∈ E := hd
  have hwv : {w, v} ∈ E := by rw [Set.pair_comm]; exact hvw
  have hwz : {w, z} ∈ E := (INVERSE1_SIGMA_FAN hfan).1 v hwv
  have hσz : sigmaFan 0 V E w z = v := (INVERSE1_SIGMA_FAN hfan).2.1 v hwv
  have hnc_vw : ¬ Collinear3 0 v w := fan6_edge hfan hvw
  have hnc_wz : ¬ Collinear3 0 w z := fan6_edge hfan hwz
  have hnc_wv : ¬ Collinear3 0 w v := fan6_edge hfan hwv
  obtain ⟨h0, hpi⟩ := h80 w z hwz
  rw [hσz] at h0 hpi
  have hdot_z : 0 < dotV (crossV v w) z := by
    have h1 : 0 < dotV (crossV w z) v :=
      (crossV_dot_pos_iff_azim hnc_wz hnc_wv).mpr ⟨h0, hpi⟩
    have hcyc : dotV (crossV v w) z = dotV (crossV w z) v := crossV_dot_cycle v w z
    linarith
  have hdis : Disjoint ({(0 : V3), v, w} : Set V3) {z} := by
    rw [Set.disjoint_singleton_right]
    rintro (h | h | h)
    · rw [h, dotV_zero_right] at hdot_z; linarith
    · rw [h, crossV_dot_self_left] at hdot_z; linarith
    · rw [h, crossV_dot_self_right] at hdot_z; linarith
  rw [AFF_GT_3_1 0 v w z hdis]
  ext p
  simp only [Set.mem_setOf_eq, halfSpace, smul_zero, zero_add]
  constructor
  · rintro ⟨t1, t2, t3, t4, ht4, _, rfl⟩
    show 0 < dotV (crossV v w) (t2 • v + t3 • w + t4 • z)
    simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left,
      crossV_dot_self_right, mul_zero, zero_add]
    exact mul_pos ht4 hdot_z
  · intro hp
    set t4 := dotV (crossV v w) p / dotV (crossV v w) z
    have ht4 : 0 < t4 := div_pos hp hdot_z
    have hperp : dotV (crossV v w) (p - t4 • z) = 0 := by
      rw [dotV_sub_right, dotV_smul_right, div_mul_cancel₀ _ hdot_z.ne', sub_self]
    have hcr : crossV v w ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc_vw
    have hexp := expand_in_plane hcr hperp
    set t2 := dotV (crossV (p - t4 • z) w) (crossV v w) / dotV (crossV v w) (crossV v w)
    set t3 := dotV (crossV v (p - t4 • z)) (crossV v w) / dotV (crossV v w) (crossV v w)
    refine ⟨1 - t2 - t3 - t4, t2, t3, t4, ht4, by ring, ?_⟩
    calc p = (p - t4 • z) + t4 • z := by abel
      _ = t2 • v + t3 • w + t4 • z := by rw [hexp]

private theorem conformingFan_zero_of_fan80 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    conformingFan 0 V E hfan := by
  set H := hypermapOfFan 0 V E hfan
  refine ⟨hcard, h80, ?_, ?_, ?_, ?_⟩
  · -- conformingBijectionFan
    intro s hs
    obtain ⟨f, ⟨hf, rfl⟩, huniq⟩ := (faceCone_bijection_components hfan hcard h80).2 s hs
    refine ⟨f, ⟨hf, (dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf).1.symm⟩, ?_⟩
    rintro f' ⟨hf', hfeq⟩
    apply huniq f'
    refine ⟨hf', ?_⟩
    rwa [(dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf').1] at hfeq
  · -- conformingHalfSpaceFan
    intro f hf
    rw [(dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf).1]
    unfold faceCone
    ext p
    simp only [Set.mem_iInter]
    refine forall₂_congr fun y hy => ?_
    have hy1 : y ∈ dart1OfFan V E := dart1_of_mem_face hfan hf hy
    rw [halfSpace_eq_affGt_f1Fan_zero hfan h80 hy1]
  · -- conformingSolidAngleFan
    intro f hf
    dsimp only
    rw [(dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf).1]
    have hopen : IsOpen (faceCone f) := isOpen_faceCone (face_finite hfan hf)
    refine ⟨fun r => (Metric.isOpen_ball.inter hopen).measurableSet, ?_,
      sol_faceCone_eq_girard hfan hcard h80 hf⟩
    refine ⟨1, one_pos, Set.inter_subset_right, fun u hu t ht htn => ?_⟩
    simp only [zero_add] at hu ⊢
    refine ⟨smul_mem_faceCone hu.1 ht, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact htn
  · -- conformingDiagonalFan
    intro f hf y hy z hz hyz
    rw [(dartsetLeadsIntoFan_zero_eq_faceCone hfan hcard h80 hf).1]
    have hy1 : y ∈ dart1OfFan V E := dart1_of_mem_face hfan hf hy
    have hz1 : z ∈ dart1OfFan V E := dart1_of_mem_face hfan hf hz
    have hsimp := simple_hypermapOfFan hfan hcard h80
    have hyz_fst : y.1 ≠ z.1 := by
      intro heq
      obtain ⟨d0, hd0, rfl⟩ := hf
      have hyH : y ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hy1
      have hzH : z ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hz1
      have hnode := (node_orbit_full_and_sum_azim_two_pi hfan hcard hyH).1
      have hz_node : z ∈ H.node y := by
        rw [hnode]
        exact ⟨heq.symm, (properties_of_setOfEdge_fan 0 V E y.1 z.2 hfan).mp (heq ▸ hz1)⟩
      have hz_face : z ∈ H.face y := by
        have hf_eq : H.face d0 = H.face y := Hypermap.face_eq_of_mem H (show y ∈ H.face d0 from hy)
        rw [← hf_eq]; exact hz
      have hmem := hsimp y hyH
      have : z ∈ ({y} : Set (V3 × V3)) := hmem ▸ ⟨hz_node, hz_face⟩
      exact hyz (Set.mem_singleton_iff.mp this).symm
    have hnc : ¬ Collinear3 0 y.1 z.1 := by
      by_cases hadj : z.1 = y.2
      · rw [hadj]; exact fan6_edge hfan hy1
      · have hpos : 0 < dotV (crossV y.1 y.2) z.1 :=
          face_vertex_strict_pos hfan hcard h80 hf hy hz hyz_fst.symm hadj
        intro hcol
        have hy0 : y.1 ≠ 0 := fan_ne_zero hfan (fan_mem_of_edge hfan hy1).1
        obtain ⟨t, ht⟩ := (collinear3_iff_smul hy0).mp hcol
        simp only [sub_zero] at ht
        rw [ht, dotV_smul_right, crossV_dot_self_left, mul_zero] at hpos
        linarith
    refine ⟨hnc, ?_⟩
    by_cases h1 : y = f1Fan 0 V E z
    · exact Or.inl h1
    · by_cases h2 : z = f1Fan 0 V E y
      · exact Or.inr (Or.inl h2)
      · right; right
        have hdis : Disjoint ({(0 : V3)} : Set V3) {y.1, z.1} := by
          rw [Set.disjoint_singleton_left]
          rintro (h | h)
          · exact fan_ne_zero hfan (fan_mem_of_edge hfan hy1).1 h.symm
          · exact fan_ne_zero hfan (fan_mem_of_edge hfan hz1).1 h.symm
        intro p hp
        rw [aff_gt_1_2 hdis] at hp
        obtain ⟨t1, t2, t3, ht2, ht3, _, rfl⟩ := hp
        simp only [smul_zero, zero_add, faceCone, Set.mem_iInter]
        intro d hd
        show 0 < dotV (crossV d.1 d.2) (t2 • y.1 + t3 • z.1)
        rw [dotV_add_right, dotV_smul_right, dotV_smul_right]
        have hge : ∀ w ∈ f, 0 ≤ dotV (crossV d.1 d.2) w.1 := fun w hw => by
          by_cases hw1 : w.1 = d.1
          · rw [hw1, crossV_dot_self_left]
          · by_cases hw2 : w.1 = d.2
            · rw [hw2, crossV_dot_self_right]
            · exact le_of_lt (face_vertex_strict_pos hfan hcard h80 hf hd hw hw1 hw2)
        have hge_y := hge y hy
        have hge_z := hge z hz
        -- At least one of `y.1`, `z.1` is outside `{d.1, d.2}` because `y` and `z` are not adjacent!
        have hnotboth : ¬ ((y.1 = d.1 ∨ y.1 = d.2) ∧ (z.1 = d.1 ∨ z.1 = d.2)) := by
          rintro ⟨hy_d, hz_d⟩
          have hd1 : d ∈ dart1OfFan V E := dart1_of_mem_face hfan hf hd
          have hfd_mem : f1Fan 0 V E d ∈ f := by
            rw [f1Fan_eq_faceMap hfan hd1]
            obtain ⟨d0, _, rfl⟩ := hf
            obtain ⟨n, rfl⟩ := hd
            exact ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
          have huniq_v : ∀ a ∈ f, ∀ b ∈ f, a.1 = b.1 → a = b := fun a ha b hb heq => by
            by_contra hab
            have ⟨d0, _, hf_eq⟩ := hf
            have ha1 : a ∈ dart1OfFan V E := dart1_of_mem_face hfan hf ha
            have haH : a ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr ha1
            have hb1 : b ∈ dart1OfFan V E := dart1_of_mem_face hfan hf hb
            have hnode := (node_orbit_full_and_sum_azim_two_pi hfan hcard haH).1
            have hb_node : b ∈ H.node a := by
              rw [hnode]
              exact ⟨heq.symm, (properties_of_setOfEdge_fan 0 V E a.1 b.2 hfan).mp (heq ▸ hb1)⟩
            have hb_face : b ∈ H.face a := by
              have ha_f : a ∈ H.face d0 := by change a ∈ orbitMap H.faceMap d0; rw [hf_eq]; exact ha
              have hb_f : b ∈ H.face d0 := by change b ∈ orbitMap H.faceMap d0; rw [hf_eq]; exact hb
              rw [← Hypermap.face_eq_of_mem H ha_f]
              exact hb_f
            have : b ∈ ({a} : Set (V3 × V3)) := hsimp a haH ▸ ⟨hb_node, hb_face⟩
            exact hab (Set.mem_singleton_iff.mp this).symm
          rcases hy_d with hy_d1 | hy_d2 <;> rcases hz_d with hz_d1 | hz_d2
          · exact hyz_fst (hy_d1.trans hz_d1.symm)
          · have hyd : y = d := huniq_v y hy d hd hy_d1
            have hzf : z = f1Fan 0 V E d := huniq_v z hz (f1Fan 0 V E d) hfd_mem hz_d2
            exact h2 (hyd ▸ hzf)
          · have hzd : z = d := huniq_v z hz d hd hz_d1
            have hyf : y = f1Fan 0 V E d := huniq_v y hy (f1Fan 0 V E d) hfd_mem hy_d2
            exact h1 (hzd ▸ hyf)
          · exact hyz_fst (hy_d2.trans hz_d2.symm)
        by_cases hy_in : y.1 = d.1 ∨ y.1 = d.2
        · have hz1' : z.1 ≠ d.1 := fun h => hnotboth ⟨hy_in, Or.inl h⟩
          have hz2' : z.1 ≠ d.2 := fun h => hnotboth ⟨hy_in, Or.inr h⟩
          have hpos_z : 0 < dotV (crossV d.1 d.2) z.1 :=
            face_vertex_strict_pos hfan hcard h80 hf hd hz hz1' hz2'
          nlinarith
        · push Not at hy_in
          have hpos_y : 0 < dotV (crossV d.1 d.2) y.1 :=
            face_vertex_strict_pos hfan hcard h80 hf hd hy hy_in.1 hy_in.2
          nlinarith

/-! ## 3. Translation Functor (`x : V3` ↔ `0 : V3`) -/

private def shiftPt (x : V3) : V3 ≃ V3 :=
  Equiv.subRight x

private def shiftPair (x : V3) : (V3 × V3) ≃ (V3 × V3) :=
  Equiv.prodCongr (shiftPt x) (shiftPt x)

private def shiftV (x : V3) (V : Set V3) : Set V3 :=
  (fun v => v - x) '' V

private def shiftE (x : V3) (E : Set (Set V3)) : Set (Set V3) :=
  (fun e => (fun v => v - x) '' e) '' E

private theorem pair_mem_shiftE {x v w : V3} {E : Set (Set V3)} :
    ({v - x, w - x} : Set V3) ∈ shiftE x E ↔ {v, w} ∈ E := by
  have himg : (fun p => p - x) '' ({v, w} : Set V3) = {v - x, w - x} := by
    ext z; simp [Set.image_pair]
  rw [← himg]
  exact (Set.image_injective.mpr (shiftPt x).injective).mem_set_image

private theorem affSign_shift {sgn : ℝ → Prop} {x : V3} {s t : Set V3} {y : V3} :
    Affsign sgn ((· - x) '' s) ((· - x) '' t) (y - x) ↔ Affsign sgn s t y := by
  have hinj : Function.Injective (fun p : V3 => p - x) := (shiftPt x).injective
  constructor
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hfin' : (s ∪ t).Finite := by
      have h1 : ((· - x) '' (s ∪ t)).Finite := by rwa [Set.image_union]
      exact h1.of_finite_image hinj.injOn
    have himg : hfin.toFinset = hfin'.toFinset.image (fun p => p - x) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_union, Set.mem_image]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨a, Or.inl ha, rfl⟩
        · exact ⟨a, Or.inr ha, rfl⟩
      · rintro ⟨a, ha | ha, rfl⟩
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩
    refine ⟨fun z => f (z - x), hfin', ?_, fun z hz => hsgn (z - x) ⟨z, hz, rfl⟩, ?_⟩
    · rw [himg, Finset.sum_image (fun _ _ _ _ h => hinj h)] at hsum hone
      have hsub : (∑ z ∈ hfin'.toFinset, f (z - x) • (z - x)) =
          (∑ z ∈ hfin'.toFinset, f (z - x) • z) - (∑ z ∈ hfin'.toFinset, f (z - x)) • x := by
        simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      rw [hsub, hone, one_smul] at hsum
      have hadd := congrArg (· + x) hsum
      simpa only [sub_add_cancel] using hadd
    · rwa [himg, Finset.sum_image (fun _ _ _ _ h => hinj h)] at hone
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hfin' : ((· - x) '' s ∪ (· - x) '' t).Finite := by
      rw [← Set.image_union]; exact hfin.image _
    have himg : hfin'.toFinset = hfin.toFinset.image (fun p => p - x) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_union, Set.mem_image]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨a, Or.inl ha, rfl⟩
        · exact ⟨a, Or.inr ha, rfl⟩
      · rintro ⟨a, ha | ha, rfl⟩
        · exact Or.inl ⟨a, ha, rfl⟩
        · exact Or.inr ⟨a, ha, rfl⟩
    refine ⟨fun z => f (z + x), hfin', ?_, ?_, ?_⟩
    · rw [himg, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      simp only [sub_add_cancel, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hone,
        one_smul, ← hsum]
    · rintro _ ⟨z, hz, rfl⟩; simpa [sub_add_cancel] using hsgn z hz
    · rw [himg, Finset.sum_image (fun _ _ _ _ h => hinj h)]
      simpa [sub_add_cancel] using hone

private theorem affGe_shift_image {x : V3} {s t : Set V3} :
    affGe ((· - x) '' s) ((· - x) '' t) = (· - x) '' affGe s t := by
  ext y
  constructor
  · intro hy
    refine ⟨y + x, ?_, by abel⟩
    have hy0 : Affsign (fun r => 0 ≤ r) ((· - x) '' s) ((· - x) '' t) y := hy
    have hy' : Affsign (fun r => 0 ≤ r) ((· - x) '' s) ((· - x) '' t) ((y + x) - x) := by
      rwa [add_sub_cancel_right]
    exact (affSign_shift (x := x)).mp hy'
  · rintro ⟨z, hz, rfl⟩
    exact (affSign_shift (x := x)).mpr hz

private theorem affGt_shift_image {x : V3} {s t : Set V3} :
    affGt ((· - x) '' s) ((· - x) '' t) = (· - x) '' affGt s t := by
  ext y
  constructor
  · intro hy
    refine ⟨y + x, ?_, by abel⟩
    have hy0 : Affsign (fun r => 0 < r) ((· - x) '' s) ((· - x) '' t) y := hy
    have hy' : Affsign (fun r => 0 < r) ((· - x) '' s) ((· - x) '' t) ((y + x) - x) := by
      rwa [add_sub_cancel_right]
    exact (affSign_shift (x := x)).mp hy'
  · rintro ⟨z, hz, rfl⟩
    exact (affSign_shift (x := x)).mpr hz

private theorem FAN_shift {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) : FAN 0 (shiftV x V) (shiftE x E) := by
  have hinj : Function.Injective (fun p : V3 => p - x) := (shiftPt x).injective
  obtain ⟨hsub, hgraph, ⟨hVfin, hVne⟩, hfan2, hfan6, hfan7⟩ := hfan
  refine ⟨?_, ?_, ⟨hVfin.image _, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨e, he, rfl⟩, ⟨v, hv, rfl⟩⟩
    exact ⟨v, hsub (Set.mem_sUnion.mpr ⟨e, he, hv⟩), rfl⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨hfin, hcard⟩ := hgraph e he
    refine ⟨hfin.image _, ?_⟩
    have hto : (hfin.image (· - x)).toFinset = hfin.toFinset.image (· - x) := by
      ext z; simp
    rw [hto, Finset.card_image_of_injective _ hinj, hcard]
  · intro hempty; apply hVne
    ext v; simp only [Set.mem_empty_iff_false, iff_false]
    intro hv; have : v - x ∈ shiftV x V := ⟨v, hv, rfl⟩; rw [hempty] at this; exact this
  · rintro ⟨v, hv, hvx⟩
    have : v = x := sub_eq_zero.mp hvx
    exact hfan2 (this ▸ hv)
  · rintro _ ⟨e, he, rfl⟩ hcol
    apply hfan6 e he
    have heq : insert (0 : V3) ((· - x) '' e) = (· - x) '' insert x e := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_image]
      constructor
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact ⟨x, Or.inl rfl, sub_self x⟩
        · exact ⟨a, Or.inr ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        rcases ha with rfl | ha'
        · exact Or.inl (sub_self a)
        · exact Or.inr ⟨a, ha', rfl⟩
    rw [collinear_iff_of_mem (Set.mem_insert (0 : V3) _)] at hcol
    obtain ⟨v0, hv0⟩ := hcol
    rw [collinear_iff_of_mem (Set.mem_insert x e)]
    refine ⟨v0, fun z hz => ?_⟩
    have hzm : z - x ∈ insert (0 : V3) ((· - x) '' e) := heq ▸ ⟨z, hz, rfl⟩
    obtain ⟨r, hr⟩ := hv0 (z - x) hzm
    exact ⟨r, by simpa [vadd_eq_add, sub_eq_add_neg] using congrArg (· + x) hr⟩
  · rintro e1' he1' e2' he2'
    have hmem : ∀ s', s' ∈ shiftE x E ∪ {s | ∃ v ∈ shiftV x V, s = {v}} →
        ∃ s ∈ E ∪ {s | ∃ v ∈ V, s = {v}}, s' = (· - x) '' s := by
      rintro s' (⟨e, he, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
      · exact ⟨e, Or.inl he, rfl⟩
      · exact ⟨{v}, Or.inr ⟨v, hv, rfl⟩, by simp⟩
    obtain ⟨e1, he1, rfl⟩ := hmem e1' he1'
    obtain ⟨e2, he2, rfl⟩ := hmem e2' he2'
    have h0 : ({(0 : V3)} : Set V3) = (· - x) '' {x} := by simp
    rw [h0, affGe_shift_image, affGe_shift_image, ← Set.image_inter hinj,
      hfan7 e1 he1 e2 he2, ← Set.image_inter hinj, affGe_shift_image]

private theorem setOfEdge_shift {x v : V3} {V : Set V3} {E : Set (Set V3)} :
    setOfEdge (v - x) (shiftV x V) (shiftE x E) = (· - x) '' setOfEdge v V E := by
  ext z
  constructor
  · rintro ⟨he, ⟨w, hwV, rfl⟩⟩
    exact ⟨w, ⟨pair_mem_shiftE.mp he, hwV⟩, rfl⟩
  · rintro ⟨w, ⟨he, hwV⟩, rfl⟩
    exact ⟨pair_mem_shiftE.mpr he, ⟨w, hwV, rfl⟩⟩

private theorem ncard_setOfEdge_shift {x v : V3} {V : Set V3} {E : Set (Set V3)} :
    (setOfEdge (v - x) (shiftV x V) (shiftE x E)).ncard = (setOfEdge v V E).ncard := by
  have hinj : Function.Injective (fun p : V3 => p - x) := (shiftPt x).injective
  rw [setOfEdge_shift, Set.ncard_image_of_injective _ hinj]

private theorem sigmaFan_shift {x v u : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x) = sigmaFan x V E v u - x := by
  have hfan0 := FAN_shift hfan
  have huS : u ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  by_cases hsing : setOfEdge v V E = {u}
  · have hsing0 : setOfEdge (v - x) (shiftV x V) (shiftE x E) = {u - x} := by
      rw [setOfEdge_shift, hsing]; simp
    unfold sigmaFan
    rw [if_pos hsing0, if_pos hsing]
  · have hsing0 : setOfEdge (v - x) (shiftV x V) (shiftE x E) ≠ {u - x} := by
      intro h; apply hsing
      rw [setOfEdge_shift] at h
      have h' : (· - x) '' setOfEdge v V E = (· - x) '' {u} := by simpa using h
      exact Set.image_injective.mpr (shiftPt x).injective h'
    obtain ⟨hσmem, hσne, hσmin⟩ := SIGMA_FAN hsing hfan huS
    apply UNIQUE_SIGMA_FAN hsing0 hfan0 (by rw [setOfEdge_shift]; exact ⟨u, huS, rfl⟩)
      (by rw [setOfEdge_shift]; exact ⟨_, hσmem, rfl⟩)
      (fun h => hσne ((shiftPt x).injective h))
    intro w1 hw1 hne1
    rw [setOfEdge_shift] at hw1
    obtain ⟨w, hwS, rfl⟩ := hw1
    have hwu : w ≠ u := fun h => hne1 (congrArg (· - x) h)
    have ha1 : azim 0 (v - x) (u - x) (sigmaFan x V E v u - x) =
        azim x v u (sigmaFan x V E v u) := (azim_sub_self x v u _).symm
    have ha2 : azim 0 (v - x) (u - x) (w - x) = azim x v u w := (azim_sub_self x v u w).symm
    change azim 0 (v - x) (u - x) (sigmaFan x V E v u - x) ≤ azim 0 (v - x) (u - x) (w - x)
    rw [ha1, ha2]
    exact hσmin w hwS hwu

private theorem inverse1SigmaFan_shift {x v u : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    inverse1SigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x) =
      inverse1SigmaFan x V E v u - x := by
  have hfan0 := FAN_shift hfan
  have hvu0 : {v - x, u - x} ∈ shiftE x E := pair_mem_shiftE.mpr hvu
  set w := inverse1SigmaFan x V E v u
  have hvw : {v, w} ∈ E := (INVERSE1_SIGMA_FAN hfan).1 u hvu
  have hσw : sigmaFan x V E v w = u := (INVERSE1_SIGMA_FAN hfan).2.1 u hvu
  have hvw0 : {v - x, w - x} ∈ shiftE x E := pair_mem_shiftE.mpr hvw
  have hσw0 : sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (w - x) = u - x := by
    rw [sigmaFan_shift hfan hvw, hσw]
  calc inverse1SigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x)
      = inverse1SigmaFan 0 (shiftV x V) (shiftE x E) (v - x)
          (sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (w - x)) := by rw [hσw0]
    _ = w - x := (INVERSE1_SIGMA_FAN hfan0).2.2 (w - x) hvw0

private theorem azimFan_shift {x v u : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    azimFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x) = azimFan x V E v u := by
  unfold azimFan
  rw [ncard_setOfEdge_shift]
  split_ifs
  · rw [sigmaFan_shift hfan hvu, ← azim_sub_self]
  · rfl

private theorem fan80_shift {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (h80 : fan80 x V E) : fan80 0 (shiftV x V) (shiftE x E) := by
  intro v' u' he'
  obtain ⟨e, he, himg⟩ := he'
  obtain ⟨v, w, hvw, rfl⟩ := edge_eq_pair hfan.2.1 he
  have hpair : ({v - x, w - x} : Set V3) = {v', u'} := by
    simpa [Set.image_pair] using himg
  have hcases : (v' = v - x ∧ u' = w - x) ∨ (v' = w - x ∧ u' = v - x) := by
    have h1 : v' ∈ ({v - x, w - x} : Set V3) := hpair ▸ Set.mem_insert v' {u'}
    have h2 : u' ∈ ({v - x, w - x} : Set V3) := hpair ▸ Set.mem_insert_of_mem v' rfl
    have hne : v' ≠ u' := by
      intro h; subst h
      have hcard : ({v - x, w - x} : Set V3).ncard = 2 :=
        Set.ncard_pair (fun heq => hvw ((shiftPt x).injective heq))
      rw [hpair] at hcard; simp at hcard
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [sigmaFan_shift hfan he, ← azim_sub_self]; exact h80 v w he
  · have he_sw : {w, v} ∈ E := by rw [Set.pair_comm]; exact he
    rw [sigmaFan_shift hfan he_sw, ← azim_sub_self]; exact h80 w v he_sw

private theorem xfan_shift {x : V3} {V : Set V3} {E : Set (Set V3)} :
    xfan 0 (shiftV x V) (shiftE x E) = (· - x) '' xfan x V E := by
  ext y
  simp only [xfan, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hy⟩
    have h0 : ({(0 : V3)} : Set V3) = (· - x) '' {x} := by simp
    rw [h0, affGe_shift_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z, ⟨e, he, hz⟩, rfl⟩
  · rintro ⟨z, ⟨e, he, hz⟩, rfl⟩
    refine ⟨(· - x) '' e, ⟨e, he, rfl⟩, ?_⟩
    have h0 : ({(0 : V3)} : Set V3) = (· - x) '' {x} := by simp
    rw [h0, affGe_shift_image]
    exact ⟨z, hz, rfl⟩

private theorem yfan_shift {x : V3} {V : Set V3} {E : Set (Set V3)} :
    yfan 0 (shiftV x V) (shiftE x E) = (· - x) '' yfan x V E := by
  ext y
  simp only [yfan, Set.mem_sdiff, Set.mem_univ, true_and, xfan_shift, Set.mem_image]
  constructor
  · intro hy
    refine ⟨y + x, fun h => hy ⟨y + x, h, by abel⟩, by abel⟩
  · rintro ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact hz (((shiftPt x).injective hwz) ▸ hw)

private theorem connectedComponentIn_shift {x : V3} {S : Set V3} {b : V3} :
    connectedComponentIn ((· - x) '' S) (b - x) = (· - x) '' connectedComponentIn S b := by
  ext y
  constructor
  · intro hy
    refine ⟨y + x, ?_, by abel⟩
    by_cases hb : b ∈ S
    · have hpre : IsPreconnected ((· + x) '' connectedComponentIn ((· - x) '' S) (b - x)) :=
        isPreconnected_connectedComponentIn.image _ (continuous_id.add continuous_const).continuousOn
      have hsub' : (· + x) '' connectedComponentIn ((· - x) '' S) (b - x) ⊆ S := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨w, hw, hzw⟩ := connectedComponentIn_subset _ _ hz
        have hwz : w = z + x := by
          have := congrArg (· + x) hzw
          simpa [sub_add_cancel] using this
        change z + x ∈ S
        rwa [← hwz]
      have hb_in : b ∈ (· + x) '' connectedComponentIn ((· - x) '' S) (b - x) :=
        ⟨b - x, mem_connectedComponentIn ⟨b, hb, rfl⟩, by abel⟩
      exact hpre.subset_connectedComponentIn hb_in hsub' ⟨y, hy, rfl⟩
    · exfalso
      have hbx : b - x ∉ (· - x) '' S := fun ⟨w, hw, h⟩ => hb ((shiftPt x).injective h ▸ hw)
      have hy_emp : connectedComponentIn ((· - x) '' S) (b - x) = ∅ :=
        connectedComponentIn_eq_empty hbx
      rw [hy_emp] at hy
      exact hy
  · rintro ⟨z, hz, rfl⟩
    by_cases hb : b ∈ S
    · have hpre : IsPreconnected ((· - x) '' connectedComponentIn S b) :=
        isPreconnected_connectedComponentIn.image _ (continuous_id.sub continuous_const).continuousOn
      have hsub : (· - x) '' connectedComponentIn S b ⊆ (· - x) '' S :=
        Set.image_mono (connectedComponentIn_subset S b)
      have hb_in : b - x ∈ (· - x) '' connectedComponentIn S b :=
        ⟨b, mem_connectedComponentIn hb, rfl⟩
      exact hpre.subset_connectedComponentIn hb_in hsub ⟨z, hz, rfl⟩
    · exfalso
      have hze : connectedComponentIn S b = ∅ := connectedComponentIn_eq_empty hb
      rw [hze] at hz
      exact hz

private theorem topologicalComponentYfan_shift {x : V3} {V : Set V3} {E : Set (Set V3)} :
    topologicalComponentYfan 0 (shiftV x V) (shiftE x E) =
      (fun U => (· - x) '' U) '' topologicalComponentYfan x V E := by
  ext U
  simp only [topologicalComponentYfan, yfan_shift, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨connectedComponentIn (yfan x V E) b, ⟨b, hb, rfl⟩, connectedComponentIn_shift.symm⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b - x, ⟨b, hb, rfl⟩, connectedComponentIn_shift⟩

private theorem dartLeadsInto_shift {x v u : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    dartLeadsInto 0 (shiftV x V) (shiftE x E) (v - x) (u - x) =
      (· - x) '' dartLeadsInto x V E v u := by
  have hfan0 := FAN_shift hfan
  have hvu0 : {v - x, u - x} ∈ shiftE x E := pair_mem_shiftE.mpr hvu
  obtain ⟨h, hh0, hspec⟩ := dartLeadsInto_spec hfan hvu
  apply unique_dart_leads_into hfan0 hvu0 ((· - x) '' dartLeadsInto x V E v u)
  refine ⟨h, hh0, fun s y hs0 hsh hy => ?_⟩
  have hrw_eq : rwDartFan 0 (shiftV x V) (shiftE x E)
      (0, v - x, u - x, sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x)) (Real.cos s) =
      (· - x) '' rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) := by
    ext p
    have hmem_iff : ∀ q : V3,
        q - x ∈ rwDartFan 0 (shiftV x V) (shiftE x E)
          (0, v - x, u - x, sigmaFan 0 (shiftV x V) (shiftE x E) (v - x) (u - x)) (Real.cos s) ↔
        q ∈ rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) := by
      intro q
      simp only [rwDartFan, Set.mem_inter_iff, rconeFan, Set.mem_setOf_eq, sub_zero,
        dist_eq_norm]
      refine and_congr ?_ (by simp only [WithLp.ofLp_zero, sub_zero]; rfl)
      unfold wDartFan
      rw [ncard_setOfEdge_shift, sigmaFan_shift hfan hvu]
      by_cases h1 : 1 < (setOfEdge v V E).ncard
      · simp only [gt_iff_lt, h1, ↓reduceIte, wedge, Set.mem_setOf_eq, ← azim_sub_self]
        refine and_congr ?_ Iff.rfl
        have hcol_iff : Collinear3 0 (v - x) (q - x) ↔ Collinear3 x v q := by
          by_cases hvx : v = x
          · subst hvx; rw [sub_self]
            exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
          · rw [collinear3_iff_smul (sub_ne_zero.mpr hvx), collinear3_iff_smul hvx]
            simp only [sub_zero]
        exact not_congr hcol_iff
      · simp only [gt_iff_lt, h1, ↓reduceIte]
        have hsing : setOfEdge (v - x) (shiftV x V) (shiftE x E) = {u - x} ↔
            setOfEdge v V E = {u} := by
          rw [setOfEdge_shift]
          have : ({u - x} : Set V3) = (· - x) '' {u} := by simp
          rw [this]
          exact (Set.image_injective.mpr (shiftPt x).injective).eq_iff
        have hemp : setOfEdge (v - x) (shiftV x V) (shiftE x E) = ∅ ↔
            setOfEdge v V E = ∅ := by
          rw [setOfEdge_shift, Set.image_eq_empty]
        by_cases h2 : setOfEdge v V E = {u}
        · rw [if_pos (hsing.mpr h2), if_pos h2]
          simp only [Set.mem_sdiff, Set.mem_univ, true_and, not_iff_not]
          have hpair : ({(0 : V3), v - x} : Set V3) = (· - x) '' {x, v} := by
            ext z; simp [Set.image_pair]
          have hsing' : ({u - x} : Set V3) = (· - x) '' {u} := by simp
          rw [hpair, hsing', affGe_shift_image]
          exact (shiftPt x).injective.mem_set_image
        · rw [if_neg (mt hsing.mp h2), if_neg h2]
          by_cases h3 : setOfEdge v V E = ∅
          · exfalso
            have huS : u ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
            rw [h3] at huS
            exact huS
          · rw [if_neg (mt hemp.mp h3), if_neg h3]; rfl
    constructor
    · intro hp
      exact ⟨p + x, (hmem_iff (p + x)).mp (by simpa [add_sub_cancel_right] using hp), by abel⟩
    · rintro ⟨q, hq, rfl⟩
      exact (hmem_iff q).mpr hq
  rw [hrw_eq] at hy ⊢
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨hsub, hcomp⟩ := hspec s q hs0 hsh hq
  refine ⟨Set.image_mono hsub, ?_⟩
  rw [yfan_shift, connectedComponentIn_shift, hcomp]

/-! ### Hypermap isomorphism under translation `shiftPair x` -/

private theorem hypermap_shift_darts {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).darts =
      (hypermapOfFan x V E hfan).darts.image (shiftPair x) := by
  ext d
  simp only [hypermapOfFan, Set.Finite.mem_toFinset, Finset.mem_image, dart1OfFan, Set.mem_setOf_eq]
  constructor
  · intro hd
    refine ⟨(d.1 + x, d.2 + x), ?_, by ext <;> simp [shiftPair, shiftPt]⟩
    have : ({(d.1 + x) - x, (d.2 + x) - x} : Set V3) ∈ shiftE x E := by
      simpa [add_sub_cancel_right] using hd
    exact pair_mem_shiftE.mp this
  · rintro ⟨d0, hd0, rfl⟩
    exact pair_mem_shiftE.mpr hd0

private theorem hypermap_shift_edgeMap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).edgeMap (shiftPair x d) =
      shiftPair x ((hypermapOfFan x V E hfan).edgeMap d) := by
  have hd0 : shiftPair x d ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).darts := by
    rw [hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ hd
  rw [hypermapOfFan_edgeMap_eq (FAN_shift hfan) hd0, hypermapOfFan_edgeMap_eq hfan hd]
  rfl

private theorem hypermap_shift_nodeMap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).nodeMap (shiftPair x d) =
      shiftPair x ((hypermapOfFan x V E hfan).nodeMap d) := by
  have hd0 : shiftPair x d ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).darts := by
    rw [hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ hd
  have hd1 : d ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd
  rw [hypermapOfFan_nodeMap_eq (FAN_shift hfan) hd0, hypermapOfFan_nodeMap_eq hfan hd]
  simp only [nFanPair, shiftPair, Equiv.prodCongr_apply, Prod.map_apply, shiftPt,
    Equiv.subRight_apply]
  congr 1
  exact sigmaFan_shift hfan hd1

private theorem hypermap_shift_faceMap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).faceMap (shiftPair x d) =
      shiftPair x ((hypermapOfFan x V E hfan).faceMap d) := by
  have hd0 : shiftPair x d ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).darts := by
    rw [hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ hd
  have hd1 : d ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd
  have h21 : {d.2, d.1} ∈ E := by rw [Set.pair_comm]; exact hd1
  have h21_0 : {d.2 - x, d.1 - x} ∈ shiftE x E := pair_mem_shiftE.mpr h21
  rw [hypermapOfFan_faceMap_eq (FAN_shift hfan) hd0, hypermapOfFan_faceMap_eq hfan hd]
  simp only [fFanPair, shiftPair, Equiv.prodCongr_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd,
    shiftPt, Equiv.subRight_apply]
  congr 1
  rw [← inverse_sigma_fan_eq_inverse1 (FAN_shift hfan) h21_0,
    ← inverse_sigma_fan_eq_inverse1 hfan h21]
  exact inverse1SigmaFan_shift hfan h21

private theorem orbitMap_conj {α : Type*} {D : Finset α} {f g : Equiv.Perm α}
    (hf : PermutesOn f D) (e : α ≃ α)
    (hconj : ∀ a ∈ D, g (e a) = e (f a)) {a : α} (ha : a ∈ D) :
    orbitMap g (e a) = e '' orbitMap f a := by
  have hpow : ∀ n : ℕ, (g ^ n) (e a) = e ((f ^ n) a) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      exact hconj _ (hf.pow_apply_mem k ha)
  ext y
  simp only [orbitMap, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨(f ^ n) a, ⟨n, rfl⟩, (hpow n).symm⟩
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, hpow n⟩

private theorem setOfOrbits_conj {α : Type*} [DecidableEq α] {D D' : Finset α}
    {f g : Equiv.Perm α} (hf : PermutesOn f D) (e : α ≃ α)
    (hD : D' = D.image e) (hconj : ∀ a ∈ D, g (e a) = e (f a)) :
    setOfOrbits D' g = (fun s => e '' s) '' setOfOrbits D f := by
  ext s
  simp only [setOfOrbits, Set.mem_setOf_eq, Set.mem_image, hD, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨orbitMap f a, ⟨a, ha, rfl⟩, (orbitMap_conj hf e hconj ha).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨e a, ⟨a, ha, rfl⟩, orbitMap_conj hf e hconj ha⟩

private theorem hypermap_shift_faceSet {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).faceSet =
      (fun f => (shiftPair x) '' f) '' (hypermapOfFan x V E hfan).faceSet :=
  setOfOrbits_conj (hypermapOfFan x V E hfan).faceMap_permutes (shiftPair x)
    (hypermap_shift_darts hfan) (fun _ hd => hypermap_shift_faceMap hfan hd)

private theorem hypermap_shift_nodeSet {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).nodeSet =
      (fun f => (shiftPair x) '' f) '' (hypermapOfFan x V E hfan).nodeSet :=
  setOfOrbits_conj (hypermapOfFan x V E hfan).nodeMap_permutes (shiftPair x)
    (hypermap_shift_darts hfan) (fun _ hd => hypermap_shift_nodeMap hfan hd)

private theorem hypermap_shift_edgeSet {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).edgeSet =
      (fun f => (shiftPair x) '' f) '' (hypermapOfFan x V E hfan).edgeSet :=
  setOfOrbits_conj (hypermapOfFan x V E hfan).edgeMap_permutes (shiftPair x)
    (hypermap_shift_darts hfan) (fun _ hd => hypermap_shift_edgeMap hfan hd)

private theorem hypermap_shift_setOfComponents {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) :
    (hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)).setOfComponents =
      (fun s => (shiftPair x) '' s) '' (hypermapOfFan x V E hfan).setOfComponents := by
  set H := hypermapOfFan x V E hfan
  set H0 := hypermapOfFan 0 (shiftV x V) (shiftE x E) (FAN_shift hfan)
  have hgo : ∀ u ∈ H.darts, ∀ v, H.goOneStep u v →
      v ∈ H.darts ∧ H0.goOneStep (shiftPair x u) (shiftPair x v) := by
    intro u hu v hstep
    rcases hstep with rfl | rfl | rfl
    · exact ⟨H.edgeMap_permutes.apply_mem hu,
        Or.inl (hypermap_shift_edgeMap hfan hu).symm⟩
    · exact ⟨H.nodeMap_permutes.apply_mem hu,
        Or.inr (Or.inl (hypermap_shift_nodeMap hfan hu).symm)⟩
    · exact ⟨H.faceMap_permutes.apply_mem hu,
        Or.inr (Or.inr (hypermap_shift_faceMap hfan hu).symm)⟩
  have hgo_inv : ∀ u ∈ H.darts, ∀ v', H0.goOneStep (shiftPair x u) v' →
      ∃ v ∈ H.darts, v' = shiftPair x v ∧ H.goOneStep u v := by
    intro u hu v' hstep
    rcases hstep with rfl | rfl | rfl
    · exact ⟨H.edgeMap u, H.edgeMap_permutes.apply_mem hu,
        hypermap_shift_edgeMap hfan hu, Or.inl rfl⟩
    · exact ⟨H.nodeMap u, H.nodeMap_permutes.apply_mem hu,
        hypermap_shift_nodeMap hfan hu, Or.inr (Or.inl rfl)⟩
    · exact ⟨H.faceMap u, H.faceMap_permutes.apply_mem hu,
        hypermap_shift_faceMap hfan hu, Or.inr (Or.inr rfl)⟩
  have hrel : ∀ a ∈ H.darts,
      H0.combComponent (shiftPair x a) = (shiftPair x) '' H.combComponent a := by
    intro a ha
    ext y
    simp only [Hypermap.combComponent, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨p, n, hp0, hpn, hpath⟩
      have hlift : ∀ k ≤ n, ∃ q : ℕ → V3 × V3,
          q 0 = a ∧ q k ∈ H.darts ∧ p k = shiftPair x (q k) ∧ H.isPath q k := by
        intro k hk
        induction k with
        | zero => exact ⟨fun _ => a, rfl, ha, hp0, True.intro⟩
        | succ m ih =>
          obtain ⟨q, hq0, hqm, hpm, hqm_path⟩ := ih (Nat.le_of_succ_le hk)
          have hstep : H0.goOneStep (shiftPair x (q m)) (p (m + 1)) := by
            rw [← hpm]; exact H0.goOneStep_of_isPath hpath hk
          obtain ⟨c, hc, hpc, hqstep⟩ := hgo_inv (q m) hqm (p (m + 1)) hstep
          refine ⟨fun i => if i ≤ m then q i else c, by simp [hq0], by simp [hc],
            by simp [hpc], ?_⟩
          rw [H.isPath_succ]
          refine ⟨?_, by simp [hqstep]⟩
          have hsub : ∀ j ≤ m, H.isPath (fun i => if i ≤ m then q i else c) j := by
            intro j hj
            induction j with
            | zero => exact True.intro
            | succ r ihr =>
              rw [H.isPath_succ]
              refine ⟨ihr (Nat.le_of_succ_le hj), ?_⟩
              have hr1 : r ≤ m := Nat.le_of_succ_le hj
              simp only [hr1, hj, ↓reduceIte]
              exact H.goOneStep_of_isPath hqm_path hj
          exact hsub m le_rfl
      obtain ⟨q, hq0, _, hqn, hqpath⟩ := hlift n le_rfl
      exact ⟨q n, ⟨q, n, hq0, rfl, hqpath⟩, (hpn.symm.trans hqn).symm⟩
    · rintro ⟨v, ⟨p, n, hp0, hpn, hpath⟩, rfl⟩
      have hfwd : ∀ k ≤ n, p k ∈ H.darts ∧ H0.isPath (fun i => shiftPair x (p i)) k := by
        intro k hk
        induction k with
        | zero => exact ⟨hp0.symm ▸ ha, True.intro⟩
        | succ m ih =>
          obtain ⟨hpm, hpm_path⟩ := ih (Nat.le_of_succ_le hk)
          obtain ⟨hpm1, hstep0⟩ := hgo (p m) hpm (p (m + 1)) (H.goOneStep_of_isPath hpath hk)
          exact ⟨hpm1, (H0.isPath_succ _ m).mpr ⟨hpm_path, hstep0⟩⟩
      exact ⟨fun i => shiftPair x (p i), n, congrArg (shiftPair x) hp0,
        congrArg (shiftPair x) hpn, (hfwd n le_rfl).2⟩
  ext s
  simp only [Hypermap.setOfComponents, Hypermap.setPartComponents, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨a0, ha0, rfl⟩
    rw [show H0.darts = H.darts.image (shiftPair x) from hypermap_shift_darts hfan,
      Finset.mem_image] at ha0
    obtain ⟨a, ha, rfl⟩ := ha0
    exact ⟨H.combComponent a, ⟨a, ha, rfl⟩, (hrel a ha).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have ha0 : shiftPair x a ∈ H0.darts := by
      rw [show H0.darts = H.darts.image (shiftPair x) from hypermap_shift_darts hfan]
      exact Finset.mem_image_of_mem _ ha
    exact ⟨shiftPair x a, ha0, hrel a ha⟩

private theorem sol_shift {x : V3} {U : Set V3} :
    sol 0 ((· - x) '' U) = sol x U := by
  have hball : ∀ r : ℝ, ((· - x) '' U) ∩ Metric.ball (0 : V3) r =
      (· - x) '' (U ∩ Metric.ball x r) := by
    intro r; ext y
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero, Set.mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hnr⟩; exact ⟨z, ⟨hz, hnr⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hnr⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, hnr⟩
  have hrad : ∀ r : ℝ, radialNorm r 0 (((· - x) '' U) ∩ Metric.ball 0 r) ↔
      radialNorm r x (U ∩ Metric.ball x r) := by
    intro r
    rw [hball r]
    unfold radialNorm
    constructor
    · rintro ⟨_, hcl⟩
      refine ⟨Set.inter_subset_right, fun u hu t ht htn => ?_⟩
      have hu' : (0 : V3) + u ∈ (· - x) '' (U ∩ Metric.ball x r) :=
        ⟨x + u, hu, by abel⟩
      have hres := hcl u hu' t ht htn
      obtain ⟨z, hz, hzeq⟩ := hres
      have hzeq' : z = x + t • u := by
        have := congrArg (· + x) hzeq
        simpa [sub_add_cancel, zero_add, add_comm] using this
      rwa [← hzeq']
    · rintro ⟨_, hcl⟩
      refine ⟨?_, fun u hu t ht htn => ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        simpa [Metric.mem_ball, dist_eq_norm, sub_zero] using hz.2
      · obtain ⟨z, hz, hzeq⟩ := hu
        have hz' : x + u ∈ U ∩ Metric.ball x r := by
          have hzeq' : z = x + u := by
            have := congrArg (· + x) hzeq
            simpa [sub_add_cancel, zero_add, add_comm] using this
          rwa [← hzeq']
        exact ⟨x + t • u, hcl u hz' t ht htn, by abel⟩
  have hmeas : ∀ r : ℝ, MeasurableSet (((· - x) '' U) ∩ Metric.ball 0 r) ↔
      MeasurableSet (U ∩ Metric.ball x r) := by
    intro r
    rw [hball r]
    have heq : (· - x) '' (U ∩ Metric.ball x r) = (fun z : V3 => z + x) ⁻¹' (U ∩ Metric.ball x r) := by
      ext z; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨w, hw, h⟩
        have hwz : w = z + x := by
          have := congrArg (· + x) h
          simpa [sub_add_cancel] using this
        rwa [← hwz]
      · intro hz; exact ⟨z + x, hz, by abel⟩
    rw [heq]
    exact ⟨fun h => by
        have h' := (measurable_id.sub (measurable_const (a := x))) h
        have hpre : ((id : V3 → V3) - fun _ => x) ⁻¹' ((fun z => z + x) ⁻¹' (U ∩ Metric.ball x r)) =
            U ∩ Metric.ball x r := by
          ext z; simp only [Set.mem_preimage, Pi.sub_apply, id_eq, sub_add_cancel]
        rwa [hpre] at h',
      fun h => (measurable_id.add (measurable_const (a := x))) h⟩
  have hvol : ∀ r : ℝ, volume.real (((· - x) '' U) ∩ Metric.ball 0 r) =
      volume.real (U ∩ Metric.ball x r) := by
    intro r
    rw [hball r]
    have hadd : (· - x) '' (U ∩ Metric.ball x r) = (fun z : V3 => (-x) + z) '' (U ∩ Metric.ball x r) := by
      ext z; simp [sub_eq_add_neg, add_comm]
    rw [hadd, volume_real_add_left]
  unfold sol
  have hex : (∃ r : ℝ, 0 < r ∧ MeasurableSet (((· - x) '' U) ∩ Metric.ball 0 r) ∧
      radialNorm r 0 (((· - x) '' U) ∩ Metric.ball 0 r)) ↔
      (∃ r : ℝ, 0 < r ∧ MeasurableSet (U ∩ Metric.ball x r) ∧
        radialNorm r x (U ∩ Metric.ball x r)) := by
    constructor <;> rintro ⟨r, hr, hm, hrad'⟩
    · exact ⟨r, hr, (hmeas r).mp hm, (hrad r).mp hrad'⟩
    · exact ⟨r, hr, (hmeas r).mpr hm, (hrad r).mpr hrad'⟩
  by_cases h1 : ∃ r : ℝ, 0 < r ∧ MeasurableSet (U ∩ Metric.ball x r) ∧
      radialNorm r x (U ∩ Metric.ball x r)
  · have h0 := hex.mpr h1
    rw [dif_pos h0, dif_pos h1]
    set r0 := Classical.choose h0
    set r1 := Classical.choose h1
    obtain ⟨hr0, hm0, hrad0⟩ := Classical.choose_spec h0
    obtain ⟨hr1, hm1, hrad1⟩ := Classical.choose_spec h1
    rw [hvol r0]
    have heq1 := sol_spec (x := x) (C := U) (r := r0) hr0 ((hmeas r0).mp hm0) ((hrad r0).mp hrad0)
    have heq2 := sol_spec (x := x) (C := U) (r := r1) hr1 hm1 hrad1
    unfold sol at heq1 heq2
    rw [dif_pos h1] at heq1 heq2
    linarith
  · rw [dif_neg (mt hex.mp h1), dif_neg h1]

/-! ## 4. General `x : V3` Exported Theorems (Exact Legacy Signatures) -/

/-- `DARTSET_LEADS_INTO_FAN` (`PlanarityComponent.lean:381`): every dart in a face leads into
`dartsetLeadsIntoFan x V E ds`. -/
theorem DARTSET_LEADS_INTO_FAN {x : V3} {V : Set V3} {E : Set (Set V3)}
    {ds : Set (V3 × V3)}
    (hfan : FAN x V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) :
    ∀ y ∈ ds, dartsetLeadsIntoFan x V E ds = dartLeadsInto x V E y.1 y.2 := by
  have hfan0 := FAN_shift hfan
  have hcard0 : ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
    rintro _ ⟨v, hv, rfl⟩; rw [ncard_setOfEdge_shift]; exact hcard v hv
  have h80_0 := fan80_shift hfan hfan80
  have hds0 : (shiftPair x) '' ds ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceSet := by
    rw [hypermap_shift_faceSet hfan]; exact ⟨ds, hds, rfl⟩
  have hspec0 := (dartsetLeadsIntoFan_zero_eq_faceCone hfan0 hcard0 h80_0 hds0).2
  have hex : ∃ s : Set V3, ∀ y ∈ ds, s = dartLeadsInto x V E y.1 y.2 := by
    refine ⟨(· + x) '' dartsetLeadsIntoFan 0 (shiftV x V) (shiftE x E) ((shiftPair x) '' ds),
      fun y hy => ?_⟩
    have hy1 : y ∈ dart1OfFan V E := dart1_of_mem_face hfan hds hy
    have h1 := hspec0 (shiftPair x y) ⟨y, hy, rfl⟩
    have h2 : dartLeadsInto 0 (shiftV x V) (shiftE x E) (y.1 - x) (y.2 - x) =
        (· - x) '' dartLeadsInto x V E y.1 y.2 := dartLeadsInto_shift hfan hy1
    change dartsetLeadsIntoFan 0 (shiftV x V) (shiftE x E) ((shiftPair x) '' ds) =
      dartLeadsInto 0 (shiftV x V) (shiftE x E) (y.1 - x) (y.2 - x) at h1
    rw [h1, h2]
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa [sub_add_cancel] using hw
    · intro hz; exact ⟨z - x, ⟨z, hz, rfl⟩, sub_add_cancel z x⟩
  exact Classical.epsilon_spec hex

private theorem dartsetLeadsIntoFan_shift {x : V3} {V : Set V3} {E : Set (Set V3)}
    {ds : Set (V3 × V3)}
    (hfan : FAN x V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) :
    dartsetLeadsIntoFan 0 (shiftV x V) (shiftE x E) ((shiftPair x) '' ds) =
      (· - x) '' dartsetLeadsIntoFan x V E ds := by
  have hfan0 := FAN_shift hfan
  have hcard0 : ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
    rintro _ ⟨v, hv, rfl⟩; rw [ncard_setOfEdge_shift]; exact hcard v hv
  have h80_0 := fan80_shift hfan hfan80
  have hds0 : (shiftPair x) '' ds ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceSet := by
    rw [hypermap_shift_faceSet hfan]; exact ⟨ds, hds, rfl⟩
  obtain ⟨y0, hy0⟩ := face_nonempty hfan hds
  have hy01 : y0 ∈ dart1OfFan V E := dart1_of_mem_face hfan hds hy0
  rw [DARTSET_LEADS_INTO_FAN hfan hcard hfan80 hds y0 hy0,
    (dartsetLeadsIntoFan_zero_eq_faceCone hfan0 hcard0 h80_0 hds0).2 (shiftPair x y0) ⟨y0, hy0, rfl⟩]
  exact dartLeadsInto_shift hfan hy01

/-- `dartset_leads_into_is_topological_component_yfan` (`PlanarityComponent.lean`). -/
theorem dartset_leads_into_is_topological_component_yfan {x : V3}
    {V : Set V3} {E : Set (Set V3)} {ds : Set (V3 × V3)}
    (hfan : FAN x V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) :
    dartsetLeadsIntoFan x V E ds ∈ topologicalComponentYfan x V E := by
  have hfan0 := FAN_shift hfan
  have hcard0 : ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
    rintro _ ⟨v, hv, rfl⟩; rw [ncard_setOfEdge_shift]; exact hcard v hv
  have h80_0 := fan80_shift hfan hfan80
  have hds0 : (shiftPair x) '' ds ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceSet := by
    rw [hypermap_shift_faceSet hfan]; exact ⟨ds, hds, rfl⟩
  have hmem0 : dartsetLeadsIntoFan 0 (shiftV x V) (shiftE x E) ((shiftPair x) '' ds) ∈
      topologicalComponentYfan 0 (shiftV x V) (shiftE x E) := by
    rw [(dartsetLeadsIntoFan_zero_eq_faceCone hfan0 hcard0 h80_0 hds0).1]
    exact (faceCone_bijection_components hfan0 hcard0 h80_0).1 _ hds0 |>.1
  rw [dartsetLeadsIntoFan_shift hfan hcard hfan80 hds, topologicalComponentYfan_shift] at hmem0
  exact (Set.image_injective.mpr (shiftPt x).injective).mem_set_image.mp hmem0

/-- `dartset_leads_into_subset_yfan` (`PlanarityComponent.lean`). -/
theorem dartset_leads_into_subset_yfan {x : V3} {V : Set V3}
    {E : Set (Set V3)} {ds : Set (V3 × V3)}
    (hfan : FAN x V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet) :
    dartsetLeadsIntoFan x V E ds ⊆ yfan x V E :=
  topological_component_subset_yfan
    (dartset_leads_into_is_topological_component_yfan hfan hcard hfan80 hds)

/-- `PIIJBJK` (`ConformingAuto21.lean:828`): `FAN ∧ deg > 1 ∧ fan80 → conformingFan`. -/
theorem PIIJBJK (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E) :
    FAN x V E ∧
    (∀ v' : V3, v' ∈ V → 1 < (setOfEdge v' V E).ncard) ∧
    fan80 x V E →
      conformingFan x V E hfan := by
  rintro ⟨_, hcard, h80⟩
  have hfan0 := FAN_shift hfan
  have hcard0 : ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
    rintro _ ⟨v, hv, rfl⟩; rw [ncard_setOfEdge_shift]; exact hcard v hv
  have h80_0 := fan80_shift hfan h80
  obtain ⟨_, _, hbij0, hhs0, hsol0, hdiag0⟩ := conformingFan_zero_of_fan80 hfan0 hcard0 h80_0
  have hinj_set : Function.Injective (fun s : Set V3 => (· - x) '' s) :=
    Set.image_injective.mpr (shiftPt x).injective
  have hinj_pairset : Function.Injective (fun f : Set (V3 × V3) => (shiftPair x) '' f) :=
    Set.image_injective.mpr (shiftPair x).injective
  refine ⟨hcard, h80, ?_, ?_, ?_, ?_⟩
  · -- conformingBijectionFan
    intro s hs
    have hs0 : (· - x) '' s ∈ topologicalComponentYfan 0 (shiftV x V) (shiftE x E) := by
      rw [topologicalComponentYfan_shift]; exact ⟨s, hs, rfl⟩
    obtain ⟨f0, ⟨hf0, hseq0⟩, huniq0⟩ := hbij0 _ hs0
    rw [hypermap_shift_faceSet hfan] at hf0
    obtain ⟨f, hf, rfl⟩ := hf0
    refine ⟨f, ⟨hf, hinj_set (hseq0.trans (dartsetLeadsIntoFan_shift hfan hcard h80 hf))⟩, ?_⟩
    rintro f' ⟨hf', hs'⟩
    apply hinj_pairset
    apply huniq0 ((shiftPair x) '' f')
    refine ⟨by rw [hypermap_shift_faceSet hfan]; exact ⟨f', hf', rfl⟩, ?_⟩
    rw [dartsetLeadsIntoFan_shift hfan hcard h80 hf', hs']
  · -- conformingHalfSpaceFan
    intro f hf
    apply hinj_set
    dsimp only
    rw [← dartsetLeadsIntoFan_shift hfan hcard h80 hf]
    have hf0 : (shiftPair x) '' f ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceSet := by
      rw [hypermap_shift_faceSet hfan]; exact ⟨f, hf, rfl⟩
    rw [hhs0 _ hf0]
    ext p
    simp only [Set.mem_iInter, Set.mem_image]
    constructor
    · intro hp
      refine ⟨p + x, ?_, by abel⟩
      intro y hy
      have hy1 : y ∈ dart1OfFan V E := dart1_of_mem_face hfan hf hy
      have hy21 : {y.2, y.1} ∈ E := by rw [Set.pair_comm]; exact hy1
      have hpy := hp (shiftPair x y) ⟨y, hy, rfl⟩
      have h0 : ({(0 : V3), (shiftPair x y).1, (shiftPair x y).2} : Set V3) =
          (· - x) '' {x, y.1, y.2} := by ext z; simp [shiftPair, shiftPt]
      have hf1 : ({(f1Fan 0 (shiftV x V) (shiftE x E) (shiftPair x y)).2} : Set V3) =
          (· - x) '' {(f1Fan x V E y).2} := by
        simp only [f1Fan, shiftPair, Equiv.prodCongr_apply, Prod.map_fst,
          Prod.map_snd, shiftPt, Equiv.subRight_apply, inverse1SigmaFan_shift hfan hy21,
          Set.image_singleton]
      rw [h0, hf1, affGt_shift_image] at hpy
      obtain ⟨z, hz, hzeq⟩ := hpy
      have hzpx : z = p + x := by
        have := congrArg (· + x) hzeq
        simpa [sub_add_cancel] using this
      rwa [← hzpx]
    · rintro ⟨q, hq, rfl⟩ _ ⟨y, hy, rfl⟩
      have hy1 : y ∈ dart1OfFan V E := dart1_of_mem_face hfan hf hy
      have hy21 : {y.2, y.1} ∈ E := by rw [Set.pair_comm]; exact hy1
      have h0 : ({(0 : V3), (shiftPair x y).1, (shiftPair x y).2} : Set V3) =
          (· - x) '' {x, y.1, y.2} := by ext z; simp [shiftPair, shiftPt]
      have hf1 : ({(f1Fan 0 (shiftV x V) (shiftE x E) (shiftPair x y)).2} : Set V3) =
          (· - x) '' {(f1Fan x V E y).2} := by
        simp only [f1Fan, shiftPair, Equiv.prodCongr_apply, Prod.map_fst,
          Prod.map_snd, shiftPt, Equiv.subRight_apply, inverse1SigmaFan_shift hfan hy21,
          Set.image_singleton]
      rw [h0, hf1, affGt_shift_image]
      exact ⟨q, hq y hy, rfl⟩
  · -- conformingSolidAngleFan
    intro f hf
    dsimp only
    have hf0 : (shiftPair x) '' f ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceSet := by
      rw [hypermap_shift_faceSet hfan]; exact ⟨f, hf, rfl⟩
    obtain ⟨hmeas0, hrad0, hsol_eq0⟩ := hsol0 _ hf0
    rw [dartsetLeadsIntoFan_shift hfan hcard h80 hf] at hmeas0 hrad0 hsol_eq0
    have hshift_ball : ∀ r : ℝ, Metric.ball x r ∩ dartsetLeadsIntoFan x V E f =
        (· - x) ⁻¹' (Metric.ball (0 : V3) r ∩ ((· - x) '' dartsetLeadsIntoFan x V E f)) := by
      intro r; ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero]
      have hinj : Function.Injective (fun p : V3 => p - x) := (shiftPt x).injective
      rw [hinj.mem_set_image]
    refine ⟨fun r => by rw [hshift_ball r]; exact (measurable_id.sub (measurable_const (a := x))) (hmeas0 r),
      ?_, ?_⟩
    · obtain ⟨r, hr, _, hcl⟩ := hrad0
      refine ⟨r, hr, Set.inter_subset_right, fun u hu t ht htn => ?_⟩
      have hu' : (0 : V3) + u ∈ ((· - x) '' dartsetLeadsIntoFan x V E f) ∩ Metric.ball 0 r := by
        refine ⟨⟨x + u, hu.1, by abel⟩, ?_⟩
        simpa [Metric.mem_ball, dist_eq_norm, sub_zero] using hu.2
      obtain ⟨⟨z, hz, hzeq⟩, hzb⟩ := hcl u hu' t ht htn
      have hzx : z = x + t • u := by
        have := congrArg (· + x) hzeq
        simpa [sub_add_cancel, zero_add, add_comm] using this
      refine ⟨hzx ▸ hz, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simpa [Metric.mem_ball, dist_eq_norm] using hzb
    · rw [← sol_shift, hsol_eq0]
      congr 1
      have hfin : f.Finite := face_finite hfan hf
      have hfin0 : ((shiftPair x) '' f).Finite := hfin.image _
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin0]
      have hto : hfin0.toFinset = hfin.toFinset.image (shiftPair x) := by
        ext z; simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_image]
      rw [hto, Finset.sum_image (fun _ _ _ _ h => (shiftPair x).injective h)]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hy1 : y ∈ dart1OfFan V E := dart1_of_mem_face hfan hf (hfin.mem_toFinset.mp hy)
      change azimFan 0 (shiftV x V) (shiftE x E) (y.1 - x) (y.2 - x) - Real.pi =
        azimFan x V E y.1 y.2 - Real.pi
      rw [azimFan_shift hfan hy1]
  · -- conformingDiagonalFan
    intro f hf y hy z hz hyz
    have hf0 : (shiftPair x) '' f ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceSet := by
      rw [hypermap_shift_faceSet hfan]; exact ⟨f, hf, rfl⟩
    obtain ⟨hnc0, hcase0⟩ := hdiag0 _ hf0 (shiftPair x y) ⟨y, hy, rfl⟩ (shiftPair x z) ⟨z, hz, rfl⟩
      (fun h => hyz ((shiftPair x).injective h))
    have hnc : ¬ Collinear3 x y.1 z.1 := fun h => by
      apply hnc0
      have hcol : Collinear3 0 (y.1 - x) (z.1 - x) := by
        by_cases hxy : y.1 = x
        · subst hxy; rw [sub_self]; exact collinear3_of_eq rfl
        · rw [collinear3_iff_smul (sub_ne_zero.mpr hxy)]
          obtain ⟨t, ht⟩ := (collinear3_iff_smul hxy).mp h
          exact ⟨t, by simpa [sub_zero] using ht⟩
      exact hcol
    refine ⟨hnc, ?_⟩
    have hy1 : y ∈ dart1OfFan V E := dart1_of_mem_face hfan hf hy
    have hz1 : z ∈ dart1OfFan V E := dart1_of_mem_face hfan hf hz
    have hf1_eq : ∀ d ∈ dart1OfFan V E,
        f1Fan 0 (shiftV x V) (shiftE x E) (shiftPair x d) = shiftPair x (f1Fan x V E d) := by
      intro d hd
      have hd21 : {d.2, d.1} ∈ E := by rw [Set.pair_comm]; exact hd
      simp only [f1Fan, shiftPair, Equiv.prodCongr_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd,
        shiftPt, Equiv.subRight_apply]
      rw [inverse1SigmaFan_shift hfan hd21]
    rcases hcase0 with h1 | h2 | h3
    · rw [hf1_eq z hz1] at h1; exact Or.inl ((shiftPair x).injective h1)
    · rw [hf1_eq y hy1] at h2; exact Or.inr (Or.inl ((shiftPair x).injective h2))
    · right; right
      rw [dartsetLeadsIntoFan_shift hfan hcard h80 hf] at h3
      intro p hp
      have h0 : ({(0 : V3)} : Set V3) = (· - x) '' {x} := by simp
      have hpair : ({(shiftPair x y).1, (shiftPair x z).1} : Set V3) =
          (· - x) '' {y.1, z.1} := by ext q; simp [shiftPair, shiftPt]
      rw [h0, hpair, affGt_shift_image] at h3
      exact (shiftPt x).injective.mem_set_image.mp (h3 ⟨p, hp, rfl⟩)

/-- `SRPRNPL` (`ConformingAuto1.lean:504`): conforming fan hypermap is simple. -/
theorem SRPRNPL {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E)
    (hconf : conformingFan x V E hfan) :
    (hypermapOfFan x V E hfan).Simple := by
  have hfan0 := FAN_shift hfan
  have hcard0 : ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
    rintro _ ⟨v, hv, rfl⟩; rw [ncard_setOfEdge_shift]; exact hconf.1 v hv
  have h80_0 := fan80_shift hfan hconf.2.1
  have hsimp0 := simple_hypermapOfFan hfan0 hcard0 h80_0
  intro d hd
  have hd0 : shiftPair x d ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).darts := by
    rw [hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ hd
  have hnode0 : (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).node (shiftPair x d) =
      (shiftPair x) '' (hypermapOfFan x V E hfan).node d :=
    orbitMap_conj (hypermapOfFan x V E hfan).nodeMap_permutes (shiftPair x)
      (fun _ ha => hypermap_shift_nodeMap hfan ha) hd
  have hface0 : (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).face (shiftPair x d) =
      (shiftPair x) '' (hypermapOfFan x V E hfan).face d :=
    orbitMap_conj (hypermapOfFan x V E hfan).faceMap_permutes (shiftPair x)
      (fun _ ha => hypermap_shift_faceMap hfan ha) hd
  have h0 := hsimp0 (shiftPair x d) hd0
  rw [hnode0, hface0, ← Set.image_inter (shiftPair x).injective,
    show ({shiftPair x d} : Set (V3 × V3)) = (shiftPair x) '' {d} by simp] at h0
  exact Set.image_injective.mpr (shiftPair x).injective h0

/-- `WGVWSKE` (`ConformingAuto23.lean:1628`): conforming fan hypermap is connected. -/
theorem WGVWSKE (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E)
    (hconf : conformingFan x V E hfan) :
    (hypermapOfFan x V E hfan).Connected := by
  have hfan0 := FAN_shift hfan
  have hcard0 : ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
    rintro _ ⟨v, hv, rfl⟩; rw [ncard_setOfEdge_shift]; exact hconf.1 v hv
  have h80_0 := fan80_shift hfan hconf.2.1
  have hconn0 := numberOfComponents_hypermapOfFan_eq_one hfan0 hcard0 h80_0
  unfold Hypermap.Connected Hypermap.numberOfComponents
  have heq : (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).setOfComponents.ncard =
      (hypermapOfFan x V E hfan).setOfComponents.ncard := by
    rw [hypermap_shift_setOfComponents hfan,
      Set.ncard_image_of_injective _ (Set.image_injective.mpr (shiftPair x).injective)]
  exact heq.symm.trans hconn0

/-- `GGRLKHP` (`ConformingAuto23.lean:1796`): conforming fan hypermap is planar. -/
theorem GGRLKHP (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E)
    (hconf : conformingFan x V E hfan) :
    (hypermapOfFan x V E hfan).Planar := by
  have hfan0 := FAN_shift hfan
  have hcard0 : ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
    rintro _ ⟨v, hv, rfl⟩; rw [ncard_setOfEdge_shift]; exact hconf.1 v hv
  have h80_0 := fan80_shift hfan hconf.2.1
  have heul0 := euler_comb_hypermapOfFan hfan0 hcard0 h80_0
  have hconn := WGVWSKE x V E hfan hconf
  have hinj := Set.image_injective.mpr (shiftPair x).injective
  have hN : (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).numberOfNodes =
      (hypermapOfFan x V E hfan).numberOfNodes := by
    unfold Hypermap.numberOfNodes
    rw [hypermap_shift_nodeSet hfan, Set.ncard_image_of_injective _ hinj]
  have hE : (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).numberOfEdges =
      (hypermapOfFan x V E hfan).numberOfEdges := by
    unfold Hypermap.numberOfEdges
    rw [hypermap_shift_edgeSet hfan, Set.ncard_image_of_injective _ hinj]
  have hF : (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).numberOfFaces =
      (hypermapOfFan x V E hfan).numberOfFaces := by
    unfold Hypermap.numberOfFaces
    rw [hypermap_shift_faceSet hfan, Set.ncard_image_of_injective _ hinj]
  have hD : (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).darts.card =
      (hypermapOfFan x V E hfan).darts.card := by
    rw [hypermap_shift_darts hfan, Finset.card_image_of_injective _ (shiftPair x).injective]
  unfold Hypermap.Planar
  rw [hconn, mul_one, ← hN, ← hE, ← hF, ← hD]
  exact heul0

/-- `SUM_SOL_IN_FACE_SET_EQ_4PI` (`ConformingAuto6.lean:663`). -/
theorem SUM_SOL_IN_FACE_SET_EQ_4PI {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) :
    (∑ᶠ f ∈ (hypermapOfFan x V E hfan).faceSet,
        sol x (dartsetLeadsIntoFan x V E f)) = 4 * Real.pi := by
  have hfan0 := FAN_shift hfan
  have hcard0 : ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
    rintro _ ⟨v, hv, rfl⟩; rw [ncard_setOfEdge_shift]; exact hconf.1 v hv
  have h80_0 := fan80_shift hfan hconf.2.1
  have hsum0 := sum_sol_faceCone_eq_four_pi hfan0 hcard0 h80_0
  have hfin := (hypermapOfFan x V E hfan).faceSet_finite
  have hfin0 := (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceSet_finite
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin0] at hsum0
  have hto : hfin0.toFinset = hfin.toFinset.image (fun f => (shiftPair x) '' f) := by
    ext f; simp [hypermap_shift_faceSet hfan]
  rw [hto, Finset.sum_image (fun _ _ _ _ h => Set.image_injective.mpr (shiftPair x).injective h)]
    at hsum0
  rw [← hsum0]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hf_mem : f ∈ (hypermapOfFan x V E hfan).faceSet := hfin.mem_toFinset.mp hf
  have hf0 : (shiftPair x) '' f ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceSet := by
    rw [hypermap_shift_faceSet hfan]; exact ⟨f, hf_mem, rfl⟩
  rw [← sol_shift, ← dartsetLeadsIntoFan_shift hfan hconf.1 hconf.2.1 hf_mem,
    (dartsetLeadsIntoFan_zero_eq_faceCone hfan0 hcard0 h80_0 hf0).1]

/-- `SUM_SOL_IN_TOPOLOGICAL_COMPONENET_EQ_IN_FACE_SET` (`ConformingAuto5.lean:54`). -/
theorem SUM_SOL_IN_TOPOLOGICAL_COMPONENET_EQ_IN_FACE_SET {x : V3} {V : Set V3}
    {E : Set (Set V3)}
    (hfan : FAN x V E)
    (hconf : conformingFan x V E hfan) :
    (∑ᶠ f ∈ topologicalComponentYfan x V E, sol x f) =
      ∑ᶠ f ∈ (hypermapOfFan x V E hfan).faceSet,
        sol x (dartsetLeadsIntoFan x V E f) := by
  have hbij := hconf.2.2.1
  have hfinF := (hypermapOfFan x V E hfan).faceSet_finite
  have himg : topologicalComponentYfan x V E =
      (fun f => dartsetLeadsIntoFan x V E f) '' (hypermapOfFan x V E hfan).faceSet := by
    ext s
    constructor
    · intro hs
      obtain ⟨f, ⟨hf, rfl⟩, _⟩ := hbij s hs
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact dartset_leads_into_is_topological_component_yfan hfan hconf.1 hconf.2.1 hf
  have hinj : Set.InjOn (fun f => dartsetLeadsIntoFan x V E f)
      (hypermapOfFan x V E hfan).faceSet := by
    intro f1 hf1 f2 hf2 heq
    have hs : dartsetLeadsIntoFan x V E f1 ∈ topologicalComponentYfan x V E :=
      dartset_leads_into_is_topological_component_yfan hfan hconf.1 hconf.2.1 hf1
    obtain ⟨_, _, huniq⟩ := hbij _ hs
    exact (huniq f1 ⟨hf1, rfl⟩).trans (huniq f2 ⟨hf2, heq⟩).symm
  have hfinT : (topologicalComponentYfan x V E).Finite := himg ▸ hfinF.image _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfinT, finsum_mem_eq_finite_toFinset_sum _ hfinF]
  have hto : hfinT.toFinset = hfinF.toFinset.image (fun f => dartsetLeadsIntoFan x V E f) := by
    ext s; simp [himg]
  rw [hto, Finset.sum_image (fun f1 hf1 f2 hf2 h =>
    hinj (hfinF.mem_toFinset.mp hf1) (hfinF.mem_toFinset.mp hf2) h)]

/-- `SUM_AZIM_FAN_OF_NODE_EQ_2PI_I_FAN` (`ConformingAuto7.lean:409`). -/
theorem SUM_AZIM_FAN_OF_NODE_EQ_2PI_I_FAN
    {x : V3} {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    (hfan : FAN x V E)
    (hf : f ∈ (hypermapOfFan x V E hfan).nodeSet)
    (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) :
    (∑ᶠ y ∈ f, azimFan x V E y.1 y.2) = 2 * Real.pi := by
  obtain ⟨d0, hd0, rfl⟩ := hf
  have hfan0 := FAN_shift hfan
  have hcard0 : ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
    rintro _ ⟨v, hv, rfl⟩; rw [ncard_setOfEdge_shift]; exact hcard v hv
  have hd0' : shiftPair x d0 ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).darts := by
    rw [hypermap_shift_darts hfan]; exact Finset.mem_image_of_mem _ hd0
  have hsum0 := (node_orbit_full_and_sum_azim_two_pi hfan0 hcard0 hd0').2
  have hnode0 : (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).node (shiftPair x d0) =
      (shiftPair x) '' (hypermapOfFan x V E hfan).node d0 :=
    orbitMap_conj (hypermapOfFan x V E hfan).nodeMap_permutes (shiftPair x)
      (fun _ ha => hypermap_shift_nodeMap hfan ha) hd0
  have hfin := Hypermap.node_finite (hypermapOfFan x V E hfan) d0
  have hfin0 := Hypermap.node_finite (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0) (shiftPair x d0)
  change (∑ᶠ y ∈ (hypermapOfFan x V E hfan).node d0, azimFan x V E y.1 y.2) = 2 * Real.pi
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin0] at hsum0
  have hto : hfin0.toFinset = hfin.toFinset.image (shiftPair x) := by
    ext z; simp only [Set.Finite.mem_toFinset, Finset.mem_image, hnode0, Set.mem_image]
  rw [hto, Finset.sum_image (fun _ _ _ _ h => (shiftPair x).injective h)] at hsum0
  rw [← hsum0]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨n, rfl⟩ := hfin.mem_toFinset.mp hy
  have hy1 : ((hypermapOfFan x V E hfan).nodeMap ^ n) d0 ∈ dart1OfFan V E :=
    (finite_dart1_fan hfan).mem_toFinset.mp
      ((hypermapOfFan x V E hfan).nodeMap_permutes.pow_apply_mem n hd0)
  exact (azimFan_shift hfan hy1).symm

/-- `DARTSET_LEADS_INTO_SUBSET_WDART_FAN` (`ConformingAuto1.lean:299`). -/
theorem DARTSET_LEADS_INTO_SUBSET_WDART_FAN {x : V3} {V : Set V3}
    {E : Set (Set V3)} {ds : Set (V3 × V3)} {y : V3 × V3}
    (hfan : FAN x V E)
    (hds : ds ∈ (hypermapOfFan x V E hfan).faceSet)
    (hy : y ∈ ds)
    (hconf : conformingFan x V E hfan) :
    dartsetLeadsIntoFan x V E ds ⊆
      wDartFan x V E (x, y.1, y.2, sigmaFan x V E y.1 y.2) := by
  have hfan0 := FAN_shift hfan
  have hcard0 : ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
    rintro _ ⟨v, hv, rfl⟩; rw [ncard_setOfEdge_shift]; exact hconf.1 v hv
  have h80_0 := fan80_shift hfan hconf.2.1
  have hds0 : (shiftPair x) '' ds ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceSet := by
    rw [hypermap_shift_faceSet hfan]; exact ⟨ds, hds, rfl⟩
  have hy1 : y ∈ dart1OfFan V E := dart1_of_mem_face hfan hds hy
  have hy0 : shiftPair x y ∈ (shiftPair x) '' ds := ⟨y, hy, rfl⟩
  have hcv : 1 < (setOfEdge y.1 V E).ncard := hconf.1 y.1 (fan_mem_of_edge hfan hy1).1
  set v0 := y.1 - x
  set w0 := y.2 - x
  set z0 := sigmaFan 0 (shiftV x V) (shiftE x E) v0 w0
  have hv0w0 : {v0, w0} ∈ shiftE x E := pair_mem_shiftE.mpr hy1
  have hcv0 : 1 < (setOfEdge v0 (shiftV x V) (shiftE x E)).ncard := by
    rw [ncard_setOfEdge_shift]; exact hcv
  have hv0z0 : {v0, z0} ∈ shiftE x E := by
    have hwS : w0 ∈ setOfEdge v0 (shiftV x V) (shiftE x E) :=
      (properties_of_setOfEdge_fan 0 (shiftV x V) (shiftE x E) v0 w0 hfan0).mp hv0w0
    have hne : setOfEdge v0 (shiftV x V) (shiftE x E) ≠ {w0} := by
      intro he; rw [he, Set.ncard_singleton] at hcv0; omega
    exact (properties_of_setOfEdge_fan 0 (shiftV x V) (shiftE x E) v0 z0 hfan0).mpr
      (SIGMA_FAN hne hfan0 hwS).1
  have hprev_mem : (z0, v0) ∈ (shiftPair x) '' ds := by
    have hz0v0 : {z0, v0} ∈ shiftE x E := by rw [Set.pair_comm]; exact hv0z0
    have hH0 := hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0
    have hfmap : (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceMap (z0, v0) = (v0, w0) := by
      have hzH : (z0, v0) ∈ (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).darts :=
        (finite_dart1_fan hfan0).mem_toFinset.mpr hz0v0
      rw [hypermapOfFan_faceMap_apply hfan0 hzH]
      simp only [fFanPair]
      congr 1
      rw [← inverse_sigma_fan_eq_inverse1 hfan0 hv0z0]
      exact (INVERSE1_SIGMA_FAN hfan0).2.2 w0 hv0w0
    obtain ⟨d0, _, hds0_eq⟩ := hds0
    rw [← hds0_eq] at hy0 ⊢
    have hperm := (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceMap_permutes
    obtain ⟨n, hn⟩ := hy0
    have hper : ∃ m : ℕ, 0 < m ∧ ((hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceMap ^ m) d0 = d0 := by
      have hex := exists_orbit_enum hperm (d0 := d0)
      exact ⟨(orbitMap (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceMap d0).ncard,
        hex.1, hex.2.1⟩
    obtain ⟨m, hm0, hper⟩ := hper
    cases n with
    | zero =>
      refine ⟨m - 1, ?_⟩
      apply (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceMap.injective
      rw [hfmap]
      have hpow : (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceMap
          (((hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceMap ^ (m - 1)) d0) = d0 := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hm0, hper]
      have hn' : d0 = (v0, w0) := by
        simpa only [pow_zero, Equiv.Perm.coe_one, id_eq, shiftPair, Equiv.prodCongr_apply,
          Prod.map_apply, Prod.map_def, shiftPt, Equiv.subRight_apply] using hn
      exact hpow.trans hn'
    | succ k =>
      refine ⟨k, ?_⟩
      apply (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceMap.injective
      rw [hfmap]
      have hpow : (hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceMap
          (((hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceMap ^ k) d0) =
          ((hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceMap ^ (k + 1)) d0 := by
        rw [pow_succ', Equiv.Perm.mul_apply]
      have hn' : ((hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0).faceMap ^ (k + 1)) d0 = (v0, w0) :=
        hn
      exact hpow.trans hn'
  intro p hp
  have hp0 : p - x ∈ faceCone ((shiftPair x) '' ds) := by
    rw [← (dartsetLeadsIntoFan_zero_eq_faceCone hfan0 hcard0 h80_0 hds0).1,
      dartsetLeadsIntoFan_shift hfan hconf.1 hconf.2.1 hds]
    exact ⟨p, hp, rfl⟩
  simp only [faceCone, Set.mem_iInter] at hp0
  have h1 : 0 < dotV (crossV v0 w0) (p - x) := hp0 (v0, w0) hy0
  have h2 : 0 < dotV (crossV z0 v0) (p - x) := hp0 (z0, v0) hprev_mem
  have hw0_eq := wedge_eq_inter_halfSpaces (fan6_edge hfan0 hv0w0) (fan6_edge hfan0 hv0z0)
    (h80_0 v0 w0 hv0w0).1 (h80_0 v0 w0 hv0w0).2
  have hp_w0 : p - x ∈ wedge 0 v0 w0 z0 := hw0_eq.symm ▸ ⟨h1, h2⟩
  unfold wDartFan
  simp only [gt_iff_lt, hcv, ↓reduceIte, wedge, Set.mem_setOf_eq]
  have hnc_px : ¬ Collinear3 x y.1 p := by
    intro hcol
    apply hp_w0.1
    by_cases hyx : y.1 = x
    · exact collinear3_of_eq (show v0 = 0 by simp only [v0, hyx, sub_self])
    · rw [collinear3_iff_smul (sub_ne_zero.mpr hyx)]
      obtain ⟨t, ht⟩ := (collinear3_iff_smul hyx).mp hcol
      exact ⟨t, by simpa [sub_zero] using ht⟩
  refine ⟨hnc_px, ?_, ?_⟩
  · rw [azim_sub_self x y.1 y.2 p]; exact hp_w0.2.1
  · rw [azim_sub_self x y.1 y.2 p, azim_sub_self x y.1 y.2 (sigmaFan x V E y.1 y.2),
      ← sigmaFan_shift hfan hy1]
    exact hp_w0.2.2

/-- `aff_gt_1_3_subset_dart_leads_into_fan` (`PlanarityAuto12.lean:270`). -/
theorem aff_gt_1_3_subset_dart_leads_into_fan (x : V3) (V : Set V3) (E : Set (Set V3))
    (v u w : V3) (hfan : FAN x V E) (hvu : {v, u} ∈ E) (huw : {u, w} ∈ E)
    (hsigma : sigmaFan x V E u w = v)
    (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 x V E) :
    affGt ({x} : Set V3) ({v, u, w} : Set V3) ⊆ dartLeadsInto x V E u w := by
  have hfan0 := FAN_shift hfan
  have hcard0 : ∀ v' ∈ shiftV x V, 1 < (setOfEdge v' (shiftV x V) (shiftE x E)).ncard := by
    rintro _ ⟨z, hz, rfl⟩; rw [ncard_setOfEdge_shift]; exact hcard z hz
  have h80_0 := fan80_shift hfan hfan80
  set v0 := v - x; set u0 := u - x; set w0 := w - x
  have hv0u0 : {v0, u0} ∈ shiftE x E := pair_mem_shiftE.mpr hvu
  have hu0w0 : {u0, w0} ∈ shiftE x E := pair_mem_shiftE.mpr huw
  have hσ0 : sigmaFan 0 (shiftV x V) (shiftE x E) u0 w0 = v0 := by
    rw [sigmaFan_shift hfan huw, hsigma]
  set H0 := hypermapOfFan 0 (shiftV x V) (shiftE x E) hfan0
  have hd1H : (v0, u0) ∈ H0.darts := (finite_dart1_fan hfan0).mem_toFinset.mpr hv0u0
  have hd2H : (u0, w0) ∈ H0.darts := (finite_dart1_fan hfan0).mem_toFinset.mpr hu0w0
  set f := H0.face (v0, u0)
  have hf : f ∈ H0.faceSet := ⟨(v0, u0), hd1H, rfl⟩
  have hvu_mem : (v0, u0) ∈ f := ⟨0, by simp⟩
  have huw_mem : (u0, w0) ∈ f := by
    refine ⟨1, ?_⟩
    rw [pow_one, hypermapOfFan_faceMap_eq hfan0 hd1H]
    simp only [fFanPair]
    congr 1
    have hu0v0 : {u0, v0} ∈ shiftE x E := by rw [Set.pair_comm]; exact hv0u0
    rw [← inverse_sigma_fan_eq_inverse1 hfan0 hu0v0, ← hσ0]
    exact (INVERSE1_SIGMA_FAN hfan0).2.2 w0 hu0w0
  have hw_mem : (w0, inverse1SigmaFan 0 (shiftV x V) (shiftE x E) w0 u0) ∈ f := by
    have hstep := f1Fan_eq_faceMap hfan0 (d := (u0, w0)) hu0w0
    obtain ⟨n, hn⟩ := huw_mem
    refine ⟨n + 1, ?_⟩
    rw [pow_succ', Equiv.Perm.mul_apply, hn, ← hstep]; rfl
  have hvw_ne : v0 ≠ w0 := by
    have h0 := (h80_0 u0 w0 hu0w0).1
    rw [hσ0] at h0
    intro heq; rw [heq, azim_refl_zero] at h0; linarith
  have hvu_ne : v0 ≠ u0 := edge_ne_of_fan hfan0 hv0u0
  have huw_ne : u0 ≠ w0 := edge_ne_of_fan hfan0 hu0w0
  have hcomp_eq : dartLeadsInto 0 (shiftV x V) (shiftE x E) u0 w0 = faceCone f := by
    rw [dartLeadsInto_zero_eq_compOfDart hfan0 hcard0 h80_0 hu0w0,
      (faceCone_bijection_components hfan0 hcard0 h80_0).1 f hf |>.2 (u0, w0) huw_mem]
  intro p hp
  have hp0 : p - x ∈ affGt ({(0 : V3)} : Set V3) {v0, u0, w0} := by
    have h0 : ({(0 : V3)} : Set V3) = (· - x) '' {x} := by simp
    have h3 : ({v0, u0, w0} : Set V3) = (· - x) '' {v, u, w} := by ext z; simp [v0, u0, w0]
    rw [h0, h3, affGt_shift_image]
    exact ⟨p, hp, rfl⟩
  have hdis0 : Disjoint ({(0 : V3)} : Set V3) {v0, u0, w0} := by
    rw [Set.disjoint_singleton_left]
    rintro (h | h | h)
    · exact fan_ne_zero hfan0 (fan_mem_of_edge hfan0 hv0u0).1 h.symm
    · exact fan_ne_zero hfan0 (fan_mem_of_edge hfan0 hu0w0).1 h.symm
    · exact fan_ne_zero hfan0 (fan_mem_of_edge hfan0 hu0w0).2 h.symm
  rw [AFF_GT_1_3 0 v0 u0 w0 hdis0] at hp0
  obtain ⟨t1, t2, t3, t4, ht2, ht3, ht4, _, hpeq⟩ := hp0
  simp only [smul_zero, zero_add] at hpeq
  have hp_cone : p - x ∈ faceCone f := by
    simp only [faceCone, Set.mem_iInter]
    intro d hd
    show 0 < dotV (crossV d.1 d.2) (p - x)
    rw [hpeq, dotV_add_right, dotV_add_right, dotV_smul_right, dotV_smul_right, dotV_smul_right]
    have hge : ∀ q ∈ f, 0 ≤ dotV (crossV d.1 d.2) q.1 := fun q hq => by
      by_cases h1 : q.1 = d.1
      · rw [h1, crossV_dot_self_left]
      · by_cases h2 : q.1 = d.2
        · rw [h2, crossV_dot_self_right]
        · exact le_of_lt (face_vertex_strict_pos hfan0 hcard0 h80_0 hf hd hq h1 h2)
    have hge_v := hge _ hvu_mem
    have hge_u := hge _ huw_mem
    have hge_w := hge _ hw_mem
    -- At least one of the 3 distinct vertices `v0, u0, w0` is outside `{d.1, d.2}`.
    by_cases hv_out : v0 ≠ d.1 ∧ v0 ≠ d.2
    · have hpos := face_vertex_strict_pos hfan0 hcard0 h80_0 hf hd hvu_mem hv_out.1 hv_out.2
      nlinarith
    · by_cases hu_out : u0 ≠ d.1 ∧ u0 ≠ d.2
      · have hpos := face_vertex_strict_pos hfan0 hcard0 h80_0 hf hd huw_mem hu_out.1 hu_out.2
        nlinarith
      · have hw_out : w0 ≠ d.1 ∧ w0 ≠ d.2 := by
          push Not at hv_out hu_out
          by_cases hvd1 : v0 = d.1
          · have hud2 : u0 = d.2 := hu_out (hvd1 ▸ hvu_ne.symm)
            exact ⟨fun h => hvw_ne (hvd1.trans h.symm), fun h => huw_ne (hud2.trans h.symm)⟩
          · have hvd2 : v0 = d.2 := hv_out hvd1
            have hud1 : u0 = d.1 := by
              by_contra hud1'; exact hvu_ne (hvd2.trans (hu_out hud1').symm)
            exact ⟨fun h => huw_ne (hud1.trans h.symm), fun h => hvw_ne (hvd2.trans h.symm)⟩
        have hpos := face_vertex_strict_pos hfan0 hcard0 h80_0 hf hd hw_mem hw_out.1 hw_out.2
        nlinarith
  rw [← hcomp_eq, dartLeadsInto_shift hfan huw] at hp_cone
  exact (shiftPt x).injective.mem_set_image.mp hp_cone

/-- `PROPERTIES_TRIANGLE_FAN` (`PlanarityAuto14.lean:368`). -/
theorem PROPERTIES_TRIANGLE_FAN {x v u w : V3} {V : Set V3}
    {E : Set (Set V3)}
    (hfan : FAN x V E) (hvu : {v, u} ∈ E) (huw : {u, w} ∈ E)
    (hwv : {w, v} ∈ E) (hsigma : sigmaFan x V E u w = v)
    (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 x V E) :
    sigmaFan x V E v u = w ∧ sigmaFan x V E w v = u := by
  have hconf := PIIJBJK x V E hfan ⟨hfan, hcard, hfan80⟩
  set H := hypermapOfFan x V E hfan
  have hd1H : (v, u) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hvu
  have hd2H : (u, w) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr huw
  set f := H.face (v, u)
  have hf : f ∈ H.faceSet := ⟨(v, u), hd1H, rfl⟩
  have hvu_mem : (v, u) ∈ f := ⟨0, by simp⟩
  have hf1_vu : f1Fan x V E (v, u) = (u, w) := by
    unfold f1Fan
    congr 1
    rw [← hsigma]
    exact (INVERSE1_SIGMA_FAN hfan).2.2 w huw
  have huw_mem : (u, w) ∈ f := by
    refine ⟨1, ?_⟩
    rw [pow_one, ← f1Fan_eq_faceMap hfan hvu, hf1_vu]
  set z := f1Fan x V E (u, w)
  have hz_mem : z ∈ f := by
    obtain ⟨n, hn⟩ := huw_mem
    refine ⟨n + 1, ?_⟩
    rw [pow_succ', Equiv.Perm.mul_apply, hn, ← f1Fan_eq_faceMap hfan huw]
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan (by rw [Set.pair_comm]; exact hwv)
  have hvu_ne : v ≠ u := edge_ne_of_fan hfan hvu
  have huw_ne : u ≠ w := edge_ne_of_fan hfan huw
  have hvuz_ne : (v, u) ≠ z := fun h => hvw_ne (congrArg Prod.fst h)
  obtain ⟨hnc, hdiag⟩ := hconf.2.2.2.2.2 f hf (v, u) hvu_mem z hz_mem hvuz_ne
  rcases hdiag with h1 | h2 | h3
  · -- `(v, u) = f1Fan x V E z`
    have hz1 : z.1 = w := rfl
    have hz2 : z.2 = v := (congrArg Prod.fst h1).symm
    have hinv_wu : inverse1SigmaFan x V E w u = v := hz2
    have hσwv : sigmaFan x V E w v = u := by
      rw [← hinv_wu]
      exact (INVERSE1_SIGMA_FAN hfan).2.1 u (by rw [Set.pair_comm]; exact huw)
    have hinv_vw : inverse1SigmaFan x V E v w = u := by
      have h2' := (congrArg Prod.snd h1).symm
      simpa [f1Fan, hz1, hz2] using h2'
    have hσvu : sigmaFan x V E v u = w := by
      rw [← hinv_vw]
      exact (INVERSE1_SIGMA_FAN hfan).2.1 w (by rw [Set.pair_comm]; exact hwv)
    exact ⟨hσvu, hσwv⟩
  · -- `z = f1Fan x V E (v, u)` impossible since `z.1 = w ≠ u`
    rw [hf1_vu] at h2
    exact absurd (congrArg Prod.fst h2).symm huw_ne
  · -- `affGt {x} {v, w} ⊆ dartsetLeadsIntoFan x V E f` impossible since `{w, v} ∈ E`!
    obtain ⟨m, hm⟩ := exists_in_aff_gt hnc
    have hm_y : m ∈ yfan x V E :=
      dartset_leads_into_subset_yfan hfan hcard hfan80 hf (h3 hm)
    have hm_x : m ∈ xfan x V E := by
      have hdis : Disjoint ({x} : Set V3) {v, w} := by
        rw [Set.disjoint_singleton_left]
        rintro (rfl | rfl)
        · exact hnc (collinear3_of_eq rfl)
        · exact hnc (collinear3_pair_left rfl)
      have hm_ge : m ∈ affGe ({x} : Set V3) {w, v} := by
        rw [Set.pair_comm]; exact aff_gt_subset_aff_ge hdis hm
      exact AFF_GE_SUBSET_XFAN x V E w v hwv hm_ge
    exact False.elim (hm_y.2 hm_x)

end Kepler.Text
