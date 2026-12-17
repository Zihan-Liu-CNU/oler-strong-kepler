/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Open half-spaces, face cones, dart collar components, and half-space
characterization of connected components of `yfan 0 V E`.
-/
module

public import Kepler.Text.Fan.GaussBonnet.ConvexComponent

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Classical
open scoped Topology BigOperators

/-! ## Section 4: Half-Spaces, Single-Face Bijection (`conformingBijectionFan`), `Simple H` (`SRPRNPL`), and Strict Convexity -/

/-- Open inward half-space of a directed dart `d = (v, w)`: `{p | (v × w) · p > 0}`. -/
def halfSpace (d : V3 × V3) : Set V3 :=
  {p : V3 | 0 < dotV (crossV d.1 d.2) p}

/-- Open convex spherical polygon cone of a face `f`: `⋂ d ∈ f, halfSpace d`. -/
def faceCone (f : Set (V3 × V3)) : Set V3 :=
  ⋂ d ∈ f, halfSpace d

theorem isOpen_halfSpace (d : V3 × V3) : IsOpen (halfSpace d) :=
  isOpen_lt continuous_const (dotV_continuous_right (crossV d.1 d.2))

theorem convex_halfSpace (d : V3 × V3) : Convex ℝ (halfSpace d) := by
  intro x hx y hy a b ha hb hab
  change 0 < dotV (crossV d.1 d.2) x at hx
  change 0 < dotV (crossV d.1 d.2) y at hy
  change 0 < dotV (crossV d.1 d.2) (a • x + b • y)
  rw [dotV_add_right, dotV_smul_right, dotV_smul_right]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1]; simpa using hy
  · have : 0 < a * dotV (crossV d.1 d.2) x := mul_pos ha_pos hx
    have : 0 ≤ b * dotV (crossV d.1 d.2) y := mul_nonneg hb (le_of_lt hy)
    linarith

theorem hypermapOfFan_edgeMap_apply {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts) :
    (hypermapOfFan 0 V E hfan).edgeMap d = eFanPair V E d := by
  unfold hypermapOfFan; dsimp only
  exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem hypermapOfFan_nodeMap_apply {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts) :
    (hypermapOfFan 0 V E hfan).nodeMap d = nFanPair 0 V E d := by
  unfold hypermapOfFan; dsimp only
  exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem hypermapOfFan_faceMap_apply {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts) :
    (hypermapOfFan 0 V E hfan).faceMap d = fFanPair 0 V E d := by
  unfold hypermapOfFan; dsimp only
  exact apply_extendPerm_of_mem (Finset.mem_coe.mpr hd)

theorem sin_eq_zero_of_mem_Ico_two_pi {θ : ℝ} (h0 : 0 ≤ θ) (h2 : θ < 2 * Real.pi)
    (hs : Real.sin θ = 0) : θ = 0 ∨ θ = Real.pi := by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : (0 : ℤ) ≤ k := by
    by_contra hlt; push Not at hlt
    have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith
  have hk2 : k < 2 := by
    by_contra hge; push Not at hge
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
    nlinarith
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl
  · left; simpa using hk.symm
  · right; simpa using hk.symm

theorem isOpen_faceCone {f : Set (V3 × V3)} (hf : f.Finite) : IsOpen (faceCone f) :=
  hf.isOpen_biInter fun d _ => isOpen_halfSpace d

theorem convex_faceCone (f : Set (V3 × V3)) : Convex ℝ (faceCone f) :=
  convex_iInter fun d => convex_iInter fun _ => convex_halfSpace d

theorem smul_mem_halfSpace {d : V3 × V3} {p : V3} (hp : p ∈ halfSpace d) {c : ℝ} (hc : 0 < c) :
    c • p ∈ halfSpace d := by
  change 0 < dotV (crossV d.1 d.2) (c • p)
  rw [dotV_smul_right]
  exact mul_pos hc hp

theorem smul_mem_faceCone {f : Set (V3 × V3)} {p : V3} (hp : p ∈ faceCone f) {c : ℝ} (hc : 0 < c) :
    c • p ∈ faceCone f := by
  simp only [faceCone, Set.mem_iInter] at hp ⊢
  intro d hd
  exact smul_mem_halfSpace (hp d hd) hc

/-- Edge interior isolation by `fan7`: a point `m ∈ affGt {0} {v, w}` lies in no other edge cone. -/
theorem not_mem_other_edge_of_affGt {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w m : V3} (he : {v, w} ∈ E)
    (hm : m ∈ affGt ({0} : Set V3) {v, w}) {e' : Set V3} (he' : e' ∈ E) (hne : e' ≠ {v, w}) :
    m ∉ affGe ({0} : Set V3) e' := by
  intro hm'
  have hnc := hfan.2.2.2.2.1 {v, w} he
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_affGt_zero_pair_iff hnc).mp hm
  have hm_ge : a • v + b • w ∈ affGe ({0} : Set V3) {v, w} :=
    (mem_affGe_zero_pair_iff hnc).mpr ⟨a, b, ha.le, hb.le, rfl⟩
  have hinter := hfan.2.2.2.2.2 {v, w} (Or.inl he) e' (Or.inl he')
  have hmem : a • v + b • w ∈ affGe ({0} : Set V3) ({v, w} ∩ e') := by
    rw [← hinter]; exact ⟨hm_ge, hm'⟩
  -- Since `e' ≠ {v, w}` and both have card 2, `{v, w} ∩ e'` is `∅`, `{v}`, or `{w}`.
  have hvw : v ≠ w := edge_ne_of_fan hfan he
  obtain ⟨u1, u2, hu12, rfl⟩ := edge_eq_pair hfan.2.1 he'
  have hnot_both : ¬ (v ∈ ({u1, u2} : Set V3) ∧ w ∈ ({u1, u2} : Set V3)) := by
    rintro ⟨hv_in, hw_in⟩
    apply hne
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_in hw_in ⊢
    rcases hv_in with rfl | rfl <;> rcases hw_in with rfl | rfl
    · exact absurd rfl hvw
    · tauto
    · tauto
    · exact absurd rfl hvw
  have hcases : ({v, w} ∩ {u1, u2} : Set V3) = ∅ ∨
      ({v, w} ∩ {u1, u2} : Set V3) = {v} ∨
      ({v, w} ∩ {u1, u2} : Set V3) = {w} := by
    by_cases hv_in : v ∈ ({u1, u2} : Set V3)
    · have hw_out : w ∉ ({u1, u2} : Set V3) := fun hw => hnot_both ⟨hv_in, hw⟩
      right; left; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hz1 | hz1, hz⟩
        · exact hz1
        · exact absurd (hz1 ▸ hz) hw_out
      · rintro rfl; exact ⟨Or.inl rfl, hv_in⟩
    · by_cases hw_in : w ∈ ({u1, u2} : Set V3)
      · right; right; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hz1 | hz1, hz⟩
          · exact absurd (hz1 ▸ hz) hv_in
          · exact hz1
        · rintro rfl; exact ⟨Or.inr rfl, hw_in⟩
      · left; ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro (rfl | rfl) hz; exact hv_in hz; exact hw_in hz
  have h0v : (0 : V3) ≠ v := fun h => hnc (h ▸ collinear3_of_eq rfl)
  have h0w : (0 : V3) ≠ w := fun h => hnc (by rw [← h]; exact collinear3_pair_left rfl)
  rcases hcases with h | h | h
  · rw [h] at hmem
    obtain ⟨f, hfin, hsum, _, _⟩ := hmem
    have hfs : hfin.toFinset = {0} := by ext z; simp
    rw [hfs, Finset.sum_singleton, smul_zero] at hsum
    have hcw := congrArg (crossV · w) hsum
    simp only [crossV_add_left, crossV_smul_left, crossV_self, smul_zero, add_zero] at hcw
    have h0 : crossV 0 w = 0 := by
      ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
    rw [h0] at hcw
    exact (crossV_ne_zero_iff_not_collinear3.mpr hnc) ((smul_eq_zero.mp hcw).resolve_left ha.ne')
  · rw [h] at hmem
    obtain ⟨t, ht⟩ := affGe_ray h0v hmem
    simp only [sub_zero] at ht
    have hcv := congrArg (crossV v) ht
    simp only [crossV_add_right, crossV_smul_right, crossV_self, smul_zero, zero_add] at hcv
    exact (crossV_ne_zero_iff_not_collinear3.mpr hnc) ((smul_eq_zero.mp hcv).resolve_left hb.ne')
  · rw [h] at hmem
    obtain ⟨t, ht⟩ := affGe_ray h0w hmem
    simp only [sub_zero] at ht
    have hcw := congrArg (crossV · w) ht
    simp only [crossV_add_left, crossV_smul_left, crossV_self, smul_zero, add_zero] at hcw
    exact (crossV_ne_zero_iff_not_collinear3.mpr hnc) ((smul_eq_zero.mp hcw).resolve_left ha.ne')

/-- Open ball around an edge interior point `m ∈ affGt {0} {v, w}` meets `xfan` only in `affGe {0} {v, w}`. -/
theorem exists_ball_edge_interior {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w m : V3} (he : {v, w} ∈ E)
    (hm : m ∈ affGt ({0} : Set V3) {v, w}) :
    ∃ δ > 0, Metric.ball m δ ∩ xfan 0 V E ⊆ affGe ({0} : Set V3) {v, w} := by
  set K : Set V3 := ⋃ e' ∈ (E \ {{v, w}}), affGe ({0} : Set V3) e'
  have hK_closed : IsClosed K := by
    refine Set.Finite.isClosed_biUnion ((setEdgesFiniteFan hfan).sdiff) fun e' he' => ?_
    obtain ⟨u1, u2, _, rfl⟩ := edge_eq_pair hfan.2.1 he'.1
    exact isClosed_affGe_zero_pair (hfan.2.2.2.2.1 _ he'.1)
  have hm_notK : m ∉ K := by
    simp only [K, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, not_exists]
    intro e' he' hm'
    exact not_mem_other_edge_of_affGt hfan he hm he'.1 he'.2 hm'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl m hm_notK
  refine ⟨δ, hδ, fun y ⟨hyb, hyx⟩ => ?_⟩
  obtain ⟨e', he', hye'⟩ := hyx
  by_cases heq : e' = {v, w}
  · exact heq ▸ hye'
  · exfalso
    have hyK : y ∈ K := Set.mem_biUnion ⟨he', heq⟩ hye'
    exact hball hyb hyK

/-- Vertex isolation by `fan7`: a positive multiple `c • v` lies only in edges incident to `v`. -/
theorem exists_ball_vertex {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v : V3} (hv : v ∈ V) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, Metric.ball (c • v) δ ∩ xfan 0 V E ⊆
      ⋃ w ∈ setOfEdge v V E, affGe ({0} : Set V3) {v, w} := by
  set E_away : Set (Set V3) := {e ∈ E | v ∉ e}
  set K : Set V3 := ⋃ e ∈ E_away, affGe ({0} : Set V3) e
  have hK_closed : IsClosed K := by
    refine Set.Finite.isClosed_biUnion ((setEdgesFiniteFan hfan).subset fun _ h => h.1) fun e he => ?_
    obtain ⟨u1, u2, _, rfl⟩ := edge_eq_pair hfan.2.1 he.1
    exact isClosed_affGe_zero_pair (hfan.2.2.2.2.1 _ he.1)
  have hv0 : v ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv)
  have hcv_notK : c • v ∉ K := by
    simp only [K, Set.mem_iUnion, not_exists]
    intro e he hmem_e
    have hcv_v : c • v ∈ affGe ({0} : Set V3) {v} := by
      have hfin : ({0} ∪ {v} : Set V3).Finite := (Set.finite_singleton 0).union (Set.finite_singleton v)
      refine ⟨fun z => if z = v then c else 1 - c, hfin, ?_, ?_, ?_⟩
      · rw [sum_insert_single_v hfin hv0.symm]; simp [hv0.symm]
      · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; simp [hc.le]
      · rw [sum_insert_single_s hfin hv0.symm]; simp [hv0.symm]
    have hinter := hfan.2.2.2.2.2 {v} (Or.inr ⟨v, hv, rfl⟩) e (Or.inl he.1)
    have hemp : ({v} ∩ e : Set V3) = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hze⟩; exact he.2 hze
    have hmem0 : c • v ∈ affGe ({0} : Set V3) ∅ := by
      rw [← hemp, ← hinter]; exact ⟨hcv_v, hmem_e⟩
    obtain ⟨f, hfin, hsum, _, _⟩ := hmem0
    have hfs : hfin.toFinset = {0} := by ext z; simp
    rw [hfs, Finset.sum_singleton, smul_zero] at hsum
    exact hv0 ((smul_eq_zero.mp hsum).resolve_left hc.ne')
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl (c • v) hcv_notK
  refine ⟨δ, hδ, fun y ⟨hyb, hyx⟩ => ?_⟩
  obtain ⟨e, he, hye⟩ := hyx
  by_cases hve : v ∈ e
  · obtain ⟨u1, u2, hu12, rfl⟩ := edge_eq_pair hfan.2.1 he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hve
    rcases hve with rfl | rfl
    · have hu2V : u2 ∈ V := (fan_mem_of_edge hfan he).2
      exact Set.mem_biUnion ⟨he, hu2V⟩ hye
    · have hu1V : u1 ∈ V := (fan_mem_of_edge hfan he).1
      have he' : {v, u1} ∈ E := by rwa [Set.pair_comm]
      exact Set.mem_biUnion ⟨he', hu1V⟩ (by rwa [Set.pair_comm])
  · exfalso
    exact hball hyb (Set.mem_biUnion ⟨he, hve⟩ hye)

/-- Canonical interior basepoint and connected component attached to each dart `d = (v, w) ∈ dart1OfFan`. -/
theorem exists_dart_collar_pt {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    ∃ ε > 0, (d.1 + d.2) + ε • crossV d.1 d.2 ∈ yfan 0 V E ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) ε, (d.1 + d.2) + t • crossV d.1 d.2 ∈ yfan 0 V E := by
  have hnc : ¬ Collinear3 0 d.1 d.2 := hfan.2.2.2.2.1 {d.1, d.2} hd
  have hm : d.1 + d.2 ∈ affGt ({0} : Set V3) {d.1, d.2} :=
    (mem_affGt_zero_pair_iff hnc).mpr ⟨1, 1, zero_lt_one, zero_lt_one, by simp⟩
  obtain ⟨δ, hδ, hball⟩ := exists_ball_edge_interior hfan hd hm
  have hcr_ne : crossV d.1 d.2 ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc
  set ε : ℝ := δ / (2 * ‖crossV d.1 d.2‖)
  have hε : 0 < ε := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hcr_ne))
  have hmem : ∀ t ∈ Set.Ioc (0 : ℝ) ε, (d.1 + d.2) + t • crossV d.1 d.2 ∈ yfan 0 V E := by
    intro t ht
    refine ⟨Set.mem_univ _, fun hx => ?_⟩
    have hbt : (d.1 + d.2) + t • crossV d.1 d.2 ∈ Metric.ball (d.1 + d.2) δ := by
      rw [Metric.mem_ball, dist_eq_norm, show (d.1 + d.2) + t • crossV d.1 d.2 - (d.1 + d.2) =
        t • crossV d.1 d.2 by abel, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      have : ε * ‖crossV d.1 d.2‖ = δ / 2 := by simp only [ε]; field_simp
      nlinarith [ht.2, norm_nonneg (crossV d.1 d.2)]
    have hge := hball ⟨hbt, hx⟩
    have h0 := ((mem_affGe_zero_pair_dot_iff hnc).mp hge).1
    rw [dotV_add_right, dotV_add_right, dotV_smul_right, crossV_dot_self_left,
      crossV_dot_self_right, add_zero, zero_add] at h0
    exact (mul_pos ht.1 (dotV_self_pos hcr_ne)).ne' h0
  exact ⟨ε, hε, hmem ε ⟨hε, le_rfl⟩, hmem⟩

/-- Connected component of `yfan 0 V E` lying on the `halfSpace d` side of dart `d`. -/
noncomputable def compOfDart {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (d : V3 × V3) : Set V3 :=
  if hd : d ∈ dart1OfFan V E then
    connectedComponentIn (yfan 0 V E)
      ((d.1 + d.2) + (Classical.choose (exists_dart_collar_pt hfan hd)) • crossV d.1 d.2)
  else ∅

theorem compOfDart_mem_components {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    compOfDart hfan d ∈ topologicalComponentYfan 0 V E := by
  unfold compOfDart; rw [dif_pos hd]
  exact ⟨_, (Classical.choose_spec (exists_dart_collar_pt hfan hd)).2.1, rfl⟩

/-- Every open edge point `m ∈ affGt {0} {d.1, d.2}` has a half-ball inside `compOfDart hfan d`! -/
theorem edge_halfBall_subset_compOfDart {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E)
    {m : V3} (hm : m ∈ affGt ({0} : Set V3) {d.1, d.2}) :
    ∃ δ > 0, Metric.ball m δ ∩ halfSpace d ⊆ compOfDart hfan d := by
  have hnc : ¬ Collinear3 0 d.1 d.2 := hfan.2.2.2.2.1 {d.1, d.2} hd
  have hcr_ne : crossV d.1 d.2 ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc
  obtain ⟨δm, hδm, hball_m⟩ := exists_ball_edge_interior hfan hd hm
  -- Every point on the segment `[d.1 + d.2, m]` lies in `affGt {0} {d.1, d.2}`!
  obtain ⟨a, b, ha, hb, rfl⟩ := (mem_affGt_zero_pair_iff hnc).mp hm
  set m0 : V3 := d.1 + d.2
  set m1 : V3 := a • d.1 + b • d.2
  have hseg_gt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • m0 + t • m1 ∈ affGt ({0} : Set V3) {d.1, d.2} := by
    intro t ht
    refine (mem_affGt_zero_pair_iff hnc).mpr ⟨(1 - t) + t * a, (1 - t) + t * b, ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · nlinarith [ht.2]
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · nlinarith [ht.2]
    · simp only [m0, m1]; module
  -- Set `K` of all other edges is closed and disjoint from the compact segment `[m0, m1]`.
  set K : Set V3 := ⋃ e' ∈ (E \ {{d.1, d.2}}), affGe ({0} : Set V3) e'
  have hK_closed : IsClosed K := by
    refine Set.Finite.isClosed_biUnion ((setEdgesFiniteFan hfan).sdiff) fun e' he' => ?_
    obtain ⟨u1, u2, _, rfl⟩ := edge_eq_pair hfan.2.1 he'.1
    exact isClosed_affGe_zero_pair (hfan.2.2.2.2.1 _ he'.1)
  have hF_cont : Continuous (fun p : ℝ × ℝ => ((1 - p.2) • m0 + p.2 • m1) + p.1 • crossV d.1 d.2) :=
    (((continuous_const.sub continuous_snd).smul continuous_const).add
      (continuous_snd.smul continuous_const)).add (continuous_fst.smul continuous_const)
  obtain ⟨δs, hδs, htube⟩ := tube_Icc_of_isOpen hK_closed.isOpen_compl
    (F := fun r t => ((1 - t) • m0 + t • m1) + r • crossV d.1 d.2) hF_cont (s := 0) (fun t ht => by
      simp only [zero_smul, add_zero, Set.mem_compl_iff, K, Set.mem_iUnion, Set.mem_sdiff,
        Set.mem_singleton_iff, not_exists]
      intro e' he' hmem'
      exact not_mem_other_edge_of_affGt hfan hd (hseg_gt t ht) he'.1 he'.2 hmem')
  set ε0 := Classical.choose (exists_dart_collar_pt hfan hd)
  have hε0_spec := Classical.choose_spec (exists_dart_collar_pt hfan hd)
  set ε : ℝ := min (min (ε0 / 2) (δs / 2)) (δm / (2 * ‖crossV d.1 d.2‖))
  have hε_pos : 0 < ε :=
    lt_min (lt_min (half_pos hε0_spec.1) (half_pos hδs))
      (div_pos hδm (mul_pos two_pos (norm_pos_iff.mpr hcr_ne)))
  -- The shifted segment `[m0 + ε • n, m1 + ε • n]` lies inside `yfan 0 V E`!
  have hshift_yfan : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t) • m0 + t • m1) + ε • crossV d.1 d.2 ∈ yfan 0 V E := by
    intro t ht
    refine ⟨Set.mem_univ _, fun hx => ?_⟩
    have hnotK : ((1 - t) • m0 + t • m1) + ε • crossV d.1 d.2 ∉ K :=
      htube ε (by
        rw [sub_zero, abs_of_pos hε_pos]
        exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (half_lt_self hδs)) t ht
    obtain ⟨e', he', hye'⟩ := hx
    by_cases heq : e' = {d.1, d.2}
    · rw [heq] at hye'
      have h0 := ((mem_affGe_zero_pair_dot_iff hnc).mp hye').1
      have hm_dot : dotV (crossV d.1 d.2) ((1 - t) • m0 + t • m1) = 0 := by
        simp only [m0, m1, dotV_add_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_self_right]; ring
      rw [dotV_add_right, hm_dot, zero_add, dotV_smul_right] at h0
      exact (mul_pos hε_pos (dotV_self_pos hcr_ne)).ne' h0
    · exact hnotK (Set.mem_biUnion ⟨he', heq⟩ hye')
  -- Connect `m0 + ε0 • n` to `m0 + ε • n` inside `yfan 0 V E`.
  have hbase_eq : connectedComponentIn (yfan 0 V E) (m0 + ε • crossV d.1 d.2) = compOfDart hfan d := by
    unfold compOfDart; rw [dif_pos hd]
    have hI_yfan : (fun r : ℝ => m0 + r • crossV d.1 d.2) '' Set.Icc ε ε0 ⊆ yfan 0 V E := by
      rintro _ ⟨r, hr, rfl⟩
      exact hε0_spec.2.2 r ⟨lt_of_lt_of_le hε_pos hr.1, hr.2⟩
    have hpre : IsPreconnected ((fun r : ℝ => m0 + r • crossV d.1 d.2) '' Set.Icc ε ε0) :=
      (convex_Icc ε ε0).isPreconnected.image _
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hε_le : ε ≤ ε0 :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (half_lt_self hε0_spec.1).le)
    have hmem0 : m0 + ε0 • crossV d.1 d.2 ∈
        (fun r : ℝ => m0 + r • crossV d.1 d.2) '' Set.Icc ε ε0 := ⟨ε0, ⟨hε_le, le_rfl⟩, rfl⟩
    have hmem1 : m0 + ε • crossV d.1 d.2 ∈
        connectedComponentIn (yfan 0 V E) (m0 + ε0 • crossV d.1 d.2) :=
      hpre.subset_connectedComponentIn hmem0 hI_yfan ⟨ε, ⟨le_rfl, hε_le⟩, rfl⟩
    exact (connectedComponentIn_eq hmem1).symm
  -- Connect `m0 + ε • n` to `m1 + ε • n` along the shifted segment.
  have hm1_comp : connectedComponentIn (yfan 0 V E) (m1 + ε • crossV d.1 d.2) = compOfDart hfan d := by
    rw [← hbase_eq]
    have hpre : IsPreconnected ((fun t : ℝ => ((1 - t) • m0 + t • m1) + ε • crossV d.1 d.2) '' Set.Icc 0 1) :=
      (convex_Icc (0 : ℝ) 1).isPreconnected.image _
        ((((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).add continuous_const).continuousOn
    have hsub : (fun t : ℝ => ((1 - t) • m0 + t • m1) + ε • crossV d.1 d.2) '' Set.Icc 0 1 ⊆ yfan 0 V E := by
      rintro _ ⟨t, ht, rfl⟩; exact hshift_yfan t ht
    have h0_mem : m0 + ε • crossV d.1 d.2 ∈
        (fun t : ℝ => ((1 - t) • m0 + t • m1) + ε • crossV d.1 d.2) '' Set.Icc 0 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have h1_mem : m1 + ε • crossV d.1 d.2 ∈
        connectedComponentIn (yfan 0 V E) (m0 + ε • crossV d.1 d.2) :=
      hpre.subset_connectedComponentIn h0_mem hsub ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    exact (connectedComponentIn_eq h1_mem).symm
  -- Finally, `Metric.ball m1 δm ∩ halfSpace d` is convex, contained in `yfan`, and contains `m1 + ε • n`!
  refine ⟨δm, hδm, ?_⟩
  have hhb_yfan : Metric.ball m1 δm ∩ halfSpace d ⊆ yfan 0 V E := by
    intro y ⟨hyb, hyh⟩
    refine ⟨Set.mem_univ _, fun hx => ?_⟩
    have hge := hball_m ⟨hyb, hx⟩
    have h0 := ((mem_affGe_zero_pair_dot_iff hnc).mp hge).1
    exact hyh.ne' h0
  have hpt_in : m1 + ε • crossV d.1 d.2 ∈ Metric.ball m1 δm ∩ halfSpace d := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show m1 + ε • crossV d.1 d.2 - m1 = ε • crossV d.1 d.2 by abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      have h1 : ε ≤ δm / (2 * ‖crossV d.1 d.2‖) := min_le_right _ _
      have h2 : δm / (2 * ‖crossV d.1 d.2‖) * ‖crossV d.1 d.2‖ = δm / 2 := by field_simp
      nlinarith [norm_nonneg (crossV d.1 d.2)]
    · change 0 < dotV (crossV d.1 d.2) (m1 + ε • crossV d.1 d.2)
      simp only [m1, dotV_add_right, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right,
        mul_zero, add_zero, zero_add]
      exact mul_pos hε_pos (dotV_self_pos hcr_ne)
  rw [← hm1_comp]
  exact ((convex_ball m1 δm).inter (convex_halfSpace d)).isPreconnected.subset_connectedComponentIn
    hpt_in hhb_yfan

/-- Vertex wedge isolation & invariance: around vertex `v`, the open wedge
`halfSpace (v, w) ∩ halfSpace (σ_v(w), v)` lies in BOTH `compOfDart (v, w)` and `compOfDart (σ_v(w), v)`! -/
theorem vertex_wedge_subset_compOfDart {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {v w : V3} (he : {v, w} ∈ E) :
    let z := sigmaFan 0 V E v w
    ∃ δ > 0,
      Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v)) ⊆ compOfDart hfan (v, w) ∧
      Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v)) ⊆ compOfDart hfan (z, v) := by
  intro z
  have hv : v ∈ V := (fan_mem_of_edge hfan he).1
  have hw_mem : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp he
  have hne_sing : setOfEdge v V E ≠ {w} := by
    intro hs; have := hcard v hv; rw [hs, Set.ncard_singleton] at this; omega
  obtain ⟨hz_mem, hz_ne, hz_min⟩ := SIGMA_FAN hne_sing hfan hw_mem
  have hz_e : {v, z} ∈ E := (properties_of_setOfEdge_fan 0 V E v z hfan).mpr hz_mem
  have hzv_e : {z, v} ∈ E := by rwa [Set.pair_comm]
  have hnc_w : ¬ Collinear3 0 v w := hfan.2.2.2.2.1 _ he
  have hnc_z : ¬ Collinear3 0 v z := hfan.2.2.2.2.1 _ hz_e
  have ⟨haz_pos, haz_lt⟩ := h80 v w he
  have hwedge_eq : wedge 0 v w z = halfSpace (v, w) ∩ halfSpace (z, v) :=
    wedge_eq_inter_halfSpaces hnc_w hnc_z haz_pos haz_lt
  obtain ⟨δ, hδ, hball_v⟩ := exists_ball_vertex hfan hv zero_lt_one
  simp only [one_smul] at hball_v
  -- Step 1: `Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v)) ⊆ yfan 0 V E`.
  have hW_yfan : Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v)) ⊆ yfan 0 V E := by
    intro y ⟨hyb, hyw, hyz⟩
    refine ⟨Set.mem_univ _, fun hx => ?_⟩
    have hu_ex := hball_v ⟨hyb, hx⟩
    simp only [Set.mem_iUnion] at hu_ex
    obtain ⟨u, hu_mem, hy_ge⟩ := hu_ex
    have hu_e : {v, u} ∈ E := (properties_of_setOfEdge_fan 0 V E v u hfan).mpr hu_mem
    have hnc_u : ¬ Collinear3 0 v u := hfan.2.2.2.2.1 _ hu_e
    obtain ⟨a, b, ha, hb, rfl⟩ := (mem_affGe_zero_pair_iff hnc_u).mp hy_ge
    have hb_pos : 0 < b := by
      rcases eq_or_lt_of_le hb with rfl | h
      · exfalso
        change 0 < dotV (crossV v w) (a • v + 0 • u) at hyw
        rw [zero_smul, add_zero, dotV_smul_right, crossV_dot_self_left, mul_zero] at hyw
        exact lt_irrefl 0 hyw
      · exact h
    have hu_hw : 0 < dotV (crossV v w) u := by
      change 0 < dotV (crossV v w) (a • v + b • u) at hyw
      rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_left, mul_zero, zero_add] at hyw
      exact (mul_pos_iff_of_pos_left hb_pos).mp hyw
    have hu_hz : 0 < dotV (crossV z v) u := by
      change 0 < dotV (crossV z v) (a • v + b • u) at hyz
      rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_right, mul_zero, zero_add] at hyz
      exact (mul_pos_iff_of_pos_left hb_pos).mp hyz
    have hu_wedge : u ∈ wedge 0 v w z := hwedge_eq.symm ▸ ⟨hu_hw, hu_hz⟩
    have hu_ne_w : u ≠ w := by
      intro h; subst h; exact hu_hw.ne' (crossV_dot_self_right v u)
    have hle := hz_min u hu_mem hu_ne_w
    linarith [hu_wedge.2.2]
  have hW_conn : IsPreconnected (Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v))) :=
    ((convex_ball v δ).inter ((convex_halfSpace (v, w)).inter (convex_halfSpace (z, v)))).isPreconnected
  -- Step 2: `W` intersects `compOfDart (v, w)`!
  have hdot_vwz : 0 < dotV (crossV v w) z := (crossV_dot_pos_iff_azim hnc_w hnc_z).mpr ⟨haz_pos, haz_lt⟩
  have hdot_zvw : 0 < dotV (crossV z v) w := by rw [crossV_dot_cycle z v w]; exact hdot_vwz
  have hw0 : w ≠ 0 := fun h => hnc_w (by rw [h]; exact collinear3_pair_left rfl)
  set tw : ℝ := δ / (2 * ‖w‖)
  have htw : 0 < tw := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hw0))
  set mw : V3 := v + tw • w
  have hmw_gt : mw ∈ affGt ({0} : Set V3) {v, w} :=
    (mem_affGt_zero_pair_iff hnc_w).mpr ⟨1, tw, zero_lt_one, htw, by simp [mw]⟩
  obtain ⟨δmw, hδmw, hhb_mw⟩ := edge_halfBall_subset_compOfDart hfan (d := (v, w)) he hmw_gt
  have hmw_in : mw ∈ Metric.ball v δ ∩ halfSpace (z, v) := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show mw - v = tw • w by simp [mw],
        norm_smul, Real.norm_eq_abs, abs_of_pos htw]
      have : tw * ‖w‖ = δ / 2 := by simp only [tw]; field_simp
      linarith
    · change 0 < dotV (crossV z v) (v + tw • w)
      rw [dotV_add_right, dotV_smul_right, crossV_dot_self_right, zero_add]
      exact mul_pos htw hdot_zvw
  have hopen1 : IsOpen (Metric.ball v δ ∩ halfSpace (z, v) ∩ Metric.ball mw δmw) :=
    (Metric.isOpen_ball.inter (isOpen_halfSpace (z, v))).inter Metric.isOpen_ball
  obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.mp hopen1 mw ⟨hmw_in, Metric.mem_ball_self hδmw⟩
  have hcr_w : crossV v w ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc_w
  set pw : V3 := mw + (r1 / (2 * ‖crossV v w‖)) • crossV v w
  have hpw_1 : pw ∈ Metric.ball v δ ∩ halfSpace (z, v) ∩ Metric.ball mw δmw := by
    apply hb1
    rw [Metric.mem_ball, dist_eq_norm, show pw - mw = (r1 / (2 * ‖crossV v w‖)) • crossV v w by simp [pw],
      norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr1 (mul_pos two_pos (norm_pos_iff.mpr hcr_w)))]
    have : r1 / (2 * ‖crossV v w‖) * ‖crossV v w‖ = r1 / 2 := by field_simp
    linarith
  have hpw_hw : pw ∈ halfSpace (v, w) := by
    change 0 < dotV (crossV v w) (v + tw • w + (r1 / (2 * ‖crossV v w‖)) • crossV v w)
    rw [dotV_add_right, dotV_add_right, dotV_smul_right, dotV_smul_right,
      crossV_dot_self_left, crossV_dot_self_right, mul_zero, add_zero, zero_add]
    exact mul_pos (div_pos hr1 (mul_pos two_pos (norm_pos_iff.mpr hcr_w))) (dotV_self_pos hcr_w)
  have hpw_W : pw ∈ Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v)) :=
    ⟨hpw_1.1.1, hpw_hw, hpw_1.1.2⟩
  have hpw_comp_w : pw ∈ compOfDart hfan (v, w) := hhb_mw ⟨hpw_1.2, hpw_hw⟩
  -- Step 3: `W` ALSO intersects `compOfDart (z, v)`!
  have hz0 : z ≠ 0 := fun h => hnc_z (by rw [h]; exact collinear3_pair_left rfl)
  set tz : ℝ := δ / (2 * ‖z‖)
  have htz : 0 < tz := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hz0))
  set mz : V3 := v + tz • z
  have hmz_gt : mz ∈ affGt ({0} : Set V3) {z, v} :=
    (mem_affGt_zero_pair_iff (hfan.2.2.2.2.1 _ hzv_e)).mpr ⟨tz, 1, htz, zero_lt_one, by simp [mz, add_comm]⟩
  obtain ⟨δmz, hδmz, hhb_mz⟩ := edge_halfBall_subset_compOfDart hfan (d := (z, v)) hzv_e hmz_gt
  have hmz_in : mz ∈ Metric.ball v δ ∩ halfSpace (v, w) := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show mz - v = tz • z by simp [mz],
        norm_smul, Real.norm_eq_abs, abs_of_pos htz]
      have : tz * ‖z‖ = δ / 2 := by simp only [tz]; field_simp
      linarith
    · change 0 < dotV (crossV v w) (v + tz • z)
      rw [dotV_add_right, dotV_smul_right, crossV_dot_self_left, zero_add]
      exact mul_pos htz hdot_vwz
  have hopen2 : IsOpen (Metric.ball v δ ∩ halfSpace (v, w) ∩ Metric.ball mz δmz) :=
    (Metric.isOpen_ball.inter (isOpen_halfSpace (v, w))).inter Metric.isOpen_ball
  obtain ⟨r2, hr2, hb2⟩ := Metric.isOpen_iff.mp hopen2 mz ⟨hmz_in, Metric.mem_ball_self hδmz⟩
  have hcr_z : crossV z v ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr (hfan.2.2.2.2.1 _ hzv_e)
  set pz : V3 := mz + (r2 / (2 * ‖crossV z v‖)) • crossV z v
  have hpz_1 : pz ∈ Metric.ball v δ ∩ halfSpace (v, w) ∩ Metric.ball mz δmz := by
    apply hb2
    rw [Metric.mem_ball, dist_eq_norm, show pz - mz = (r2 / (2 * ‖crossV z v‖)) • crossV z v by simp [pz],
      norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr2 (mul_pos two_pos (norm_pos_iff.mpr hcr_z)))]
    have : r2 / (2 * ‖crossV z v‖) * ‖crossV z v‖ = r2 / 2 := by field_simp
    linarith
  have hpz_hz : pz ∈ halfSpace (z, v) := by
    change 0 < dotV (crossV z v) (v + tz • z + (r2 / (2 * ‖crossV z v‖)) • crossV z v)
    rw [dotV_add_right, dotV_add_right, dotV_smul_right, dotV_smul_right,
      crossV_dot_self_left, crossV_dot_self_right, mul_zero, add_zero, zero_add]
    exact mul_pos (div_pos hr2 (mul_pos two_pos (norm_pos_iff.mpr hcr_z))) (dotV_self_pos hcr_z)
  have hpz_W : pz ∈ Metric.ball v δ ∩ (halfSpace (v, w) ∩ halfSpace (z, v)) :=
    ⟨hpz_1.1.1, hpz_1.1.2, hpz_hz⟩
  have hpz_comp_z : pz ∈ compOfDart hfan (z, v) := hhb_mz ⟨hpz_1.2, hpz_hz⟩
  refine ⟨δ, hδ, ?_, ?_⟩
  · obtain ⟨b0, _, hb0⟩ := compOfDart_mem_components hfan (d := (v, w)) he
    rw [← hb0] at hpw_comp_w ⊢
    rw [connectedComponentIn_eq hpw_comp_w]
    exact hW_conn.subset_connectedComponentIn hpw_W hW_yfan
  · obtain ⟨b0, _, hb0⟩ := compOfDart_mem_components hfan (d := (z, v)) hzv_e
    rw [← hb0] at hpz_comp_z ⊢
    rw [connectedComponentIn_eq hpz_comp_z]
    exact hW_conn.subset_connectedComponentIn hpz_W hW_yfan

/-- `compOfDart` is invariant along every face orbit: `compOfDart (H.faceMap d) = compOfDart d`! -/
theorem compOfDart_faceMap {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts) :
    compOfDart hfan ((hypermapOfFan 0 V E hfan).faceMap d) = compOfDart hfan d := by
  have hd1 : d ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd
  have hf_eq : (hypermapOfFan 0 V E hfan).faceMap d = fFanPair 0 V E d :=
    hypermapOfFan_faceMap_apply hfan hd
  rw [hf_eq]
  set d' := fFanPair 0 V E d
  have hd'1 : d' ∈ dart1OfFan V E := fFanPair_mem_dart1 hfan hd1
  -- Notice `d' = (d.2, inverseSigmaFan 0 V E d.2 d.1)`, so `sigmaFan 0 V E d'.1 d'.2 = d.1`!
  have hσ : sigmaFan 0 V E d'.1 d'.2 = d.1 := by
    have hd1_e : {d.2, d.1} ∈ E := by rw [Set.pair_comm]; exact hd1
    have hinv_eq : d'.2 = inverse1SigmaFan 0 V E d.2 d.1 :=
      (inverse_sigma_fan_eq_inverse1 hfan hd1_e).symm
    have hspec := INVERSE1_SIGMA_FAN (v := d.2) hfan
    have h := hspec.2.1 d.1 hd1_e
    change sigmaFan 0 V E d.2 (inverseSigmaFan 0 V E d.2 d.1) = d.1
    rw [← inverse_sigma_fan_eq_inverse1 hfan hd1_e]
    exact h
  obtain ⟨δ, hδ, hsub1, hsub2⟩ := vertex_wedge_subset_compOfDart hfan hcard h80 hd'1
  -- Pick a point in the nonempty open wedge `Metric.ball d'.1 δ ∩ (halfSpace d' ∩ halfSpace (d.1, d'.1))`!
  have hnc' : ¬ Collinear3 0 d'.1 d'.2 := hfan.2.2.2.2.1 _ hd'1
  have hnc1 : ¬ Collinear3 0 d'.1 d.1 := by
    rw [← hσ]; exact hfan.2.2.2.2.1 _ (by rw [hσ, Set.pair_comm]; exact hd1)
  have ⟨hpos, hlt⟩ := h80 d'.1 d'.2 hd'1
  have hdot_pos : 0 < dotV (crossV d'.1 d'.2) d.1 := by
    rw [← hσ]; exact (crossV_dot_pos_iff_azim hnc' (by rw [hσ]; exact hnc1)).mpr ⟨hpos, hlt⟩
  have hdot_pos2 : 0 < dotV (crossV d.1 d'.1) d'.2 := by
    rw [crossV_dot_cycle d.1 d'.1 d'.2]; exact hdot_pos
  set u := d'.2 + d.1
  have hu0 : u ≠ 0 := by
    intro h0
    have := congrArg (dotV (crossV d'.1 d'.2)) h0
    rw [dotV_add_right, crossV_dot_self_right, zero_add, dotV_zero_right] at this
    exact hdot_pos.ne' this
  set t := δ / (2 * ‖u‖)
  have ht : 0 < t := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hu0))
  set p := d'.1 + t • u
  have hp_mem : p ∈ Metric.ball d'.1 δ ∩ (halfSpace d' ∩ halfSpace (sigmaFan 0 V E d'.1 d'.2, d'.1)) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show p - d'.1 = t • u by simp [p],
        norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have : t * ‖u‖ = δ / 2 := by simp only [t]; field_simp
      linarith
    · change 0 < dotV (crossV d'.1 d'.2) (d'.1 + t • (d'.2 + d.1))
      rw [dotV_add_right, dotV_smul_right, dotV_add_right, crossV_dot_self_left,
        crossV_dot_self_right, zero_add, zero_add]
      exact mul_pos ht hdot_pos
    · rw [hσ]
      change 0 < dotV (crossV d.1 d'.1) (d'.1 + t • (d'.2 + d.1))
      rw [dotV_add_right, dotV_smul_right, dotV_add_right, crossV_dot_self_right,
        crossV_dot_self_left, add_zero, zero_add]
      exact mul_pos ht hdot_pos2
  have hp1 : p ∈ compOfDart hfan d' := hsub1 hp_mem
  have hp2 : p ∈ compOfDart hfan d := by
    have : (sigmaFan 0 V E d'.1 d'.2, d'.1) = d := Prod.ext hσ rfl
    rw [← this]
    exact hsub2 hp_mem
  obtain ⟨b1, _, hb1⟩ := compOfDart_mem_components hfan hd'1
  obtain ⟨b2, _, hb2⟩ := compOfDart_mem_components hfan hd1
  rw [← hb1] at hp1 ⊢
  rw [← hb2] at hp2 ⊢
  rw [connectedComponentIn_eq hp1, ← connectedComponentIn_eq hp2]

/-- `compOfDart` is constant on every face `f ∈ H.faceSet`. -/
theorem compOfDart_eq_of_mem_face {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {d d' : V3 × V3} (hd : d ∈ (hypermapOfFan 0 V E hfan).darts)
    (hd' : d' ∈ (hypermapOfFan 0 V E hfan).face d) :
    compOfDart hfan d' = compOfDart hfan d := by
  obtain ⟨n, rfl⟩ := hd'
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hk : ((hypermapOfFan 0 V E hfan).faceMap ^ k) d ∈ (hypermapOfFan 0 V E hfan).darts :=
      (hypermapOfFan 0 V E hfan).faceMap_permutes.pow_apply_mem k hd
    rw [compOfDart_faceMap hfan hcard h80 hk, ih]

/-- Claim 2a: If `compOfDart d = U`, then `U ⊆ halfSpace d` (uses Master Lemma `isConvex_component_yfan`!). -/
theorem component_subset_halfSpace {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    compOfDart hfan d ⊆ halfSpace d := by
  set U := compOfDart hfan d
  have hU : U ∈ topologicalComponentYfan 0 V E := compOfDart_mem_components hfan hd
  have hU_open : IsOpen U := isOpen_component_yfan hfan hU
  have hU_conv : Convex ℝ U := isConvex_component_yfan hfan hcard h80 hU
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, hUb0⟩ := hU; rw [← hUb0]; exact connectedComponentIn_subset (yfan 0 V E) b0
  have hnc : ¬ Collinear3 0 d.1 d.2 := hfan.2.2.2.2.1 _ hd
  have hcr_ne : crossV d.1 d.2 ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc
  set n : V3 := crossV d.1 d.2
  have hn_pos : 0 < dotV n n := dotV_self_pos hcr_ne
  set m : V3 := d.1 + d.2
  have hm_gt : m ∈ affGt ({0} : Set V3) {d.1, d.2} :=
    (mem_affGt_zero_pair_iff hnc).mpr ⟨1, 1, zero_lt_one, zero_lt_one, by simp [m]⟩
  obtain ⟨δm, hδm, hhb⟩ := edge_halfBall_subset_compOfDart hfan hd hm_gt
  intro p hpU
  by_contra hp_le
  change ¬ (0 < dotV n p) at hp_le
  push Not at hp_le
  -- Perturb `p` inside open `U` so `dotV n p' < 0`.
  obtain ⟨δp, hδp, hbp⟩ := Metric.isOpen_iff.mp hU_open p hpU
  set εp : ℝ := δp / (2 * ‖n‖)
  have hεp : 0 < εp := div_pos hδp (mul_pos two_pos (norm_pos_iff.mpr hcr_ne))
  set p' : V3 := p - εp • n
  have hp'U : p' ∈ U := by
    apply hbp
    rw [Metric.mem_ball, dist_eq_norm, show p' - p = -(εp • n) by simp [p'],
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hεp]
    have : εp * ‖n‖ = δp / 2 := by simp only [εp]; field_simp
    linarith
  set a : ℝ := -dotV n p'
  have ha_pos : 0 < a := by
    simp only [a, p', dotV_sub_right, dotV_smul_right]
    nlinarith [mul_pos hεp hn_pos]
  -- Choose tiny `ε > 0` so `q = m + ε • n ∈ U` and the convex crossing point `r ∈ span {d.1, d.2}`
  -- lies strictly inside `affGe {0} {d.1, d.2}`!
  set c1 : V3 := crossV d.2 n
  set c2 : V3 := crossV n d.1
  have hc1_m : dotV c1 m = dotV n n := by
    simp only [c1, m, dotV_add_right, crossV_dot_self_left, add_zero,
      crossV_dot_cycle d.2 n d.1, crossV_dot_cycle n d.1 d.2]; rfl
  have hc2_m : dotV c2 m = dotV n n := by
    simp only [c2, m, dotV_add_right, crossV_dot_self_right, zero_add,
      crossV_dot_cycle n d.1 d.2]; rfl
  have hopen_pos : IsOpen {y : V3 | 0 < dotV c1 y ∧ 0 < dotV c2 y} :=
    (isOpen_lt continuous_const (dotV_continuous_right c1)).inter
      (isOpen_lt continuous_const (dotV_continuous_right c2))
  obtain ⟨δc, hδc, hbc⟩ := Metric.isOpen_iff.mp hopen_pos m ⟨hc1_m.symm ▸ hn_pos, hc2_m.symm ▸ hn_pos⟩
  -- Pick `ε > 0` small enough that: (1) `m + ε • n ∈ ball m δm`, (2) `‖r - m‖ < δc`!
  set M : ℝ := ‖p' - m‖ + 1
  have hM_pos : 0 < M := by linarith [norm_nonneg (p' - m)]
  set ε : ℝ := min (δm / (2 * ‖n‖)) (min (δc / (4 * ‖n‖)) (a * δc / (4 * M * dotV n n)))
  have hε_pos : 0 < ε :=
    lt_min (div_pos hδm (mul_pos two_pos (norm_pos_iff.mpr hcr_ne)))
      (lt_min (div_pos hδc (mul_pos (by norm_num) (norm_pos_iff.mpr hcr_ne)))
        (div_pos (mul_pos ha_pos hδc) (mul_pos (mul_pos (by norm_num) hM_pos) hn_pos)))
  set q : V3 := m + ε • n
  have hqU : q ∈ U := by
    apply hhb
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show q - m = ε • n by simp [q],
        norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      have h1 : ε ≤ δm / (2 * ‖n‖) := min_le_left _ _
      have h2 : δm / (2 * ‖n‖) * ‖n‖ = δm / 2 := by field_simp
      nlinarith [norm_nonneg n]
    · change 0 < dotV n (m + ε • n)
      have hnm : dotV n m = 0 := by
        simp only [n, m, dotV_add_right, crossV_dot_self_left, crossV_dot_self_right, add_zero]
      rw [dotV_add_right, hnm, zero_add, dotV_smul_right]
      exact mul_pos hε_pos hn_pos
  set b : ℝ := ε * dotV n n
  have hb_pos : 0 < b := mul_pos hε_pos hn_pos
  set t : ℝ := b / (a + b)
  have ht_pos : 0 < t := div_pos hb_pos (add_pos ha_pos hb_pos)
  have ht_lt1 : t < 1 := (div_lt_one (add_pos ha_pos hb_pos)).mpr (by linarith)
  set r : V3 := t • p' + (1 - t) • q
  have hrU : r ∈ U := hU_conv hp'U hqU ht_pos.le (by linarith) (by ring)
  have hr_plane : dotV n r = 0 := by
    have hnq : dotV n q = b := by
      have hnm : dotV n m = 0 := by
        simp only [n, m, dotV_add_right, crossV_dot_self_left, crossV_dot_self_right, add_zero]
      simp only [q, b, dotV_add_right, hnm, zero_add, dotV_smul_right]
    have hnp' : dotV n p' = -a := by simp [a]
    simp only [r, dotV_add_right, dotV_smul_right, hnp', hnq, t]
    have hab_ne : a + b ≠ 0 := (add_pos ha_pos hb_pos).ne'
    field_simp; ring
  have hr_ball : r ∈ Metric.ball m δc := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : r - m = t • (p' - m) + (1 - t) • (ε • n) := by simp only [r, q]; module
    rw [hdiff]
    have htri := norm_add_le (t • (p' - m)) ((1 - t) • (ε • n))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, norm_smul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr ht_lt1), norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos] at htri
    have h1 : t * ‖p' - m‖ ≤ δc / 4 := by
      have ht_le : t ≤ b / a := by
        simp only [t]; exact div_le_div_of_nonneg_left hb_pos.le ha_pos (by linarith)
      have hε_le : ε ≤ a * δc / (4 * M * dotV n n) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hb_le : b / a ≤ δc / (4 * M) := by
        simp only [b]
        have : ε * dotV n n / a ≤ (a * δc / (4 * M * dotV n n)) * dotV n n / a :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hε_le hn_pos.le) ha_pos.le
        have hsimp : (a * δc / (4 * M * dotV n n)) * dotV n n / a = δc / (4 * M) := by
          field_simp
        linarith
      have hnorm_le : ‖p' - m‖ ≤ M := by simp only [M]; linarith
      calc t * ‖p' - m‖ ≤ (b / a) * M := mul_le_mul ht_le hnorm_le (norm_nonneg _) (div_pos hb_pos ha_pos).le
        _ ≤ (δc / (4 * M)) * M := mul_le_mul_of_nonneg_right hb_le hM_pos.le
        _ = δc / 4 := by field_simp
    have h2 : (1 - t) * (ε * ‖n‖) ≤ δc / 4 := by
      have hε_le : ε ≤ δc / (4 * ‖n‖) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hεn : ε * ‖n‖ ≤ δc / 4 := by
        have := mul_le_mul_of_nonneg_right hε_le (norm_nonneg n)
        have hsimp : δc / (4 * ‖n‖) * ‖n‖ = δc / 4 := by field_simp
        linarith
      nlinarith [ht_pos, ht_lt1, mul_pos hε_pos (norm_pos_iff.mpr hcr_ne)]
    linarith
  have ⟨hc1_r, hc2_r⟩ := hbc hr_ball
  have hr_xfan : r ∈ xfan 0 V E :=
    ⟨{d.1, d.2}, hd, (mem_affGe_zero_pair_dot_iff hnc).mpr ⟨hr_plane, hc1_r.le, hc2_r.le⟩⟩
  exact (hU_sub hrU).2 hr_xfan

/-- Pairwise disjointness of open vertex wedges around `v`! -/
theorem vertex_wedges_disjoint {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (_h80 : fan80 0 V E)
    {v w1 w2 : V3} (hw1 : {v, w1} ∈ E) (hw2 : {v, w2} ∈ E) (hne : w1 ≠ w2) :
    Disjoint (wedge 0 v w1 (sigmaFan 0 V E v w1)) (wedge 0 v w2 (sigmaFan 0 V E v w2)) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have hv : v ∈ V := (fan_mem_of_edge hfan hw1).1
  have h1m : w1 ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w1 hfan).mp hw1
  have h2m : w2 ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w2 hfan).mp hw2
  have hne1 : setOfEdge v V E ≠ {w1} := by
    intro hs; have := hcard v hv; rw [hs, Set.ncard_singleton] at this; omega
  have hne2 : setOfEdge v V E ≠ {w2} := by
    intro hs; have := hcard v hv; rw [hs, Set.ncard_singleton] at this; omega
  have hmin1 := (SIGMA_FAN hne1 hfan h1m).2.2 w2 h2m hne.symm
  have hmin2 := (SIGMA_FAN hne2 hfan h2m).2.2 w1 h1m hne
  have hnc1 : ¬ Collinear3 0 v w1 := hfan.2.2.2.2.1 _ hw1
  have hnc2 : ¬ Collinear3 0 v w2 := hfan.2.2.2.2.1 _ hw2
  have hncp : ¬ Collinear3 0 v p := hp1.1
  have h1p : azim 0 v w1 p < azim 0 v w1 w2 := lt_of_lt_of_le hp1.2.2 hmin1
  have h2p : azim 0 v w2 p < azim 0 v w2 w1 := lt_of_lt_of_le hp2.2.2 hmin2
  have hadd := azim_add_of_le hnc1 hncp hnc2 h1p.le
  have hp2_pos : 0 < azim 0 v p w2 := by linarith [hp1.2.1]
  have hcompl := azim_compl hncp hnc2
  rw [if_neg hp2_pos.ne'] at hcompl
  have h12_ne0 : azim 0 v w1 w2 ≠ 0 := fun h0 => hne (unique_azim0_point_fan hfan hw1 hw2 h0)
  have hcompl12 := azim_compl hnc1 hnc2
  rw [if_neg h12_ne0] at hcompl12
  linarith [hp1.2.1, hp2.2.1]

/-- Every point `y` off the planes `span {v, w}` (`w ∈ setOfEdge v V E`) lies in some open vertex wedge! -/
theorem exists_vertex_wedge_mem {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {v y : V3} (hv : v ∈ V) (hy : ∀ w ∈ setOfEdge v V E, dotV (crossV v w) y ≠ 0) :
    ∃ w ∈ setOfEdge v V E, y ∈ wedge 0 v w (sigmaFan 0 V E v w) := by
  have hfin : (setOfEdge v V E).Finite := remark_finite_fan1 v V E hfan.2.2.1.1
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨w, hw⟩ := (Set.ncard_pos hfin).mp (by have := hcard v hv; omega)
    exact ⟨w, hfin.mem_toFinset.mpr hw⟩
  -- Pick `w0 ∈ setOfEdge v V E` minimizing `azim 0 v w y`!
  obtain ⟨w0, hw0_fs, hw0_min⟩ := Finset.exists_min_image hfin.toFinset (fun w => azim 0 v w y) hne
  have hw0 : w0 ∈ setOfEdge v V E := hfin.mem_toFinset.mp hw0_fs
  have he0 : {v, w0} ∈ E := (properties_of_setOfEdge_fan 0 V E v w0 hfan).mpr hw0
  have hnc0 : ¬ Collinear3 0 v w0 := hfan.2.2.2.2.1 _ he0
  have hncy : ¬ Collinear3 0 v y := not_collinear3_of_crossV_dot_ne_zero (hy w0 hw0)
  have h0y_pos : 0 < azim 0 v w0 y := by
    rcases eq_or_lt_of_le (azim_nonneg 0 v w0 y) with h0 | hpos
    · exfalso
      obtain ⟨c, _, hdot⟩ := crossV_dot_eq_mul_sin_azim hnc0 hncy
      rw [← h0, Real.sin_zero, mul_zero] at hdot
      exact hy w0 hw0 hdot
    · exact hpos
  set z := sigmaFan 0 V E v w0
  have hne_sing : setOfEdge v V E ≠ {w0} := by
    intro hs; have := hcard v hv; rw [hs, Set.ncard_singleton] at this; omega
  obtain ⟨hz_mem, hz_ne, _⟩ := SIGMA_FAN hne_sing hfan hw0
  have hez : {v, z} ∈ E := (properties_of_setOfEdge_fan 0 V E v z hfan).mpr hz_mem
  have hncz : ¬ Collinear3 0 v z := hfan.2.2.2.2.1 _ hez
  have h0y_lt : azim 0 v w0 y < azim 0 v w0 z := by
    by_contra hge
    have hle : azim 0 v w0 z ≤ azim 0 v w0 y := not_lt.mp hge
    have hadd := azim_add_of_le hnc0 hncz hncy hle
    have hmin_z : azim 0 v w0 y ≤ azim 0 v z y := hw0_min z (hfin.mem_toFinset.mpr hz_mem)
    have hz_pos : 0 < azim 0 v w0 z := (h80 v w0 he0).1
    linarith
  exact ⟨w0, hw0, hncy, h0y_pos, h0y_lt⟩

/-- Reusable Boundary-Dart Lemma: every nonzero boundary point `z ∈ closure U ∩ xfan`
lies on `crossV d.1 d.2 ⊥` for some dart `d ∈ dart1OfFan V E` with `compOfDart hfan d = U`! -/
theorem exists_dart_of_mem_closure_xfan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {z : V3} (hz_cl : z ∈ closure U) (hz_xf : z ∈ xfan 0 V E) (hz0 : z ≠ 0) :
    ∃ d ∈ dart1OfFan V E, compOfDart hfan d = U ∧ dotV (crossV d.1 d.2) z = 0 := by
  have hU_open : IsOpen U := isOpen_component_yfan hfan hU
  obtain ⟨e, he, hze⟩ := hz_xf
  obtain ⟨v, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he
  have hnc : ¬ Collinear3 0 v w := hfan.2.2.2.2.1 _ he
  obtain ⟨a, b, ha, hb, hzeq⟩ := (mem_affGe_zero_pair_iff hnc).mp hze
  by_cases ha_pos : 0 < a
  · by_cases hb_pos : 0 < b
    · -- Case 1: `z ∈ affGt {0} {v, w}` (edge interior).
      have hz_gt : z ∈ affGt ({0} : Set V3) {v, w} := (mem_affGt_zero_pair_iff hnc).mpr ⟨a, b, ha_pos, hb_pos, hzeq⟩
      obtain ⟨δ1, hδ1, hhb1⟩ := edge_halfBall_subset_compOfDart hfan (d := (v, w)) he hz_gt
      have he' : {w, v} ∈ E := by rwa [Set.pair_comm]
      have hz_gt' : z ∈ affGt ({0} : Set V3) {w, v} :=
        (mem_affGt_zero_pair_iff (hfan.2.2.2.2.1 _ he')).mpr ⟨b, a, hb_pos, ha_pos, by rw [hzeq, add_comm]⟩
      obtain ⟨δ2, hδ2, hhb2⟩ := edge_halfBall_subset_compOfDart hfan (d := (w, v)) he' hz_gt'
      set δ := min δ1 δ2
      have hδ : 0 < δ := lt_min hδ1 hδ2
      obtain ⟨y, hyU, hyb⟩ := Metric.mem_closure_iff.mp hz_cl δ hδ
      -- Perturb `y` inside open `B(z, δ) ∩ U` off the plane `dotV (crossV v w) · = 0`!
      have hopen : IsOpen (Metric.ball z δ ∩ U) := Metric.isOpen_ball.inter hU_open
      obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hopen y ⟨by simpa [Metric.mem_ball, dist_comm] using hyb, hyU⟩
      have hcr_ne : crossV v w ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc
      set y' := if dotV (crossV v w) y = 0 then y + (r / (2 * ‖crossV v w‖)) • crossV v w else y
      have hy'_in : y' ∈ Metric.ball z δ ∩ U := by
        by_cases h0 : dotV (crossV v w) y = 0
        · simp only [y', if_pos h0]
          apply hbr
          rw [Metric.mem_ball, dist_eq_norm, show y + (r / (2 * ‖crossV v w‖)) • crossV v w - y =
            (r / (2 * ‖crossV v w‖)) • crossV v w by abel, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hcr_ne)))]
          have : r / (2 * ‖crossV v w‖) * ‖crossV v w‖ = r / 2 := by field_simp
          linarith
        · simp only [y', if_neg h0]
          exact ⟨by simpa [Metric.mem_ball, dist_comm] using hyb, hyU⟩
      have hy'_ne : dotV (crossV v w) y' ≠ 0 := by
        by_cases h0 : dotV (crossV v w) y = 0
        · simp only [y', if_pos h0, dotV_add_right, h0, zero_add, dotV_smul_right]
          exact (mul_pos (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hcr_ne))) (dotV_self_pos hcr_ne)).ne'
        · simp only [y', if_neg h0]; exact h0
      have hdot_z : dotV (crossV v w) z = 0 := by
        rw [hzeq, dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_self_right]; ring
      obtain ⟨bU, _, hUbU⟩ := hU
      rcases lt_or_gt_of_ne hy'_ne with hneg | hpos
      · have hy'_c : y' ∈ compOfDart hfan (w, v) := by
          apply hhb2
          refine ⟨Metric.ball_subset_ball (min_le_right _ _) hy'_in.1, ?_⟩
          change 0 < dotV (crossV w v) y'
          rw [crossV_anticomm, dotV_neg_left]; linarith
        obtain ⟨bc, _, hbc⟩ := compOfDart_mem_components hfan (d := (w, v)) he'
        have heq : compOfDart hfan (w, v) = U := by
          rw [← hbc, ← hUbU]
          rw [← hbc] at hy'_c; rw [← hUbU] at hy'_in
          rw [connectedComponentIn_eq hy'_c, ← connectedComponentIn_eq hy'_in.2]
        exact ⟨(w, v), he', heq, by rw [crossV_anticomm, dotV_neg_left, hdot_z, neg_zero]⟩
      · have hy'_c : y' ∈ compOfDart hfan (v, w) :=
          hhb1 ⟨Metric.ball_subset_ball (min_le_left _ _) hy'_in.1, hpos⟩
        obtain ⟨bc, _, hbc⟩ := compOfDart_mem_components hfan (d := (v, w)) he
        have heq : compOfDart hfan (v, w) = U := by
          rw [← hbc, ← hUbU]
          rw [← hbc] at hy'_c; rw [← hUbU] at hy'_in
          rw [connectedComponentIn_eq hy'_c, ← connectedComponentIn_eq hy'_in.2]
        exact ⟨(v, w), he, heq, hdot_z⟩
    · -- Case 2a: `b = 0, a > 0`, so `z = a • v` (vertex ray at `v`).
      have hb0 : b = 0 := le_antisymm (not_lt.mp hb_pos) hb
      have hz_v : z = a • v := by simp [hzeq, hb0]
      have hvV : v ∈ V := (fan_mem_of_edge hfan he).1
      -- Scale `z = a • v ∈ closure U` by `a⁻¹ > 0` to get `v ∈ closure U`!
      have hv_cl : v ∈ closure U := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hz_cl (a * ε) (mul_pos ha_pos hε)
        refine ⟨a⁻¹ • y, smul_mem_component_yfan hfan hU hyU (inv_pos.mpr ha_pos), ?_⟩
        rw [dist_eq_norm] at hyd ⊢
        have hdiff : v - a⁻¹ • y = a⁻¹ • (z - y) := by
          rw [hz_v, smul_sub, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
        have : a⁻¹ * (a * ε) = ε := by field_simp
        nlinarith [inv_pos.mpr ha_pos]
      -- Take min wedge ball radius over all `u ∈ setOfEdge v V E`.
      have hfin : (setOfEdge v V E).Finite := remark_finite_fan1 v V E hfan.2.2.1.1
      have hne_fs : hfin.toFinset.Nonempty := ⟨w, hfin.mem_toFinset.mpr ((properties_of_setOfEdge_fan 0 V E v w hfan).mp he)⟩
      have hδ_ex : ∀ u ∈ hfin.toFinset, ∃ δ > 0,
          Metric.ball v δ ∩ (halfSpace (v, u) ∩ halfSpace (sigmaFan 0 V E v u, v)) ⊆ compOfDart hfan (v, u) := by
        intro u hu
        have hue : {v, u} ∈ E := (properties_of_setOfEdge_fan 0 V E v u hfan).mpr (hfin.mem_toFinset.mp hu)
        obtain ⟨δ, hδ, h1, _⟩ := vertex_wedge_subset_compOfDart hfan hcard h80 hue
        exact ⟨δ, hδ, h1⟩
      choose δu hδu_pos hδu_sub using fun u (hu : u ∈ hfin.toFinset) => hδ_ex u hu
      obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image hfin.toFinset (fun u => if h : u ∈ hfin.toFinset then δu u h else 1) hne_fs
      set δ := δu u0 hu0
      have hδ_pos : 0 < δ := hδu_pos u0 hu0
      obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hv_cl δ hδ_pos
      have hopen : IsOpen (Metric.ball v δ ∩ U) := Metric.isOpen_ball.inter hU_open
      -- The finite union of planes `⋃ u ∈ setOfEdge v V E, {p | dotV (crossV v u) p = 0}` has empty interior,
      -- so the nonempty open set `B(v, δ) ∩ U` contains a point off all of them!
      have hy_in : y ∈ Metric.ball v δ ∩ U := ⟨by simpa [Metric.mem_ball, dist_comm] using hyd, hyU⟩
      have hplanes_open : IsOpen (⋂ u ∈ setOfEdge v V E, {p : V3 | dotV (crossV v u) p ≠ 0}) :=
        hfin.isOpen_biInter fun u _ => isOpen_ne_fun (dotV_continuous_right _) continuous_const
      -- Prove `Metric.ball v δ ∩ U` intersects the dense open complement of the finite union of planes!
      have h_exists_off : ∃ y' ∈ Metric.ball v δ ∩ U,
          ∀ u ∈ setOfEdge v V E, dotV (crossV v u) y' ≠ 0 := by
        obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hopen y hy_in
        -- By induction on any Finset `S` of nonzero vectors, every nonempty open ball avoids `⋃ n ∈ S, n^⊥`!
        have havoid : ∀ (S : Finset V3), (∀ n ∈ S, n ≠ 0) → ∀ (x0 : V3) (r0 : ℝ), 0 < r0 →
            ∃ x1 ∈ Metric.ball x0 r0, ∀ n ∈ S, dotV n x1 ≠ 0 := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _ x0 r0 hr0; exact ⟨x0, Metric.mem_ball_self hr0, by simp⟩
          | insert n0 S' hn0 ih =>
            intro hne_S x0 r0 hr0
            obtain ⟨x1, hx1, hall1⟩ := ih (fun n hn => hne_S n (Finset.mem_insert_of_mem hn)) x0 r0 hr0
            by_cases h0 : dotV n0 x1 ≠ 0
            · exact ⟨x1, hx1, fun n hn => by
                rcases Finset.mem_insert.mp hn with rfl | hn'
                · exact h0
                · exact hall1 n hn'⟩
            · push Not at h0
              have hn0_ne : n0 ≠ 0 := hne_S n0 (Finset.mem_insert_self _ _)
              have hopen' : IsOpen (Metric.ball x0 r0 ∩ ⋂ n ∈ S', {p : V3 | dotV n p ≠ 0}) :=
                Metric.isOpen_ball.inter (S'.finite_toSet.isOpen_biInter fun n _ =>
                  isOpen_ne_fun (dotV_continuous_right n) continuous_const)
              have hx1_in : x1 ∈ Metric.ball x0 r0 ∩ ⋂ n ∈ S', {p : V3 | dotV n p ≠ 0} :=
                ⟨hx1, Set.mem_iInter₂.mpr fun n hn => hall1 n hn⟩
              obtain ⟨r1, hr1, hbr1⟩ := Metric.isOpen_iff.mp hopen' x1 hx1_in
              set x2 := x1 + (r1 / (2 * ‖n0‖)) • n0
              have hx2_in : x2 ∈ Metric.ball x0 r0 ∩ ⋂ n ∈ S', {p : V3 | dotV n p ≠ 0} := by
                apply hbr1
                rw [Metric.mem_ball, dist_eq_norm, show x2 - x1 = (r1 / (2 * ‖n0‖)) • n0 by simp [x2],
                  norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr1 (mul_pos two_pos (norm_pos_iff.mpr hn0_ne)))]
                have : r1 / (2 * ‖n0‖) * ‖n0‖ = r1 / 2 := by field_simp
                linarith
              refine ⟨x2, hx2_in.1, fun n hn => ?_⟩
              rcases Finset.mem_insert.mp hn with rfl | hn'
              · simp only [x2, dotV_add_right, h0, zero_add, dotV_smul_right]
                exact (mul_pos (div_pos hr1 (mul_pos two_pos (norm_pos_iff.mpr hn0_ne))) (dotV_self_pos hn0_ne)).ne'
              · exact Set.mem_iInter₂.mp hx2_in.2 n hn'
        set S : Finset V3 := hfin.toFinset.image (fun u => crossV v u)
        have hS_ne : ∀ n ∈ S, n ≠ 0 := by
          intro n hn
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
          have hue : {v, u} ∈ E := (properties_of_setOfEdge_fan 0 V E v u hfan).mpr (hfin.mem_toFinset.mp hu)
          exact crossV_ne_zero_iff_not_collinear3.mpr (hfan.2.2.2.2.1 _ hue)
        obtain ⟨y', hy'b, hy'off⟩ := havoid S hS_ne y r hr
        exact ⟨y', hbr hy'b, fun u hu => hy'off (crossV v u) (Finset.mem_image.mpr ⟨u, hfin.mem_toFinset.mpr hu, rfl⟩)⟩
      obtain ⟨y', hy'_in, hy'_off⟩ := h_exists_off
      obtain ⟨u, hu_mem, hy'_wedge⟩ := exists_vertex_wedge_mem hfan hcard h80 hvV hy'_off
      have hue : {v, u} ∈ E := (properties_of_setOfEdge_fan 0 V E v u hfan).mpr hu_mem
      have hu_fs : u ∈ hfin.toFinset := hfin.mem_toFinset.mpr hu_mem
      have hδ_le : δ ≤ δu u hu_fs := by
        have := hmin u hu_fs
        simpa only [δ, dif_pos hu0, dif_pos hu_fs] using this
      have hnc_u : ¬ Collinear3 0 v u := hfan.2.2.2.2.1 _ hue
      have hne_s : setOfEdge v V E ≠ {u} := by
        intro hs; have := hcard v hvV; rw [hs, Set.ncard_singleton] at this; omega
      have hσ_e : {v, sigmaFan 0 V E v u} ∈ E :=
        (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr (SIGMA_FAN hne_s hfan hu_mem).1
      have ⟨hpos_u, hlt_u⟩ := h80 v u hue
      have hweq := wedge_eq_inter_halfSpaces hnc_u (hfan.2.2.2.2.1 _ hσ_e) hpos_u hlt_u
      have hy'_hs : y' ∈ halfSpace (v, u) ∩ halfSpace (sigmaFan 0 V E v u, v) := by
        rw [hweq] at hy'_wedge; exact hy'_wedge
      have hy'_c : y' ∈ compOfDart hfan (v, u) :=
        hδu_sub u hu_fs ⟨Metric.ball_subset_ball hδ_le hy'_in.1, hy'_hs⟩
      obtain ⟨bU, _, hUbU⟩ := hU
      obtain ⟨bc, _, hbc⟩ := compOfDart_mem_components hfan (d := (v, u)) hue
      have heq : compOfDart hfan (v, u) = U := by
        rw [← hbc, ← hUbU]
        rw [← hbc] at hy'_c; rw [← hUbU] at hy'_in
        rw [connectedComponentIn_eq hy'_c, ← connectedComponentIn_eq hy'_in.2]
      exact ⟨(v, u), hue, heq, by rw [hz_v, dotV_smul_right, crossV_dot_self_left, mul_zero]⟩
  · -- Case 2b: `a = 0, b > 0`, so `z = b • w` (vertex ray at `w`).
    have ha0 : a = 0 := le_antisymm (not_lt.mp ha_pos) ha
    have hb_pos : 0 < b := by
      rcases eq_or_lt_of_le hb with rfl | h
      · exfalso; exact hz0 (by simp [hzeq, ha0])
      · exact h
    have hz_w : z = b • w := by simp [hzeq, ha0]
    have hwV : w ∈ V := (fan_mem_of_edge hfan he).2
    have hw_cl : w ∈ closure U := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hz_cl (b * ε) (mul_pos hb_pos hε)
      refine ⟨b⁻¹ • y, smul_mem_component_yfan hfan hU hyU (inv_pos.mpr hb_pos), ?_⟩
      rw [dist_eq_norm] at hyd ⊢
      have hdiff : w - b⁻¹ • y = b⁻¹ • (z - y) := by
        rw [hz_w, smul_sub, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb_pos)]
      have : b⁻¹ * (b * ε) = ε := by field_simp
      nlinarith [inv_pos.mpr hb_pos]
    have hfin : (setOfEdge w V E).Finite := remark_finite_fan1 w V E hfan.2.2.1.1
    have he' : {w, v} ∈ E := by rwa [Set.pair_comm]
    have hne_fs : hfin.toFinset.Nonempty := ⟨v, hfin.mem_toFinset.mpr ((properties_of_setOfEdge_fan 0 V E w v hfan).mp he')⟩
    have hδ_ex : ∀ u ∈ hfin.toFinset, ∃ δ > 0,
        Metric.ball w δ ∩ (halfSpace (w, u) ∩ halfSpace (sigmaFan 0 V E w u, w)) ⊆ compOfDart hfan (w, u) := by
      intro u hu
      have hue : {w, u} ∈ E := (properties_of_setOfEdge_fan 0 V E w u hfan).mpr (hfin.mem_toFinset.mp hu)
      obtain ⟨δ, hδ, h1, _⟩ := vertex_wedge_subset_compOfDart hfan hcard h80 hue
      exact ⟨δ, hδ, h1⟩
    choose δu hδu_pos hδu_sub using fun u (hu : u ∈ hfin.toFinset) => hδ_ex u hu
    obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image hfin.toFinset (fun u => if h : u ∈ hfin.toFinset then δu u h else 1) hne_fs
    set δ := δu u0 hu0
    have hδ_pos : 0 < δ := hδu_pos u0 hu0
    obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hw_cl δ hδ_pos
    have hopen : IsOpen (Metric.ball w δ ∩ U) := Metric.isOpen_ball.inter hU_open
    have hy_in : y ∈ Metric.ball w δ ∩ U := ⟨by simpa [Metric.mem_ball, dist_comm] using hyd, hyU⟩
    have h_exists_off : ∃ y' ∈ Metric.ball w δ ∩ U,
        ∀ u ∈ setOfEdge w V E, dotV (crossV w u) y' ≠ 0 := by
      obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hopen y hy_in
      have havoid : ∀ (S : Finset V3), (∀ n ∈ S, n ≠ 0) → ∀ (x0 : V3) (r0 : ℝ), 0 < r0 →
          ∃ x1 ∈ Metric.ball x0 r0, ∀ n ∈ S, dotV n x1 ≠ 0 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _ x0 r0 hr0; exact ⟨x0, Metric.mem_ball_self hr0, by simp⟩
        | insert n0 S' hn0 ih =>
          intro hne_S x0 r0 hr0
          obtain ⟨x1, hx1, hall1⟩ := ih (fun n hn => hne_S n (Finset.mem_insert_of_mem hn)) x0 r0 hr0
          by_cases h0 : dotV n0 x1 ≠ 0
          · exact ⟨x1, hx1, fun n hn => by
              rcases Finset.mem_insert.mp hn with rfl | hn'
              · exact h0
              · exact hall1 n hn'⟩
          · push Not at h0
            have hn0_ne : n0 ≠ 0 := hne_S n0 (Finset.mem_insert_self _ _)
            have hopen' : IsOpen (Metric.ball x0 r0 ∩ ⋂ n ∈ S', {p : V3 | dotV n p ≠ 0}) :=
              Metric.isOpen_ball.inter (S'.finite_toSet.isOpen_biInter fun n _ =>
                isOpen_ne_fun (dotV_continuous_right n) continuous_const)
            have hx1_in : x1 ∈ Metric.ball x0 r0 ∩ ⋂ n ∈ S', {p : V3 | dotV n p ≠ 0} :=
              ⟨hx1, Set.mem_iInter₂.mpr fun n hn => hall1 n hn⟩
            obtain ⟨r1, hr1, hbr1⟩ := Metric.isOpen_iff.mp hopen' x1 hx1_in
            set x2 := x1 + (r1 / (2 * ‖n0‖)) • n0
            have hx2_in : x2 ∈ Metric.ball x0 r0 ∩ ⋂ n ∈ S', {p : V3 | dotV n p ≠ 0} := by
              apply hbr1
              rw [Metric.mem_ball, dist_eq_norm, show x2 - x1 = (r1 / (2 * ‖n0‖)) • n0 by simp [x2],
                norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr1 (mul_pos two_pos (norm_pos_iff.mpr hn0_ne)))]
              have : r1 / (2 * ‖n0‖) * ‖n0‖ = r1 / 2 := by field_simp
              linarith
            refine ⟨x2, hx2_in.1, fun n hn => ?_⟩
            rcases Finset.mem_insert.mp hn with rfl | hn'
            · simp only [x2, dotV_add_right, h0, zero_add, dotV_smul_right]
              exact (mul_pos (div_pos hr1 (mul_pos two_pos (norm_pos_iff.mpr hn0_ne))) (dotV_self_pos hn0_ne)).ne'
            · exact Set.mem_iInter₂.mp hx2_in.2 n hn'
      set S : Finset V3 := hfin.toFinset.image (fun u => crossV w u)
      have hS_ne : ∀ n ∈ S, n ≠ 0 := by
        intro n hn
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
        have hue : {w, u} ∈ E := (properties_of_setOfEdge_fan 0 V E w u hfan).mpr (hfin.mem_toFinset.mp hu)
        exact crossV_ne_zero_iff_not_collinear3.mpr (hfan.2.2.2.2.1 _ hue)
      obtain ⟨y', hy'b, hy'off⟩ := havoid S hS_ne y r hr
      exact ⟨y', hbr hy'b, fun u hu => hy'off (crossV w u) (Finset.mem_image.mpr ⟨u, hfin.mem_toFinset.mpr hu, rfl⟩)⟩
    obtain ⟨y', hy'_in, hy'_off⟩ := h_exists_off
    obtain ⟨u, hu_mem, hy'_wedge⟩ := exists_vertex_wedge_mem hfan hcard h80 hwV hy'_off
    have hue : {w, u} ∈ E := (properties_of_setOfEdge_fan 0 V E w u hfan).mpr hu_mem
    have hu_fs : u ∈ hfin.toFinset := hfin.mem_toFinset.mpr hu_mem
    have hδ_le : δ ≤ δu u hu_fs := by
      have := hmin u hu_fs
      simpa only [δ, dif_pos hu0, dif_pos hu_fs] using this
    have hnc_u : ¬ Collinear3 0 w u := hfan.2.2.2.2.1 _ hue
    have hne_s : setOfEdge w V E ≠ {u} := by
      intro hs; have := hcard w hwV; rw [hs, Set.ncard_singleton] at this; omega
    have hσ_e : {w, sigmaFan 0 V E w u} ∈ E :=
      (properties_of_setOfEdge_fan 0 V E w _ hfan).mpr (SIGMA_FAN hne_s hfan hu_mem).1
    have ⟨hpos_u, hlt_u⟩ := h80 w u hue
    have hweq := wedge_eq_inter_halfSpaces hnc_u (hfan.2.2.2.2.1 _ hσ_e) hpos_u hlt_u
    have hy'_hs : y' ∈ halfSpace (w, u) ∩ halfSpace (sigmaFan 0 V E w u, w) := by
      rw [hweq] at hy'_wedge; exact hy'_wedge
    have hy'_c : y' ∈ compOfDart hfan (w, u) :=
      hδu_sub u hu_fs ⟨Metric.ball_subset_ball hδ_le hy'_in.1, hy'_hs⟩
    obtain ⟨bU, _, hUbU⟩ := hU
    obtain ⟨bc, _, hbc⟩ := compOfDart_mem_components hfan (d := (w, u)) hue
    have heq : compOfDart hfan (w, u) = U := by
      rw [← hbc, ← hUbU]
      rw [← hbc] at hy'_c; rw [← hUbU] at hy'_in
      rw [connectedComponentIn_eq hy'_c, ← connectedComponentIn_eq hy'_in.2]
    exact ⟨(w, u), hue, heq, by rw [hz_w, dotV_smul_right, crossV_dot_self_left, mul_zero]⟩

/-- First-exit boundary point on a segment `[p, q]` from `p ∈ U` to `q ∉ U` (avoiding `0`). -/
theorem exists_exit_point_of_not_mem {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {p q : V3} (hp : p ∈ U) (hq : q ∉ U) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1,
      (1 - t) • p + t • q ∈ closure U ∧ (1 - t) • p + t • q ∈ xfan 0 V E := by
  have hU_open : IsOpen U := isOpen_component_yfan hfan hU
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, hUb0⟩ := hU; rw [← hUb0]; exact connectedComponentIn_subset (yfan 0 V E) b0
  set γ : ℝ → V3 := fun t => (1 - t) • p + t • q
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  set S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∉ U}
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa [γ] using hq⟩
  have hS_ne : S.Nonempty := ⟨1, h1S⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (hU_open.isClosed_compl.preimage hγ_cont)
  set tstar := sInf S
  have ht_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht_pos : 0 < tstar := by
    rcases eq_or_lt_of_le ht_mem.1.1 with h0 | hpos
    · exfalso; exact ht_mem.2 (by rw [← h0]; simpa [γ] using hp)
    · exact hpos
  have ht_lt_in : ∀ r ∈ Set.Ico (0 : ℝ) tstar, γ r ∈ U := by
    intro r hr
    by_contra hnot
    have hrS : r ∈ S := ⟨⟨hr.1, hr.2.le.trans ht_mem.1.2⟩, hnot⟩
    have := csInf_le hS_bdd hrS
    linarith [hr.2]
  have hz_cl : γ tstar ∈ closure U := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hγ_cont tstar ε hε
    set r := max 0 (tstar - δ / 2)
    have hr_lt : r < tstar := max_lt ht_pos (by linarith)
    have hr_in : γ r ∈ U := ht_lt_in r ⟨le_max_left _ _, hr_lt⟩
    have hdist_r : dist r tstar < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
      have : tstar - δ / 2 ≤ r := le_max_right _ _
      linarith
    exact ⟨γ r, hr_in, by rw [dist_comm]; exact hball r hdist_r⟩
  have hz_xf : γ tstar ∈ xfan 0 V E := by
    by_contra hnot_xf
    have hz_yf : γ tstar ∈ yfan 0 V E := ⟨Set.mem_univ _, hnot_xf⟩
    -- Since `yfan` is open, a ball around `γ tstar` lies in `yfan` and meets `U`, so `γ tstar ∈ U`, contradiction!
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_yfan hfan) (γ tstar) hz_yf
    obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hz_cl ε hε
    obtain ⟨b0, _, hUb0⟩ := hU
    rw [← hUb0] at hyU
    have hy_in : y ∈ Metric.ball (γ tstar) ε := by simpa [Metric.mem_ball, dist_comm] using hyd
    have hsub := (convex_ball (γ tstar) ε).isPreconnected.subset_connectedComponentIn hy_in hball
    have hz_in : γ tstar ∈ connectedComponentIn (yfan 0 V E) y := hsub (Metric.mem_ball_self hε)
    rw [(connectedComponentIn_eq hyU).symm, hUb0] at hz_in
    exact ht_mem.2 hz_in
  exact ⟨tstar, ⟨ht_pos, ht_mem.1.2⟩, hz_cl, hz_xf⟩

/-- Claim 2b: Every component `U` has nonempty dart-set `F_U` and equals `⋂ d ∈ F_U, halfSpace d`! -/
theorem component_eq_iInter_FU {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E) :
    let FU := {d ∈ dart1OfFan V E | compOfDart hfan d = U}
    FU.Nonempty ∧ U = ⋂ d ∈ FU, halfSpace d := by
  intro FU
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, hUb0⟩ := hU; rw [← hUb0]; exact connectedComponentIn_subset (yfan 0 V E) b0
  obtain ⟨p, hpU⟩ : U.Nonempty := by
    obtain ⟨b0, hb0, rfl⟩ := hU; exact ⟨b0, mem_connectedComponentIn hb0⟩
  -- Pick `q ∈ xfan 0 V E` not collinear with `0, p` so `0 ∉ segment ℝ p q`.
  obtain ⟨v0, hv0⟩ := Set.nonempty_iff_ne_empty.mpr hfan.2.2.1.2
  have hfin0 : (setOfEdge v0 V E).Finite := remark_finite_fan1 v0 V E hfan.2.2.1.1
  obtain ⟨w0, hw0⟩ := (Set.ncard_pos hfin0).mp (by have := hcard v0 hv0; omega)
  have he0 : {v0, w0} ∈ E := (properties_of_setOfEdge_fan 0 V E v0 w0 hfan).mpr hw0
  have hnc0 : ¬ Collinear3 0 v0 w0 := hfan.2.2.2.2.1 _ he0
  have hv0_xf : v0 ∈ xfan 0 V E :=
    ⟨{v0, w0}, he0, (mem_affGe_zero_pair_iff hnc0).mpr ⟨1, 0, zero_le_one, le_rfl, by simp⟩⟩
  have hw0_xf : w0 ∈ xfan 0 V E :=
    ⟨{v0, w0}, he0, (mem_affGe_zero_pair_iff hnc0).mpr ⟨0, 1, le_rfl, zero_le_one, by simp⟩⟩
  have hp0 : p ≠ 0 := ne_zero_of_mem_yfan hfan hcard (hU_sub hpU)
  have hq_ex : ∃ q ∈ xfan 0 V E, ¬ Collinear3 0 p q := by
    by_cases h1 : ¬ Collinear3 0 p v0
    · exact ⟨v0, hv0_xf, h1⟩
    · push Not at h1
      refine ⟨w0, hw0_xf, fun h2 => hnc0 ?_⟩
      obtain ⟨c1, hc1⟩ := (collinear3_iff_smul hp0).mp h1
      obtain ⟨c2, hc2⟩ := (collinear3_iff_smul hp0).mp h2
      simp only [sub_zero] at hc1 hc2
      have hv0_ne : v0 ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv0)
      have hc1_ne : c1 ≠ 0 := fun h => hv0_ne (by simp [hc1, h])
      rw [collinear3_iff_smul hv0_ne]
      exact ⟨c2 / c1, by simp only [sub_zero, hc1, hc2, smul_smul]; congr 1; field_simp⟩
  obtain ⟨q, hq_xf, hnc_pq⟩ := hq_ex
  have hq_notU : q ∉ U := fun h => (hU_sub h).2 hq_xf
  obtain ⟨t1, ht1, hz1_cl, hz1_xf⟩ := exists_exit_point_of_not_mem hfan hU hpU hq_notU
  have hz1_ne0 : (1 - t1) • p + t1 • q ≠ 0 := by
    intro h0
    have hcr := congrArg (crossV p) h0
    simp only [crossV_add_right, crossV_smul_right, crossV_self, smul_zero, zero_add] at hcr
    have hzero : crossV p 0 = 0 := by
      ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
    rw [hzero] at hcr
    exact (crossV_ne_zero_iff_not_collinear3.mpr hnc_pq) ((smul_eq_zero.mp hcr).resolve_left ht1.1.ne')
  obtain ⟨d0, hd0, hcd0, _⟩ := exists_dart_of_mem_closure_xfan hfan hcard h80 hU hz1_cl hz1_xf hz1_ne0
  have hFU_ne : FU.Nonempty := ⟨d0, hd0, hcd0⟩
  refine ⟨hFU_ne, Set.Subset.antisymm ?_ ?_⟩
  · -- `U ⊆ ⋂ d ∈ FU, halfSpace d` (Claim 2a).
    intro x hxU
    simp only [Set.mem_iInter]
    intro d ⟨hd1, hcd⟩
    rw [← hcd] at hxU
    exact component_subset_halfSpace hfan hcard h80 hd1 hxU
  · -- `⋂ d ∈ FU, halfSpace d ⊆ U`.
    intro y hy_int
    by_contra hy_notU
    obtain ⟨t, ht, hz_cl, hz_xf⟩ := exists_exit_point_of_not_mem hfan hU hpU hy_notU
    set z := (1 - t) • p + t • y
    have hp_int : p ∈ ⋂ d ∈ FU, halfSpace d := by
      simp only [Set.mem_iInter]; intro d ⟨hd1, hcd⟩
      exact component_subset_halfSpace hfan hcard h80 hd1 (hcd.symm ▸ hpU)
    have hz_int : z ∈ ⋂ d ∈ FU, halfSpace d :=
      (convex_iInter fun d => convex_iInter fun _ => convex_halfSpace d)
        hp_int hy_int (by linarith [ht.2]) ht.1.le (by ring)
    have hz_ne0 : z ≠ 0 := by
      intro h0
      have hd0_z : z ∈ halfSpace d0 := Set.mem_iInter₂.mp hz_int d0 ⟨hd0, hcd0⟩
      change 0 < dotV (crossV d0.1 d0.2) z at hd0_z
      rw [h0, dotV_zero_right] at hd0_z
      exact lt_irrefl 0 hd0_z
    obtain ⟨d, hd1, hcd, hdot0⟩ := exists_dart_of_mem_closure_xfan hfan hcard h80 hU hz_cl hz_xf hz_ne0
    have hd_z : z ∈ halfSpace d := Set.mem_iInter₂.mp hz_int d ⟨hd1, hcd⟩
    exact hd_z.ne' hdot0

end Kepler.Text.Fan.GaussBonnet
