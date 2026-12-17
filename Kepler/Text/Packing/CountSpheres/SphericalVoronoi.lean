/-
Kepler.Text.Packing.CountSpheres.SphericalVoronoi — Direct $S^2$ spherical
Voronoi / polar-polytope counting theorem:
given a `CapConfig C` (weakly saturated, `|V| ≥ 13`, pairwise disjoint caps
of radii `theta v`), produces face degrees `k : V3 → ℕ` satisfying:
  1. `∀ v ∈ C.V, 3 ≤ k v`
  2. `∑ v ∈ C.V, k v ≤ 6 * C.V.card - 12`
  3. `∑ v ∈ C.V, max 0 (regularSphericalPolygonAreaP22 (Real.cos (C.theta v)) (k v)) ≤ 4 * Real.pi`.
-/
module

public import Kepler.Text.Packing.CountSpheres.FaceWedge
public import Kepler.Geom.LuneVolume

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.CountSpheres

open Kepler.Geom Kepler.Text Kepler.Text.Fan.GaussBonnet MeasureTheory Set Classical
open scoped BigOperators

namespace CapConfig

/-! ## Section 1: Volume & Solid-Angle Helpers -/

private lemma volume_unit_ball_real :
    volume.real (Metric.ball (0 : V3) 1) = 4 * Real.pi / 3 := by
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three (0 : V3) 1,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma dihV_symm_last (z w w1 w2 : V3) : dihV z w w1 w2 = dihV z w w2 w1 := by
  simp only [dihV, arcV, sub_zero, WithLp.ofLp_zero]
  rw [dotProduct_comm, mul_comm (dist _ _)]

lemma isOpen_openCone (C : CapConfig) (v : V3) : IsOpen (C.openCone v) := by
  have heq : C.openCone v = ⋂ w ∈ C.V.erase v, {x : V3 | dotV (C.a w) x < dotV (C.a v) x} := by
    ext x; simp only [openCone, Set.mem_iInter, Finset.mem_erase, Set.mem_setOf_eq]
    exact ⟨fun h w ⟨hne, hw⟩ => h w hw hne, fun h w hw hne => h w ⟨hne, hw⟩⟩
  rw [heq]
  exact isOpen_biInter_finset fun w _ =>
    isOpen_lt (dotV_continuous_right (C.a w)) (dotV_continuous_right (C.a v))

lemma smul_mem_openCone (C : CapConfig) {v : V3} {x : V3} (hx : x ∈ C.openCone v)
    {t : ℝ} (ht : 0 < t) : t • x ∈ C.openCone v := by
  intro w hw hne
  rw [dotV_smul_right, dotV_smul_right]
  exact mul_lt_mul_of_pos_left (hx w hw hne) ht

/-- Solid angles of the open Voronoi cones partition the sphere and sum to `4π`. -/
lemma sum_sol_openCone_eq_four_pi (C : CapConfig) :
    ∑ v ∈ C.V, sol 0 (C.openCone v) = 4 * Real.pi := by
  have hdisj : Set.PairwiseDisjoint (C.V : Set V3) (fun v => C.openCone v ∩ Metric.ball 0 1) := by
    intro v hv w hw hvw
    rw [Function.onFun, Set.disjoint_left]
    intro x hxv hxw
    have h1 := hxv.1 w hw hvw.symm
    have h2 := hxw.1 v hv hvw
    linarith
  have hmeas : ∀ v ∈ C.V, MeasurableSet (C.openCone v ∩ Metric.ball (0 : V3) 1) := fun v _ =>
    (C.isOpen_openCone v).measurableSet.inter Metric.isOpen_ball.measurableSet
  let B : Set V3 := ⋃ v ∈ C.V, ⋃ w ∈ C.V.erase v, {x : V3 | dotV (C.a v - C.a w) x = 0}
  have hB_null : volume B = 0 := by
    refine measure_biUnion_null_iff (Finset.countable_toSet C.V) |>.mpr fun v hv => ?_
    refine measure_biUnion_null_iff (Finset.countable_toSet (C.V.erase v)) |>.mpr fun w hw => ?_
    have hne : C.a v - C.a w ≠ 0 :=
      sub_ne_zero.mpr (C.a_ne_a hv (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm)
    exact volume_dotV_eq_zero hne
  have hcover : Metric.ball (0 : V3) 1 \ B ⊆ ⋃ v ∈ C.V, (C.openCone v ∩ Metric.ball 0 1) := by
    intro x ⟨hxB, hxnot⟩
    have hVne : C.V.Nonempty := Finset.card_pos.mp (by have := C.hcard; omega)
    obtain ⟨v, hvV, hvmax⟩ := Finset.exists_max_image C.V (fun u => dotV (C.a u) x) hVne
    refine Set.mem_biUnion hvV ⟨?_, hxB⟩
    intro w hw hne
    have hle : dotV (C.a w) x ≤ dotV (C.a v) x := hvmax w hw
    refine lt_of_le_of_ne hle fun heq => hxnot ?_
    refine Set.mem_biUnion hvV (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, hw⟩) ?_)
    simp only [Set.mem_setOf_eq, dotV_sub_left, heq, sub_self]
  have hunion_vol : volume (⋃ v ∈ C.V, (C.openCone v ∩ Metric.ball (0 : V3) 1)) =
      volume (Metric.ball (0 : V3) 1) := by
    refine le_antisymm ?_ ?_
    · exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right)
    · calc volume (Metric.ball (0 : V3) 1)
          = volume (Metric.ball (0 : V3) 1 \ B) := (measure_sdiff_null hB_null).symm
        _ ≤ volume (⋃ v ∈ C.V, (C.openCone v ∩ Metric.ball (0 : V3) 1)) := measure_mono hcover
  have hsum_vol : ∑ v ∈ C.V, volume.real (C.openCone v ∩ Metric.ball (0 : V3) 1) =
      volume.real (Metric.ball (0 : V3) 1) := by
    have hfin : ∀ v ∈ C.V, volume (C.openCone v ∩ Metric.ball (0 : V3) 1) ≠ ⊤ := fun v _ =>
      ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono Set.inter_subset_right)
    rw [← MeasureTheory.measureReal_biUnion_finset hdisj hmeas hfin, Measure.real_def,
      Measure.real_def, hunion_vol]
  calc ∑ v ∈ C.V, sol 0 (C.openCone v)
      = ∑ v ∈ C.V, (3 * volume.real (C.openCone v ∩ Metric.ball (0 : V3) 1)) :=
        Finset.sum_congr rfl fun v _ =>
          sol_zero_of_isOpen_cone (C.isOpen_openCone v) (fun y hy t ht => C.smul_mem_openCone hy ht)
    _ = 3 * ∑ v ∈ C.V, volume.real (C.openCone v ∩ Metric.ball (0 : V3) 1) :=
        (Finset.mul_sum _ _ _).symm
    _ = 3 * (4 * Real.pi / 3) := by rw [hsum_vol, volume_unit_ball_real]
    _ = 4 * Real.pi := by ring

/-! ## Section 2: Face Triangulation & Girard's Formula -/

lemma sol_openCone_eq_sum_tri (C : CapConfig) {v : V3} (fp : C.FacePoly v) :
    sol 0 (C.openCone v) =
      ∑ i ∈ Finset.range fp.k, sol 0 (affGt ({0} : Set V3) {C.u v, fp.p i, fp.p (i + 1)}) := by
  let T : ℕ → Set V3 := fun i => affGt ({0} : Set V3) {C.u v, fp.p i, fp.p (i + 1)}
  have hTopen : ∀ i, IsOpen (T i) := fun i => isOpen_affGt_zero_triple (fp.hdet i)
  have hTcone : ∀ i, ∀ y ∈ T i, ∀ t : ℝ, 0 < t → t • y ∈ T i := by
    intro i y hy t ht
    have hmem := (mem_affGt_zero_triple_iff (fp.hdet i) (y := y)).mp hy
    exact (mem_affGt_zero_triple_iff (fp.hdet i) (y := t • y)).mpr
      ⟨by rw [dotV_smul_right]; exact mul_pos ht hmem.1,
       by rw [dotV_smul_right]; exact mul_pos ht hmem.2.1,
       by rw [dotV_smul_right]; exact mul_pos ht hmem.2.2⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range fp.k : Set ℕ) (fun i => T i ∩ Metric.ball 0 1) := by
    intro i hi j hj hij
    rw [Function.onFun]
    exact (fp.htri_disj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij).mono
      Set.inter_subset_left Set.inter_subset_left
  have hmeas : ∀ i ∈ Finset.range fp.k, MeasurableSet (T i ∩ Metric.ball (0 : V3) 1) := fun i _ =>
    (hTopen i).measurableSet.inter Metric.isOpen_ball.measurableSet
  let B : Set V3 := ⋃ i ∈ Finset.range fp.k, {x : V3 | dotV (crossV (C.u v) (fp.p i)) x = 0}
  have hB_null : volume B = 0 := by
    refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun i _ => ?_
    have hne : crossV (C.u v) (fp.p i) ≠ 0 := fun h0 => by
      have := fp.hdet i; rw [h0, dotV_zero_left] at this; exact lt_irrefl 0 this
    exact volume_dotV_eq_zero hne
  have hunion_vol : volume (⋃ i ∈ Finset.range fp.k, (T i ∩ Metric.ball (0 : V3) 1)) =
      volume (C.openCone v ∩ Metric.ball (0 : V3) 1) := by
    refine le_antisymm ?_ ?_
    · exact measure_mono (Set.iUnion₂_subset fun i _ =>
        Set.inter_subset_inter_left _ (fp.htri_sub i))
    · calc volume (C.openCone v ∩ Metric.ball (0 : V3) 1)
          = volume ((C.openCone v ∩ Metric.ball (0 : V3) 1) \ B) := (measure_sdiff_null hB_null).symm
        _ ≤ volume (⋃ i ∈ Finset.range fp.k, (T i ∩ Metric.ball (0 : V3) 1)) := by
          refine measure_mono fun x ⟨⟨hxC, hxB⟩, hxnot⟩ => ?_
          have hno : ∀ i < fp.k, dotV (crossV (C.u v) (fp.p i)) x ≠ 0 := fun i hi h0 =>
            hxnot (Set.mem_biUnion (Finset.mem_range.mpr hi) h0)
          obtain ⟨i, hi, hxi⟩ := fp.hcover x hxC hno
          exact Set.mem_biUnion (Finset.mem_range.mpr hi) ⟨hxi, hxB⟩
  have hfin : ∀ i ∈ Finset.range fp.k, volume (T i ∩ Metric.ball (0 : V3) 1) ≠ ⊤ := fun i _ =>
    ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono Set.inter_subset_right)
  have hsum_vol : ∑ i ∈ Finset.range fp.k, volume.real (T i ∩ Metric.ball (0 : V3) 1) =
      volume.real (C.openCone v ∩ Metric.ball (0 : V3) 1) := by
    rw [← MeasureTheory.measureReal_biUnion_finset hdisj hmeas hfin, Measure.real_def,
      Measure.real_def, hunion_vol]
  rw [sol_zero_of_isOpen_cone (C.isOpen_openCone v) (fun y hy t ht => C.smul_mem_openCone hy ht),
    ← hsum_vol, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (sol_zero_of_isOpen_cone (hTopen i) (hTcone i)).symm

/-- Dihedral angle additivity at vertex `fp.p i` via Carathéodory separation + `volume_ball_affGt_simple`. -/
lemma dihV_split (C : CapConfig) {v : V3} (hv : v ∈ C.V) (fp : C.FacePoly v) (i : ℕ) :
    dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (C.u v) +
      dihV 0 (fp.p i) (C.u v) (fp.p (i + 1)) =
    dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (fp.p (i + 1)) := by
  obtain ⟨_, hsub1, hsub2, hcov⟩ := fp.hwedge_split i
  let A := Metric.ball (0 : V3) 1 ∩ affGt ({0, fp.p i} : Set V3) {fp.p (i + fp.k - 1), C.u v}
  let B := Metric.ball (0 : V3) 1 ∩ affGt ({0, fp.p i} : Set V3) {C.u v, fp.p (i + 1)}
  let D := Metric.ball (0 : V3) 1 ∩ affGt ({0, fp.p i} : Set V3) {fp.p (i + fp.k - 1), fp.p (i + 1)}
  let n : V3 := crossV (fp.p i) (C.u v)
  let H : Set V3 := {y : V3 | dotV n y = 0}
  let U : Set V3 := {y : V3 | 0 < dotV n y}
  have hU_meas : MeasurableSet U := (isOpen_lt continuous_const (dotV_continuous_right n)).measurableSet
  have hn_prev : 0 < dotV n (fp.p (i + fp.k - 1)) := by
    have hk : 0 < fp.k := by have := fp.hk; omega
    have hp_eq : fp.p (i + fp.k - 1 + 1) = fp.p i := by
      rw [show i + fp.k - 1 + 1 = i + fp.k by omega, fp.hper]
    have h := fp.hdet (i + fp.k - 1); rw [hp_eq] at h
    simpa only [n] using (by rw [crossV_dot_cycle (fp.p i) (C.u v) (fp.p (i + fp.k - 1))]; exact h)
  have hn_next : dotV n (fp.p (i + 1)) < 0 := by
    simp only [n]; rw [crossV_anticomm, dotV_neg_left]; linarith [fp.hdet i]
  have hH_null : volume H = 0 := by
    have hne : n ≠ 0 := fun h0 => by rw [h0, dotV_zero_left] at hn_next; linarith
    exact volume_dotV_eq_zero hne
  have hu_dot : 1 < dotV (C.a v) (C.u v) := by
    rw [C.dotV_a_eq, C.dotV_u_self hv, mul_one, one_lt_inv₀ (C.cos_pos hv)]
    calc Real.cos (C.theta v) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨(C.htpos v hv).1.le, by linarith [(C.htpos v hv).2, Real.pi_pos]⟩ (C.htpos v hv).1
      _ = 1 := Real.cos_zero
  have hA_sub_U : A ⊆ U := by
    intro y ⟨_, hy⟩
    have hdis : Disjoint ({0, fp.p i} : Set V3) {fp.p (i + fp.k - 1), C.u v} := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · have h1 := (fp.hmem (i + fp.k - 1)).1.2; rw [← h, dotV_zero_right] at h1; norm_num at h1
      · rw [← h, dotV_zero_right] at hu_dot; linarith
      · rw [← h, crossV_dot_self_left] at hn_prev; exact lt_irrefl 0 hn_prev
      · have h1 := (fp.hmem i).1.2; rw [h] at h1; linarith
    rw [affGt2_2 hdis] at hy
    obtain ⟨t1, t2, t3, t4, ht3, -, -, rfl⟩ := hy
    change 0 < dotV n _
    simp only [n, smul_zero, zero_add, dotV_add_right, dotV_smul_right,
      crossV_dot_self_left, crossV_dot_self_right, mul_zero, zero_add, add_zero]
    exact mul_pos ht3 hn_prev
  have hB_disj_U : Disjoint B U := by
    rw [Set.disjoint_left]; intro y ⟨_, hy⟩ hyU
    have hdis : Disjoint ({0, fp.p i} : Set V3) {C.u v, fp.p (i + 1)} := by
      rw [Set.disjoint_left]; intro z hz1 hz2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
      · rw [← h, dotV_zero_right] at hu_dot; linarith
      · have h1 := (fp.hmem (i + 1)).1.2; rw [← h, dotV_zero_right] at h1; norm_num at h1
      · have h1 := (fp.hmem i).1.2; rw [h] at h1; linarith
      · rw [← h, crossV_dot_self_left] at hn_next; exact lt_irrefl 0 hn_next
    rw [affGt2_2 hdis] at hy
    obtain ⟨t1, t2, t3, t4, -, ht4, -, rfl⟩ := hy
    change 0 < dotV n _ at hyU
    simp only [n, smul_zero, zero_add, dotV_add_right, dotV_smul_right,
      crossV_dot_self_left, crossV_dot_self_right, mul_zero, zero_add, add_zero] at hyU
    nlinarith
  have hinter : (A ∪ B) ∩ U = A := by
    ext y; constructor
    · rintro ⟨hA | hB, hyU⟩
      · exact hA
      · exact (Set.disjoint_left.mp hB_disj_U hB hyU).elim
    · intro hA; exact ⟨Or.inl hA, hA_sub_U hA⟩
  have hdiff : (A ∪ B) \ U = B := by
    ext y; constructor
    · rintro ⟨hA | hB, hnotU⟩
      · exact (hnotU (hA_sub_U hA)).elim
      · exact hB
    · intro hB; exact ⟨Or.inr hB, fun hyU => Set.disjoint_left.mp hB_disj_U hB hyU⟩
  have hvol_eq : volume (A ∪ B) = volume D := by
    refine le_antisymm ?_ ?_
    · exact measure_mono (Set.union_subset (Set.inter_subset_inter_right _ hsub1)
        (Set.inter_subset_inter_right _ hsub2))
    · calc volume D = volume (D \ H) := (measure_sdiff_null hH_null).symm
        _ ≤ volume (A ∪ B) := by
          refine measure_mono fun y ⟨⟨hyB, hyW⟩, hyH⟩ => ?_
          rcases hcov y hyW hyH with h1 | h2
          · exact Or.inl ⟨hyB, h1⟩
          · exact Or.inr ⟨hyB, h2⟩
  have hsum : volume A + volume B = volume D := by
    have hcar := measure_inter_add_sdiff (μ := volume) (A ∪ B) hU_meas
    rw [hinter, hdiff, hvol_eq] at hcar
    exact hcar
  have hA := volume_ball_affGt_simple (r := 1) zero_le_one (fp.hnotcop_prev i)
  have hB := volume_ball_affGt_simple (r := 1) zero_le_one (fp.hnotcop_next i)
  have hD := volume_ball_affGt_simple (r := 1) zero_le_one (fp.hnotcop_full i)
  change volume A = ENNReal.ofReal (dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (C.u v) * 2 * 1 ^ 3 / 3) at hA
  change volume B = ENNReal.ofReal (dihV 0 (fp.p i) (C.u v) (fp.p (i + 1)) * 2 * 1 ^ 3 / 3) at hB
  change volume D = ENNReal.ofReal (dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (fp.p (i + 1)) * 2 * 1 ^ 3 / 3) at hD
  rw [hA, hB, hD] at hsum
  have hnn1 : 0 ≤ dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (C.u v) * 2 * 1 ^ 3 / 3 := by
    have : 0 ≤ dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (C.u v) := Real.arccos_nonneg _; positivity
  have hnn2 : 0 ≤ dihV 0 (fp.p i) (C.u v) (fp.p (i + 1)) * 2 * 1 ^ 3 / 3 := by
    have : 0 ≤ dihV 0 (fp.p i) (C.u v) (fp.p (i + 1)) := Real.arccos_nonneg _; positivity
  have hnn3 : 0 ≤ dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (fp.p (i + 1)) * 2 * 1 ^ 3 / 3 := by
    have : 0 ≤ dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (fp.p (i + 1)) := Real.arccos_nonneg _; positivity
  rw [← ENNReal.ofReal_add hnn1 hnn2] at hsum
  have heq := (ENNReal.ofReal_eq_ofReal_iff (add_nonneg hnn1 hnn2) hnn3).mp hsum
  linarith

/-- Girard's theorem for a single Voronoi face `C.openCone v`. -/
lemma sol_openCone_eq_girard (C : CapConfig) {v : V3} (hv : v ∈ C.V) (fp : C.FacePoly v) :
    sol 0 (C.openCone v) =
      (∑ i ∈ Finset.range fp.k, dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (fp.p (i + 1))) -
      ((fp.k : ℝ) - 2) * Real.pi := by
  have hk : 0 < fp.k := by have := fp.hk; omega
  rw [C.sol_openCone_eq_sum_tri fp]
  have htri : ∀ i ∈ Finset.range fp.k,
      sol 0 (affGt ({0} : Set V3) {C.u v, fp.p i, fp.p (i + 1)}) =
        dihV 0 (C.u v) (fp.p i) (fp.p (i + 1)) +
        dihV 0 (fp.p i) (C.u v) (fp.p (i + 1)) +
        dihV 0 (fp.p (i + 1)) (fp.p i) (C.u v) - Real.pi := fun i _ => by
    rw [sol_affGt_zero_triple (fp.hdet i),
      dihV_symm_last 0 (fp.p i) (fp.p (i + 1)) (C.u v),
      dihV_symm_last 0 (fp.p (i + 1)) (C.u v) (fp.p i)]
  rw [Finset.sum_congr rfl htri]
  -- Cyclic shift `j = (i + 1) % fp.k` on the third sum!
  have hshift : ∑ i ∈ Finset.range fp.k, dihV 0 (fp.p (i + 1)) (fp.p i) (C.u v) =
      ∑ j ∈ Finset.range fp.k, dihV 0 (fp.p j) (fp.p (j + fp.k - 1)) (C.u v) := by
    refine Finset.sum_bij (fun i _ => (i + 1) % fp.k)
      (fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ hk))
      (fun i hi j hj heq => ?_) (fun j hj => ?_) (fun i hi => ?_)
    · have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      by_cases hi1 : i + 1 < fp.k <;> by_cases hj1 : j + 1 < fp.k
      · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at heq; omega
      · have : j + 1 = fp.k := by omega
        rw [Nat.mod_eq_of_lt hi1, this, Nat.mod_self] at heq; omega
      · have : i + 1 = fp.k := by omega
        rw [Nat.mod_eq_of_lt hj1, this, Nat.mod_self] at heq; omega
      · omega
    · have hj' := Finset.mem_range.mp hj
      refine ⟨(j + fp.k - 1) % fp.k, Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
      by_cases hj0 : j = 0
      · subst hj0; rw [zero_add, Nat.mod_eq_of_lt (by omega : fp.k - 1 < fp.k),
          show fp.k - 1 + 1 = fp.k by omega, Nat.mod_self]
      · rw [show j + fp.k - 1 = (j - 1) + fp.k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : j - 1 < fp.k), show j - 1 + 1 = j by omega,
          Nat.mod_eq_of_lt hj']
    · have hi' := Finset.mem_range.mp hi
      have h1 : fp.p ((i + 1) % fp.k) = fp.p (i + 1) := by
        by_cases hi1 : i + 1 < fp.k
        · rw [Nat.mod_eq_of_lt hi1]
        · have : i + 1 = fp.k := by omega
          rw [this, Nat.mod_self]; simpa using (fp.hper 0).symm
      have h2 : fp.p ((i + 1) % fp.k + fp.k - 1) = fp.p i := by
        by_cases hi1 : i + 1 < fp.k
        · rw [Nat.mod_eq_of_lt hi1, show i + 1 + fp.k - 1 = i + fp.k by omega, fp.hper]
        · have : i + 1 = fp.k := by omega
          rw [this, Nat.mod_self, zero_add]; congr 1; omega
      rw [h1, h2]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  rw [fp.hangle_sum, hshift]
  have hcomb : ∑ i ∈ Finset.range fp.k, dihV 0 (fp.p i) (C.u v) (fp.p (i + 1)) +
      ∑ j ∈ Finset.range fp.k, dihV 0 (fp.p j) (fp.p (j + fp.k - 1)) (C.u v) =
      ∑ i ∈ Finset.range fp.k, dihV 0 (fp.p i) (fp.p (i + fp.k - 1)) (fp.p (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm, C.dihV_split hv fp i]
  linarith

/-! ## Section 3: Vertex Angle Sum = `2π` & Euler Degree Bound `∑ k ≤ 6|V| - 12` -/

noncomputable def cornerAngle (C : CapConfig) (FP : ∀ v ∈ C.V, C.FacePoly v) (v p : V3) : ℝ :=
  if hv : v ∈ C.V then
    if hp : p ∈ C.faceVerts v then
      let fp := FP v hv
      let idx := Classical.choose (fp.hsurj p hp)
      dihV 0 (fp.p idx) (fp.p (idx + fp.k - 1)) (fp.p (idx + 1))
    else 0
  else 0

/-- At each polytope vertex `p ∈ C.verts`, the face corner angles of all incident faces
`v ∈ C.active p` sum to `2π`. -/
lemma vertex_angle_sum_two_pi (C : CapConfig)
    (FP : ∀ v ∈ C.V, C.FacePoly v) {p : V3} (hp : p ∈ C.verts) :
    ∑ v ∈ C.active p, C.cornerAngle FP v p = 2 * Real.pi := by
  let W : V3 → Set V3 := fun v =>
    {y : V3 | ∀ w ∈ C.active p, w ≠ v → dotV (C.a w) y < dotV (C.a v) y}
  have hW_open : ∀ v, IsOpen (W v) := fun v => by
    have heq : W v = ⋂ w ∈ (C.active p).erase v, {y : V3 | dotV (C.a w) y < dotV (C.a v) y} := by
      ext y; simp only [W, Set.mem_iInter, Finset.mem_erase, Set.mem_setOf_eq]
      exact ⟨fun h w ⟨hne, hw⟩ => h w hw hne, fun h w hw hne => h w ⟨hne, hw⟩⟩
    rw [heq]
    exact isOpen_biInter_finset fun w _ =>
      isOpen_lt (dotV_continuous_right (C.a w)) (dotV_continuous_right (C.a v))
  have hdisj : Set.PairwiseDisjoint (C.active p : Set V3) (fun v => Metric.ball 0 1 ∩ W v) := by
    intro v hv w hw hvw
    rw [Function.onFun, Set.disjoint_left]
    intro y hyv hyw
    have h1 := hyv.2 w hw hvw.symm
    have h2 := hyw.2 v hv hvw
    linarith
  have hmeas : ∀ v ∈ C.active p, MeasurableSet (Metric.ball (0 : V3) 1 ∩ W v) := fun v _ =>
    Metric.isOpen_ball.measurableSet.inter (hW_open v).measurableSet
  let B : Set V3 := ⋃ v ∈ C.active p, ⋃ w ∈ (C.active p).erase v,
    {y : V3 | dotV (C.a v - C.a w) y = 0}
  have hB_null : volume B = 0 := by
    refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun v hv => ?_
    refine measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun w hw => ?_
    have hvV : v ∈ C.V := (Finset.mem_filter.mp hv).1
    have hwV : w ∈ C.V := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).1
    exact volume_dotV_eq_zero (sub_ne_zero.mpr (C.a_ne_a hvV hwV (Finset.ne_of_mem_erase hw).symm))
  have hcover : Metric.ball (0 : V3) 1 \ B ⊆ ⋃ v ∈ C.active p, (Metric.ball 0 1 ∩ W v) := by
    intro y ⟨hyB, hynot⟩
    have hne : (C.active p).Nonempty := Finset.card_pos.mp (by have := C.active_card_ge_three hp; omega)
    obtain ⟨v, hvA, hvmax⟩ := Finset.exists_max_image (C.active p) (fun u => dotV (C.a u) y) hne
    refine Set.mem_biUnion hvA ⟨hyB, fun w hw hne' => ?_⟩
    have hle := hvmax w hw
    refine lt_of_le_of_ne hle fun heq => hynot ?_
    refine Set.mem_biUnion hvA (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne', hw⟩) ?_)
    simp only [Set.mem_setOf_eq, dotV_sub_left, heq, sub_self]
  have hunion_vol : volume (⋃ v ∈ C.active p, (Metric.ball (0 : V3) 1 ∩ W v)) =
      volume (Metric.ball (0 : V3) 1) := by
    refine le_antisymm ?_ ?_
    · exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
    · calc volume (Metric.ball (0 : V3) 1)
          = volume (Metric.ball (0 : V3) 1 \ B) := (measure_sdiff_null hB_null).symm
        _ ≤ volume (⋃ v ∈ C.active p, (Metric.ball (0 : V3) 1 ∩ W v)) := measure_mono hcover
  have hfin : ∀ v ∈ C.active p, volume (Metric.ball (0 : V3) 1 ∩ W v) ≠ ⊤ := fun v _ =>
    ne_top_of_le_ne_top (measure_ball_lt_top.ne) (measure_mono Set.inter_subset_left)
  have hsum_vol : ∑ v ∈ C.active p, volume.real (Metric.ball (0 : V3) 1 ∩ W v) = 4 * Real.pi / 3 := by
    rw [← MeasureTheory.measureReal_biUnion_finset hdisj hmeas hfin, Measure.real_def,
      hunion_vol, ← Measure.real_def, volume_unit_ball_real]
  have hterm : ∀ v ∈ C.active p,
      volume.real (Metric.ball (0 : V3) 1 ∩ W v) = C.cornerAngle FP v p * 2 / 3 := by
    intro v hvA
    have hv : v ∈ C.V := (Finset.mem_filter.mp hvA).1
    have hpF : p ∈ C.faceVerts v := by
      rw [C.faceVerts_eq_verts_inter_face v hv]
      exact ⟨hp, hp.1, (Finset.mem_filter.mp hvA).2⟩
    simp only [cornerAngle, dif_pos hv, dif_pos hpF]
    set fp := FP v hv
    set idx := Classical.choose (fp.hsurj p hpF)
    have hidx_eq : fp.p idx = p := (Classical.choose_spec (fp.hsurj p hpF)).2
    have hW_eq : W v = affGt ({0, fp.p idx} : Set V3) {fp.p (idx + fp.k - 1), fp.p (idx + 1)} := by
      simpa only [W, hidx_eq] using fp.hwedge_eq idx
    rw [Measure.real_def, hW_eq, volume_ball_affGt_simple (r := 1) zero_le_one (fp.hnotcop_full idx)]
    have hnn : 0 ≤ dihV 0 (fp.p idx) (fp.p (idx + fp.k - 1)) (fp.p (idx + 1)) * 2 * 1 ^ 3 / 3 := by
      have : 0 ≤ dihV 0 (fp.p idx) (fp.p (idx + fp.k - 1)) (fp.p (idx + 1)) := Real.arccos_nonneg _
      positivity
    rw [ENNReal.toReal_ofReal hnn]; ring
  have hsum2 : (∑ v ∈ C.active p, C.cornerAngle FP v p) * 2 / 3 = 4 * Real.pi / 3 := by
    rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_congr rfl hterm, hsum_vol]
  linarith

/-! ## Section 4: Per-Face Area Lower Bound via `sol_triangle_ge_symm` + `jensen_rspa_le` -/

lemma sol_openCone_ge_rspa (C : CapConfig) {v : V3} (hv : v ∈ C.V) (fp : C.FacePoly v) :
    max 0 (regularSphericalPolygonAreaP22 (Real.cos (C.theta v)) fp.k) ≤ sol 0 (C.openCone v) := by
  have hsol_nn : 0 ≤ sol 0 (C.openCone v) := by
    rw [sol_zero_of_isOpen_cone (C.isOpen_openCone v) (fun y hy t ht => C.smul_mem_openCone hy ht)]
    exact mul_nonneg (by norm_num) MeasureTheory.measureReal_nonneg
  refine max_le hsol_nn ?_
  rw [C.sol_openCone_eq_sum_tri fp]
  let β : ℕ → ℝ := fun i => dihV 0 (C.u v) (fp.p i) (fp.p (i + 1))
  have htri_bound : ∀ i < fp.k,
      β i ∈ Set.Icc 0 Real.pi ∧
      β i - 2 * Real.arcsin (Real.cos (C.theta v) * Real.sin (β i / 2)) ≤
        sol 0 (affGt ({0} : Set V3) {C.u v, fp.p i, fp.p (i + 1)}) := by
    intro i _
    obtain ⟨w, hwV, hne, hwp1, hwp2⟩ := fp.hsupp i
    set d := C.a v - C.a w
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr (C.a_ne_a hv hwV hne.symm)
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    set n := ‖d‖⁻¹ • d
    have hn_norm : ‖n‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
    have hp1n : dotV n (fp.p i) = 0 := by
      simp only [n, d, dotV_smul_left, dotV_sub_left, (fp.hmem i).1.2, hwp1, sub_self, mul_zero]
    have hp2n : dotV n (fp.p (i + 1)) = 0 := by
      simp only [n, d, dotV_smul_left, dotV_sub_left, (fp.hmem (i + 1)).1.2, hwp2, sub_self, mul_zero]
    have hp1u : 0 < dotV (C.u v) (fp.p i) := by
      have h := (fp.hmem i).1.2
      rw [C.dotV_a_eq, ← div_eq_inv_mul, div_eq_one_iff_eq (C.cos_pos hv).ne'] at h
      rw [h]; exact C.cos_pos hv
    have hp2u : 0 < dotV (C.u v) (fp.p (i + 1)) := by
      have h := (fp.hmem (i + 1)).1.2
      rw [C.dotV_a_eq, ← div_eq_inv_mul, div_eq_one_iff_eq (C.cos_pos hv).ne'] at h
      rw [h]; exact C.cos_pos hv
    -- Show `0 < dotV n (C.u v) < 1` and `Real.sin (C.theta v) ≤ dotV n (C.u v)`.
    have hnu_pos : 0 < dotV n (C.u v) := by
      have hcu : C.u v = (Real.cos (C.theta v))⁻¹ • C.center v := by
        simp only [center, smul_smul, inv_mul_cancel₀ (C.cos_pos hv).ne', one_smul]
      rw [hcu, dotV_smul_right, dotV_smul_left, dotV_sub_left, (C.center_mem_face hv).2]
      exact mul_pos (inv_pos.mpr (C.cos_pos hv))
        (mul_pos (inv_pos.mpr hd_pos) (sub_pos.mpr (C.center_strict hv hwV hne.symm)))
    have hnu_le : dotV n (C.u v) ≤ 1 := by
      have h := abs_real_inner_le_norm n (C.u v)
      rw [inner_eq_dotV, hn_norm, C.norm_u hv, mul_one] at h; exact (abs_le.mp h).2
    have hnu_lt : dotV n (C.u v) < 1 := by
      refine lt_of_le_of_ne hnu_le fun heq1 => ?_
      have hsub0 : dotV (n - C.u v) (n - C.u v) = 0 := by
        rw [dotV_sub_left, dotV_sub_right, dotV_sub_right,
          dotV_self_eq_norm_sq, hn_norm, C.dotV_u_self hv, dotV_comm (C.u v) n, heq1]; norm_num
      have hneq : n = C.u v :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (dotV_self_eq_norm_sq _ ▸ hsub0)))
      rw [hneq] at hp1n; linarith
    have hs_ge : Real.sin (C.theta v) ≤ dotV n (C.u v) := by
      by_contra hlt; push Not at hlt
      set s := dotV n (C.u v)
      have hc2_pos : 0 < 1 - s ^ 2 := by nlinarith
      set c := Real.sqrt (1 - s ^ 2)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr hc2_pos
      set m := c⁻¹ • (C.u v - s • n)
      have hnn_dot : dotV n n = 1 := by rw [dotV_self_eq_norm_sq, hn_norm]; norm_num
      have hdm : dotV (C.u v - s • n) (C.u v - s • n) = 1 - s ^ 2 := by
        have hs_eq : dotV n (C.u v) = s := rfl
        simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
          C.dotV_u_self hv, hnn_dot, dotV_comm (C.u v) n, hs_eq]; ring
      have hm_norm : ‖m‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [← dotV_self_eq_norm_sq]
        simp only [m, dotV_smul_left, dotV_smul_right, hdm]
        have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hc2_pos.le
        field_simp [hc_pos.ne']; linarith
      have hmn : dotV n m = 0 := by
        simp only [m, dotV_smul_right, dotV_sub_right, dotV_self_eq_norm_sq, hn_norm]; ring
      have hmu : dotV (C.u v) m = c := by
        simp only [m, dotV_smul_right, dotV_sub_right, C.dotV_u_self hv, dotV_comm (C.u v) n]
        have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hc2_pos.le
        have : 1 - s * s = c * c := by linarith
        rw [this]; field_simp [hc_pos.ne']
      have hcos_lt_c : Real.cos (C.theta v) < c := by
        have hsq : Real.cos (C.theta v) ^ 2 < c ^ 2 := by
          rw [Real.sq_sqrt hc2_pos.le]
          have h1 := Real.sin_sq_add_cos_sq (C.theta v)
          nlinarith [C.sin_pos hv]
        nlinarith [C.cos_pos hv]
      have hdom := C.cap_strict_dom hv hwV hne.symm hm_norm (by rw [hmu]; exact hcos_lt_c)
      have hdm0 : dotV d m = 0 := by
        have : dotV n m = ‖d‖⁻¹ * dotV d m := dotV_smul_left _ _ _
        rw [hmn] at this
        exact (mul_eq_zero.mp this.symm).resolve_left (inv_pos.mpr hd_pos).ne'
      rw [dotV_sub_left] at hdm0
      linarith [hdom.1, hdom.2]
    have hres := sol_triangle_ge_symm (C.norm_u hv) hn_norm (C.htpos v hv).1 (C.htpos v hv).2
      hs_ge hnu_lt hp1n hp2n hp1u hp2u (fp.hdet i)
    exact ⟨⟨hres.1.le, hres.2.1.le⟩, hres.2.2⟩
  have hcos_lt : Real.cos (C.theta v) < 1 := by
    calc Real.cos (C.theta v) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨(C.htpos v hv).1.le, by linarith [(C.htpos v hv).2, Real.pi_pos]⟩ (C.htpos v hv).1
      _ = 1 := Real.cos_zero
  calc regularSphericalPolygonAreaP22 (Real.cos (C.theta v)) fp.k
      ≤ ∑ i ∈ Finset.range fp.k, (β i - 2 * Real.arcsin (Real.cos (C.theta v) * Real.sin (β i / 2))) :=
        jensen_rspa_le (C.cos_pos hv) hcos_lt (by have := fp.hk; omega) β
          (fun i hi => (htri_bound i hi).1) fp.hangle_sum
    _ ≤ ∑ i ∈ Finset.range fp.k, sol 0 (affGt ({0} : Set V3) {C.u v, fp.p i, fp.p (i + 1)}) :=
        Finset.sum_le_sum fun i hi => (htri_bound i (Finset.mem_range.mp hi)).2

/-! ## Section 5: Main Spherical Voronoi Counting Theorem -/

theorem exists_spherical_voronoi_counts (C : CapConfig) :
    ∃ k : V3 → ℕ,
      (∀ v ∈ C.V, 3 ≤ k v) ∧
      (∑ v ∈ C.V, k v) ≤ 6 * C.V.card - 12 ∧
      (∑ v ∈ C.V, max 0 (regularSphericalPolygonAreaP22 (Real.cos (C.theta v)) (k v))) ≤
        4 * Real.pi := by
  let FP : ∀ v ∈ C.V, C.FacePoly v := fun v hv => Classical.choice (C.exists_facePoly v hv)
  let k : V3 → ℕ := fun v => if hv : v ∈ C.V then (FP v hv).k else 3
  refine ⟨k, ?_, ?_, ?_⟩
  · intro v hv; simp only [k, dif_pos hv]; exact (FP v hv).hk
  · -- Euler degree bound `∑_{v ∈ V} k v ≤ 6|V| - 12`!
    let Wfin : Finset V3 := C.verts_finite.toFinset
    have hface_bij : ∀ v (hv : v ∈ C.V),
        (∑ i ∈ Finset.range (FP v hv).k,
          dihV 0 ((FP v hv).p i) ((FP v hv).p (i + (FP v hv).k - 1)) ((FP v hv).p (i + 1))) =
        ∑ p ∈ Wfin.filter (fun p => v ∈ C.active p), C.cornerAngle FP v p := by
      intro v hv
      set fp := FP v hv
      refine Finset.sum_bij (fun i _ => fp.p i) ?_ ?_ ?_ ?_
      · intro i _
        have hmem := fp.hmem i
        rw [C.faceVerts_eq_verts_inter_face v hv] at hmem
        exact Finset.mem_filter.mpr ⟨C.verts_finite.mem_toFinset.mpr hmem.1,
          Finset.mem_filter.mpr ⟨hv, hmem.2.2⟩⟩
      · intro i hi j hj heq
        exact fp.hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq
      · intro p hpF
        have hpV : p ∈ C.verts := C.verts_finite.mem_toFinset.mp (Finset.mem_filter.mp hpF).1
        have hpA : dotV (C.a v) p = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpF).2).2
        have hpfv : p ∈ C.faceVerts v := by
          rw [C.faceVerts_eq_verts_inter_face v hv]; exact ⟨hpV, hpV.1, hpA⟩
        obtain ⟨i, hi, rfl⟩ := fp.hsurj p hpfv
        exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
      · intro i hi
        have hmem := fp.hmem i
        simp only [cornerAngle, dif_pos hv, dif_pos hmem]
        set idx := Classical.choose (fp.hsurj (fp.p i) hmem)
        have hspec := Classical.choose_spec (fp.hsurj (fp.p i) hmem)
        have hid_eq : idx = i := fp.hinj idx hspec.1 i (Finset.mem_range.mp hi) hspec.2
        rw [hid_eq]
    have hface_card : ∀ v (hv : v ∈ C.V),
        k v = (Wfin.filter (fun p => v ∈ C.active p)).card := by
      intro v hv
      simp only [k, dif_pos hv]
      set fp := FP v hv
      have h1 : fp.k = (Finset.range fp.k).card := (Finset.card_range fp.k).symm
      rw [h1]
      refine Finset.card_bij (fun i _ => fp.p i) ?_ ?_ ?_
      · intro i _
        have hmem := fp.hmem i
        rw [C.faceVerts_eq_verts_inter_face v hv] at hmem
        exact Finset.mem_filter.mpr ⟨C.verts_finite.mem_toFinset.mpr hmem.1,
          Finset.mem_filter.mpr ⟨hv, hmem.2.2⟩⟩
      · intro i hi j hj heq
        exact fp.hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq
      · intro p hpF
        have hpV : p ∈ C.verts := C.verts_finite.mem_toFinset.mp (Finset.mem_filter.mp hpF).1
        have hpA : dotV (C.a v) p = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpF).2).2
        have hpfv : p ∈ C.faceVerts v := by
          rw [C.faceVerts_eq_verts_inter_face v hv]; exact ⟨hpV, hpV.1, hpA⟩
        obtain ⟨i, hi, rfl⟩ := fp.hsurj p hpfv
        exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have hact_sub : ∀ p : V3, C.active p ⊆ C.V := fun p => Finset.filter_subset _ _
    have hinc_eq : ∑ v ∈ C.V, k v = ∑ p ∈ Wfin, (C.active p).card := by
      calc ∑ v ∈ C.V, k v
          = ∑ v ∈ C.V, ∑ p ∈ Wfin, (if v ∈ C.active p then 1 else 0) :=
            Finset.sum_congr rfl fun v hv => by rw [hface_card v hv, Finset.card_filter]
        _ = ∑ p ∈ Wfin, ∑ v ∈ C.V, (if v ∈ C.active p then 1 else 0) := Finset.sum_comm
        _ = ∑ p ∈ Wfin, (C.active p).card := Finset.sum_congr rfl fun p _ => by
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (hact_sub p)]
    have h3W : 3 * Wfin.card ≤ ∑ v ∈ C.V, k v := by
      rw [hinc_eq]
      calc 3 * Wfin.card = ∑ _p ∈ Wfin, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ Wfin, (C.active p).card := Finset.sum_le_sum fun p hp =>
            C.active_card_ge_three (C.verts_finite.mem_toFinset.mp hp)
    have hang_double : (∑ v ∈ C.V, ∑ p ∈ Wfin.filter (fun p => v ∈ C.active p), C.cornerAngle FP v p) =
        2 * Real.pi * (Wfin.card : ℝ) := by
      have h1 : ∀ v ∈ C.V, ∑ p ∈ Wfin.filter (fun p => v ∈ C.active p), C.cornerAngle FP v p =
          ∑ p ∈ Wfin, (if v ∈ C.active p then C.cornerAngle FP v p else 0) := fun v _ => by
        rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ p ∈ Wfin,
          (∑ v ∈ C.V, if v ∈ C.active p then C.cornerAngle FP v p else 0) = 2 * Real.pi := by
        intro p hpW
        have hpV : p ∈ C.verts := C.verts_finite.mem_toFinset.mp hpW
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hact_sub p)]
        exact C.vertex_angle_sum_two_pi FP hpV
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]; ring
    have h4pi : (4 * Real.pi : ℝ) =
        2 * Real.pi * (Wfin.card : ℝ) - Real.pi * ((∑ v ∈ C.V, k v : ℕ) : ℝ) +
          2 * Real.pi * (C.V.card : ℝ) := by
      have hgir : ∑ v ∈ C.V, sol 0 (C.openCone v) =
          ∑ v ∈ C.V, ((∑ p ∈ Wfin.filter (fun p => v ∈ C.active p), C.cornerAngle FP v p) -
            ((k v : ℝ) - 2) * Real.pi) :=
        Finset.sum_congr rfl fun v hv => by
          rw [C.sol_openCone_eq_girard hv (FP v hv), hface_bij v hv]
          simp only [k, dif_pos hv]
      rw [C.sum_sol_openCone_eq_four_pi] at hgir
      rw [Finset.sum_sub_distrib, hang_double] at hgir
      have hsumk : ∑ v ∈ C.V, ((k v : ℝ) - 2) * Real.pi =
          Real.pi * ((∑ v ∈ C.V, k v : ℕ) : ℝ) - 2 * Real.pi * (C.V.card : ℝ) := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
          nsmul_eq_mul, Nat.cast_sum]
        ring
      linarith
    have hreal_euler : 2 * (Wfin.card : ℝ) + 2 * (C.V.card : ℝ) - ((∑ v ∈ C.V, k v : ℕ) : ℝ) = 4 := by
      have hmul : Real.pi * (2 * (Wfin.card : ℝ) + 2 * (C.V.card : ℝ) - ((∑ v ∈ C.V, k v : ℕ) : ℝ)) =
          Real.pi * 4 := by linarith
      exact mul_left_cancel₀ Real.pi_ne_zero hmul
    have hnat_euler : 2 * Wfin.card + 2 * C.V.card = (∑ v ∈ C.V, k v) + 4 := by
      have h : ((2 * Wfin.card + 2 * C.V.card : ℕ) : ℝ) = (((∑ v ∈ C.V, k v) + 4 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat]
        linarith
      exact Nat.cast_injective h
    have hV13 := C.hcard
    omega
  · -- Area bound `∑_{v ∈ V} max 0 (rspa (cos (theta v)) (k v)) ≤ 4π`!
    calc ∑ v ∈ C.V, max 0 (regularSphericalPolygonAreaP22 (Real.cos (C.theta v)) (k v))
        ≤ ∑ v ∈ C.V, sol 0 (C.openCone v) := Finset.sum_le_sum fun v hv => by
          simp only [k, dif_pos hv]; exact C.sol_openCone_ge_rspa hv (FP v hv)
      _ = 4 * Real.pi := C.sum_sol_openCone_eq_four_pi

end CapConfig
end Kepler.Text.CountSpheres
