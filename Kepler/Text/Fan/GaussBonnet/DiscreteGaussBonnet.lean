/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Local triangulation, Girard's formula (`sol_faceCone_eq_girard`),
`SUM_SOL = 4*pi`, node angle sum `2*pi`, Frankel connectivity (`C = 1`),
and Discrete Gauss-Bonnet (`planar_hypermapOfFan`, `fullySurrounded_gauss_bonnet_suite`).
-/
module

public import Kepler.Text.Fan.GaussBonnet.FaceBijectionB
public import Kepler.Geom.SolidAngle
public import Kepler.Geom.Volume
public import Kepler.Geom.LuneVolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan MeasureTheory Set Classical
open scoped Topology BigOperators

/-! ## Section 5: Local Triangulation & Girard's Formula (`sol_faceCone_eq_girard`) -/

/-- Any hyperplane `n^⊥` (`n ≠ 0`) in `V3` has Lebesgue measure `0`. -/
theorem volume_dotV_eq_zero {n : V3} (hn : n ≠ 0) :
    volume {y : V3 | dotV n y = 0} = 0 := by
  let L : V3 →ₗ[ℝ] ℝ :=
    { toFun := fun y => dotV n y
      map_add' := fun x y => dotV_add_right n x y
      map_smul' := fun c x => by simpa using dotV_smul_right n c x }
  have hker : {y : V3 | dotV n y = 0} = (LinearMap.ker L : Set V3) := rfl
  rw [hker]
  apply Measure.addHaar_submodule volume (LinearMap.ker L)
  intro htop
  have hmem : n ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
  exact (dotV_self_pos hn).ne' hmem

/-- Every open cone `C` (open + closed under `c > 0` scaling) satisfies `sol 0 C = 3 * volume.real (C ∩ ball 0 1)`. -/
theorem sol_zero_of_isOpen_cone {C : Set V3} (hopen : IsOpen C)
    (hcone : ∀ y ∈ C, ∀ t : ℝ, 0 < t → t • y ∈ C) :
    sol 0 C = 3 * volume.real (C ∩ Metric.ball 0 1) := by
  have hm : MeasurableSet (C ∩ Metric.ball 0 1) :=
    hopen.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hrad : radialNorm 1 0 (C ∩ Metric.ball 0 1) := by
    refine ⟨Set.inter_subset_right, fun u hu t ht htn => ?_⟩
    simp only [zero_add] at hu ⊢
    refine ⟨hcone u hu.1 t ht, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact htn
  have hspec := sol_spec (x := 0) (C := C) (r := 1) zero_lt_one hm hrad
  simpa using hspec

/-- If `dotV (crossV v1 v2) v3 ≠ 0`, then `{0, v1, v2, v3}` is not `Coplanar`. -/
theorem not_coplanar_of_triple_ne_zero {v1 v2 v3 : V3} (h : dotV (crossV v1 v2) v3 ≠ 0) :
    ¬ Coplanar ({0, v1, v2, v3} : Set V3) := by
  rintro ⟨a, b, c, hsub⟩
  have h0 : (0 : V3) ∈ affineSpan ℝ ({a, b, c} : Set V3) := hsub (by simp)
  have h1 : v1 ∈ affineSpan ℝ ({a, b, c} : Set V3) := hsub (by simp)
  have h2 : v2 ∈ affineSpan ℝ ({a, b, c} : Set V3) := hsub (by simp)
  have h3 : v3 ∈ affineSpan ℝ ({a, b, c} : Set V3) := hsub (by simp)
  have hle : vectorSpan ℝ ({a, b, c} : Set V3) ≤ Submodule.span ℝ ({b - a, c - a} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert a _)]
    refine Submodule.span_le.mpr ?_
    rintro y ⟨w, rfl | rfl | rfl, rfl⟩
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have hmem_span : ∀ x ∈ affineSpan ℝ ({a, b, c} : Set V3),
      x ∈ Submodule.span ℝ ({b - a, c - a} : Set V3) := fun x hx =>
    hle (by simpa using vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hx h0)
  have hspan_pair : ∀ x ∈ Submodule.span ℝ ({b - a, c - a} : Set V3),
      ∃ r s : ℝ, x = r • (b - a) + s • (c - a) := by
    intro x hx
    obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp hx
    exact ⟨r, s, hrs.symm⟩
  obtain ⟨r1, s1, h1'⟩ := hspan_pair v1 (hmem_span v1 h1)
  obtain ⟨r2, s2, h2'⟩ := hspan_pair v2 (hmem_span v2 h2)
  obtain ⟨r3, s3, h3'⟩ := hspan_pair v3 (hmem_span v3 h3)
  apply h
  rw [h1', h2', h3']
  set u := b - a; set w := c - a
  simp only [crossV_add_left, crossV_add_right, crossV_smul_left, crossV_smul_right,
    crossV_self, smul_zero, add_zero, zero_add, dotV_add_left, dotV_add_right,
    dotV_smul_left, dotV_smul_right, crossV_dot_self_left, crossV_dot_self_right,
    crossV_anticomm w u, dotV_neg_left]
  ring

/-- Explicit characterization of `affGt {0} {v1, v2, v3}` when `dotV (crossV v1 v2) v3 > 0`:
it is the intersection of the 3 open half-spaces `{y | (v2 × v3)·y > 0 ∧ (v3 × v1)·y > 0 ∧ (v1 × v2)·y > 0}`! -/
theorem mem_affGt_zero_triple_iff {v1 v2 v3 y : V3} (hdet : 0 < dotV (crossV v1 v2) v3) :
    y ∈ affGt ({0} : Set V3) {v1, v2, v3} ↔
      0 < dotV (crossV v2 v3) y ∧ 0 < dotV (crossV v3 v1) y ∧ 0 < dotV (crossV v1 v2) y := by
  have h10 : v1 ≠ 0 := fun h => hdet.ne' (by
    rw [h, show crossV 0 v2 = 0 by ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2],
      dotV_zero_left])
  have h20 : v2 ≠ 0 := fun h => hdet.ne' (by
    rw [h, show crossV v1 0 = 0 by ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2],
      dotV_zero_left])
  have h30 : v3 ≠ 0 := fun h => hdet.ne' (by rw [h, dotV_zero_right])
  have h12 : v1 ≠ v2 := fun h => hdet.ne' (by rw [h, crossV_self, dotV_zero_left])
  have h13 : v1 ≠ v3 := fun h => hdet.ne' (by rw [h, crossV_dot_cycle, crossV_dot_self_right])
  have h23 : v2 ≠ v3 := fun h => hdet.ne' (by rw [h, crossV_dot_self_right])
  have hfin : ({0} ∪ {v1, v2, v3} : Set V3).Finite :=
    (Set.finite_singleton 0).union (((Set.finite_singleton v3).insert v2).insert v1)
  have hfs_eq : ∀ h' : ({0} ∪ {v1, v2, v3} : Set V3).Finite,
      h'.toFinset = ({0, v1, v2, v3} : Finset V3) := by
    intro h'; ext z; simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_insert_iff, Finset.mem_insert, Finset.mem_singleton]
  have hsum_v : ∀ (f : V3 → ℝ) (h' : ({0} ∪ {v1, v2, v3} : Set V3).Finite),
      ∑ z ∈ h'.toFinset, f z • z = f v1 • v1 + f v2 • v2 + f v3 • v3 := by
    intro f h'
    rw [hfs_eq h',
      Finset.sum_insert (by simp [h10.symm, h20.symm, h30.symm]),
      Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton, smul_zero, zero_add, add_assoc]
  have hsum_s : ∀ (f : V3 → ℝ) (h' : ({0} ∪ {v1, v2, v3} : Set V3).Finite),
      ∑ z ∈ h'.toFinset, f z = f 0 + f v1 + f v2 + f v3 := by
    intro f h'
    rw [hfs_eq h',
      Finset.sum_insert (by simp [h10.symm, h20.symm, h30.symm]),
      Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    ring
  constructor
  · rintro ⟨f, h', hyeq, hpos, _⟩
    rw [hsum_v f h'] at hyeq
    have hf1 : 0 < f v1 := hpos v1 (by simp)
    have hf2 : 0 < f v2 := hpos v2 (by simp)
    have hf3 : 0 < f v3 := hpos v3 (by simp)
    have hd1 : dotV (crossV v2 v3) y = f v1 * dotV (crossV v1 v2) v3 := by
      rw [hyeq, dotV_add_right, dotV_add_right, dotV_smul_right, dotV_smul_right, dotV_smul_right,
        crossV_dot_self_left, crossV_dot_self_right, crossV_dot_cycle v2 v3 v1,
        crossV_dot_cycle v3 v1 v2]; ring
    have hd2 : dotV (crossV v3 v1) y = f v2 * dotV (crossV v1 v2) v3 := by
      rw [hyeq, dotV_add_right, dotV_add_right, dotV_smul_right, dotV_smul_right, dotV_smul_right,
        crossV_dot_self_left, crossV_dot_self_right, crossV_dot_cycle v3 v1 v2]; ring
    have hd3 : dotV (crossV v1 v2) y = f v3 * dotV (crossV v1 v2) v3 := by
      rw [hyeq, dotV_add_right, dotV_add_right, dotV_smul_right, dotV_smul_right, dotV_smul_right,
        crossV_dot_self_left, crossV_dot_self_right]; ring
    exact ⟨hd1.symm ▸ mul_pos hf1 hdet, hd2.symm ▸ mul_pos hf2 hdet, hd3.symm ▸ mul_pos hf3 hdet⟩
  · rintro ⟨h1, h2, h3⟩
    set D := dotV (crossV v1 v2) v3
    set a := dotV (crossV v2 v3) y / D
    set b := dotV (crossV v3 v1) y / D
    set c := dotV (crossV v1 v2) y / D
    have hy_eq : y = a • v1 + b • v2 + c • v3 := by
      have hcr := cramer_3d v1 v2 v3 y
      have hinv := congrArg (D⁻¹ • ·) hcr
      rw [smul_smul, inv_mul_cancel₀ hdet.ne', one_smul] at hinv
      rw [hinv, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      simp only [a, b, c, D, div_eq_inv_mul]
    let f : V3 → ℝ := fun z => if z = v1 then a else if z = v2 then b else if z = v3 then c else 1 - a - b - c
    refine ⟨f, hfin, ?_, ?_, ?_⟩
    · rw [hsum_v f hfin]
      simp only [f, ite_true, if_neg h12.symm, if_neg h13.symm, if_neg h23.symm]
      exact hy_eq
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · simp only [f, ite_true]; exact div_pos h1 hdet
      · simp only [f, if_neg h12.symm, ite_true]; exact div_pos h2 hdet
      · simp only [f, if_neg h13.symm, if_neg h23.symm, ite_true]; exact div_pos h3 hdet
    · rw [hsum_s f hfin]
      simp only [f, if_neg h10.symm, if_neg h20.symm, if_neg h30.symm, ite_true,
        if_neg h12.symm, if_neg h13.symm, if_neg h23.symm]
      ring

theorem isOpen_affGt_zero_triple {v1 v2 v3 : V3} (hdet : 0 < dotV (crossV v1 v2) v3) :
    IsOpen (affGt ({0} : Set V3) {v1, v2, v3}) := by
  have heq : affGt ({0} : Set V3) {v1, v2, v3} =
      halfSpace (v2, v3) ∩ halfSpace (v3, v1) ∩ halfSpace (v1, v2) := by
    ext y; rw [mem_affGt_zero_triple_iff hdet]; simp [halfSpace, and_assoc]
  rw [heq]
  exact ((isOpen_halfSpace _).inter (isOpen_halfSpace _)).inter (isOpen_halfSpace _)

/-- Solid angle of an open solid triangle `affGt {0} {v1, v2, v3}` equals Girard's formula
`dihV 0 v1 v2 v3 + dihV 0 v2 v3 v1 + dihV 0 v3 v1 v2 - π`! -/
theorem sol_affGt_zero_triple {v1 v2 v3 : V3} (hdet : 0 < dotV (crossV v1 v2) v3) :
    sol 0 (affGt ({0} : Set V3) {v1, v2, v3}) =
      dihV 0 v1 v2 v3 + dihV 0 v2 v3 v1 + dihV 0 v3 v1 v2 - Real.pi := by
  have hopen := isOpen_affGt_zero_triple hdet
  have hcone : ∀ y ∈ affGt ({0} : Set V3) {v1, v2, v3}, ∀ t : ℝ, 0 < t →
      t • y ∈ affGt ({0} : Set V3) {v1, v2, v3} := by
    intro y hy t ht
    rw [mem_affGt_zero_triple_iff hdet] at hy ⊢
    simp only [dotV_smul_right]
    exact ⟨mul_pos ht hy.1, mul_pos ht hy.2.1, mul_pos ht hy.2.2⟩
  rw [sol_zero_of_isOpen_cone hopen hcone, Measure.real_def, Set.inter_comm]
  have hvol := volume_solid_triangle (v0 := 0) (v1 := v1) (v2 := v2) (v3 := v3) (r := 1)
    zero_lt_one (not_coplanar_of_triple_ne_zero hdet.ne')
  rw [hvol]
  -- Non-negativity of Girard excess follows from `volume ≥ 0`! Wait: check `0 ≤ (dih1 + dih2 + dih3 - π) / 3`!
  -- Actually `ENNReal.toReal (ENNReal.ofReal x) = x` when `0 ≤ x`!
  -- How do we know `0 ≤ dih1 + dih2 + dih3 - π`? Because `affGt` is nonempty open, so `volume > 0`,
  -- wait: `ENNReal.ofReal x = volume ... > 0` implies `0 < x`!
  have hne : (Metric.ball (0 : V3) 1 ∩ affGt ({0} : Set V3) {v1, v2, v3}).Nonempty := by
    set u := v1 + v2 + v3
    have hu_in : u ∈ affGt ({0} : Set V3) {v1, v2, v3} := by
      rw [mem_affGt_zero_triple_iff hdet]
      refine ⟨?_, ?_, ?_⟩
      · simp only [u, dotV_add_right, crossV_dot_self_left, crossV_dot_self_right, add_zero,
          crossV_dot_cycle v2 v3 v1, crossV_dot_cycle v3 v1 v2]; exact hdet
      · simp only [u, dotV_add_right, crossV_dot_self_left, crossV_dot_self_right, add_zero, zero_add,
          crossV_dot_cycle v3 v1 v2]; exact hdet
      · simp only [u, dotV_add_right, crossV_dot_self_left, crossV_dot_self_right, zero_add]; exact hdet
    have hu0 : u ≠ 0 := by
      intro h0
      have := ((mem_affGt_zero_triple_iff hdet).mp hu_in).1
      rw [h0, dotV_zero_right] at this; exact lt_irrefl 0 this
    set r := (2 * ‖u‖)⁻¹
    have hr : 0 < r := inv_pos.mpr (mul_pos two_pos (norm_pos_iff.mpr hu0))
    refine ⟨r • u, ?_, hcone u hu_in r hr⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have : r * ‖u‖ = 1 / 2 := by simp only [r]; field_simp
    linarith
  have hvol_pos : 0 < volume (Metric.ball (0 : V3) 1 ∩ affGt ({0} : Set V3) {v1, v2, v3}) :=
    (Metric.isOpen_ball.inter hopen).measure_pos volume hne
  rw [hvol] at hvol_pos
  have hexcess_pos : 0 < (dihV 0 v1 v2 v3 + dihV 0 v2 v3 v1 + dihV 0 v3 v1 v2 - Real.pi) * 1 ^ 3 / 3 :=
    ENNReal.ofReal_pos.mp hvol_pos
  rw [ENNReal.toReal_ofReal hexcess_pos.le]
  ring

/-- Cyclic enumeration of a finite orbit of `f : Equiv.Perm α` with `PermutesOn f D`. -/
theorem exists_orbit_enum {α : Type*} [DecidableEq α] {D : Finset α} {f : Equiv.Perm α}
    (hf : PermutesOn f D) {d0 : α} :
    let k := (orbitMap f d0).ncard
    0 < k ∧ (f ^ k) d0 = d0 ∧
    (∀ i < k, ∀ j < k, (f ^ i) d0 = (f ^ j) d0 → i = j) ∧
    orbitMap f d0 = (fun i : ℕ => (f ^ i) d0) '' (Set.Iio k) := by
  have hfin : (orbitMap f d0).Finite := orbitMap_finite hf d0
  -- Find minimal positive period `m`.
  have hex_pos : ∃ n : ℕ, 0 < n ∧ (f ^ n) d0 = d0 := by
    have hnot_inj : ¬ Function.Injective (fun n : ℕ => (⟨(f ^ n) d0, pow_apply_mem_orbitMap f n d0⟩ : orbitMap f d0)) := by
      intro hinj
      haveI hFin : Finite (orbitMap f d0) := hfin.to_subtype
      haveI hInf : Infinite (orbitMap f d0) := Infinite.of_injective _ hinj
      exact not_finite (orbitMap f d0)
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, hij, hne⟩ := hnot_inj
    have hij' : (f ^ i) d0 = (f ^ j) d0 := congrArg Subtype.val hij
    have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne hne
    rcases hlt_or with hlt | hlt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      have hsplit : j = i + (j - i) := (Nat.add_sub_cancel' hlt.le).symm
      rw [hsplit, pow_add, Equiv.Perm.mul_apply] at hij'
      exact (f ^ i).injective hij'.symm
    · refine ⟨i - j, Nat.sub_pos_of_lt hlt, ?_⟩
      have hsplit : i = j + (i - j) := (Nat.add_sub_cancel' hlt.le).symm
      rw [hsplit, pow_add, Equiv.Perm.mul_apply] at hij'
      exact (f ^ j).injective hij'
  classical
  set m := Nat.find hex_pos
  have hm_spec : 0 < m ∧ (f ^ m) d0 = d0 := Nat.find_spec hex_pos
  have hm_inj : ∀ i < m, ∀ j < m, (f ^ i) d0 = (f ^ j) d0 → i = j := by
    intro i hi j hj hij
    by_contra hne
    wlog hlt : i < j generalizing i j with H
    · exact H j hj i hi hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hdiff_pos : 0 < j - i := Nat.sub_pos_of_lt hlt
    have hdiff_lt : j - i < m := by omega
    have hsplit : j = i + (j - i) := (Nat.add_sub_cancel' hlt.le).symm
    rw [hsplit, pow_add, Equiv.Perm.mul_apply] at hij
    have hper : (f ^ (j - i)) d0 = d0 := (f ^ i).injective hij.symm
    exact Nat.find_min hex_pos hdiff_lt ⟨hdiff_pos, hper⟩
  have hm_pow_mod : ∀ n : ℕ, (f ^ n) d0 = (f ^ (n % m)) d0 := by
    intro n
    have hdiv : n = n % m + m * (n / m) := by linarith [Nat.div_add_mod n m]
    have hmul : ∀ q : ℕ, (f ^ (m * q)) d0 = d0 := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hm_spec.2, ih]
    conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul]
  have horb_eq : orbitMap f d0 = (fun i : ℕ => (f ^ i) d0) '' (Set.Iio m) := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n % m, Nat.mod_lt n hm_spec.1, (hm_pow_mod n).symm⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
  have hcard_eq : (orbitMap f d0).ncard = m := by
    rw [horb_eq]
    have hIio : (Set.Iio m : Set ℕ) = ↑(Finset.range m) := by ext i; simp
    rw [hIio, ← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn]
    · exact Finset.card_range m
    · intro i hi j hj hij
      exact hm_inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij
  simpa only [hcard_eq] using ⟨hm_spec.1, hm_spec.2, hm_inj, horb_eq⟩

/-- **Girard's Formula for every convex face cone (`conformingSolidAngleFan`)**:
`sol 0 (faceCone f) = 2 * π + ∑ᶠ d ∈ f, (azimFan 0 V E d.1 d.2 - π)`!
Proved by local triangulation of `faceCone f` from `v 0` into `k - 2` solid triangles + `volume_solid_triangle`. -/
theorem sol_faceCone_eq_girard {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet) :
    sol 0 (faceCone f) = 2 * Real.pi + ∑ᶠ d ∈ f, (azimFan 0 V E d.1 d.2 - Real.pi) := by
  set H := hypermapOfFan 0 V E hfan
  have hf_copy := hf
  obtain ⟨d0, hd0, hfeq⟩ := hf_copy
  have hf_fin : f.Finite := hfeq ▸ Hypermap.face_finite H d0
  set k := f.ncard
  have hk3 : 3 ≤ k := face_ncard_ge_three hfan hcard h80 hf
  have hEnum := exists_orbit_enum H.faceMap_permutes (d0 := d0)
  rw [hfeq] at hEnum
  obtain ⟨hk_pos, hD_per, hD_inj, hf_img⟩ := hEnum
  set D : ℕ → V3 × V3 := fun i => (H.faceMap ^ i) d0
  set v : ℕ → V3 := fun i => (D i).1
  have hD_in_f : ∀ i : ℕ, D i ∈ f := fun i => hfeq ▸ pow_apply_mem_orbitMap H.faceMap i d0
  have hD_in_H : ∀ i : ℕ, D i ∈ H.darts := fun i => H.faceMap_permutes.pow_apply_mem i hd0
  have hD_in_1 : ∀ i : ℕ, D i ∈ dart1OfFan V E := fun i => (finite_dart1_fan hfan).mem_toFinset.mp (hD_in_H i)
  have hD_succ : ∀ i : ℕ, D (i + 1) = fFanPair 0 V E (D i) := by
    intro i
    change (H.faceMap ^ (i + 1)) d0 = _
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hypermapOfFan_faceMap_apply hfan (hD_in_H i)
  have hD_snd : ∀ i : ℕ, (D i).2 = v (i + 1) := by
    intro i; simp only [v, hD_succ i, fFanPair]
  have hD_pair : ∀ i : ℕ, D i = (v i, v (i + 1)) := fun i => Prod.ext rfl (hD_snd i)
  have hD_per' : ∀ i : ℕ, D (i + k) = D i := by
    intro i
    change (H.faceMap ^ (i + k)) d0 = (H.faceMap ^ i) d0
    rw [pow_add, Equiv.Perm.mul_apply, show (H.faceMap ^ k) d0 = d0 from hD_per]
  have hv_per : ∀ i : ℕ, v (i + k) = v i := fun i => congrArg Prod.fst (hD_per' i)
  have hv_edge : ∀ i : ℕ, {v i, v (i + 1)} ∈ E := fun i => by
    have h : {(D i).1, (D i).2} ∈ E := hD_in_1 i
    rwa [hD_snd i] at h
  have hv_nc : ∀ i : ℕ, ¬ Collinear3 0 (v i) (v (i + 1)) := fun i => hfan.2.2.2.2.1 _ (hv_edge i)
  -- `sigmaFan 0 V E (v (i+1)) (v (i+2)) = v i`!
  have hσ_step : ∀ i : ℕ, sigmaFan 0 V E (v (i + 1)) (v (i + 2)) = v i := by
    intro i
    have h1 := hD_succ i
    have he_sw : {(D i).2, (D i).1} ∈ E := by rw [Set.pair_comm]; exact hD_in_1 i
    have hinv : (D (i + 1)).2 = inverse1SigmaFan 0 V E (D i).2 (D i).1 := by
      rw [h1]; exact (inverse_sigma_fan_eq_inverse1 hfan he_sw).symm
    have hspec := (INVERSE1_SIGMA_FAN (v := (D i).2) hfan).2.1 (D i).1 he_sw
    rw [← hinv, hD_snd i, hD_snd (i + 1)] at hspec
    exact hspec
  -- Vertices `v 0, ..., v (k-1)` are pairwise distinct (from `simple_hypermapOfFan`)!
  have hv_inj : ∀ i < k, ∀ j < k, v i = v j → i = j := by
    intro i hi j hj hvij
    -- `D i, D j ∈ f` with same `.1`, so `D i = D j`!
    have hDi_eq_Dj : D i = D j := by
      by_contra hne
      have h2_ne : (D i).2 ≠ (D j).2 := fun h => hne (Prod.ext hvij h)
      obtain ⟨b0, hb0, hb0_eq⟩ := (faceCone_bijection_components hfan hcard h80).1 f hf |>.1
      have hp : b0 ∈ faceCone f := hb0_eq ▸ mem_connectedComponentIn hb0
      have hwedge_of : ∀ m : ℕ, b0 ∈ wedge 0 (v (m + 1)) (v (m + 2)) (v m) := by
        intro m
        have h1 : b0 ∈ halfSpace (D (m + 1)) := Set.mem_iInter₂.mp hp (D (m + 1)) (hD_in_f (m + 1))
        have h2 : b0 ∈ halfSpace (D m) := Set.mem_iInter₂.mp hp (D m) (hD_in_f m)
        rw [hD_pair (m + 1)] at h1; rw [hD_pair m] at h2
        have hnc1 : ¬ Collinear3 0 (v (m + 1)) (v (m + 2)) := hv_nc (m + 1)
        have hnc2 : ¬ Collinear3 0 (v (m + 1)) (v m) :=
          hfan.2.2.2.2.1 _ (by rw [Set.pair_comm]; exact hv_edge m)
        have ⟨hpos, hlt⟩ := h80 (v (m + 1)) (v (m + 2)) (hv_edge (m + 1))
        rw [hσ_step m] at hpos hlt
        rw [wedge_eq_inter_halfSpaces hnc1 hnc2 hpos hlt]; exact ⟨h1, h2⟩
      -- Shift indices by `+ k - 1` so `m + 1 ≡ i (mod k)`!
      set mi := i + k - 1
      set mj := j + k - 1
      have hmi1 : v (mi + 1) = v i := by rw [show mi + 1 = i + k by omega, hv_per]
      have hmi2 : v (mi + 2) = v (i + 1) := by rw [show mi + 2 = (i + 1) + k by omega, hv_per]
      have hmj1 : v (mj + 1) = v j := by rw [show mj + 1 = j + k by omega, hv_per]
      have hmj2 : v (mj + 2) = v (j + 1) := by rw [show mj + 2 = (j + 1) + k by omega, hv_per]
      have hw1 : b0 ∈ wedge 0 (v i) (v (i + 1)) (sigmaFan 0 V E (v i) (v (i + 1))) := by
        have h := hwedge_of mi
        rw [← hσ_step mi, hmi1, hmi2] at h; exact h
      have hw2 : b0 ∈ wedge 0 (v i) (v (j + 1)) (sigmaFan 0 V E (v i) (v (j + 1))) := by
        have h := hwedge_of mj
        rw [← hσ_step mj, hmj1, hmj2, ← hvij] at h; exact h
      have he1 : {v i, v (i + 1)} ∈ E := hv_edge i
      have he2 : {v i, v (j + 1)} ∈ E := hvij ▸ hv_edge j
      have hdisj := vertex_wedges_disjoint hfan hcard h80 he1 he2 (by rwa [← hD_snd i, ← hD_snd j])
      exact Set.disjoint_left.mp hdisj hw1 hw2
    exact hD_inj i hi j hj hDi_eq_Dj
  -- Strict positivity of `(v i × v (i+1)) · v m` whenever `m < k`, `i < k`, `m ≠ i`, `m ≠ (i+1) % k`!
  have hstrict : ∀ i < k, ∀ m < k, m ≠ i → v m ≠ v (i + 1) →
      0 < dotV (crossV (v i) (v (i + 1))) (v m) := by
    intro i hi m hm hmi hmi1
    have h := face_vertex_strict_pos hfan hcard h80 hf (hD_in_f i) (hD_in_f m)
      (fun heq => hmi (hv_inj m hm i hi heq)) (by simpa [hD_snd i] using hmi1)
    simpa only [hD_pair i] using h
  -- In particular, for `1 ≤ j ≤ k - 2`: `0 < dotV (crossV (v 0) (v j)) (v (j + 1))`!
  have hdet_pos : ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → 0 < dotV (crossV (v 0) (v j)) (v (j + 1)) := by
    intro j hj1 hj2
    have h1 : 0 < dotV (crossV (v j) (v (j + 1))) (v 0) :=
      hstrict j (by omega) 0 (by omega) (by omega) (fun heq => by
        have := hv_inj 0 (by omega) (j + 1) (by omega) heq; omega)
    rw [crossV_dot_cycle (v 0) (v j) (v (j + 1))]; exact h1
  -- Non-collinearity of `0, v 0, v j` for all `1 ≤ j ≤ k - 1`!
  have hnc_v0 : ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → ¬ Collinear3 0 (v 0) (v j) := by
    intro j hj1 hj2
    by_cases hj_lt : j ≤ k - 2
    · exact crossV_ne_zero_iff_not_collinear3.mp (fun h0 => (hdet_pos j hj1 hj_lt).ne' (by rw [h0, dotV_zero_left]))
    · have hj_eq : j = k - 1 := by omega
      rw [hj_eq]
      have h1 : 0 < dotV (crossV (v (k - 1)) (v 0)) (v 1) := by
        have hk_eq : v (k - 1 + 1) = v 0 := by rw [show k - 1 + 1 = 0 + k by omega, hv_per]
        rw [← hk_eq]
        exact hstrict (k - 1) (by omega) 1 (by omega) (by omega) (fun heq => by
          rw [hk_eq] at heq; have := hv_inj 1 (by omega) 0 (by omega) heq; omega)
      exact crossV_ne_zero_iff_not_collinear3.mp (fun h0 => h1.ne' (by
        rw [crossV_anticomm, h0, neg_zero, dotV_zero_left]))
  -- Azimuth angles `α j := azim 0 (v 0) (v 1) (v j)` strictly increase on `1 ≤ j ≤ k - 1` inside `[0, π)`!
  set α : ℕ → ℝ := fun j => azim 0 (v 0) (v 1) (v j)
  have hα_lt_pi : ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → α j < Real.pi := by
    intro j hj1 hj2
    rcases eq_or_lt_of_le hj1 with rfl | hj2_ge
    · simp only [α, azim_self]; exact Real.pi_pos
    · have hpos : 0 < dotV (crossV (v 0) (v 1)) (v j) :=
        hstrict 0 (by omega) j (by omega) (by omega) (fun heq => by
          have := hv_inj j (by omega) 1 (by omega) heq; omega)
      exact ((crossV_dot_pos_iff_azim (hnc_v0 1 (by omega) (by omega)) (hnc_v0 j hj1 hj2)).mp hpos).2
  have hα_strict : ∀ j : ℕ, 1 ≤ j → j ≤ k - 2 → α j < α (j + 1) ∧ α (j + 1) = α j + azim 0 (v 0) (v j) (v (j + 1)) := by
    intro j hj1 hj2
    have hncj := hnc_v0 j hj1 (by omega)
    have hncj1 := hnc_v0 (j + 1) (by omega) (by omega)
    have hnc1 := hnc_v0 1 (by omega) (by omega)
    have ⟨hpos_jj1, hlt_jj1⟩ := (crossV_dot_pos_iff_azim hncj hncj1).mp (hdet_pos j hj1 hj2)
    have hlt_α : α j < α (j + 1) := by
      by_contra hge
      have hle : α (j + 1) ≤ α j := not_lt.mp hge
      have hadd := azim_add_of_le hnc1 hncj1 hncj hle
      have hj1j_lt : azim 0 (v 0) (v (j + 1)) (v j) < Real.pi := by linarith [hα_lt_pi j hj1 (by omega), azim_nonneg 0 (v 0) (v 1) (v (j + 1))]
      have hcompl := azim_compl hncj1 hncj
      rcases eq_or_lt_of_le (azim_nonneg 0 (v 0) (v (j + 1)) (v j)) with h0 | hp
      · have := (azim_eq_zero_symm hncj1 hncj).mp h0.symm; linarith
      · rw [if_neg hp.ne'] at hcompl; linarith
    exact ⟨hlt_α, azim_add_of_le hnc1 hncj hncj1 hlt_α.le⟩
  have hα_mono : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ k - 1 → α i < α j := by
    intro i j hi hij hj
    induction j with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hlt
      · exact (hα_strict i hi (by omega)).1
      · exact lt_trans (ih hlt (by omega)) (hα_strict m (by omega) (by omega)).1
  -- Define open solid triangles `T j := affGt {0} {v 0, v j, v (j + 1)}` for `j ∈ Icc 1 (k - 2)`.
  set T : ℕ → Set V3 := fun j => affGt ({0} : Set V3) {v 0, v j, v (j + 1)}
  -- 1. Each `T j ⊆ faceCone f`!
  have hT_sub : ∀ j ∈ Finset.Icc 1 (k - 2), T j ⊆ faceCone f := by
    intro j hj y hy
    rw [Finset.mem_Icc] at hj
    have hdet := hdet_pos j hj.1 hj.2
    have hmem := (mem_affGt_zero_triple_iff hdet).mp hy
    set D0 := dotV (crossV (v 0) (v j)) (v (j + 1))
    set a := dotV (crossV (v j) (v (j + 1))) y / D0
    set b := dotV (crossV (v (j + 1)) (v 0)) y / D0
    set c := dotV (crossV (v 0) (v j)) y / D0
    have ha : 0 < a := div_pos hmem.1 hdet
    have hb : 0 < b := div_pos hmem.2.1 hdet
    have hc : 0 < c := div_pos hmem.2.2 hdet
    have hy_eq : y = a • v 0 + b • v j + c • v (j + 1) := by
      have hcr := cramer_3d (v 0) (v j) (v (j + 1)) y
      have hinv := congrArg (D0⁻¹ • ·) hcr
      rw [smul_smul, inv_mul_cancel₀ hdet.ne', one_smul] at hinv
      rw [hinv, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      simp only [a, b, c, D0, div_eq_inv_mul]
    simp only [faceCone, Set.mem_iInter]
    intro d hd_f
    rw [hf_img] at hd_f
    obtain ⟨i, hi, rfl⟩ := hd_f
    have hi_lt : i < k := hi
    change 0 < dotV (crossV (D i).1 (D i).2) y
    rw [hD_pair i, hy_eq, dotV_add_right, dotV_add_right, dotV_smul_right, dotV_smul_right, dotV_smul_right]
    have hnn : ∀ m < k, 0 ≤ dotV (crossV (v i) (v (i + 1))) (v m) := by
      intro m hm
      by_cases h1 : m = i
      · subst h1; rw [crossV_dot_self_left]
      · by_cases h2 : v m = v (i + 1)
        · rw [h2, crossV_dot_self_right]
        · exact (hstrict i hi_lt m hm h1 h2).le
    have h0_nn := hnn 0 (by omega)
    have hj_nn := hnn j (by omega)
    have hj1_nn := hnn (j + 1) (by omega)
    -- At least one of `0, j, j+1` is distinct from `v i` and `v (i + 1)` (since 3 distinct vertices vs 2)!
    have hex_pos : 0 < dotV (crossV (v i) (v (i + 1))) (v 0) ∨
        0 < dotV (crossV (v i) (v (i + 1))) (v j) ∨
        0 < dotV (crossV (v i) (v (i + 1))) (v (j + 1)) := by
      by_cases h0a : 0 ≠ i ∧ v 0 ≠ v (i + 1)
      · exact Or.inl (hstrict i hi_lt 0 (by omega) h0a.1 h0a.2)
      · by_cases hja : j ≠ i ∧ v j ≠ v (i + 1)
        · exact Or.inr (Or.inl (hstrict i hi_lt j (by omega) hja.1 hja.2))
        · refine Or.inr (Or.inr (hstrict i hi_lt (j + 1) (by omega) ?_ ?_))
          · intro h_eq
            have h0_c : 0 = i ∨ v 0 = v (i + 1) := by tauto
            have hj_c : j = i ∨ v j = v (i + 1) := by tauto
            rcases h0_c with h0i | h0i1 <;> rcases hj_c with hji | hji1
            · omega
            · omega
            · omega
            · have := hv_inj 0 (by omega) j (by omega) (h0i1.trans hji1.symm); omega
          · intro h_eq
            have h0_c : 0 = i ∨ v 0 = v (i + 1) := by tauto
            have hj_c : j = i ∨ v j = v (i + 1) := by tauto
            rcases h0_c with h0i | h0i1 <;> rcases hj_c with hji | hji1
            · omega
            · have := hv_inj j (by omega) (j + 1) (by omega) (hji1.trans h_eq.symm); omega
            · have := hv_inj 0 (by omega) (j + 1) (by omega) (h0i1.trans h_eq.symm); omega
            · have := hv_inj 0 (by omega) j (by omega) (h0i1.trans hji1.symm); omega
    rcases hex_pos with h | h | h <;> nlinarith
  -- 2. The `T j` (`j ∈ Icc 1 (k - 2)`) are PAIRWISE DISJOINT!
  have hT_disj : (Finset.Icc 1 (k - 2) : Set ℕ).PairwiseDisjoint T := by
    intro j1 hj1 j2 hj2 hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2
    wlog hlt : j1 < j2 generalizing j1 j2 with H
    · exact (H hj2 hj1 hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    have hm1 := (mem_affGt_zero_triple_iff (hdet_pos j1 hj1.1 hj1.2)).mp hy1
    have hm2 := (mem_affGt_zero_triple_iff (hdet_pos j2 hj2.1 hj2.2)).mp hy2
    -- Every `y ∈ T j` has `α j < azim 0 (v 0) (v 1) y < α (j + 1)`!
    have h_az_range : ∀ j, 1 ≤ j → j ≤ k - 2 → y ∈ T j → α j < azim 0 (v 0) (v 1) y ∧ azim 0 (v 0) (v 1) y < α (j + 1) := by
      intro j hj1' hj2' hyj
      have hmj := (mem_affGt_zero_triple_iff (hdet_pos j hj1' hj2')).mp hyj
      have hncy : ¬ Collinear3 0 (v 0) y := not_collinear3_of_crossV_dot_ne_zero hmj.2.2.ne'
      have hnc1 := hnc_v0 1 (by omega) (by omega)
      have hncj := hnc_v0 j hj1' (by omega)
      have hncj1 := hnc_v0 (j + 1) (by omega) (by omega)
      have hy_fc : y ∈ faceCone f := hT_sub j (Finset.mem_Icc.mpr ⟨hj1', hj2'⟩) hyj
      have hy_d0 : 0 < dotV (crossV (v 0) (v 1)) y := by
        have := Set.mem_iInter₂.mp hy_fc (D 0) (hD_in_f 0); rwa [hD_pair 0] at this
      have ⟨hy_pos, hy_pi⟩ := (crossV_dot_pos_iff_azim hnc1 hncy).mp hy_d0
      have ⟨hjy_pos, hjy_pi⟩ := (crossV_dot_pos_iff_azim hncj hncy).mp hmj.2.2
      have hyj1_dot : 0 < dotV (crossV (v 0) y) (v (j + 1)) := by
        rw [crossV_dot_cycle (v 0) y (v (j + 1)), crossV_dot_cycle y (v (j + 1)) (v 0)]
        exact hmj.2.1
      have ⟨hyj1_pos, hyj1_pi⟩ := (crossV_dot_pos_iff_azim hncy hncj1).mp hyj1_dot
      constructor
      · by_contra hge
        have hadd := azim_add_of_le hnc1 hncy hncj (not_lt.mp hge)
        have hcompl := azim_compl hncy hncj
        rcases eq_or_lt_of_le (azim_nonneg 0 (v 0) y (v j)) with h0 | hp
        · have := (azim_eq_zero_symm hncy hncj).mp h0.symm; linarith
        · rw [if_neg hp.ne'] at hcompl; linarith [hα_lt_pi j hj1' (by omega)]
      · by_contra hge
        have hadd := azim_add_of_le hnc1 hncj1 hncy (not_lt.mp hge)
        have hcompl := azim_compl hncj1 hncy
        rcases eq_or_lt_of_le (azim_nonneg 0 (v 0) (v (j + 1)) y) with h0 | hp
        · have := (azim_eq_zero_symm hncj1 hncy).mp h0.symm; linarith
        · rw [if_neg hp.ne'] at hcompl
          linarith [azim_nonneg 0 (v 0) (v 1) (v (j + 1)), hy_pi, hyj1_pi]
    have ⟨_, h_ub⟩ := h_az_range j1 hj1.1 hj1.2 hy1
    have ⟨h_lb, _⟩ := h_az_range j2 hj2.1 hj2.2 hy2
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hlt'
    · linarith
    · have := hα_mono (j1 + 1) j2 (by omega) hlt' (by omega); linarith
  -- 3. `faceCone f \ (⋃ j ∈ Icc 1 (k - 2), T j) ⊆ ⋃ j ∈ Icc 2 (k - 2), {y | dotV (crossV (v 0) (v j)) y = 0}`!
  set P : Set V3 := ⋃ j ∈ Finset.Icc 2 (k - 2), {y : V3 | dotV (crossV (v 0) (v j)) y = 0}
  have hP_null : volume P = 0 := by
    refine measure_biUnion_null_iff (Finset.Icc 2 (k - 2)).countable_toSet |>.mpr fun j hj => ?_
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    exact volume_dotV_eq_zero (crossV_ne_zero_iff_not_collinear3.mpr (hnc_v0 j (by omega) (by omega)))
  have hcover : faceCone f ⊆ (⋃ j ∈ Finset.Icc 1 (k - 2), T j) ∪ P := by
    intro y hy
    by_cases hyP : y ∈ P
    · exact Or.inr hyP
    left
    have hnc1 := hnc_v0 1 (by omega) (by omega)
    have hnc_last := hnc_v0 (k - 1) (by omega) (by omega)
    have hy_d0 : 0 < dotV (crossV (v 0) (v 1)) y := by
      have := Set.mem_iInter₂.mp hy (D 0) (hD_in_f 0); rwa [hD_pair 0] at this
    have hy_dlast : 0 < dotV (crossV (v (k - 1)) (v 0)) y := by
      have := Set.mem_iInter₂.mp hy (D (k - 1)) (hD_in_f (k - 1))
      rw [hD_pair (k - 1), show k - 1 + 1 = 0 + k by omega, hv_per] at this
      exact this
    have hncy : ¬ Collinear3 0 (v 0) y := not_collinear3_of_crossV_dot_ne_zero hy_d0.ne'
    have ⟨hy_pos, hy_pi⟩ := (crossV_dot_pos_iff_azim hnc1 hncy).mp hy_d0
    -- Also `azim 0 (v 0) (v 1) y < α (k - 1)`!
    have hy_lt_last : azim 0 (v 0) (v 1) y < α (k - 1) := by
      have hlast_pos : 0 < dotV (crossV (v 0) y) (v (k - 1)) := by
        rw [crossV_dot_cycle (v 0) y (v (k - 1)), crossV_dot_cycle y (v (k - 1)) (v 0)]; exact hy_dlast
      have ⟨hyl_pos, hyl_pi⟩ := (crossV_dot_pos_iff_azim hncy hnc_last).mp hlast_pos
      by_contra hge
      have hadd := azim_add_of_le hnc1 hnc_last hncy (not_lt.mp hge)
      have hcompl := azim_compl hnc_last hncy
      rcases eq_or_lt_of_le (azim_nonneg 0 (v 0) (v (k - 1)) y) with h0 | hp
      · have := (azim_eq_zero_symm hnc_last hncy).mp h0.symm; linarith
      · rw [if_neg hp.ne'] at hcompl
        linarith [azim_nonneg 0 (v 0) (v 1) (v (k - 1)), hy_pi, hyl_pi]
    -- Pick the largest `j ∈ Icc 1 (k - 2)` with `α j < azim 0 (v 0) (v 1) y`!
    set S_lt := (Finset.Icc 1 (k - 2)).filter (fun j => α j < azim 0 (v 0) (v 1) y)
    have h1_in : 1 ∈ S_lt := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, by omega⟩, by simpa [α, azim_self] using hy_pos⟩
    set j := S_lt.max' ⟨1, h1_in⟩
    have hj_in : j ∈ S_lt := Finset.max'_mem S_lt ⟨1, h1_in⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hj_in
    obtain ⟨⟨hj1, hj2⟩, hαj_lt⟩ := hj_in
    have hy_lt_j1 : azim 0 (v 0) (v 1) y < α (j + 1) := by
      by_cases hj_last : j + 1 = k - 1
      · rw [hj_last]; exact hy_lt_last
      · have hj1_mem : j + 1 ∈ Finset.Icc 1 (k - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hnot_lt : ¬ (α (j + 1) < azim 0 (v 0) (v 1) y) := by
          intro hlt'
          have hmem' : j + 1 ∈ S_lt := Finset.mem_filter.mpr ⟨hj1_mem, hlt'⟩
          have := Finset.le_max' S_lt (j + 1) hmem'; omega
        have hne_eq : azim 0 (v 0) (v 1) y ≠ α (j + 1) := by
          intro heq
          apply hyP
          refine Set.mem_biUnion (x := j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_
          have hncj1 := hnc_v0 (j + 1) (by omega) (by omega)
          have h0 : azim 0 (v 0) (v (j + 1)) y = 0 := by
            have hadd := azim_add_of_le hnc1 hncj1 hncy heq.symm.le
            linarith
          obtain ⟨c, _, hdot⟩ := crossV_dot_eq_mul_sin_azim hncj1 hncy
          rw [Set.mem_setOf_eq, hdot, h0, Real.sin_zero, mul_zero]
        exact lt_of_le_of_ne (not_lt.mp hnot_lt) hne_eq
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hj1, hj2⟩) ?_
    rw [mem_affGt_zero_triple_iff (hdet_pos j hj1 hj2)]
    have hncj := hnc_v0 j hj1 (by omega)
    have hncj1 := hnc_v0 (j + 1) (by omega) (by omega)
    have hadd1 := azim_add_of_le hnc1 hncj hncy hαj_lt.le
    have hadd2 := azim_add_of_le hnc1 hncy hncj1 hy_lt_j1.le
    have h1 : 0 < dotV (crossV (v j) (v (j + 1))) y := by
      have := Set.mem_iInter₂.mp hy (D j) (hD_in_f j); rwa [hD_pair j] at this
    have h2 : 0 < dotV (crossV (v (j + 1)) (v 0)) y := by
      have hpos := (crossV_dot_pos_iff_azim hncy hncj1).mpr
        ⟨by linarith, by linarith [hα_lt_pi (j + 1) (by omega) (by omega)]⟩
      rw [crossV_dot_cycle (v (j + 1)) (v 0) y]; exact hpos
    have h3 : 0 < dotV (crossV (v 0) (v j)) y :=
      (crossV_dot_pos_iff_azim hncj hncy).mpr ⟨by linarith, by linarith [azim_nonneg 0 (v 0) (v 1) (v j)]⟩
    exact ⟨h1, h2, h3⟩
  -- 4. Sum solid angles over `j ∈ Icc 1 (k - 2)`!
  have hsol_sum : sol 0 (faceCone f) = ∑ j ∈ Finset.Icc 1 (k - 2), sol 0 (T j) := by
    rw [sol_zero_of_isOpen_cone (isOpen_faceCone hf_fin) (fun y hy t ht => smul_mem_faceCone hy ht)]
    have hvol_eq : volume (faceCone f ∩ Metric.ball 0 1) =
        ∑ j ∈ Finset.Icc 1 (k - 2), volume (T j ∩ Metric.ball 0 1) := by
      have hU_sub : (⋃ j ∈ Finset.Icc 1 (k - 2), (T j ∩ Metric.ball 0 1)) ⊆ faceCone f ∩ Metric.ball 0 1 := by
        rintro y hy; simp only [Set.mem_iUnion] at hy
        obtain ⟨j, hj, hyT, hyB⟩ := hy; exact ⟨hT_sub j hj hyT, hyB⟩
      have hU_sup : faceCone f ∩ Metric.ball 0 1 ⊆ (⋃ j ∈ Finset.Icc 1 (k - 2), (T j ∩ Metric.ball 0 1)) ∪ P := by
        rintro y ⟨hyF, hyB⟩
        rcases hcover hyF with hyU | hyP
        · simp only [Set.mem_iUnion] at hyU
          obtain ⟨j, hj, hyT⟩ := hyU
          exact Or.inl (Set.mem_biUnion hj ⟨hyT, hyB⟩)
        · exact Or.inr hyP
      have hle1 : volume (⋃ j ∈ Finset.Icc 1 (k - 2), (T j ∩ Metric.ball 0 1)) ≤
          volume (faceCone f ∩ Metric.ball 0 1) := measure_mono hU_sub
      have hle2 : volume (faceCone f ∩ Metric.ball 0 1) ≤
          volume (⋃ j ∈ Finset.Icc 1 (k - 2), (T j ∩ Metric.ball 0 1)) := by
        calc volume (faceCone f ∩ Metric.ball 0 1)
            ≤ volume ((⋃ j ∈ Finset.Icc 1 (k - 2), (T j ∩ Metric.ball 0 1)) ∪ P) := measure_mono hU_sup
          _ ≤ volume (⋃ j ∈ Finset.Icc 1 (k - 2), (T j ∩ Metric.ball 0 1)) + volume P := measure_union_le _ _
          _ = volume (⋃ j ∈ Finset.Icc 1 (k - 2), (T j ∩ Metric.ball 0 1)) := by rw [hP_null, add_zero]
      rw [le_antisymm hle2 hle1, measure_biUnion_finset]
      · intro j1 hj1 j2 hj2 hne
        exact (hT_disj hj1 hj2 hne).mono Set.inter_subset_left Set.inter_subset_left
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact (isOpen_affGt_zero_triple (hdet_pos j hj.1 hj.2)).measurableSet.inter
          Metric.isOpen_ball.measurableSet
    have hball_fin : volume (Metric.ball (0 : V3) 1) ≠ ⊤ := (measure_ball_lt_top).ne
    have hTj_fin : ∀ j ∈ Finset.Icc 1 (k - 2), volume (T j ∩ Metric.ball 0 1) ≠ ⊤ := fun j _ =>
      ne_top_of_le_ne_top hball_fin (measure_mono Set.inter_subset_right)
    rw [Measure.real_def, hvol_eq, ENNReal.toReal_sum hTj_fin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hdet := hdet_pos j hj.1 hj.2
    have hcone_j : ∀ y ∈ T j, ∀ t : ℝ, 0 < t → t • y ∈ T j := by
      intro y hy t ht
      rw [mem_affGt_zero_triple_iff hdet] at hy ⊢
      simp only [dotV_smul_right]; exact ⟨mul_pos ht hy.1, mul_pos ht hy.2.1, mul_pos ht hy.2.2⟩
    rw [sol_zero_of_isOpen_cone (isOpen_affGt_zero_triple hdet) hcone_j, Measure.real_def]
  -- 5. Express each `sol 0 (T j)` via `azim` and telescope to `2π + ∑_{d ∈ f} (azimFan d - π)`!
  have hazim_eq_azimFan : ∀ i < k, azimFan 0 V E (v i) (v (i + 1)) =
      azim 0 (v i) (v (i + 1)) (v (i + k - 1)) := by
    intro i hi
    have hei : {v i, v (i + 1)} ∈ E := hv_edge i
    have hv : v i ∈ V := (fan_mem_of_edge hfan hei).1
    have hcard_i : 1 < (setOfEdge (v i) V E).ncard := hcard (v i) hv
    simp only [azimFan, if_pos hcard_i]
    have hσ := hσ_step (i + k - 1)
    rw [show i + k - 1 + 1 = i + k by omega, show i + k - 1 + 2 = (i + 1) + k by omega,
      hv_per i, hv_per (i + 1)] at hσ
    rw [hσ]
  -- Each triangle's 3 dihedral angles equal their corresponding `azim`s!
  have hT_girard : ∀ j ∈ Finset.Icc 1 (k - 2),
      sol 0 (T j) = azim 0 (v 0) (v j) (v (j + 1)) +
        azim 0 (v j) (v (j + 1)) (v 0) +
        azim 0 (v (j + 1)) (v 0) (v j) - Real.pi := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hdet := hdet_pos j hj.1 hj.2
    rw [sol_affGt_zero_triple hdet]
    have hnc0j := hnc_v0 j hj.1 (by omega)
    have hnc0j1 := hnc_v0 (j + 1) (by omega) (by omega)
    have hncjj1 : ¬ Collinear3 0 (v j) (v (j + 1)) := hv_nc j
    have hncj0 : ¬ Collinear3 0 (v j) (v 0) :=
      crossV_ne_zero_iff_not_collinear3.mp (by rw [crossV_anticomm]; exact neg_ne_zero.mpr (crossV_ne_zero_iff_not_collinear3.mpr hnc0j))
    have hncj10 : ¬ Collinear3 0 (v (j + 1)) (v 0) :=
      crossV_ne_zero_iff_not_collinear3.mp (by rw [crossV_anticomm]; exact neg_ne_zero.mpr (crossV_ne_zero_iff_not_collinear3.mpr hnc0j1))
    have hncj1j : ¬ Collinear3 0 (v (j + 1)) (v j) :=
      crossV_ne_zero_iff_not_collinear3.mp (by rw [crossV_anticomm]; exact neg_ne_zero.mpr (crossV_ne_zero_iff_not_collinear3.mpr hncjj1))
    have hlt1 : azim 0 (v 0) (v j) (v (j + 1)) < Real.pi := ((crossV_dot_pos_iff_azim hnc0j hnc0j1).mp hdet).2
    have hlt2 : azim 0 (v j) (v (j + 1)) (v 0) < Real.pi := by
      have hd2 : 0 < dotV (crossV (v j) (v (j + 1))) (v 0) := by
        rw [← crossV_dot_cycle (v 0) (v j) (v (j + 1))]; exact hdet
      exact ((crossV_dot_pos_iff_azim hncjj1 hncj0).mp hd2).2
    have hlt3 : azim 0 (v (j + 1)) (v 0) (v j) < Real.pi := by
      have hd3 : 0 < dotV (crossV (v (j + 1)) (v 0)) (v j) := by
        rw [crossV_dot_cycle (v (j + 1)) (v 0) (v j)]; exact hdet
      exact ((crossV_dot_pos_iff_azim hncj10 hncj1j).mp hd3).2
    rw [azim_dihv_same hnc0j hnc0j1 hlt1, azim_dihv_same hncjj1 hncj0 hlt2,
      azim_dihv_same hncj10 hncj1j hlt3]
  -- Angle additivity at each interior vertex `v j` (`2 ≤ j ≤ k - 2`):
  -- `azim 0 (v j) (v (j + 1)) (v 0) + azim 0 (v j) (v 0) (v (j - 1)) = azim 0 (v j) (v (j + 1)) (v (j - 1))`!
  have hsplit_vj : ∀ j : ℕ, 2 ≤ j → j ≤ k - 2 →
      azim 0 (v j) (v (j + 1)) (v (j - 1)) =
        azim 0 (v j) (v (j + 1)) (v 0) + azim 0 (v j) (v 0) (v (j - 1)) := by
    intro j hj2 hjk
    have hej : {v j, v (j + 1)} ∈ E := hv_edge j
    have hejm : {v j, v (j - 1)} ∈ E := by
      rw [Set.pair_comm]; have := hv_edge (j - 1)
      rwa [show j - 1 + 1 = j by omega] at this
    have hnc1 : ¬ Collinear3 0 (v j) (v (j + 1)) := hfan.2.2.2.2.1 _ hej
    have hnc2 : ¬ Collinear3 0 (v j) (v (j - 1)) := hfan.2.2.2.2.1 _ hejm
    have hnc0 : ¬ Collinear3 0 (v j) (v 0) :=
      crossV_ne_zero_iff_not_collinear3.mp (by
        rw [crossV_anticomm]; exact neg_ne_zero.mpr (crossV_ne_zero_iff_not_collinear3.mpr (hnc_v0 j (by omega) (by omega))))
    have ⟨hpos_f, hlt_f⟩ := h80 (v j) (v (j + 1)) hej
    have hσj : sigmaFan 0 V E (v j) (v (j + 1)) = v (j - 1) := by
      have := hσ_step (j - 1)
      rwa [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at this
    rw [hσj] at hpos_f hlt_f
    have hd1 : 0 < dotV (crossV (v j) (v (j + 1))) (v 0) := by
      rw [← crossV_dot_cycle (v 0) (v j) (v (j + 1))]; exact hdet_pos j (by omega) hjk
    have hd2 : 0 < dotV (crossV (v (j - 1)) (v j)) (v 0) := by
      have := hdet_pos (j - 1) (by omega) (by omega)
      rw [show j - 1 + 1 = j by omega, crossV_dot_cycle (v 0) (v (j - 1)) (v j)] at this
      exact this
    have h0_wedge : v 0 ∈ wedge 0 (v j) (v (j + 1)) (v (j - 1)) := by
      rw [wedge_eq_inter_halfSpaces hnc1 hnc2 hpos_f hlt_f]; exact ⟨hd1, hd2⟩
    exact azim_add_of_le hnc1 hnc0 hnc2 h0_wedge.2.2.le
  -- Sum at `v 0`: `∑ j ∈ Icc 1 (k - 2), azim 0 (v 0) (v j) (v (j + 1)) = α (k - 1)`!
  have hsum_v0 : ∑ j ∈ Finset.Icc 1 (k - 2), azim 0 (v 0) (v j) (v (j + 1)) = α (k - 1) := by
    have htele : ∀ n : ℕ, 1 ≤ n → n ≤ k - 1 →
        ∑ j ∈ Finset.Ico 1 n, azim 0 (v 0) (v j) (v (j + 1)) = α n := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ m ih =>
        intro hm1 hmk
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < m + 1)) with rfl | hm_pos
        · simp [α, azim_self]
        · rw [Finset.sum_Ico_succ_top hm_pos, ih hm_pos (by omega), ← (hα_strict m hm_pos (by omega)).2]
    have hIcc : Finset.Icc 1 (k - 2) = Finset.Ico 1 (k - 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
    exact htele (k - 1) (by omega) le_rfl
  -- Combine all sums algebraically!
  rw [hsol_sum, Finset.sum_congr rfl hT_girard]
  have hsum_split :
      (∑ j ∈ Finset.Icc 1 (k - 2),
        (azim 0 (v 0) (v j) (v (j + 1)) + azim 0 (v j) (v (j + 1)) (v 0) +
          azim 0 (v (j + 1)) (v 0) (v j) - Real.pi)) =
      (∑ j ∈ Finset.Icc 1 (k - 2), azim 0 (v 0) (v j) (v (j + 1))) +
      (∑ j ∈ Finset.Icc 1 (k - 2), azim 0 (v j) (v (j + 1)) (v 0)) +
      (∑ j ∈ Finset.Icc 1 (k - 2), azim 0 (v (j + 1)) (v 0) (v j)) -
      ((k - 2 : ℕ) : ℝ) * Real.pi := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Nat.card_Icc, show k - 2 + 1 - 1 = k - 2 by omega, nsmul_eq_mul]
  rw [hsum_split, hsum_v0]
  -- Reindex the third sum `j ∈ Icc 1 (k - 2)` to `m = j + 1 ∈ Icc 2 (k - 1)`!
  have hsum3 : (∑ j ∈ Finset.Icc 1 (k - 2), azim 0 (v (j + 1)) (v 0) (v j)) =
      ∑ m ∈ Finset.Icc 2 (k - 1), azim 0 (v m) (v 0) (v (m - 1)) := by
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro a _ b _ h; omega
    · intro m hm; rw [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; simp
  rw [hsum3]
  -- Split `Icc 1 (k - 2) = {1} ∪ Icc 2 (k - 2)` and `Icc 2 (k - 1) = Icc 2 (k - 2) ∪ {k - 1}`!
  have hIcc1 : Finset.Icc 1 (k - 2) = insert 1 (Finset.Icc 2 (k - 2)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc2 : Finset.Icc 2 (k - 1) = insert (k - 1) (Finset.Icc 2 (k - 2)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc1, Finset.sum_insert (by simp), hIcc2, Finset.sum_insert (by simp; omega)]
  -- Pair up interior vertices `m ∈ Icc 2 (k - 2)` via `hsplit_vj`!
  have hpair :
      (∑ j ∈ Finset.Icc 2 (k - 2), azim 0 (v j) (v (j + 1)) (v 0)) +
      (∑ m ∈ Finset.Icc 2 (k - 2), azim 0 (v m) (v 0) (v (m - 1))) =
      ∑ j ∈ Finset.Icc 2 (k - 2), azimFan 0 V E (v j) (v (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    rw [← hsplit_vj j hj.1 hj.2, hazim_eq_azimFan j (by omega)]
    rw [show j + k - 1 = (j - 1) + k by omega, hv_per]
  -- Match the 3 boundary terms: `v 0`, `v 1`, `v (k - 1)`!
  have hterm0 : α (k - 1) = azimFan 0 V E (v 0) (v 1) := by
    rw [hazim_eq_azimFan 0 (by omega)]; simp [α]
  have hterm1 : azim 0 (v 1) (v 2) (v 0) = azimFan 0 V E (v 1) (v 2) := by
    rw [hazim_eq_azimFan 1 (by omega), show 1 + k - 1 = 0 + k by omega, hv_per]
  have htermlast : azim 0 (v (k - 1)) (v 0) (v (k - 2)) = azimFan 0 V E (v (k - 1)) (v k) := by
    rw [show v k = v (k - 1 + 1) by rw [show k - 1 + 1 = k by omega]]
    rw [hazim_eq_azimFan (k - 1) (by omega), show k - 1 + 1 = 0 + k by omega, hv_per 0,
      show k - 1 + k - 1 = (k - 2) + k by omega, hv_per (k - 2)]
  -- Now compare with `2π + ∑ᶠ d ∈ f, (azimFan d - π)`!
  have hfinsum : (∑ᶠ d ∈ f, (azimFan 0 V E d.1 d.2 - Real.pi)) =
      (∑ i ∈ Finset.range k, azimFan 0 V E (v i) (v (i + 1))) - (k : ℝ) * Real.pi := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hf_fin, Finset.sum_sub_distrib,
      Finset.sum_const, ← Set.ncard_eq_toFinset_card f hf_fin, nsmul_eq_mul]
    congr 1
    have htofs : hf_fin.toFinset = (Finset.range k).image D := by
      ext d
      rw [hf_fin.mem_toFinset, hf_img]
      simp [D, k]
    rw [htofs, Finset.sum_image (fun i hi j hj hij => hD_inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change azimFan 0 V E (D i).1 (D i).2 = azimFan 0 V E (v i) (v (i + 1))
    rw [hD_snd i]
  have hrange_split : (∑ i ∈ Finset.range k, azimFan 0 V E (v i) (v (i + 1))) =
      azimFan 0 V E (v 0) (v 1) + azimFan 0 V E (v 1) (v 2) +
      (∑ j ∈ Finset.Icc 2 (k - 2), azimFan 0 V E (v j) (v (j + 1))) +
      azimFan 0 V E (v (k - 1)) (v k) := by
    have hset : Finset.range k = insert 0 (insert 1 (insert (k - 1) (Finset.Icc 2 (k - 2)))) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset,
      Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega)]
    rw [show k - 1 + 1 = k by omega]; ring
  rw [hfinsum, hrange_split]
  have hk_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  rw [hk_cast, hterm0, hterm1, show k - 1 - 1 = k - 2 by omega, htermlast]
  linarith [hpair]

/-! ## Section 6: `SUM_SOL = 4π`, Node Angle Sum `2π`, Frankel Connectivity (`C = 1`), and Discrete Gauss–Bonnet (`H.Planar`) -/

/-- `xfan 0 V E` is a finite union of 2D-plane subsets, hence has Lebesgue measure `0`. -/
theorem volume_xfan_eq_zero {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    volume (xfan 0 V E) = 0 := by
  have hsub : xfan 0 V E ⊆ ⋃ e ∈ E, affGe ({0} : Set V3) e := by
    intro y ⟨e, he, hye⟩; exact Set.mem_biUnion he hye
  refine measure_mono_null hsub ?_
  refine (measure_biUnion_null_iff (setEdgesFiniteFan hfan).countable).mpr fun e he => ?_
  obtain ⟨v, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he
  have hnc := hfan.2.2.2.2.1 {v, w} he
  have hsub' : affGe ({0} : Set V3) {v, w} ⊆ {y : V3 | dotV (crossV v w) y = 0} :=
    fun y hy => ((mem_affGe_zero_pair_dot_iff hnc).mp hy).1
  refine measure_mono_null hsub' ?_
  exact volume_dotV_eq_zero (crossV_ne_zero_iff_not_collinear3.mpr hnc)

/-- `sol 0 (yfan 0 V E) = 4 * π`. -/
theorem sol_yfan_eq_four_pi {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    sol 0 (yfan 0 V E) = 4 * Real.pi := by
  rw [sol_zero_of_isOpen_cone (isOpen_yfan hfan) (fun y hy t ht => smul_mem_yfan hfan hy ht)]
  have hvol_eq : volume (yfan 0 V E ∩ Metric.ball 0 1) = volume (Metric.ball (0 : V3) 1) := by
    have hdiff : yfan 0 V E ∩ Metric.ball 0 1 = Metric.ball (0 : V3) 1 \ xfan 0 V E := by
      ext y; simp [yfan, and_comm]
    rw [hdiff]
    exact measure_sdiff_null (volume_xfan_eq_zero hfan)
  rw [Measure.real_def, hvol_eq, EuclideanSpace.volume_ball_fin_three (0 : V3) 1]
  rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **`SUM_SOL_IN_FACE_SET_EQ_4PI` (Direct Measure-Theory Proof, ZERO `Planarity*`/`Conforming*`)**:
For any fully-surrounded fan `(V, E)`, the solid angles of all face cones sum to `4π`! -/
theorem sum_sol_faceCone_eq_four_pi {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    (∑ᶠ f ∈ (hypermapOfFan 0 V E hfan).faceSet, sol 0 (faceCone f)) = 4 * Real.pi := by
  set H := hypermapOfFan 0 V E hfan
  obtain ⟨hdisj, hunion⟩ := faceCones_partition_yfan hfan hcard h80
  have hF_fin : H.faceSet.Finite := H.faceSet_finite
  rw [finsum_mem_eq_finite_toFinset_sum _ hF_fin]
  have hface_fin : ∀ f ∈ hF_fin.toFinset, f.Finite := fun f hf => by
    obtain ⟨d, _, rfl⟩ := hF_fin.mem_toFinset.mp hf; exact Hypermap.face_finite H d
  have hvol_sum : volume (yfan 0 V E ∩ Metric.ball 0 1) =
      ∑ f ∈ hF_fin.toFinset, volume (faceCone f ∩ Metric.ball 0 1) := by
    have heq : yfan 0 V E ∩ Metric.ball 0 1 =
        ⋃ f ∈ hF_fin.toFinset, (faceCone f ∩ Metric.ball 0 1) := by
      rw [← hunion, Set.iUnion₂_inter]
      ext y; simp [H, hF_fin.mem_toFinset]
    rw [heq, measure_biUnion_finset]
    · intro f1 hf1 f2 hf2 hne
      exact (hdisj (hF_fin.mem_toFinset.mp hf1) (hF_fin.mem_toFinset.mp hf2) hne).mono
        Set.inter_subset_left Set.inter_subset_left
    · intro f hf
      exact (isOpen_faceCone (hface_fin f hf)).measurableSet.inter Metric.isOpen_ball.measurableSet
  have hball_fin : volume (Metric.ball (0 : V3) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hf_ne_top : ∀ f ∈ hF_fin.toFinset, volume (faceCone f ∩ Metric.ball 0 1) ≠ ⊤ := fun f _ =>
    ne_top_of_le_ne_top hball_fin (measure_mono Set.inter_subset_right)
  have hsol_yfan := sol_yfan_eq_four_pi hfan
  rw [sol_zero_of_isOpen_cone (isOpen_yfan hfan) (fun y hy t ht => smul_mem_yfan hfan hy ht),
    Measure.real_def, hvol_sum, ENNReal.toReal_sum hf_ne_top, Finset.mul_sum] at hsol_yfan
  rw [← hsol_yfan]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [sol_zero_of_isOpen_cone (isOpen_faceCone (hface_fin f hf))
    (fun y hy t ht => smul_mem_faceCone hy ht), Measure.real_def]

/-- Node orbit completeness AND `∑_{d ∈ node} azimFan d = 2π`! -/
theorem node_orbit_full_and_sum_azim_two_pi {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard)
    {d0 : V3 × V3} (hd0 : d0 ∈ (hypermapOfFan 0 V E hfan).darts) :
    ((hypermapOfFan 0 V E hfan).node d0 = {d : V3 × V3 | d.1 = d0.1 ∧ d.2 ∈ setOfEdge d0.1 V E}) ∧
    (∑ᶠ d ∈ (hypermapOfFan 0 V E hfan).node d0, azimFan 0 V E d.1 d.2) = 2 * Real.pi := by
  set H := hypermapOfFan 0 V E hfan
  set v := d0.1
  set n := H.node d0
  have hn_fin : n.Finite := Hypermap.node_finite H d0
  have hd01 : d0 ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd0
  have hvV : v ∈ V := (fan_mem_of_edge hfan hd01).1
  have hcard_v : 1 < (setOfEdge v V E).ncard := hcard v hvV
  obtain ⟨hm_pos, hD_per, hD_inj, hn_img⟩ := exists_orbit_enum H.nodeMap_permutes (d0 := d0)
  set m := n.ncard
  set D : ℕ → V3 × V3 := fun i => (H.nodeMap ^ i) d0
  have hm_pos' : 0 < m := hm_pos
  have hD_inj' : ∀ i < m, ∀ j < m, D i = D j → i = j := hD_inj
  have hn_img' : n = D '' Set.Iio m := hn_img
  set w : ℕ → V3 := fun i => (D i).2
  have hD_H : ∀ i : ℕ, D i ∈ H.darts := fun i => H.nodeMap_permutes.pow_apply_mem i hd0
  have hD_1 : ∀ i : ℕ, D i ∈ dart1OfFan V E := fun i => (finite_dart1_fan hfan).mem_toFinset.mp (hD_H i)
  have hD_fst : ∀ i : ℕ, (D i).1 = v := by
    intro i; induction i with
    | zero => rfl
    | succ k ih =>
      have hstep : D (k + 1) = H.nodeMap (D k) := by
        change (H.nodeMap ^ (k + 1)) d0 = _; rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep, hypermapOfFan_nodeMap_apply hfan (hD_H k)]; exact ih
  have hD_succ : ∀ i : ℕ, w (i + 1) = sigmaFan 0 V E v (w i) := by
    intro i
    have hstep : D (i + 1) = H.nodeMap (D i) := by
      change (H.nodeMap ^ (i + 1)) d0 = _; rw [pow_succ', Equiv.Perm.mul_apply]
    change (D (i + 1)).2 = _
    rw [hstep, hypermapOfFan_nodeMap_apply hfan (hD_H i), nFanPair, hD_fst i]
  have hw_edge : ∀ i : ℕ, {v, w i} ∈ E := fun i => by
    have h : {(D i).1, (D i).2} ∈ E := hD_1 i
    rwa [hD_fst i] at h
  have hw_mem : ∀ i : ℕ, w i ∈ setOfEdge v V E := fun i =>
    (properties_of_setOfEdge_fan 0 V E v (w i) hfan).mp (hw_edge i)
  have hw_nc : ∀ i : ℕ, ¬ Collinear3 0 v (w i) := fun i => hfan.2.2.2.2.1 _ (hw_edge i)
  have hw_inj : ∀ i < m, ∀ j < m, w i = w j → i = j := fun i hi j hj hw_eq =>
    hD_inj' i hi j hj (Prod.ext ((hD_fst i).trans (hD_fst j).symm) hw_eq)
  have hw_per : w m = w 0 := congrArg Prod.snd hD_per
  have hne_sing : ∀ u ∈ setOfEdge v V E, setOfEdge v V E ≠ {u} := fun u _ hs => by
    rw [hs, Set.ncard_singleton] at hcard_v; omega
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have h01 : w 1 = w 0 := hm1 ▸ hw_per
    rw [hD_succ 0] at h01
    exact (SIGMA_FAN (hne_sing (w 0) (hw_mem 0)) hfan (hw_mem 0)).2.1 h01
  -- Key monotonicity: `θ i := azim 0 v (w 0) (w i)` satisfies `0 = θ 0 < θ 1 < ... < θ (m-1) < 2π`,
  -- with `azim 0 v (w i) (w (i+1)) = θ (i+1) - θ i` for `i < m - 1` and `azim 0 v (w (m-1)) (w 0) = 2π - θ (m-1)`!
  set θ : ℕ → ℝ := fun i => azim 0 v (w 0) (w i)
  have hstep : ∀ i : ℕ, i + 1 < m → θ i < θ (i + 1) ∧ azim 0 v (w i) (w (i + 1)) = θ (i + 1) - θ i := by
    intro i hi
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · have hne : w 1 ≠ w 0 := fun h => by have := hw_inj 1 hi 0 hm_pos h; omega
      have hpos : 0 < azim 0 v (w 0) (w 1) := by
        rcases eq_or_lt_of_le (azim_nonneg 0 v (w 0) (w 1)) with h0 | hp
        · exact absurd (unique_azim0_point_fan hfan (hw_edge 0) (hw_edge 1) h0.symm) hne.symm
        · exact hp
      exact ⟨by simpa [θ, azim_self] using hpos, by simp [θ, azim_self]⟩
    · have hne0 : w (i + 1) ≠ w 0 := fun h => by have := hw_inj (i + 1) hi 0 hm_pos h; omega
      have hnei : w (i + 1) ≠ w i := fun h => by have := hw_inj (i + 1) hi i (by omega) h; omega
      have hne0i : w i ≠ w 0 := fun h => by have := hw_inj i (by omega) 0 hm_pos h; omega
      have hlt : θ i < θ (i + 1) := by
        by_contra hge
        have hle : θ (i + 1) ≤ θ i := not_lt.mp hge
        have hadd := azim_add_of_le (hw_nc 0) (hw_nc (i + 1)) (hw_nc i) hle
        have hpos_i1 : 0 < θ (i + 1) := by
          rcases eq_or_lt_of_le (azim_nonneg 0 v (w 0) (w (i + 1))) with h0 | hp
          · exact absurd (unique_azim0_point_fan hfan (hw_edge 0) (hw_edge (i + 1)) h0.symm) hne0.symm
          · exact hp
        have hne_zero_i1i : azim 0 v (w (i + 1)) (w i) ≠ 0 := fun h0 =>
          hnei (unique_azim0_point_fan hfan (hw_edge (i + 1)) (hw_edge i) h0)
        have hcompl1 := azim_compl (hw_nc (i + 1)) (hw_nc i)
        rw [if_neg hne_zero_i1i] at hcompl1
        have hne_zero_0i : azim 0 v (w 0) (w i) ≠ 0 := fun h0 =>
          hne0i (unique_azim0_point_fan hfan (hw_edge 0) (hw_edge i) h0).symm
        have hcompl2 := azim_compl (hw_nc 0) (hw_nc i)
        rw [if_neg hne_zero_0i] at hcompl2
        -- Minimality of `w (i + 1) = sigmaFan 0 V E v (w i)` against `w 0`:
        have hmin := (SIGMA_FAN (hne_sing (w i) (hw_mem i)) hfan (hw_mem i)).2.2 (w 0) (hw_mem 0) hne0i.symm
        rw [← hD_succ i] at hmin
        linarith
      have hadd := azim_add_of_le (hw_nc 0) (hw_nc i) (hw_nc (i + 1)) hlt.le
      exact ⟨hlt, by linarith⟩
  have hlast : azim 0 v (w (m - 1)) (w m) = 2 * Real.pi - θ (m - 1) := by
    rw [hw_per]
    have hne0 : w (m - 1) ≠ w 0 := fun h => by have := hw_inj (m - 1) (by omega) 0 hm_pos h; omega
    have hne_z : azim 0 v (w 0) (w (m - 1)) ≠ 0 := fun h0 =>
      hne0 (unique_azim0_point_fan hfan (hw_edge 0) (hw_edge (m - 1)) h0).symm
    have hcompl := azim_compl (hw_nc 0) (hw_nc (m - 1))
    rw [if_neg hne_z] at hcompl
    exact hcompl
  -- Part 1: `n = {d | d.1 = v ∧ d.2 ∈ setOfEdge v V E}`!
  have hnode_full : n = {d : V3 × V3 | d.1 = v ∧ d.2 ∈ setOfEdge v V E} := by
    ext d
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hd
      rw [hn_img'] at hd
      obtain ⟨i, _, rfl⟩ := hd
      exact ⟨hD_fst i, hw_mem i⟩
    · rintro ⟨hd1, hd2⟩
      by_contra hnot
      have heu : {v, d.2} ∈ E := (properties_of_setOfEdge_fan 0 V E v d.2 hfan).mpr hd2
      have hncu : ¬ Collinear3 0 v d.2 := hfan.2.2.2.2.1 _ heu
      have hne_all : ∀ i < m, d.2 ≠ w i := fun i hi heq => hnot (by
        rw [hn_img']; exact ⟨i, hi, Prod.ext ((hD_fst i).trans hd1.symm) heq.symm⟩)
      have hpos_u : 0 < azim 0 v (w 0) d.2 := by
        rcases eq_or_lt_of_le (azim_nonneg 0 v (w 0) d.2) with h0 | hp
        · exact absurd (unique_azim0_point_fan hfan (hw_edge 0) heu h0.symm) (hne_all 0 hm_pos).symm
        · exact hp
      -- Pick largest `i < m` with `θ i < azim 0 v (w 0) d.2`!
      set S_lt := (Finset.range m).filter (fun i => θ i < azim 0 v (w 0) d.2)
      have h0_in : 0 ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, by simpa [θ, azim_self] using hpos_u⟩
      set i := S_lt.max' ⟨0, h0_in⟩
      have hi_in := Finset.max'_mem S_lt ⟨0, h0_in⟩
      rw [Finset.mem_filter, Finset.mem_range] at hi_in
      obtain ⟨hi_lt, hθi_lt⟩ := hi_in
      have hadd1 := azim_add_of_le (hw_nc 0) (hw_nc i) hncu hθi_lt.le
      have hmin := (SIGMA_FAN (hne_sing (w i) (hw_mem i)) hfan (hw_mem i)).2.2 d.2 hd2 (hne_all i hi_lt)
      rw [← hD_succ i] at hmin
      by_cases hi_last : i + 1 < m
      · have hnot_lt : ¬ (θ (i + 1) < azim 0 v (w 0) d.2) := fun hlt' => by
          have := Finset.le_max' S_lt (i + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_last, hlt'⟩); omega
        have hne_eq : azim 0 v (w 0) d.2 ≠ θ (i + 1) := fun heq =>
          hne_all (i + 1) hi_last (unique_azim_point_fan hfan (hw_edge 0) heu (hw_edge (i + 1)) heq)
        have hlt_next : azim 0 v (w 0) d.2 < θ (i + 1) := lt_of_le_of_ne (not_lt.mp hnot_lt) hne_eq
        have ⟨_, hdiff⟩ := hstep i hi_last
        linarith
      · have hi_eq : i = m - 1 := by omega
        rw [hi_eq] at hadd1 hmin
        have hlt2 : azim 0 v (w 0) d.2 < 2 * Real.pi := azim_lt_two_pi 0 v (w 0) d.2
        rw [show m - 1 + 1 = m by omega] at hmin
        linarith [hlast]
  -- Part 2: Telescoping sum = `2 * π`!
  have hsum_2pi : (∑ᶠ d ∈ n, azimFan 0 V E d.1 d.2) = 2 * Real.pi := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hn_fin]
    have htofs : hn_fin.toFinset = (Finset.range m).image D := by
      ext d; rw [hn_fin.mem_toFinset, hn_img']; simp [D, m]
    rw [htofs, Finset.sum_image (fun i hi j hj hij => hD_inj' i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij)]
    have hterm : ∀ i ∈ Finset.range m, azimFan 0 V E (D i).1 (D i).2 = azim 0 v (w i) (w (i + 1)) := by
      intro i _
      rw [hD_fst i]; simp only [azimFan, if_pos hcard_v, hD_succ i, w]
    rw [Finset.sum_congr rfl hterm]
    have htele : ∀ r : ℕ, r ≤ m - 1 → ∑ i ∈ Finset.range r, azim 0 v (w i) (w (i + 1)) = θ r := by
      intro r
      induction r with
      | zero => intro _; simp [θ, azim_self]
      | succ q ih =>
        intro hq
        rw [Finset.sum_range_succ, ih (by omega), (hstep q (by omega)).2]; ring
    have hm_split : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_split]
    rw [Finset.sum_range_succ, htele (m - 1) le_rfl, show m - 1 + 1 = m by omega, hlast]
    ring
  exact ⟨hnode_full, hsum_2pi⟩

/-- **Part A — Discrete Gauss–Bonnet Algebraic Identity (`2F + 2N - D = 4` & `N + E + F = D + 2`)**:
Directly from `sol_faceCone_eq_girard`, `sum_sol_faceCone_eq_four_pi`, and `node_orbit_full_and_sum_azim_two_pi`! -/
theorem euler_comb_hypermapOfFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    let H := hypermapOfFan 0 V E hfan
    H.numberOfNodes + H.numberOfEdges + H.numberOfFaces = H.darts.card + 2 := by
  intro H
  have hfin_const : ∀ {α : Type} {s : Set α}, s.Finite → ∀ c : ℝ, (∑ᶠ _ ∈ s, c) = c * (s.ncard : ℝ) := by
    intro α s hs c
    rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card s hs, mul_comm]
  have hF_disj : H.faceSet.PairwiseDisjoint id := by
    intro a ha b hb hne
    obtain ⟨xa, -, rfl⟩ := ha; obtain ⟨xb, -, rfl⟩ := hb
    rcases orbitMap_disjoint_or_eq H.faceMap_permutes xa xb with h | h
    · exact Set.disjoint_iff_inter_eq_empty.mpr h
    · exact absurd h hne
  have hN_disj : H.nodeSet.PairwiseDisjoint id := by
    intro a ha b hb hne
    obtain ⟨xa, -, rfl⟩ := ha; obtain ⟨xb, -, rfl⟩ := hb
    rcases orbitMap_disjoint_or_eq H.nodeMap_permutes xa xb with h | h
    · exact Set.disjoint_iff_inter_eq_empty.mpr h
    · exact absurd h hne
  have hE_disj : H.edgeSet.PairwiseDisjoint id := by
    intro a ha b hb hne
    obtain ⟨xa, -, rfl⟩ := ha; obtain ⟨xb, -, rfl⟩ := hb
    rcases orbitMap_disjoint_or_eq H.edgeMap_permutes xa xb with h | h
    · exact Set.disjoint_iff_inter_eq_empty.mpr h
    · exact absurd h hne
  let g : V3 × V3 → ℝ := fun d => azimFan 0 V E d.1 d.2
  have h4pi : (∑ᶠ f ∈ H.faceSet, (2 * Real.pi + ∑ᶠ d ∈ f, (g d - Real.pi))) = 4 * Real.pi := by
    rw [← sum_sol_faceCone_eq_four_pi hfan hcard h80]
    exact finsum_mem_congr rfl fun f hf => (sol_faceCone_eq_girard hfan hcard h80 hf).symm
  have hsplit : (∑ᶠ f ∈ H.faceSet, (2 * Real.pi + ∑ᶠ d ∈ f, (g d - Real.pi))) =
      2 * Real.pi * (H.numberOfFaces : ℝ) + ∑ᶠ f ∈ H.faceSet, ∑ᶠ d ∈ f, (g d - Real.pi) := by
    rw [finsum_mem_add_distrib H.faceSet_finite, hfin_const H.faceSet_finite (2 * Real.pi)]
    rfl
  have hface_darts : (∑ᶠ f ∈ H.faceSet, ∑ᶠ d ∈ f, (g d - Real.pi)) =
      ∑ᶠ d ∈ (↑H.darts : Set (V3 × V3)), (g d - Real.pi) := by
    rw [← finsum_mem_sUnion hF_disj H.faceSet_finite (fun a ⟨x, _, hx⟩ => hx ▸ Hypermap.face_finite H x),
      show ⋃₀ H.faceSet = (↑H.darts : Set (V3 × V3)) from (sUnion_setOfOrbits H.faceMap_permutes).symm]
  have hnode_darts : (∑ᶠ n ∈ H.nodeSet, ∑ᶠ d ∈ n, g d) = ∑ᶠ d ∈ (↑H.darts : Set (V3 × V3)), g d := by
    rw [← finsum_mem_sUnion hN_disj H.nodeSet_finite (fun a ⟨x, _, hx⟩ => hx ▸ Hypermap.node_finite H x),
      show ⋃₀ H.nodeSet = (↑H.darts : Set (V3 × V3)) from (sUnion_setOfOrbits H.nodeMap_permutes).symm]
  have hdarts_g : (∑ᶠ d ∈ (↑H.darts : Set (V3 × V3)), g d) = 2 * Real.pi * (H.numberOfNodes : ℝ) := by
    rw [← hnode_darts]
    have hcongr : (∑ᶠ n ∈ H.nodeSet, ∑ᶠ d ∈ n, g d) = ∑ᶠ _ ∈ H.nodeSet, (2 * Real.pi) :=
      finsum_mem_congr rfl fun n ⟨d0, hd0, hn⟩ => hn ▸ (node_orbit_full_and_sum_azim_two_pi hfan hcard hd0).2
    rw [hcongr, hfin_const H.nodeSet_finite (2 * Real.pi)]; rfl
  have hdarts_sub : (∑ᶠ d ∈ (↑H.darts : Set (V3 × V3)), (g d - Real.pi)) =
      2 * Real.pi * (H.numberOfNodes : ℝ) - Real.pi * (H.darts.card : ℝ) := by
    rw [finsum_mem_sub_distrib g (fun _ => Real.pi) H.darts.finite_toSet, hdarts_g,
      hfin_const H.darts.finite_toSet Real.pi, Set.ncard_coe_finset]
  have hreal_id : 2 * (H.numberOfFaces : ℝ) + 2 * (H.numberOfNodes : ℝ) - (H.darts.card : ℝ) = 4 := by
    have hcomb : 2 * Real.pi * (H.numberOfFaces : ℝ) +
        (2 * Real.pi * (H.numberOfNodes : ℝ) - Real.pi * (H.darts.card : ℝ)) = 4 * Real.pi := by
      rw [← hdarts_sub, ← hface_darts, ← hsplit, h4pi]
    have hmul : Real.pi * (2 * (H.numberOfFaces : ℝ) + 2 * (H.numberOfNodes : ℝ) - (H.darts.card : ℝ)) =
        Real.pi * 4 := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero hmul
  have hnat_id : 2 * H.numberOfFaces + 2 * H.numberOfNodes = H.darts.card + 4 := by
    have : ((2 * H.numberOfFaces + 2 * H.numberOfNodes : ℕ) : ℝ) = ((H.darts.card + 4 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  -- Also `H.darts.card = 2 * H.numberOfEdges` since every edge orbit has size 2!
  have hD_eq_2E : H.darts.card = 2 * H.numberOfEdges := by
    have hsum1 : (∑ᶠ d ∈ (↑H.darts : Set (V3 × V3)), (1 : ℝ)) = (H.darts.card : ℝ) := by
      rw [hfin_const H.darts.finite_toSet 1, Set.ncard_coe_finset, one_mul]
    have hedge_card2 : ∀ e ∈ H.edgeSet, (∑ᶠ _ ∈ e, (1 : ℝ)) = 2 := by
      rintro e ⟨d, hd, rfl⟩
      have hd1 : d ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd
      have he_eq : H.edge d = {d, eFanPair V E d} := by
        have hstep1 : H.edgeMap d = eFanPair V E d := hypermapOfFan_edgeMap_apply hfan hd
        have hedH : eFanPair V E d ∈ H.darts := hstep1 ▸ H.edgeMap_permutes.apply_mem hd
        have hstep2 : H.edgeMap (eFanPair V E d) = d := by
          rw [hypermapOfFan_edgeMap_apply hfan hedH, eFanPair_sq d hd1]
        have hpow : ∀ n : ℕ, (H.edgeMap ^ n) d = if n % 2 = 0 then d else eFanPair V E d := by
          intro n; induction n with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih]
            by_cases hk : k % 2 = 0
            · rw [if_pos hk, if_neg (by omega), hstep1]
            · rw [if_neg hk, if_pos (by omega), hstep2]
        ext x; constructor
        · rintro ⟨n, rfl⟩; rw [hpow n]; split_ifs <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simpa using hstep1⟩
      have hne : d ≠ eFanPair V E d := (e_fan_no_fix hfan d hd1).symm
      change (∑ᶠ _ ∈ H.edge d, (1 : ℝ)) = 2
      rw [hfin_const (Hypermap.edge_finite H d) 1, one_mul, he_eq, Set.ncard_pair hne]; norm_num
    have hsum2 : (∑ᶠ d ∈ (↑H.darts : Set (V3 × V3)), (1 : ℝ)) = 2 * (H.numberOfEdges : ℝ) := by
      rw [show (↑H.darts : Set (V3 × V3)) = ⋃₀ H.edgeSet from sUnion_setOfOrbits H.edgeMap_permutes,
        finsum_mem_sUnion hE_disj H.edgeSet_finite (fun a ⟨x, _, hx⟩ => hx ▸ Hypermap.edge_finite H x),
        finsum_mem_congr rfl hedge_card2, hfin_const H.edgeSet_finite 2]; rfl
    have hreal : (H.darts.card : ℝ) = ((2 * H.numberOfEdges : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  omega

/-- **Frankel's Theorem on `S²` (`H.numberOfComponents = 1`)**:
No two disjoint `fullySurrounded` edge-complexes can coexist on `S²` (5-line second-variation proof)! -/
theorem numberOfComponents_hypermapOfFan_eq_one {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    (hypermapOfFan 0 V E hfan).numberOfComponents = 1 := by
  set H := hypermapOfFan 0 V E hfan
  -- First `H.darts.Nonempty`, so `1 ≤ H.numberOfComponents`.
  obtain ⟨v0, hv0⟩ := Set.nonempty_iff_ne_empty.mpr hfan.2.2.1.2
  have hfin0 : (setOfEdge v0 V E).Finite := remark_finite_fan1 v0 V E hfan.2.2.1.1
  obtain ⟨w0, hw0⟩ := (Set.ncard_pos hfin0).mp (by have := hcard v0 hv0; omega)
  have he0 : {v0, w0} ∈ E := (properties_of_setOfEdge_fan 0 V E v0 w0 hfan).mpr hw0
  have hd0H : (v0, w0) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr he0
  by_contra hne1
  set C1 : Set (V3 × V3) := H.combComponent (v0, w0)
  have hC1_in : C1 ∈ H.setOfComponents := ⟨(v0, w0), hd0H, rfl⟩
  -- Since `H.setOfComponents.ncard ≠ 1` and `C1 ∈ H.setOfComponents`, there exists `d1 ∈ H.darts` with `d1 ∉ C1`!
  have hd1_ex : ∃ d1 ∈ H.darts, d1 ∉ C1 := by
    by_contra hall
    push Not at hall
    have hsing : H.setOfComponents = {C1} := by
      ext C; constructor
      · rintro ⟨d, hd, rfl⟩
        rw [Set.mem_singleton_iff]
        have hd_in : d ∈ C1 := hall d hd
        -- `d ∈ H.combComponent (v0, w0)` implies `H.combComponent d = H.combComponent (v0, w0)`!
        exact Hypermap.combComponent_eq_of_mem H hd_in |>.symm
      · rintro rfl; exact hC1_in
    apply hne1
    change H.setOfComponents.ncard = 1
    rw [hsing, Set.ncard_singleton]
  obtain ⟨d1, hd1H, hd1_notC1⟩ := hd1_ex
  set C2 : Set (V3 × V3) := (↑H.darts : Set (V3 × V3)) \ C1
  have hd0_C1 : (v0, w0) ∈ C1 := Hypermap.mem_combComponent_self H (v0, w0)
  have hd1_C2 : d1 ∈ C2 := ⟨Finset.mem_coe.mpr hd1H, hd1_notC1⟩
  -- `C1` is closed under `H.edgeMap` and `H.nodeMap` (and therefore `C2` is too!).
  have hC1_sub_darts : C1 ⊆ (↑H.darts : Set (V3 × V3)) := by
    intro d hd
    have hstep : ∀ x y : V3 × V3, x ∈ H.darts → H.goOneStep x y → y ∈ H.darts := by
      intro x y hx hgo
      rcases hgo with rfl | rfl | rfl
      · exact H.edgeMap_permutes.apply_mem hx
      · exact H.nodeMap_permutes.apply_mem hx
      · exact H.faceMap_permutes.apply_mem hx
    obtain ⟨p, n, hp0, hpn, hpath⟩ := hd
    have hall : ∀ k ≤ n, p k ∈ H.darts := by
      intro k; induction k with
      | zero => intro _; rw [hp0]; exact hd0H
      | succ j ih =>
        intro hj
        exact hstep (p j) (p (j + 1)) (ih (by omega)) ((H.isPath_iff p n).mp hpath j hj)
    exact Finset.mem_coe.mpr (hpn ▸ hall n le_rfl)
  have hC1_node : ∀ d ∈ C1, H.node d ⊆ C1 := by
    intro d hd x hx
    have hceq := Hypermap.combComponent_eq_of_mem H hd
    change x ∈ H.combComponent (v0, w0)
    rw [hceq]
    obtain ⟨k, rfl⟩ := hx
    have hpow : ∀ k : ℕ, (H.nodeMap ^ k) d ∈ H.combComponent d := by
      intro k; induction k with
      | zero => exact Hypermap.mem_combComponent_self H d
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hstep : H.nodeMap ((H.nodeMap ^ j) d) ∈ H.combComponent ((H.nodeMap ^ j) d) :=
          ⟨fun i => if i = 0 then (H.nodeMap ^ j) d else H.nodeMap ((H.nodeMap ^ j) d), 1,
            rfl, rfl, (H.isPath_iff _ 1).mpr fun i hi => by
              have : i = 0 := by omega
              subst this; exact Or.inr (Or.inl rfl)⟩
        rwa [← Hypermap.combComponent_eq_of_mem H ih] at hstep
    exact hpow k
  have hC1_edge : ∀ d ∈ C1, H.edgeMap d ∈ C1 := by
    intro d hd
    change H.edgeMap d ∈ H.combComponent (v0, w0)
    rw [Hypermap.combComponent_eq_of_mem H hd]
    exact ⟨fun i => if i = 0 then d else H.edgeMap d, 1, rfl, rfl,
      (H.isPath_iff _ 1).mpr fun i hi => by
        have : i = 0 := by omega
        subst this; exact Or.inl rfl⟩
  -- Split `V` and `E` into `(V1, E1)` and `(V2, E2)`.
  set V1 : Set V3 := Prod.fst '' C1
  set V2 : Set V3 := Prod.fst '' C2
  set E1 : Set (Set V3) := {e ∈ E | ∃ d ∈ C1, e = {d.1, d.2}}
  set E2 : Set (Set V3) := {e ∈ E | ∃ d ∈ C2, e = {d.1, d.2}}
  have hV_disj : Disjoint V1 V2 := by
    rw [Set.disjoint_left]
    rintro v ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have haH : a ∈ H.darts := Finset.mem_coe.mp (hC1_sub_darts ha)
    have hbH : b ∈ H.darts := Finset.mem_coe.mp hb.1
    have hb1 : b ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hbH
    have hb_in_node : b ∈ H.node a := by
      rw [(node_orbit_full_and_sum_azim_two_pi hfan hcard haH).1]
      exact ⟨hba, (properties_of_setOfEdge_fan 0 V E a.1 b.2 hfan).mp (hba ▸ hb1)⟩
    exact hb.2 (hC1_node a ha hb_in_node)
  have hE1_all : ∀ v ∈ V1, ∀ w ∈ setOfEdge v V E, {v, w} ∈ E1 := by
    rintro v ⟨a, ha, rfl⟩ w hw
    have haH : a ∈ H.darts := Finset.mem_coe.mp (hC1_sub_darts ha)
    have he : {a.1, w} ∈ E := (properties_of_setOfEdge_fan 0 V E a.1 w hfan).mpr hw
    have hdw_in : (a.1, w) ∈ H.node a := by
      rw [(node_orbit_full_and_sum_azim_two_pi hfan hcard haH).1]
      exact ⟨rfl, hw⟩
    exact ⟨he, (a.1, w), hC1_node a ha hdw_in, rfl⟩
  have hE2_all : ∀ v ∈ V2, ∀ w ∈ setOfEdge v V E, {v, w} ∈ E2 := by
    rintro v ⟨b, hb, rfl⟩ w hw
    have he : {b.1, w} ∈ E := (properties_of_setOfEdge_fan 0 V E b.1 w hfan).mpr hw
    have hdw_H : (b.1, w) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr he
    have hdw_notC1 : (b.1, w) ∉ C1 := fun hmem =>
      Set.disjoint_left.mp hV_disj ⟨(b.1, w), hmem, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨he, (b.1, w), ⟨Finset.mem_coe.mpr hdw_H, hdw_notC1⟩, rfl⟩
  have hE1_V1 : ∀ e ∈ E1, ∀ u ∈ e, u ∈ V1 := by
    rintro e ⟨he, d, hdC1, rfl⟩ u hu
    rcases hu with rfl | rfl
    · exact ⟨d, hdC1, rfl⟩
    · have hdH : d ∈ H.darts := Finset.mem_coe.mp (hC1_sub_darts hdC1)
      have heC1 : H.edgeMap d ∈ C1 := hC1_edge d hdC1
      rw [hypermapOfFan_edgeMap_apply hfan hdH] at heC1
      exact ⟨eFanPair V E d, heC1, rfl⟩
  have hE2_V2 : ∀ e ∈ E2, ∀ u ∈ e, u ∈ V2 := by
    rintro e ⟨he, d, hdC2, rfl⟩ u hu
    rcases hu with rfl | rfl
    · exact ⟨d, hdC2, rfl⟩
    · have hdH : d ∈ H.darts := Finset.mem_coe.mp hdC2.1
      have heH : H.edgeMap d ∈ H.darts := H.edgeMap_permutes.apply_mem hdH
      have he_notC1 : H.edgeMap d ∉ C1 := fun hmem => by
        have hback : H.edgeMap (H.edgeMap d) ∈ C1 := hC1_edge _ hmem
        have hd1 : d ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hdH
        rw [hypermapOfFan_edgeMap_apply hfan heH, hypermapOfFan_edgeMap_apply hfan hdH,
          eFanPair_sq d hd1] at hback
        exact hdC2.2 hback
      rw [hypermapOfFan_edgeMap_apply hfan hdH] at heH he_notC1
      exact ⟨eFanPair V E d, ⟨Finset.mem_coe.mpr heH, he_notC1⟩, rfl⟩
  -- Define compact nonempty disjoint subsets `K1, K2 ⊆ S²`!
  set K1 : Set V3 := (⋃ e ∈ E1, affGe ({0} : Set V3) e) ∩ Metric.sphere (0 : V3) 1
  set K2 : Set V3 := (⋃ e ∈ E2, affGe ({0} : Set V3) e) ∩ Metric.sphere (0 : V3) 1
  have hK1_compact : IsCompact K1 := by
    have hcl : IsClosed (⋃ e ∈ E1, affGe ({0} : Set V3) e) :=
      Set.Finite.isClosed_biUnion ((setEdgesFiniteFan hfan).subset fun _ h => h.1) fun e he => by
        obtain ⟨u, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he.1
        exact isClosed_affGe_zero_pair (hfan.2.2.2.2.1 _ he.1)
    exact (isCompact_sphere (0 : V3) 1).inter_left hcl
  have hK2_compact : IsCompact K2 := by
    have hcl : IsClosed (⋃ e ∈ E2, affGe ({0} : Set V3) e) :=
      Set.Finite.isClosed_biUnion ((setEdgesFiniteFan hfan).subset fun _ h => h.1) fun e he => by
        obtain ⟨u, w, _, rfl⟩ := edge_eq_pair hfan.2.1 he.1
        exact isClosed_affGe_zero_pair (hfan.2.2.2.2.1 _ he.1)
    exact (isCompact_sphere (0 : V3) 1).inter_left hcl
  have hK1_ne : K1.Nonempty := by
    have hv0_ne : v0 ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv0)
    refine ⟨(‖v0‖)⁻¹ • v0, Set.mem_biUnion ⟨he0, (v0, w0), hd0_C1, rfl⟩ ?_, ?_⟩
    · exact (mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 _ he0)).mpr
        ⟨(‖v0‖)⁻¹, 0, (inv_pos.mpr (norm_pos_iff.mpr hv0_ne)).le, le_rfl, by simp⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv0_ne)), inv_mul_cancel₀ (norm_pos_iff.mpr hv0_ne).ne']
  have hK2_ne : K2.Nonempty := by
    have hd1_1 : d1 ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd1H
    have hv1_V : d1.1 ∈ V := (fan_mem_of_edge hfan hd1_1).1
    have hv1_ne : d1.1 ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv1_V)
    refine ⟨(‖d1.1‖)⁻¹ • d1.1, Set.mem_biUnion ⟨hd1_1, d1, hd1_C2, rfl⟩ ?_, ?_⟩
    · exact (mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 _ hd1_1)).mpr
        ⟨(‖d1.1‖)⁻¹, 0, (inv_pos.mpr (norm_pos_iff.mpr hv1_ne)).le, le_rfl, by simp⟩
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv1_ne)), inv_mul_cancel₀ (norm_pos_iff.mpr hv1_ne).ne']
  have hK_disj : Disjoint K1 K2 := by
    rw [Set.disjoint_left]
    rintro x ⟨hx1, hxs⟩ ⟨hx2, _⟩
    simp only [Set.mem_iUnion] at hx1 hx2
    obtain ⟨e1, he1, hxe1⟩ := hx1
    obtain ⟨e2, he2, hxe2⟩ := hx2
    have hemp : e1 ∩ e2 = ∅ := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      exact Set.disjoint_left.mp hV_disj (hE1_V1 e1 he1 u h1) (hE2_V2 e2 he2 u h2)
    have hinter := hfan.2.2.2.2.2 e1 (Or.inl he1.1) e2 (Or.inl he2.1)
    have hx0 : x ∈ affGe ({0} : Set V3) ∅ := by rw [← hemp, ← hinter]; exact ⟨hxe1, hxe2⟩
    obtain ⟨f, hfin, hsum, _, _⟩ := hx0
    have hfs : hfin.toFinset = {0} := by ext z; simp
    rw [hfs, Finset.sum_singleton, smul_zero] at hsum
    rw [Metric.mem_sphere, dist_zero_right, hsum, norm_zero] at hxs
    norm_num at hxs
  -- Maximize `dotV p.1 p.2` on compact `K1 ×ˢ K2`!
  have hdot_cont : Continuous (fun p : V3 × V3 => dotV p.1 p.2) := by
    have : (fun p : V3 × V3 => dotV p.1 p.2) = fun p => inner ℝ p.1 p.2 := by
      ext p; exact (inner_eq_dotV p.1 p.2).symm
    rw [this]; exact continuous_fst.inner continuous_snd
  obtain ⟨⟨q1, q2⟩, ⟨hq1, hq2⟩, hmax⟩ :=
    (hK1_compact.prod hK2_compact).exists_isMaxOn (hK1_ne.prod hK2_ne) hdot_cont.continuousOn
  have dq1 : dotV q1 q1 = 1 := by
    rw [dotV_self_eq_norm_sq, show ‖q1‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hq1.2]; norm_num
  have dq2 : dotV q2 q2 = 1 := by
    rw [dotV_self_eq_norm_sq, show ‖q2‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hq2.2]; norm_num
  -- Strict bounds `-1 < dotV q1 q2 < 1`!
  have hlt1 : dotV q1 q2 < 1 := by
    have hnn : 0 ≤ dotV (q1 - q2) (q1 - q2) := dotV_self_nonneg _
    rw [dotV_sub_left, dotV_sub_right, dotV_sub_right, dq1, dq2, dotV_comm q2 q1] at hnn
    rcases eq_or_lt_of_le (by linarith : dotV q1 q2 ≤ 1) with heq | hlt
    · exfalso
      have h0 : ‖q1 - q2‖ ^ 2 = 0 := by
        rw [← dotV_self_eq_norm_sq, dotV_sub_left, dotV_sub_right, dotV_sub_right, dq1, dq2,
          dotV_comm q2 q1, heq]; ring
      have hqeq : q1 = q2 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      exact Set.disjoint_left.mp hK_disj hq1 (hqeq ▸ hq2)
    · exact hlt
  have hgt_neg1 : -1 < dotV q1 q2 := by
    have hnn : 0 ≤ dotV (q1 + q2) (q1 + q2) := dotV_self_nonneg _
    rw [dotV_add_left, dotV_add_right, dotV_add_right, dq1, dq2, dotV_comm q2 q1] at hnn
    rcases eq_or_lt_of_le (by linarith : -1 ≤ dotV q1 q2) with heq | hgt
    · exfalso
      have h0 : ‖q1 + q2‖ ^ 2 = 0 := by
        rw [← dotV_self_eq_norm_sq, dotV_add_left, dotV_add_right, dotV_add_right, dq1, dq2,
          dotV_comm q2 q1, ← heq]; ring
      have hq2_eq : q2 = -q1 := eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      -- Pick another unit point `q1' ∈ K1` with `q1' ≠ q1` (from edge `{v0, w0} ∈ E1`)!
      have hv0_ne : v0 ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv0)
      have hw0_V : w0 ∈ V := (fan_mem_of_edge hfan he0).2
      have hw0_ne : w0 ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hw0_V)
      set u1 : V3 := (‖v0‖)⁻¹ • v0
      set u2 : V3 := (‖w0‖)⁻¹ • w0
      have hu1_K1 : u1 ∈ K1 := ⟨Set.mem_biUnion ⟨he0, (v0, w0), hd0_C1, rfl⟩
        ((mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 _ he0)).mpr ⟨(‖v0‖)⁻¹, 0, (inv_pos.mpr (norm_pos_iff.mpr hv0_ne)).le, le_rfl, by simp [u1]⟩),
        by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv0_ne)), inv_mul_cancel₀ (norm_pos_iff.mpr hv0_ne).ne']⟩
      have hu2_K1 : u2 ∈ K1 := ⟨Set.mem_biUnion ⟨he0, (v0, w0), hd0_C1, rfl⟩
        ((mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 _ he0)).mpr ⟨0, (‖w0‖)⁻¹, le_rfl, (inv_pos.mpr (norm_pos_iff.mpr hw0_ne)).le, by simp [u2]⟩),
        by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw0_ne)), inv_mul_cancel₀ (norm_pos_iff.mpr hw0_ne).ne']⟩
      have hu12 : u1 ≠ u2 := by
        intro h
        apply hfan.2.2.2.2.1 {v0, w0} he0
        change Collinear3 0 v0 w0
        rw [collinear3_iff_smul hv0_ne]
        refine ⟨‖w0‖ * (‖v0‖)⁻¹, ?_⟩
        simp only [sub_zero]
        have := congrArg (‖w0‖ • ·) h
        simp only [u1, u2, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hw0_ne).ne', one_smul] at this
        exact this.symm
      have hq1'_ex : ∃ q1' ∈ K1, q1' ≠ q1 := by
        by_cases h : u1 = q1
        · exact ⟨u2, hu2_K1, h ▸ hu12.symm⟩
        · exact ⟨u1, hu1_K1, h⟩
      obtain ⟨q1', hq1'K, hq1'ne⟩ := hq1'_ex
      have dq1' : dotV q1' q1' = 1 := by
        rw [dotV_self_eq_norm_sq, show ‖q1'‖ = 1 by simpa [Metric.mem_sphere, dist_zero_right] using hq1'K.2]; norm_num
      have hpos_diff : 0 < dotV (q1' - q1) (q1' - q1) := dotV_self_pos (sub_ne_zero.mpr hq1'ne)
      rw [dotV_sub_left, dotV_sub_right, dotV_sub_right, dq1', dq1, dotV_comm q1 q1'] at hpos_diff
      have hgt' : dotV q1 q2 < dotV q1' q2 := by
        rw [hq2_eq, dotV_neg_right, dotV_neg_right, dq1]; linarith
      have hle' : dotV q1' q2 ≤ dotV q1 q2 := hmax (Set.mk_mem_prod hq1'K hq2)
      linarith
    · exact hgt
  have hnorm_cs : ∀ {a b : V3} {s : ℝ}, dotV a a = 1 → dotV b b = 1 → dotV a b = 0 →
      ‖Real.cos s • a + Real.sin s • b‖ = 1 := by
    intro a b s da db dab
    have hsq : ‖Real.cos s • a + Real.sin s • b‖ ^ 2 = 1 := by
      rw [← dotV_self_eq_norm_sq, dotV_add_left, dotV_add_right, dotV_add_right,
        dotV_smul_left, dotV_smul_left, dotV_smul_left, dotV_smul_left,
        dotV_smul_right, dotV_smul_right, dotV_smul_right, dotV_smul_right,
        da, db, dab, dotV_comm b a, dab]
      nlinarith [Real.sin_sq_add_cos_sq s]
    nlinarith [norm_nonneg (Real.cos s • a + Real.sin s • b)]
  -- First-variation helper: if `t ⊥ q` (`‖t‖ = 1`, `‖q‖ = 1`), `dotV t p > 0`, and `cos s • q + sin s • t ∈ K`
  -- for small `s > 0`, then `q` does not maximize `dotV · p` on `K`!
  have hfirst_var : ∀ {q p t : V3} {K : Set V3},
      dotV q q = 1 → dotV t t = 1 → dotV q t = 0 → 0 < dotV t p →
      (∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ, Real.cos s • q + Real.sin s • t ∈ K) →
      ∃ q' ∈ K, dotV q p < dotV q' p := by
    intro q p t K _ _ _ htp ⟨δ, hδ, hK_in⟩
    set a := dotV q p
    set β := dotV t p
    set s := min (δ / 2) (min (Real.pi / 4) (β / (2 * (|a| + 1))))
    have hs_pos : 0 < s :=
      lt_min (half_pos hδ) (lt_min (by positivity) (div_pos htp (by positivity)))
    have hs_lt_δ : s < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hs_lt_pi4 : s ≤ Real.pi / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hs_sin_pos : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs_pos (by linarith [Real.pi_pos])
    have hs_cos_pos : 0 < Real.cos s :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h1mcos : 1 - Real.cos s ≤ Real.sin s ^ 2 := by
      have hsq : (1 - Real.cos s) * (1 + Real.cos s) = Real.sin s ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq s]
      nlinarith
    have hsin_le_s : Real.sin s ≤ s := (Real.sin_le hs_pos.le)
    have hs_bd : s ≤ β / (2 * (|a| + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsin_mul : Real.sin s * |a| < β := by
      have h1 : Real.sin s * (|a| + 1) ≤ (β / (2 * (|a| + 1))) * (|a| + 1) :=
        mul_le_mul_of_nonneg_right (hsin_le_s.trans hs_bd) (by positivity)
      have h2 : (β / (2 * (|a| + 1))) * (|a| + 1) = β / 2 := by
        have : |a| + 1 ≠ 0 := by positivity
        field_simp
      nlinarith [abs_nonneg a]
    refine ⟨Real.cos s • q + Real.sin s • t, hK_in s ⟨hs_pos, hs_lt_δ⟩, ?_⟩
    rw [dotV_add_left, dotV_smul_left, dotV_smul_left]
    have ha_le : (1 - Real.cos s) * a ≤ Real.sin s ^ 2 * |a| := by
      have h1 : a ≤ |a| := le_abs_self a
      have hnn : 0 ≤ 1 - Real.cos s := by nlinarith [Real.cos_le_one s]
      calc (1 - Real.cos s) * a ≤ (1 - Real.cos s) * |a| := mul_le_mul_of_nonneg_left h1 hnn
        _ ≤ Real.sin s ^ 2 * |a| := mul_le_mul_of_nonneg_right h1mcos (abs_nonneg a)
    nlinarith [mul_lt_mul_of_pos_left hsin_mul hs_sin_pos]
  -- Helper: any unit `q ∈ K_i` maximizing `dotV · p` (with `-1 < dotV q p < 1`) cannot be a vertex ray,
  -- so it lies in `affGt {0} {u, w}` with unit tangent `t` orthogonal to `q` AND `p`!
  have hex_tangent : ∀ {q p : V3} {Vi : Set V3} {Ei : Set (Set V3)} {Ki : Set V3},
      (∀ e ∈ Ei, e ∈ E) → (∀ e ∈ Ei, ∀ u ∈ e, u ∈ Vi) → (∀ v ∈ Vi, v ∈ V) →
      (∀ v ∈ Vi, ∀ w ∈ setOfEdge v V E, {v, w} ∈ Ei) →
      Ki = (⋃ e ∈ Ei, affGe ({0} : Set V3) e) ∩ Metric.sphere (0 : V3) 1 →
      q ∈ Ki → dotV q q = 1 → dotV p p = 1 → -1 < dotV q p → dotV q p < 1 →
      (∀ q' ∈ Ki, dotV q' p ≤ dotV q p) →
      ∃ t : V3, dotV t t = 1 ∧ dotV q t = 0 ∧ dotV t p = 0 ∧
        ∃ δ > 0, ∀ s : ℝ, |s| < δ → Real.cos s • q + Real.sin s • t ∈ Ki := by
    intro q p Vi Ei Ki hEiE hEiV hViV hViAll hKi_def hqKi dq dp hgt1 hlt1 hqmax
    have hq_mem : q ∈ ⋃ e ∈ Ei, affGe ({0} : Set V3) e := (hKi_def ▸ hqKi).1
    simp only [Set.mem_iUnion] at hq_mem
    obtain ⟨e, heEi, hqe⟩ := hq_mem
    obtain ⟨u, w, _, rfl⟩ := edge_eq_pair hfan.2.1 (hEiE e heEi)
    have heE : {u, w} ∈ E := hEiE {u, w} heEi
    have hnc : ¬ Collinear3 0 u w := hfan.2.2.2.2.1 _ heE
    obtain ⟨a, b, ha, hb, hqeq⟩ := (mem_affGe_zero_pair_iff hnc).mp hqe
    -- First exclude vertex rays (`a = 0` or `b = 0`) using `exists_edge_dot_pos` + `hfirst_var`!
    have hno_vtx : ∀ {v : V3} {c : ℝ}, v ∈ Vi → 0 < c → q = c • v → False := by
      intro v c hvVi hc hqvc
      set n := p - dotV p q • q
      have hnq : dotV n q = 0 := by simp only [n, dotV_sub_left, dotV_smul_left, dq]; ring
      have hn_ne : n ≠ 0 := by
        intro h0
        have hpq : p = dotV p q • q := sub_eq_zero.mp h0
        have hd : dotV p p = dotV p q ^ 2 := by
          conv_lhs => rw [hpq]; rw [dotV_smul_left, dotV_smul_right, dq]; ring
        rw [dp, dotV_comm] at hd; nlinarith
      have hnv : dotV n v = 0 := by
        have := hnq; rw [hqvc, dotV_smul_right] at this
        exact (mul_eq_zero.mp this).resolve_left hc.ne'
      obtain ⟨w', hw'_mem, hnw'⟩ := exists_edge_dot_pos hfan hcard h80 (hViV v hvVi) hn_ne hnv
      have he' : {v, w'} ∈ Ei := hViAll v hvVi w' hw'_mem
      have hnc' : ¬ Collinear3 0 v w' := hfan.2.2.2.2.1 _ (hEiE _ he')
      set tperp := w' - dotV w' q • q
      have htperp_ne : tperp ≠ 0 := by
        intro h0
        have hwq : w' = dotV w' q • q := sub_eq_zero.mp h0
        have hdot := congrArg (dotV n) hwq
        rw [dotV_smul_right, hnq, mul_zero] at hdot
        exact hnw'.ne' hdot
      set t := (‖tperp‖)⁻¹ • tperp
      have htp_norm : 0 < ‖tperp‖ := norm_pos_iff.mpr htperp_ne
      have dt : dotV t t = 1 := by
        rw [show t = (‖tperp‖)⁻¹ • tperp from rfl, dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]; field_simp
      have dqt : dotV q t = 0 := by
        simp only [t, tperp, dotV_smul_right, dotV_sub_right, dotV_smul_right, dq, dotV_comm q w']; ring
      have htp_pos : 0 < dotV t p := by
        have h1 : dotV tperp p = dotV n w' := by
          rw [show tperp = w' - dotV w' q • q from rfl, show n = p - dotV p q • q from rfl,
            dotV_sub_left, dotV_sub_left, dotV_smul_left, dotV_smul_left,
            dotV_comm w' p, dotV_comm p q, dotV_comm q w']
          ring
        simp only [t, dotV_smul_left, h1]
        exact mul_pos (inv_pos.mpr htp_norm) hnw'
      -- For small `s > 0`, `cos s • q + sin s • t ∈ affGe {0} {v, w'} ∩ sphere 0 1 ⊆ Ki`!
      set κ := |dotV w' q| / ‖tperp‖ + 1
      set δ := min (Real.pi / 4) (1 / (2 * κ))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      have hK_in : ∀ s ∈ Set.Ioo (0 : ℝ) δ, Real.cos s • q + Real.sin s • t ∈ Ki := by
        intro s hs
        rw [hKi_def]
        refine ⟨Set.mem_biUnion he' ?_, ?_⟩
        · have hs_cos : 1 / 2 < Real.cos s := by
            have hs_lt : s < Real.pi / 4 := lt_of_lt_of_le hs.2 (min_le_left _ _)
            have hmono : Real.cos (Real.pi / 4) ≤ Real.cos s :=
              Real.strictAntiOn_cos.antitoneOn ⟨hs.1.le, by linarith [Real.pi_pos]⟩
                ⟨by positivity, by linarith [Real.pi_pos]⟩ hs_lt.le
            rw [Real.cos_pi_div_four] at hmono
            have : (1 : ℝ) < Real.sqrt 2 := by
              rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
            linarith
          have hs_sin_pos : 0 < Real.sin s :=
            Real.sin_pos_of_pos_of_lt_pi hs.1 (lt_trans (lt_of_lt_of_le hs.2 (min_le_left _ _)) (by linarith [Real.pi_pos]))
          have hs_sin_le : Real.sin s ≤ 1 / (2 * κ) := (Real.sin_le hs.1.le).trans (hs.2.le.trans (min_le_right _ _))
          have hcoeff_q : 0 ≤ Real.cos s - Real.sin s * (dotV w' q / ‖tperp‖) := by
            have h1 : Real.sin s * (dotV w' q / ‖tperp‖) ≤ Real.sin s * κ := by
              apply mul_le_mul_of_nonneg_left _ hs_sin_pos.le
              have : dotV w' q / ‖tperp‖ ≤ |dotV w' q| / ‖tperp‖ :=
                div_le_div_of_nonneg_right (le_abs_self _) htp_norm.le
              linarith
            have h2 : Real.sin s * κ ≤ 1 / 2 := by
              have := mul_le_mul_of_nonneg_right hs_sin_le (by positivity : (0 : ℝ) ≤ κ)
              have hκne : κ ≠ 0 := by positivity
              have hsimp : 1 / (2 * κ) * κ = 1 / 2 := by field_simp
              linarith
            linarith
          refine (mem_affGe_zero_pair_iff hnc').mpr
            ⟨(Real.cos s - Real.sin s * (dotV w' q / ‖tperp‖)) * c, Real.sin s / ‖tperp‖,
              mul_nonneg hcoeff_q hc.le, div_nonneg hs_sin_pos.le htp_norm.le, ?_⟩
          have hrew : Real.cos s • q + Real.sin s • t =
              (Real.cos s - Real.sin s * (dotV w' q / ‖tperp‖)) • q + (Real.sin s / ‖tperp‖) • w' := by
            simp only [t, tperp, smul_sub, smul_smul, div_eq_mul_inv]
            module
          rw [hrew, hqvc]
          module
        · rw [Metric.mem_sphere, dist_zero_right]
          exact hnorm_cs dq dt dqt
      obtain ⟨q', hq'K, hlt'⟩ := hfirst_var dq dt dqt htp_pos ⟨δ, hδ_pos, hK_in⟩
      linarith [hqmax q' hq'K]
    have ha_pos : 0 < a := by
      rcases eq_or_lt_of_le ha with rfl | hp
      · exfalso
        have hb_pos : 0 < b := by
          rcases eq_or_lt_of_le hb with rfl | hp
          · exfalso; rw [zero_smul, zero_smul, add_zero] at hqeq; rw [hqeq, dotV_zero_left] at dq; norm_num at dq
          · exact hp
        exact hno_vtx (hEiV _ heEi w (by simp)) hb_pos (by simpa using hqeq)
      · exact hp
    have hb_pos : 0 < b := by
      rcases eq_or_lt_of_le hb with rfl | hp
      · exfalso
        exact hno_vtx (hEiV _ heEi u (by simp)) ha_pos (by simpa using hqeq)
      · exact hp
    -- Both `a > 0, b > 0`! Build unit tangent `t` to `{u, w}` at `q`: `tperp = w - dotV w q • q`.
    set tperp := w - dotV w q • q
    have htperp_ne : tperp ≠ 0 := by
      intro h0
      have hwq : w = dotV w q • q := sub_eq_zero.mp h0
      have hcr := congrArg (crossV u) hwq
      rw [hqeq, crossV_smul_right, crossV_add_right, crossV_smul_right, crossV_smul_right,
        crossV_self, smul_zero, zero_add, smul_smul] at hcr
      -- Wait: `w = c • (a • u + b • w)` implies `(1 - c * b) • w = (c * a) • u`, contradicting `¬ Collinear3 0 u w`!
      have hlin : (dotV w q * a) • u + (dotV w q * b - 1) • w = 0 := by
        have : dotV w q • (a • u + b • w) - w = 0 := sub_eq_zero.mpr (by rw [← hqeq, ← hwq])
        rw [← this]; module
      have hcw := congrArg (crossV · w) hlin
      simp only [crossV_add_left, crossV_smul_left, crossV_self, smul_zero, add_zero] at hcw
      have hz : crossV 0 w = 0 := by ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
      rw [hz] at hcw
      have hd0 : dotV w q * a = 0 := (smul_eq_zero.mp hcw).resolve_right (crossV_ne_zero_iff_not_collinear3.mpr hnc)
      have hdw0 : dotV w q = 0 := (mul_eq_zero.mp hd0).resolve_right ha_pos.ne'
      rw [hdw0, zero_smul] at hwq
      exact hnc (by rw [hwq]; exact collinear3_pair_left rfl)
    set t := (‖tperp‖)⁻¹ • tperp
    have htp_norm : 0 < ‖tperp‖ := norm_pos_iff.mpr htperp_ne
    have dt : dotV t t = 1 := by
      rw [show t = (‖tperp‖)⁻¹ • tperp from rfl, dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]; field_simp
    have dqt : dotV q t = 0 := by
      simp only [t, tperp, dotV_smul_right, dotV_sub_right, dotV_smul_right, dq, dotV_comm q w]; ring
    -- For `|s| < δ`, `cos s • q + sin s • t = c_u(s) • u + c_w(s) • w` has `c_u(s) > 0, c_w(s) > 0`, hence `∈ Ki`!
    set κ1 := |dotV w q| / ‖tperp‖ + 1
    set κ2 := (b * |dotV w q| + 1) / ‖tperp‖ + 1
    set δ := min (Real.pi / 4) (min (1 / (2 * κ1)) (b / (2 * κ2)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hK_two : ∀ s : ℝ, |s| < δ → Real.cos s • q + Real.sin s • t ∈ Ki := by
      intro s hs
      rw [hKi_def]
      refine ⟨Set.mem_biUnion heEi ?_, ?_⟩
      · have hs_abs_lt : |s| < Real.pi / 4 := lt_of_lt_of_le hs (min_le_left _ _)
        have hcos_gt : 1 / 2 < Real.cos s := by
          rw [← Real.cos_abs]
          have hmono : Real.cos (Real.pi / 4) ≤ Real.cos |s| :=
            Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg s, by linarith [Real.pi_pos]⟩
              ⟨by positivity, by linarith [Real.pi_pos]⟩ hs_abs_lt.le
          rw [Real.cos_pi_div_four] at hmono
          have : (1 : ℝ) < Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
          linarith
        have hsin_abs : |Real.sin s| ≤ |s| := Real.abs_sin_le_abs
        have hcu : 0 ≤ (Real.cos s - Real.sin s * (dotV w q / ‖tperp‖)) * a := by
          apply mul_nonneg _ ha_pos.le
          have h1 : |Real.sin s * (dotV w q / ‖tperp‖)| ≤ |s| * κ1 := by
            rw [abs_mul, abs_div, abs_of_pos htp_norm]
            exact mul_le_mul hsin_abs (by linarith) (by positivity) (abs_nonneg s)
          have h2 : |s| * κ1 ≤ 1 / 2 := by
            have hle : |s| ≤ 1 / (2 * κ1) := le_trans hs.le (le_trans (min_le_right _ _) (min_le_left _ _))
            have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ κ1)
            have hne : κ1 ≠ 0 := by positivity
            have hsimp : 1 / (2 * κ1) * κ1 = 1 / 2 := by field_simp
            linarith
          have h3 : Real.sin s * (dotV w q / ‖tperp‖) ≤ |Real.sin s * (dotV w q / ‖tperp‖)| := le_abs_self _
          linarith
        have hcw : 0 ≤ (Real.cos s - Real.sin s * (dotV w q / ‖tperp‖)) * b + Real.sin s / ‖tperp‖ := by
          have h1 : |Real.sin s * ((b * dotV w q - 1) / ‖tperp‖)| ≤ |s| * κ2 := by
            rw [abs_mul, abs_div, abs_of_pos htp_norm]
            have htri : |b * dotV w q - 1| ≤ b * |dotV w q| + 1 := by
              calc |b * dotV w q - 1| ≤ |b * dotV w q| + |1| := abs_sub _ _
                _ = b * |dotV w q| + 1 := by rw [abs_mul, abs_of_pos hb_pos, abs_one]
            have hdiv : |b * dotV w q - 1| / ‖tperp‖ ≤ κ2 := by
              have := div_le_div_of_nonneg_right htri htp_norm.le; linarith
            exact mul_le_mul hsin_abs hdiv (by positivity) (abs_nonneg s)
          have h2 : |s| * κ2 ≤ b / 2 := by
            have hle : |s| ≤ b / (2 * κ2) := le_trans hs.le (le_trans (min_le_right _ _) (min_le_right _ _))
            have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ κ2)
            have hne : κ2 ≠ 0 := by positivity
            have hsimp : b / (2 * κ2) * κ2 = b / 2 := by field_simp
            linarith
          have h3 : Real.sin s * ((b * dotV w q - 1) / ‖tperp‖) ≤ |Real.sin s * ((b * dotV w q - 1) / ‖tperp‖)| := le_abs_self _
          have h4 : (Real.cos s - Real.sin s * (dotV w q / ‖tperp‖)) * b + Real.sin s / ‖tperp‖ =
              Real.cos s * b - Real.sin s * ((b * dotV w q - 1) / ‖tperp‖) := by ring
          rw [h4]; nlinarith
        refine (mem_affGe_zero_pair_iff hnc).mpr ⟨_, _, hcu, hcw, ?_⟩
        have hrew : Real.cos s • q + Real.sin s • t =
            (Real.cos s - Real.sin s * (dotV w q / ‖tperp‖)) • q + (Real.sin s / ‖tperp‖) • w := by
          simp only [t, tperp, smul_sub, smul_smul, div_eq_mul_inv]
          module
        rw [hrew, hqeq]
        module
      · rw [Metric.mem_sphere, dist_zero_right]
        exact hnorm_cs dq dt dqt
    -- First-order optimality forces `dotV t p = 0`!
    have htp0 : dotV t p = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hnt : 0 < dotV (-t) p := by rw [dotV_neg_left]; linarith
        have dnt : dotV (-t) (-t) = 1 := by rw [dotV_neg_left, dotV_neg_right, neg_neg, dt]
        have dqnt : dotV q (-t) = 0 := by rw [dotV_neg_right, dqt, neg_zero]
        obtain ⟨q', hq'K, hlt'⟩ := hfirst_var dq dnt dqnt hnt ⟨δ, hδ_pos, fun s hs => by
          have h := hK_two (-s) (by rw [abs_neg, abs_of_pos hs.1]; exact hs.2)
          simpa [Real.cos_neg, Real.sin_neg, smul_neg, neg_smul] using h⟩
        linarith [hqmax q' hq'K]
      · obtain ⟨q', hq'K, hlt'⟩ := hfirst_var dq dt dqt hpos ⟨δ, hδ_pos, fun s hs =>
          hK_two s (by rw [abs_of_pos hs.1]; exact hs.2)⟩
        linarith [hqmax q' hq'K]
    exact ⟨t, dt, dqt, htp0, δ, hδ_pos, hK_two⟩
  -- Apply `hex_tangent` to BOTH `q1 ∈ K1` and `q2 ∈ K2`!
  have hV1_sub_V : ∀ v ∈ V1, v ∈ V := by
    rintro v ⟨d, hd, rfl⟩
    exact (fan_mem_of_edge hfan ((finite_dart1_fan hfan).mem_toFinset.mp (Finset.mem_coe.mp (hC1_sub_darts hd)))).1
  have hV2_sub_V : ∀ v ∈ V2, v ∈ V := by
    rintro v ⟨d, hd, rfl⟩
    exact (fan_mem_of_edge hfan ((finite_dart1_fan hfan).mem_toFinset.mp (Finset.mem_coe.mp hd.1))).1
  have hE1_E : E1 ⊆ E := fun _ h => h.1
  have hE2_E : E2 ⊆ E := fun _ h => h.1
  obtain ⟨t1, dt1, dq1t1, dt1q2, δ1, hδ1, hK1_arc⟩ :=
    hex_tangent hE1_E hE1_V1 hV1_sub_V hE1_all rfl hq1 dq1 dq2 hgt_neg1 hlt1
      (fun q' hq' => hmax (Set.mk_mem_prod hq' hq2))
  obtain ⟨t2, dt2, dq2t2, dt2q1, δ2, hδ2, hK2_arc⟩ :=
    hex_tangent hE2_E hE2_V2 hV2_sub_V hE2_all rfl hq2 dq2 dq1
      (by rwa [dotV_comm]) (by rwa [dotV_comm])
      (fun q' hq' => by rw [dotV_comm q' q1, dotV_comm q2 q1]; exact hmax (Set.mk_mem_prod hq1 hq'))
  -- Since `q1, q2` are linearly independent, both `t1` and `t2` are unit vectors parallel to `crossV q1 q2`,
  -- so `t2 = t1` or `t2 = -t1`!
  have hcr_ne : crossV q1 q2 ≠ 0 := by
    intro h0
    have hsq : dotV (crossV q1 q2) (crossV q1 q2) = 0 := by rw [h0, dotV_zero_left]
    rw [crossV_dot_lagrange, dq1, dq2, dotV_comm q2 q1] at hsq
    nlinarith
  have hpar : ∀ t : V3, dotV t t = 1 → dotV q1 t = 0 → dotV q2 t = 0 →
      t = (dotV (crossV q1 q2) t / dotV (crossV q1 q2) (crossV q1 q2)) • crossV q1 q2 := by
    intro t _ h1 h2
    have hcr := cramer_3d q1 q2 (crossV q1 q2) t
    have ha : dotV (crossV q2 (crossV q1 q2)) t = 0 := by
      rw [crossV_anticomm q2, dotV_neg_left, crossV_crossV_left, dotV_sub_left, dotV_smul_left,
        dotV_smul_left, h1, h2]; ring
    have hb : dotV (crossV (crossV q1 q2) q1) t = 0 := by
      rw [crossV_crossV_left, dotV_sub_left, dotV_smul_left, dotV_smul_left, h1, h2]; ring
    rw [ha, hb, zero_smul, zero_smul, zero_add, zero_add] at hcr
    have hpos := dotV_self_pos hcr_ne
    have hinv := congrArg ((dotV (crossV q1 q2) (crossV q1 q2))⁻¹ • ·) hcr
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, smul_smul] at hinv
    exact hinv.trans (by rw [div_eq_inv_mul])
  have ht1_par := hpar t1 dt1 dq1t1 (by rw [dotV_comm]; exact dt1q2)
  have ht2_par := hpar t2 dt2 (by rw [dotV_comm]; exact dt2q1) dq2t2
  set c1 := dotV (crossV q1 q2) t1 / dotV (crossV q1 q2) (crossV q1 q2)
  set c2 := dotV (crossV q1 q2) t2 / dotV (crossV q1 q2) (crossV q1 q2)
  have hc1_sq : c1 ^ 2 * dotV (crossV q1 q2) (crossV q1 q2) = 1 := by
    have := dt1; conv_lhs at this => rw [ht1_par]
    rw [dotV_smul_left, dotV_smul_right] at this; linarith
  have hc2_sq : c2 ^ 2 * dotV (crossV q1 q2) (crossV q1 q2) = 1 := by
    have := dt2; conv_lhs at this => rw [ht2_par]
    rw [dotV_smul_left, dotV_smul_right] at this; linarith
  have hc_eq : c1 = c2 ∨ c1 = -c2 := by
    have hsq : c1 ^ 2 = c2 ^ 2 := mul_right_cancel₀ (dotV_self_pos hcr_ne).ne' (hc1_sq.trans hc2_sq.symm)
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  -- Second variation! Pick `s = min (δ1 / 2) (min (δ2 / 2) (Real.pi / 4)) > 0`!
  set s := min (δ1 / 2) (min (δ2 / 2) (Real.pi / 4))
  have hs_pos : 0 < s := lt_min (half_pos hδ1) (lt_min (half_pos hδ2) (by positivity))
  have hs1 : |s| < δ1 := by rw [abs_of_pos hs_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ1)
  have hs2 : |s| < δ2 := by rw [abs_of_pos hs_pos]; exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hδ2)
  have hsin_pos : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi hs_pos (lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith [Real.pi_pos]))
  have hq1s : Real.cos s • q1 + Real.sin s • t1 ∈ K1 := hK1_arc s hs1
  have hq2s : Real.cos s • q2 + Real.sin s • t1 ∈ K2 := by
    rcases hc_eq with h | h
    · have ht12 : t1 = t2 := by rw [ht1_par, ht2_par, h]
      rw [ht12]; exact hK2_arc s hs2
    · have ht12 : t1 = -t2 := by rw [ht1_par, ht2_par, h, neg_smul]
      have h' := hK2_arc (-s) (by rwa [abs_neg])
      have heq : Real.cos s • q2 + Real.sin s • t1 = Real.cos (-s) • q2 + Real.sin (-s) • t2 := by
        rw [Real.cos_neg, Real.sin_neg, ht12, smul_neg, neg_smul]
      rw [heq]; exact h'
  have hdot_s : dotV (Real.cos s • q1 + Real.sin s • t1) (Real.cos s • q2 + Real.sin s • t1) =
      dotV q1 q2 + Real.sin s ^ 2 * (1 - dotV q1 q2) := by
    rw [dotV_add_left, dotV_add_right, dotV_add_right,
      dotV_smul_left, dotV_smul_left, dotV_smul_left, dotV_smul_left,
      dotV_smul_right, dotV_smul_right, dotV_smul_right, dotV_smul_right,
      dq1t1, dt1q2, dt1]
    have hcs := Real.sin_sq_add_cos_sq s
    nlinarith
  have hle_max : dotV (Real.cos s • q1 + Real.sin s • t1) (Real.cos s • q2 + Real.sin s • t1) ≤ dotV q1 q2 :=
    hmax (Set.mk_mem_prod hq1s hq2s)
  rw [hdot_s] at hle_max
  nlinarith [sq_pos_of_pos hsin_pos]

/-- **FINAL PILOT THEOREM (`PIIJBJK` → `planar_hypermap` via Discrete Gauss–Bonnet)**:
For ANY fully-surrounded fan `(V, E)` (`FAN 0 V E` + `fullySurrounded V E`),
`(hypermapOfFan 0 V E hfan).Planar` holds directly — ZERO `Planarity*`, ZERO `Conforming*`,
ZERO `TopologyFan`, ZERO `FANADD`, ZERO Jordan Curve Theorem! -/
theorem planar_hypermapOfFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    (hypermapOfFan 0 V E hfan).Planar := by
  obtain ⟨hcard, h80⟩ := (fullySurrounded_iff_card_fan80 hfan).mp hfs
  unfold Hypermap.Planar
  rw [euler_comb_hypermapOfFan hfan hcard h80,
    numberOfComponents_hypermapOfFan_eq_one hfan hcard h80]

/-- Combined Pilot B5 Summary Theorem exporting ALL 4 live contracts of `Planarity*` + `Conforming*`:
1. `H.Planar` (`PIIJBJK` / Euler formula `|V| - |E| + |F| = 2`)
2. `H.Simple` (`SRPRNPL`)
3. `∀ f ∈ H.faceSet, 3 ≤ f.ncard ∧ sol 0 (faceCone f) = 2π + ∑ᶠ d ∈ f, (azimFan 0 V E d.1 d.2 - π)` (Girard)
4. `∑ᶠ f ∈ H.faceSet, sol 0 (faceCone f) = 4π` (`SUM_SOL_IN_FACE_SET_EQ_4PI`)
5. Bijection `f ↦ faceCone f` from `H.faceSet` onto `topologicalComponentYfan 0 V E` (`conformingBijectionFan` + `conformingHalfSpaceFan`). -/
theorem fullySurrounded_gauss_bonnet_suite {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : fullySurrounded V E) :
    let H := hypermapOfFan 0 V E hfan
    H.Planar ∧
    H.Simple ∧
    (∀ f ∈ H.faceSet, 3 ≤ f.ncard ∧
      sol 0 (faceCone f) = 2 * Real.pi + ∑ᶠ d ∈ f, (azimFan 0 V E d.1 d.2 - Real.pi)) ∧
    (∑ᶠ f ∈ H.faceSet, sol 0 (faceCone f)) = 4 * Real.pi ∧
    (∀ U ∈ topologicalComponentYfan 0 V E, ∃! f, f ∈ H.faceSet ∧ U = faceCone f) := by
  obtain ⟨hcard, h80⟩ := (fullySurrounded_iff_card_fan80 hfan).mp hfs
  exact ⟨planar_hypermapOfFan hfan hfs,
    simple_hypermapOfFan hfan hcard h80,
    fun f hf => ⟨face_ncard_ge_three hfan hcard h80 hf, sol_faceCone_eq_girard hfan hcard h80 hf⟩,
    sum_sol_faceCone_eq_four_pi hfan hcard h80,
    (faceCone_bijection_components hfan hcard h80).2⟩

end Kepler.Text.Fan.GaussBonnet
