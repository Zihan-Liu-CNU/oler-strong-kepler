module

public import Kepler.Geom.Aff
public import Kepler.Text.Packing.PackDefs.Defs
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# Kepler.Text.Fan.ContraFan.Basic

Foundational definitions and three-point geometric lemmas for the `CKQOWSA` fan
construction (`(V, ESTD V)` on `ballAnnulus`): `ESTD`, `inBallAnnulus`,
explicit `affGe {0}` characterizations (`affGe_0_1_char`, `affGe_0_2_char`),
annulus non-collinearity, and `LEMMA_3_POINTS_FINAL`.

HOL provenance: `tame/CKQOWSA.hl`, `tame/CKQOWSA_3.hl`, `tame/CKQOWSA_4.hl`.
-/

@[expose] public section

open Kepler.Geom
open Kepler.Text
open Kepler
open Set Metric
open Classical

namespace Kepler.Text.ContraFan

/-! ## Basic Definitions (`ESTD` and `ballAnnulus` Bounds) -/

/-- HOL `ESTD`（`tame/tame_defs.hl:191-192`）。与 `Kepler.Text.TameLp.ESTD`、
`Kepler.Assembly.ESTD` 同体（definitional unfolding 可互换）。 -/
def ESTD (V : Set V3) : Set (Set V3) :=
  {e | ∃ v w : V3, e = {v, w} ∧ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w ≤ 2 * h0}

theorem mem_ESTD {V : Set V3} {e : Set V3} :
    e ∈ ESTD V ↔ ∃ v w : V3, e = {v, w} ∧ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w ≤ 2 * h0 :=
  Iff.rfl

/-- HOL `in_ball_annulus`（CKQOWSA_3.hl:33-34）。 -/
theorem inBallAnnulus {v : V3} (hv : v ∈ ballAnnulus) : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 := by
  simp only [ballAnnulus, Set.mem_diff, Set.mem_singleton_iff, mem_closedBall, mem_ball,
    dist_zero_right, not_lt] at hv
  exact ⟨hv.2, hv.1⟩

/-- HOL `h0`（pack_defs.hl:147）的数值。 -/
theorem two_h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]

/-! ## Explicit Characterization of `affGe {0}`

HOL provenance: `aff_ge_0_2` (`CKQOWSA_3.hl:115-142`), `HALFLINE`, and
`points_in_aff_ge_0_2` (`CKQOWSA_4.hl:313-336`). The singleton case holds
unconditionally; the two-point case requires nonzero endpoints. -/

private theorem fin_sum_two {M : Type*} [AddCommMonoid M] {g : V3 → M} {a b : V3}
    (hne : a ≠ b) :
    ∑ z ∈ ({a, b} : Finset V3), g z = g a + g b := by
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]

theorem fin_sum_three {M : Type*} [AddCommMonoid M] {g : V3 → M} {a b c : V3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ z ∈ ({a, b, c} : Finset V3), g z = g a + g b + g c := by
  rw [Finset.sum_insert (by simp [hab, hac] : (a : V3) ∉ ({b, c} : Finset V3)),
    fin_sum_two hbc, add_assoc]

/-- `y ∈ affGe {0} {v}` 的显式刻画（HOL `HALFLINE`/`AFF_GE_1_1` 在 `x = 0`
的组合形式；无条件版：v = 0 时两侧同为 `y = 0`）。 -/
theorem affGe_0_1_char (v y : V3) :
    y ∈ affGe {0} ({v} : Set V3) ↔ ∃ t : ℝ, 0 ≤ t ∧ y = t • v := by
  simp only [affGe, Set.mem_setOf_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hsum, hpos, hone⟩
    by_cases h0v : (0:V3) = v
    · subst h0v
      have hS : hfin.toFinset = ({0} : Finset V3) := by
        ext z
        simp [Set.Finite.mem_toFinset] <;> tauto
      rw [hS, Finset.sum_singleton] at hsum
      exact ⟨0, le_refl 0, by rw [hsum]; simp⟩
    · have hS : hfin.toFinset = ({0, v} : Finset V3) := by
        ext z
        simp [Set.Finite.mem_toFinset] <;> tauto
      rw [hS, Finset.sum_insert (by simpa using h0v), Finset.sum_singleton] at hsum
      refine ⟨f v, hpos v (by simp), ?_⟩
      rw [hsum]
      simp
  · rintro ⟨t, ht, rfl⟩
    by_cases h0v : (0:V3) = v
    · subst h0v
      have hfin0 : (({0} : Set V3) ∪ {0} : Set V3).Finite := Set.toFinite _
      have hS : hfin0.toFinset = ({0} : Finset V3) := by
        ext z
        simp [Set.Finite.mem_toFinset] <;> tauto
      refine ⟨fun _ => 1, hfin0, ?_, ?_, ?_⟩
      · rw [hS]
        simp
      · intro z _
        simp
      · rw [hS]
        simp
    · have hfin0 : (({0} : Set V3) ∪ {v} : Set V3).Finite := Set.toFinite _
      have hS : hfin0.toFinset = ({0, v} : Finset V3) := by
        ext z
        simp [Set.Finite.mem_toFinset] <;> tauto
      refine ⟨fun z => if z = v then t else 1 - t, hfin0, ?_, ?_, ?_⟩
      · rw [hS, Finset.sum_insert (by simpa using h0v), Finset.sum_singleton]
        simp [h0v]
      · intro z hz
        have hzv : z = v := by simpa using hz
        simp [hzv, ht]
      · rw [hS, Finset.sum_insert (by simpa using h0v), Finset.sum_singleton]
        simp [h0v]

/-- `y ∈ affGe {0} {v1, v2}` 的显式二系数刻画（HOL `aff_ge_0_2`
CKQOWSA_3.hl:115-142 的组合形式；非退化假设与 HOL 一致）。 -/
theorem affGe_0_2_char {v1 v2 : V3} (h01 : v1 ≠ 0) (h02 : v2 ≠ 0) (h12 : v1 ≠ v2)
    (y : V3) :
    y ∈ affGe {0} ({v1, v2} : Set V3) ↔
      ∃ t1 t2 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ y = t1 • v1 + t2 • v2 := by
  simp only [affGe, Set.mem_setOf_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hsum, hpos, hone⟩
    have hS : hfin.toFinset = ({0, v1, v2} : Finset V3) := by
      ext z
      simp [Set.Finite.mem_toFinset] <;> tauto
    rw [hS, fin_sum_three (g := fun z => f z • z) (fun h => h01 h.symm)
      (fun h => h02 h.symm) h12] at hsum
    simp only [smul_zero, zero_add] at hsum
    exact ⟨f v1, f v2, hpos v1 (by simp), hpos v2 (by simp), by rw [hsum]⟩
  · rintro ⟨t1, t2, ht1, ht2, rfl⟩
    have hv01 : (0:V3) ≠ v1 := fun h => h01 h.symm
    have hv02 : (0:V3) ≠ v2 := fun h => h02 h.symm
    have hfin0 : (({0} : Set V3) ∪ {v1, v2} : Set V3).Finite := Set.toFinite _
    have hS : hfin0.toFinset = ({0, v1, v2} : Finset V3) := by
      ext z
      simp [Set.Finite.mem_toFinset] <;> tauto
    refine ⟨fun z => if z = v2 then t2 else if z = v1 then t1 else 1 - t1 - t2,
      hfin0, ?_, ?_, ?_⟩
    · rw [hS, fin_sum_three (g := fun z => (if z = v2 then t2 else if z = v1 then t1
          else 1 - t1 - t2) • z) (fun h => h01 h.symm) (fun h => h02 h.symm) h12]
      simp [hv01, hv02, h12]
    · intro z hz
      by_cases hz2 : z = v2
      · simp [hz2, ht2]
      · by_cases hz1 : z = v1
        · rw [hz1]
          simp [h12, ht1]
        · exact absurd hz (by simp [hz1, hz2])
    · rw [hS, fin_sum_three (g := fun z => if z = v2 then t2 else if z = v1 then t1
          else 1 - t1 - t2) (fun h => h01 h.symm) (fun h => h02 h.symm) h12]
      simp [hv01, hv02, h12] <;> ring

/-- `affGe {0} ∅ = {0}`（CKQOWSA.hl:115 的 `AFF_GE_EQ_AFFINE_HULL` +
`AFFINE_HULL_SING` 改写在 `x = 0` 的形式）。 -/
theorem affGe_0_empty : affGe {0} (∅ : Set V3) = {0} := by
  ext y
  simp only [affGe, Set.mem_setOf_eq, Affsign, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hfin, hsum, -, hone⟩
    have hS : hfin.toFinset = ({0} : Finset V3) := by
      ext z
      simp [Set.Finite.mem_toFinset] <;> tauto
    rw [hS, Finset.sum_singleton] at hsum
    rw [hsum]
    simp
  · intro hy
    have hfin0 : (({0} : Set V3) ∪ (∅ : Set V3)).Finite := Set.toFinite _
    have hS : hfin0.toFinset = ({0} : Finset V3) := by
      ext z
      simp [Set.Finite.mem_toFinset] <;> tauto
    refine ⟨fun _ => 1, hfin0, ?_, ?_, ?_⟩
    · rw [hS]
      simp [hy]
    · intro z hz
      simp at hz
    · rw [hS]
      simp

/-- `affGe {0}` 对第二参数的单调性（CKQOWSA.hl:205 `SUBSET_INTER_ABSORPTION`
分支所需；前提 `0 ∉ t'` 与用途匹配：t' 为 ESTD 边，端点在 annulus 中非零；
`hfin'` 为并集有限性——本仓库 `Affsign` 的显式有限化要求）。 -/
theorem affGe_0_subset {t t' : Set V3} (hsub : t ⊆ t') (h0t' : (0:V3) ∉ t')
    (hfin' : (({0} : Set V3) ∪ t').Finite) :
    affGe {0} t ⊆ affGe {0} t' := by
  rintro y ⟨f, hfin, hsum, hpos, hone⟩
  set g : V3 → ℝ := fun z => if z ∈ ({0} : Set V3) ∪ t then f z else 0 with hgdef
  have hSsub : hfin.toFinset ⊆ hfin'.toFinset := by
    intro z hz
    simp only [Set.Finite.mem_toFinset, Set.mem_union] at hz ⊢
    tauto
  have h1 : ∀ z ∈ hfin.toFinset, g z = f z := by
    intro z hz
    have hzt : z ∈ ({0} : Set V3) ∪ t := by
      simpa only [Set.Finite.mem_toFinset] using hz
    show (if z ∈ ({0} : Set V3) ∪ t then f z else 0) = f z
    rw [if_pos hzt]
  have hside : ∀ z ∈ hfin'.toFinset, z ∉ hfin.toFinset → g z • z = 0 := by
    intro z hz' hz
    have hzn : z ∉ ({0} : Set V3) ∪ t := by
      intro hcontra
      exact hz (by simpa only [Set.Finite.mem_toFinset] using hcontra)
    show (if z ∈ ({0} : Set V3) ∪ t then f z else 0) • z = 0
    rw [if_neg hzn, zero_smul]
  have hvec : ∑ w ∈ hfin.toFinset, g w • w = ∑ w ∈ hfin'.toFinset, g w • w :=
    Finset.sum_subset hSsub hside
  have hscal : ∑ w ∈ hfin.toFinset, g w = ∑ w ∈ hfin'.toFinset, g w :=
    Finset.sum_subset hSsub (fun z hz' hz => by
      have hzn : z ∉ ({0} : Set V3) ∪ t := fun h =>
        hz (by simpa only [Set.Finite.mem_toFinset] using h)
      show (if z ∈ ({0} : Set V3) ∪ t then f z else 0) = 0
      rw [if_neg hzn])
  refine ⟨g, hfin', ?_, ?_, ?_⟩
  · calc y = ∑ w ∈ hfin.toFinset, f w • w := hsum
      _ = ∑ w ∈ hfin.toFinset, g w • w :=
          Finset.sum_congr rfl fun z hz => by rw [← h1 z hz]
      _ = ∑ w ∈ hfin'.toFinset, g w • w := hvec
  · intro z hz
    by_cases hzt : z ∈ t
    · have hpz := hpos z hzt
      have hzt' : z ∈ ({0} : Set V3) ∪ t := Set.mem_union_right _ hzt
      show 0 ≤ (if z ∈ ({0} : Set V3) ∪ t then f z else 0)
      rw [if_pos hzt']
      exact hpz
    · have hz0 : z ≠ 0 := fun h => h0t' (h ▸ hz)
      have hzn : z ∉ ({0} : Set V3) ∪ t := fun h => by
        rcases Set.mem_union _ _ _ |>.1 h with h1 | h1
        · exact hz0 h1
        · exact hzt h1
      show 0 ≤ (if z ∈ ({0} : Set V3) ∪ t then f z else 0)
      rw [if_neg hzn]
  · calc ∑ w ∈ hfin'.toFinset, g w = ∑ w ∈ hfin.toFinset, g w := hscal.symm
      _ = ∑ w ∈ hfin.toFinset, f w := Finset.sum_congr rfl fun z hz => h1 z hz
      _ = 1 := hone

/-! ## Annulus Arithmetic Core and Non-Collinearity -/

/-- fan7_2 与 estd_non_collinear 共用的算术核：annulus 中两点若沿同一射线
（`v = c • w`，c ≥ 0）则违反距离约束。对应 CKQOWSA.hl:131-169 的
`REAL_LE_ADD2` 论证。 -/
theorem annulus_ray_absurd {v w : V3} (hv2 : 2 ≤ ‖v‖) (hw2 : 2 ≤ ‖w‖)
    (hvw2 : 2 ≤ dist v w) (hvup : ‖v‖ ≤ 2 * h0) (hwup : ‖w‖ ≤ 2 * h0)
    {c : ℝ} (hc : 0 ≤ c) (hvc : v = c • w) : False := by
  have hn_v : ‖v‖ = c * ‖w‖ := by
    rw [hvc, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  have hd_vw : dist v w = |c - 1| * ‖w‖ := by
    rw [hvc, dist_eq_norm]
    have hse : c • w - w = (c - 1) • w := by module
    rw [hse, norm_smul, Real.norm_eq_abs]
  rcases le_or_gt c 1 with h1 | h1
  · have hab : |c - 1| = 1 - c := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - c)]
    have hsum : ‖v‖ + dist v w = ‖w‖ := by rw [hn_v, hd_vw, hab]; ring
    have h4 : (4:ℝ) ≤ ‖v‖ + dist v w := by linarith
    have h252 : (2:ℝ) * h0 = 2.52 := two_h0
    linarith
  · have hab : |c - 1| = c - 1 := abs_of_nonneg (by linarith)
    have hsum : ‖w‖ + dist v w = ‖v‖ := by rw [hn_v, hd_vw, hab]; ring
    have h4 : (4:ℝ) ≤ ‖w‖ + dist v w := by linarith
    have h252 : (2:ℝ) * h0 = 2.52 := two_h0
    linarith

/-- HOL `dot_pos_lemma`（CKQOWSA_3.hl:1071-1105）：annulus 中距离 ≤ 2h0 的
两点内积为正。 -/
theorem dot_pos_lemma {v w : V3} (hv : v ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (hd : dist v w ≤ 2 * h0) : 0 < inner ℝ v w := by
  obtain ⟨hv2, -⟩ := inBallAnnulus hv
  obtain ⟨hw2, -⟩ := inBallAnnulus hw
  by_contra hcon
  push_neg at hcon
  have hsqv : (4:ℝ) ≤ ‖v‖ ^ 2 := by nlinarith [hv2]
  have hsqw : (4:ℝ) ≤ ‖w‖ ^ 2 := by nlinarith [hw2]
  have hkey : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * inner ℝ v w := by
    have h1 : ‖v - w‖ ^ 2 = inner ℝ (v - w) (v - w) := (real_inner_self_eq_norm_sq _).symm
    rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v w,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hdist : dist v w = ‖v - w‖ := dist_eq_norm v w
  have h1 : (8:ℝ) ≤ ‖v - w‖ ^ 2 := by rw [hkey]; linarith
  have h2 : dist v w ^ 2 ≤ (2 * h0) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
  rw [two_h0] at h2
  rw [← hdist] at h1
  linarith

/-- HOL `estd_non_collinear_lemma`（CKQOWSA_4.hl:45-53）：ESTD 边两端与原点
不共线（HOL 经 `COLLINEAR_BETWEEN_CASES` 归为 `REAL_ARITH`；此处经
`collinear_iff_exists_forall_eq_smul_vadd` 提取共线参数后归为三分支算术，
与 HOL 的 between 三分支逐一对应）。 -/
theorem estd_non_collinear_lemma {v w : V3} (hv : v ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (hd1 : 2 ≤ dist v w) (hd2 : dist v w ≤ 2 * h0) :
    ¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3)) := by
  obtain ⟨hv2, hvup⟩ := inBallAnnulus hv
  obtain ⟨hw2, hwup⟩ := inBallAnnulus hw
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, u, hall⟩ := hcol
  obtain ⟨r0, hr0⟩ := hall (0:V3) (by simp)
  obtain ⟨r1, hr1⟩ := hall v (by simp)
  obtain ⟨r2, hr2⟩ := hall w (by simp)
  simp only [vadd_eq_add] at hr0 hr1 hr2
  have hr0' : r0 • u + p₀ = 0 := by rw [hr0]
  have hvne0 : v ≠ 0 := by
    intro he
    rw [he, norm_zero] at hv2
    norm_num at hv2
  have hva : v = (r1 - r0) • u := by
    have h4 : p₀ = -(r0 • u) := eq_neg_of_add_eq_zero_right hr0'
    rw [hr1, h4]
    module
  have ha0 : r1 - r0 ≠ 0 := by
    intro he
    rw [he, zero_smul] at hva
    exact hvne0 hva
  have huv : u = (r1 - r0)⁻¹ • v := by rw [hva, inv_smul_smul₀ ha0]
  have hwt : w = ((r2 - r0) * (r1 - r0)⁻¹) • v := by
    have h4 : p₀ = -(r0 • u) := eq_neg_of_add_eq_zero_right hr0'
    rw [hr2, h4, hva, smul_smul]
    have hk : (r2 - r0) * (r1 - r0)⁻¹ * (r1 - r0) = r2 - r0 := by
      field_simp
    rw [hk, sub_smul]
    abel
  have hn_w : ‖w‖ = |(r2 - r0) * (r1 - r0)⁻¹| * ‖v‖ := by
    rw [hwt, norm_smul, Real.norm_eq_abs]
  have hd : dist v w = |1 - (r2 - r0) * (r1 - r0)⁻¹| * ‖v‖ := by
    rw [hwt, dist_eq_norm]
    have hse : v - ((r2 - r0) * (r1 - r0)⁻¹) • v =
        (1 - (r2 - r0) * (r1 - r0)⁻¹) • v := by module
    rw [hse, norm_smul, Real.norm_eq_abs]
  rcases lt_trichotomy ((r2 - r0) * (r1 - r0)⁻¹ : ℝ) 0 with ht | ht | ht
  · have h1 : |(r2 - r0) * (r1 - r0)⁻¹| = -((r2 - r0) * (r1 - r0)⁻¹) := abs_of_neg ht
    have h2 : |1 - (r2 - r0) * (r1 - r0)⁻¹| = 1 - (r2 - r0) * (r1 - r0)⁻¹ :=
      abs_of_pos (by linarith)
    have hdn : dist v w = ‖v‖ + ‖w‖ := by rw [hd, hn_w, h1, h2]; ring
    have h4 : (4:ℝ) ≤ ‖v‖ + ‖w‖ := by linarith
    have h252 : (2:ℝ) * h0 = 2.52 := two_h0
    linarith
  · -- t = 0：w = 0，与 annulus 下界矛盾
    rw [ht, zero_smul] at hwt
    rw [hwt, norm_zero] at hw2
    norm_num at hw2
  · -- 0 < t：分 0 < t ≤ 1 与 1 < t 两段
    rcases le_or_gt ((r2 - r0) * (r1 - r0)⁻¹) 1 with hle | hgt
    · -- 0 < t ≤ 1：dist = ‖v‖ - ‖w‖ ≤ 2h0 - 2 < 2
      have h1 : |(r2 - r0) * (r1 - r0)⁻¹| = (r2 - r0) * (r1 - r0)⁻¹ :=
        abs_of_nonneg (le_of_lt ht)
      have h2 : |1 - (r2 - r0) * (r1 - r0)⁻¹| = 1 - (r2 - r0) * (r1 - r0)⁻¹ :=
        abs_of_nonneg (by linarith)
      have hwn : ‖w‖ = (r2 - r0) * (r1 - r0)⁻¹ * ‖v‖ := by rw [hn_w, h1]
      have hdn : dist v w = ‖v‖ - ‖w‖ := by rw [hd, h2, hwn]; ring
      have h252 : (2:ℝ) * h0 = 2.52 := two_h0
      linarith
    · -- 1 < t：dist = ‖w‖ - ‖v‖ ≤ 2h0 - 2 < 2
      have h1 : |(r2 - r0) * (r1 - r0)⁻¹| = (r2 - r0) * (r1 - r0)⁻¹ :=
        abs_of_nonneg (by linarith : (0:ℝ) ≤ (r2 - r0) * (r1 - r0)⁻¹)
      have h2 : |1 - (r2 - r0) * (r1 - r0)⁻¹| = (r2 - r0) * (r1 - r0)⁻¹ - 1 := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith : (0:ℝ) ≤ (r2 - r0) * (r1 - r0)⁻¹ - 1)]
      have hwn : ‖w‖ = (r2 - r0) * (r1 - r0)⁻¹ * ‖v‖ := by rw [hn_w, h1]
      have hdn : dist v w = ‖w‖ - ‖v‖ := by rw [hd, h2, hwn]; ring
      have h252 : (2:ℝ) * h0 = 2.52 := two_h0
      linarith

/-! ## Three-Point Geometric Core (`LEMMA_3_POINTS_FINAL`) -/

/-! ### Rational Angle Bounds for `LEMMA_3_POINTS_FINAL`

Uses cone-angle additivity `InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span`
together with pure rational cosine bounds (`cos ∠(v1,v3) ≤ 2719/3969`,
`cos ∠(v1,v2) ≥ 1031/7938`) and `2 * arccos(2719/3969) > arccos(1031/7938)`;
collinear degeneracies are ruled out by `annulus_ray_absurd`. -/

/-- 角点二次型引理：a, b ∈ [2, 2h0]（= [2, 63/25]）⟹
a² + b² − (5438/3969)·a·b ≤ 4。恒等变形 x = 63/25 − a、y = 63/25 − b 后
g = x² + y² − (5438/3969)xy − (100/63)(x+y)（常数项 2·(63/25)²·(1250/3969) = 4
恰相消），由 x² ≤ (13/25)x、y² ≤ (13/25)y、13/25 < 100/63 收口；
等号在角点 (63/25, 63/25)（即 r = 2h0、dist = 2）取到。 -/
private theorem quad_corner (a b : ℝ) (ha1 : (2:ℝ) ≤ a) (ha2 : a ≤ 2 * h0)
    (hb1 : (2:ℝ) ≤ b) (hb2 : b ≤ 2 * h0) :
    a * a + b * b - (5438:ℝ) / 3969 * a * b ≤ 4 := by
  rw [two_h0] at ha2 hb2
  have hkey : a * a + b * b - (5438:ℝ) / 3969 * a * b - 4
      = (63/25 - a) * (63/25 - a) + (63/25 - b) * (63/25 - b)
        - (5438:ℝ) / 3969 * (63/25 - a) * (63/25 - b)
        - (100:ℝ) / 63 * ((63/25 - a) + (63/25 - b)) := by
    field_simp
    ring
  have hx1 : (0:ℝ) ≤ 63/25 - a := by linarith
  have hx2 : 63/25 - a ≤ 13/25 := by linarith
  have hy1 : (0:ℝ) ≤ 63/25 - b := by linarith
  have hy2 : 63/25 - b ≤ 13/25 := by linarith
  have hp1 : (63/25 - a) * (63/25 - a) ≤ (13/25) * (63/25 - a) := by nlinarith
  have hp2 : (63/25 - b) * (63/25 - b) ≤ (13/25) * (63/25 - b) := by nlinarith
  have hp3 : (0:ℝ) ≤ (63/25 - a) * (63/25 - b) := by nlinarith
  have hp4 : (0:ℝ) ≤ (5438:ℝ) / 3969 * ((63/25 - a) * (63/25 - b)) :=
    mul_nonneg (by norm_num) hp3
  linarith [hkey, hp1, hp2, hp3, hp4]

/-- 短边角的下界：annulus 中 dist v w ≤ 2h0 ⟹ cos ∠(v,w) ≥ 1031/7938。
由余弦定理 inner = (‖v‖² + ‖w‖² − dist²)/2 ≥ (8 − (2h0)²)/2 与
‖v‖·‖w‖ ≤ (2h0)²，且 (1031/7938)·(2h0)² = (8 − (2h0)²)/2（角点等式）。 -/
private theorem cos_ge_1031 {v w : V3} (hv2 : (2:ℝ) ≤ ‖v‖) (hvup : ‖v‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwup : ‖w‖ ≤ 2 * h0) (hd : dist v w ≤ 2 * h0) :
    (1031:ℝ) / 7938 ≤ Real.cos (InnerProductGeometry.angle v w) := by
  rw [two_h0] at hvup hwup hd
  have hvpos : (0:ℝ) < ‖v‖ := by linarith
  have hwpos : (0:ℝ) < ‖w‖ := by linarith
  have hv4 : (4:ℝ) ≤ ‖v‖ ^ 2 := by nlinarith
  have hw4 : (4:ℝ) ≤ ‖w‖ ^ 2 := by nlinarith
  have hsq : (2.52:ℝ) ^ 2 = 6.3504 := by norm_num
  have e1 : (0:ℝ) ≤ (2.52 - ‖w‖) * ‖v‖ :=
    mul_nonneg (sub_nonneg.2 hwup) hvpos.le
  have e2 : (0:ℝ) ≤ (2.52 - ‖v‖) * 2.52 :=
    mul_nonneg (sub_nonneg.2 hvup) (by norm_num)
  have hab : ‖v‖ * ‖w‖ ≤ 2.52 * 2.52 := by linarith
  have hd2 : dist v w ^ 2 ≤ 6.3504 := le_trans (pow_le_pow_left₀ dist_nonneg hd 2)
    (le_of_eq hsq)
  have hkey : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * inner ℝ v w := by
    have h1 : ‖v - w‖ ^ 2 = inner ℝ (v - w) (v - w) := (real_inner_self_eq_norm_sq _).symm
    rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v w,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hdist : dist v w = ‖v - w‖ := dist_eq_norm v w
  have h2A : (8:ℝ) - 6.3504 ≤ 2 * inner ℝ v w := by
    have h1 : ‖v - w‖ ^ 2 = dist v w ^ 2 := by rw [hdist]
    linarith
  rw [InnerProductGeometry.cos_angle, le_div_iff₀ (mul_pos hvpos hwpos)]
  linarith

/-- 长距离角的上界：annulus 中 2 ≤ dist v w ⟹ cos ∠(v,w) ≤ 2719/3969。
由余弦定理 inner ≤ (‖v‖² + ‖w‖² − 4)/2 与 `quad_corner`
‖v‖² + ‖w‖² − (5438/3969)·‖v‖·‖w‖ ≤ 4 合成。 -/
private theorem cos_le_2719 {v w : V3} (hv2 : (2:ℝ) ≤ ‖v‖) (hvup : ‖v‖ ≤ 2 * h0)
    (hw2 : (2:ℝ) ≤ ‖w‖) (hwup : ‖w‖ ≤ 2 * h0) (hd : (2:ℝ) ≤ dist v w) :
    Real.cos (InnerProductGeometry.angle v w) ≤ (2719:ℝ) / 3969 := by
  have hvpos : (0:ℝ) < ‖v‖ := by linarith
  have hwpos : (0:ℝ) < ‖w‖ := by linarith
  have hkey : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * inner ℝ v w := by
    have h1 : ‖v - w‖ ^ 2 = inner ℝ (v - w) (v - w) := (real_inner_self_eq_norm_sq _).symm
    rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v w,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hdist : dist v w = ‖v - w‖ := dist_eq_norm v w
  have hd4 : (4:ℝ) ≤ dist v w ^ 2 := by nlinarith
  have hqc := quad_corner ‖v‖ ‖w‖ hv2 hvup hw2 hwup
  have h2A : 2 * inner ℝ v w ≤ (5438:ℝ) / 3969 * (‖v‖ * ‖w‖) := by
    have h1 : ‖v - w‖ ^ 2 = dist v w ^ 2 := by rw [hdist]
    linarith
  rw [InnerProductGeometry.cos_angle, div_le_iff₀ (mul_pos hvpos hwpos)]
  linarith

/-- 纯有理数角隙：2·arccos(2719/3969) > arccos(1031/7938)。
cos(2·arccos c₁) = 2c₁² − 1 = −967159/15753081 < 0 < 1031/7938，
再由 `Real.arccos_lt_arccos` 与 `Real.arccos_cos`（2·arccos c₁ ∈ [0, π]）折返。 -/
private theorem two_arccos_gt :
    Real.arccos ((1031:ℝ) / 7938) < 2 * Real.arccos ((2719:ℝ) / 3969) := by
  have hc1 : (2719:ℝ) / 3969 ≤ 1 := by norm_num
  have hc1m : -1 ≤ (2719:ℝ) / 3969 := by norm_num
  have hpos : (0:ℝ) ≤ 2719 / 3969 := by norm_num
  have hle : 2 * Real.arccos ((2719:ℝ) / 3969) ≤ Real.pi := by
    have h := Real.arccos_le_pi_div_two.2 hpos
    linarith
  have hge : (0:ℝ) ≤ 2 * Real.arccos ((2719:ℝ) / 3969) := by
    have h := Real.arccos_nonneg ((2719:ℝ) / 3969)
    linarith
  have hcos : Real.cos (2 * Real.arccos ((2719:ℝ) / 3969))
      = 2 * ((2719:ℝ) / 3969) ^ 2 - 1 := by
    rw [Real.cos_two_mul, Real.cos_arccos hc1m hc1]
  have hval : 2 * ((2719:ℝ) / 3969) ^ 2 - 1 < (1031:ℝ) / 7938 := by norm_num
  have hkey := Real.arccos_lt_arccos (x := 2 * ((2719:ℝ) / 3969) ^ 2 - 1)
    (y := (1031:ℝ) / 7938)
    (by linarith [sq_nonneg ((2719:ℝ) / 3969)]) hval (by norm_num)
  rwa [← hcos, Real.arccos_cos hge hle] at hkey

/-- HOL `LEMMA_3_POINTS_FINAL`（CKQOWSA_3.hl:1350-1356）：annulus 中三点，
第三点在锥内、两两距离约束 ⟹ 矛盾。
DISCHARGES：已真化（CF-3，2026-09-29，commit e9ee264a）——路线 B 绕开 HOL 连续
旋转链：`angle_eq_angle_add_add_angle_add_of_mem_span`（锥内角加法）+ 有理余弦界
（cos ≤ 2719/3969、cos ≥ 1031/7938，`quad_corner` 角点恒等）+ 退化三分支
`annulus_ray_absurd`；`#print axioms` 无 sorryAx。
HOL 原链（未走，存档备查）：`LEMMA_3_POINTS`（:1306）←
`lemma_3_points`（:1147，经 `dist_decreasing_ivt_lemma` :1106 的 IVT 论证）←
`rotation_lemma`（:828，连续旋转归约）← `triangle_height_lemma`（:283）、
`in_aff_ge_dist_lemma`（:327）、`in_aff_ge_dist_lower_bound`（:436）、
`rotation_dist_decrease`（:673）、`projection_lemma`（:42）等，约 1300 行。 -/
theorem LEMMA_3_POINTS_FINAL {v1 v2 v3 : V3}
    (hcone : v3 ∈ affGe {0} ({v1, v2} : Set V3))
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hd : dist v1 v2 ≤ 2 * h0) (hd13 : 2 ≤ dist v1 v3) (hd23 : 2 ≤ dist v2 v3) :
    False := by
  obtain ⟨ha1, hau1⟩ := inBallAnnulus hb1
  obtain ⟨ha2, hau2⟩ := inBallAnnulus hb2
  obtain ⟨ha3, hau3⟩ := inBallAnnulus hb3
  have hv1n : v1 ≠ 0 := by
    intro h; rw [h, norm_zero] at ha1; norm_num at ha1
  have hv2n : v2 ≠ 0 := by
    intro h; rw [h, norm_zero] at ha2; norm_num at ha2
  have hv3n : v3 ≠ 0 := by
    intro h; rw [h, norm_zero] at ha3; norm_num at ha3
  rcases eq_or_ne v1 v2 with hv12 | hv12
  · -- v1 = v2：v3 落在射线 v1 上，1D 算术反证
    subst hv12
    rw [Set.pair_eq_singleton] at hcone
    obtain ⟨t, ht0, hv3t⟩ := (affGe_0_1_char v1 v3).1 hcone
    have htp : (0:ℝ) < t := by
      rcases lt_or_eq_of_le ht0 with h | h
      · exact h
      · rw [← h, zero_smul] at hv3t
        exact absurd hv3t hv3n
    exact annulus_ray_absurd ha1 ha3 hd13 hau1 hau3 (le_of_lt (inv_pos.2 htp))
      (by rw [hv3t, inv_smul_smul₀ htp.ne'])
  · -- v1 ≠ v2：锥内二系数显式化
    obtain ⟨t1, t2, ht1, ht2, hv3t⟩ := (affGe_0_2_char hv1n hv2n hv12 v3).1 hcone
    rcases lt_or_eq_of_le ht1 with ht1p | ht10
    · rcases lt_or_eq_of_le ht2 with ht2p | ht20
      · -- 主分支：t1, t2 > 0，锥内角加法 + 纯有理数余弦界
        have hmem : v3 ∈ Submodule.span NNReal ({v1, v2} : Set V3) := by
          rw [Submodule.mem_span_pair]
          refine ⟨⟨t1, ht1p.le⟩, ⟨t2, ht2p.le⟩, ?_⟩
          show t1 • v1 + t2 • v2 = v3
          exact hv3t.symm
        have hsplit : InnerProductGeometry.angle v1 v2
            = InnerProductGeometry.angle v1 v3 + InnerProductGeometry.angle v3 v2 :=
          InnerProductGeometry.angle_eq_angle_add_add_angle_add_of_mem_span hv3n hmem
        have hBge : Real.arccos ((2719:ℝ) / 3969)
            ≤ InnerProductGeometry.angle v1 v3 := by
          have h1 : Real.arccos ((2719:ℝ) / 3969)
              ≤ Real.arccos (Real.cos (InnerProductGeometry.angle v1 v3)) :=
            Real.antitone_arccos (cos_le_2719 ha1 hau1 ha3 hau3 hd13)
          rwa [Real.arccos_cos (InnerProductGeometry.angle_nonneg v1 v3)
            (InnerProductGeometry.angle_le_pi v1 v3)] at h1
        have hCge : Real.arccos ((2719:ℝ) / 3969)
            ≤ InnerProductGeometry.angle v3 v2 := by
          have h1 : Real.arccos ((2719:ℝ) / 3969)
              ≤ Real.arccos (Real.cos (InnerProductGeometry.angle v2 v3)) :=
            Real.antitone_arccos (cos_le_2719 ha2 hau2 ha3 hau3 hd23)
          rw [Real.arccos_cos (InnerProductGeometry.angle_nonneg v2 v3)
            (InnerProductGeometry.angle_le_pi v2 v3), InnerProductGeometry.angle_comm
            v2 v3] at h1
          exact h1
        have hAge : InnerProductGeometry.angle v1 v2
            ≤ Real.arccos ((1031:ℝ) / 7938) := by
          have h1 : Real.arccos (Real.cos (InnerProductGeometry.angle v1 v2))
              ≤ Real.arccos ((1031:ℝ) / 7938) :=
            Real.antitone_arccos (cos_ge_1031 ha1 hau1 ha2 hau2 hd)
          rwa [Real.arccos_cos (InnerProductGeometry.angle_nonneg v1 v2)
            (InnerProductGeometry.angle_le_pi v1 v2)] at h1
        have hsum : 2 * Real.arccos ((2719:ℝ) / 3969)
            ≤ InnerProductGeometry.angle v1 v3 + InnerProductGeometry.angle v3 v2 := by
          linarith
        linarith [hsum, hsplit, hAge, two_arccos_gt]
      · -- t2 = 0：v3 在射线 v1 上
        have ht20' : t2 = 0 := ht20.symm
        simp only [ht20', zero_smul, add_zero] at hv3t
        exact annulus_ray_absurd ha1 ha3 hd13 hau1 hau3 (le_of_lt (inv_pos.2 ht1p))
          (by rw [hv3t, inv_smul_smul₀ ht1p.ne'])
    · -- t1 = 0：v3 在射线 v2 上
      have ht10' : t1 = 0 := ht10.symm
      simp only [ht10', zero_smul, zero_add] at hv3t
      have ht2p : (0:ℝ) < t2 := by
        rcases lt_or_eq_of_le ht2 with h | h
        · exact h
        · rw [← h, zero_smul] at hv3t
          exact absurd hv3t hv3n
      exact annulus_ray_absurd ha2 ha3 hd23 hau2 hau3 (le_of_lt (inv_pos.2 ht2p))
        (by rw [hv3t, inv_smul_smul₀ ht2p.ne'])


end Kepler.Text.ContraFan
