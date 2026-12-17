module

public import Kepler.Text.Fan.Topology.CyclicWedge

/-!
# Kepler.Text.Fan.Topology.WedgeDisjoint

`wedge3Fan` orbit wedges, pairwise disjointness of `aff` / `affGt` regions,
`VBTIKLP`, `IBZWFFH`, and `aff_ge_inter_aff_ge`.

HOL provenance: `fan/topology.hl:1237-2288`.
-/

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom
open Kepler.Text.Fan
open Complex

namespace TopologyInternal
end TopologyInternal
open TopologyInternal

variable {x v u w : V3} {V : Set V3} {E : Set (Set V3)}

/-! ## `wedge3Fan` and Orbit Wedges (`topology.hl:1237-1343`)

Orbit invariance (`IN2_ORBITS_FAN`), iterated-point properties, three-point
azimuth addition, `wedge3Fan` strict bounds, and `w_dart_eq_wedge3_fan`. -/

/-- HOL fan.hl:1056 `IN2_ORBITS_FAN`：σ-迭代保持边。 -/
theorem in2_orbits_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E) (i : ℕ) :
    {v, (sigmaFan x V E v)^[i] u} ∈ E := by
  have hu_soe : u ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  exact (properties_of_setOfEdge_fan x V E v _ hfan).mpr
    (iterates_mem_setOfEdge hfan v u hu_soe i)

/-- HOL fan.hl `remark_power_map_points`：迭代点全体性质
（边、共线、互异、仿射包外）。 -/
theorem remark_power_map_points (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (i : ℕ) :
    (sigmaFan x V E v)^[i] u ∈ setOfEdge v V E ∧
    {v, (sigmaFan x V E v)^[i] u} ∈ E ∧
    ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u) ∧
    x ≠ (sigmaFan x V E v)^[i] u ∧
    v ≠ (sigmaFan x V E v)^[i] u ∧
    (sigmaFan x V E v)^[i] u ∉
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) := by
  have hu_soe : u ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hw_soe : (sigmaFan x V E v)^[i] u ∈ setOfEdge v V E :=
    iterates_mem_setOfEdge hfan v u hu_soe i
  have hw_edge : {v, (sigmaFan x V E v)^[i] u} ∈ E :=
    (properties_of_setOfEdge_fan x V E v _ hfan).mpr hw_soe
  have hncw : ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u) :=
    fan_not_collinear hfan hw_edge
  have hxv : x ≠ v := by
    intro he
    exact fan_not_collinear hfan hvu
      (collinear3_of_eq (v := x) (w := v) (w1 := u) he.symm)
  constructor
  · exact hw_soe
  constructor
  · exact hw_edge
  constructor
  · exact hncw
  constructor
  · intro he
    exact hncw (collinear3_pair_left (v0 := x) (v1 := v) (x := (sigmaFan x V E v)^[i] u) he.symm)
  constructor
  · intro he
    exact hncw (collinear3_pair_right (v0 := x) (v1 := v) (x := (sigmaFan x V E v)^[i] u) he.symm)
  · intro hwa
    exact hncw ((collinear3_iff_mem_affineSpan hxv).mpr hwa)

/-- 三点角加法的标架核心：给定非共线，`azim x v u w2` 与
`azim x v u w1 + azim x v w1 w2` 相差 `n·2π`。 -/
private theorem azim_sum_core (hxv : v ≠ x) (hncu : ¬ Collinear3 x v u)
    (hnc1 : ¬ Collinear3 x v w1) (hnc2 : ¬ Collinear3 x v w2) :
    ∃ n : ℤ, azim x v u w2 =
      azim x v u w1 + azim x v w1 w2 + (n : ℝ) * (2 * Real.pi) := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v - x)
    (sub_ne_zero.mpr (fun he => hxv he))
  have hax : (v - x : V3) = dist v x • f3 := by
    rw [dist_eq_norm]
    exact halign
  obtain ⟨ψ, ru, r1, hru, hr1, hzu, hzw1⟩ := azim_frame_spec hncu hnc1 hon hax hxv
  obtain ⟨ψ2, ru2, r2, hru2, hr2, hzu2, hzw2⟩ := azim_frame_spec hncu hnc2 hon hax hxv
  obtain ⟨ψ', r1', r2', hr1', hr2', hzw1', hzw2'⟩ :=
    azim_frame_spec hnc1 hnc2 hon hax hxv
  have hψu : Complex.exp (((ψ : ℝ) : ℂ) * I)
      = Complex.exp (((ψ2 : ℝ) : ℂ) * I) :=
    exp_pos_mul_eq hru hru2 (hzu.symm.trans hzu2)
  have hE2 : Complex.exp ((((ψ + azim x v u w1 : ℝ) : ℂ)) * I)
      = Complex.exp (((ψ' : ℝ) : ℂ) * I) :=
    exp_pos_mul_eq hr1 hr1' (hzw1.symm.trans hzw1')
  have hE1' : Complex.exp ((((ψ2 + azim x v u w2 : ℝ) : ℂ)) * I)
      = Complex.exp ((((ψ' + azim x v w1 w2 : ℝ) : ℂ)) * I) :=
    exp_pos_mul_eq hr2 hr2' (hzw2.symm.trans hzw2')
  rw [exp_add_I, exp_add_I] at hE1'
  rw [exp_add_I] at hE2
  rw [hψu.symm] at hE1'
  rw [← hE2] at hE1'
  have hE3 : Complex.exp (((azim x v u w2 : ℝ) : ℂ) * I)
      = Complex.exp ((((azim x v u w1 + azim x v w1 w2 : ℝ) : ℂ)) * I) := by
    have hkey : Complex.exp (((ψ : ℝ) : ℂ) * I)
        * Complex.exp (((azim x v u w2 : ℝ) : ℂ) * I)
      = Complex.exp (((ψ : ℝ) : ℂ) * I)
        * Complex.exp ((((azim x v u w1 + azim x v w1 w2 : ℝ) : ℂ)) * I) := by
      rw [hE1', mul_assoc, ← exp_add_I]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hkey
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE3
  refine ⟨n, ?_⟩
  have hc2 : ((azim x v u w2 : ℝ) : ℂ) * Complex.I
      = ((((azim x v u w1 + azim x v w1 w2 : ℝ)
          + (n:ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
    rw [hn]
    push_cast
    ring
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc2

/-- HOL fan.hl:1698 `sum4_azim_fan`：三点角加法（`azim x v u w1 ≤
azim x v u w2` 版本，无 E 前提）。 -/
theorem sum4_azim_fan (hxv : v ≠ x) (hncu : ¬ Collinear3 x v u)
    (hnc1 : ¬ Collinear3 x v w1) (hnc2 : ¬ Collinear3 x v w2)
    (hle : azim x v u w1 ≤ azim x v u w2) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  obtain ⟨n, hc3⟩ := azim_sum_core hxv hncu hnc1 hnc2
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  have hr1'0 : (0:ℝ) ≤ azim x v u w1 := azim_nonneg x v u w1
  have hr2'0 : (0:ℝ) ≤ azim x v w1 w2 := azim_nonneg x v w1 w2
  have hr3'0 : (0:ℝ) ≤ azim x v u w2 := azim_nonneg x v u w2
  have hr3'1 : azim x v u w2 < 2 * Real.pi := azim_lt_two_pi x v u w2
  have hφ1 : azim x v w1 w2 < 2 * Real.pi := azim_lt_two_pi x v w1 w2
  rcases Int.lt_trichotomy n 0 with hneg | hzero | hpos
  · exfalso
    have hle2 : ((n:ℤ) : ℝ) ≤ -1 := by
      have := (by omega : (n : ℤ) ≤ -1)
      exact_mod_cast this
    have hmul : (n:ℝ) * (2 * Real.pi) ≤ (-1:ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hle2 h2pi.le
    linarith
  · rw [hzero] at hc3
    simp only [Int.cast_zero, zero_mul, add_zero] at hc3
    exact hc3
  · exfalso
    have hge : ((n:ℤ) : ℝ) ≥ 1 := by
      have := (by omega : (n : ℤ) ≥ 1)
      exact_mod_cast this
    have hmul : (n:ℝ) * (2 * Real.pi) ≥ (1:ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hge h2pi.le
    linarith

/-- HOL fan.hl:1597 `sum3_azim_fan`：三点角加法（`azim x v u w1 +
azim x v w1 w2 < 2π` 版本）。 -/
theorem sum3_azim_fan (hxv : v ≠ x) (hncu : ¬ Collinear3 x v u)
    (hnc1 : ¬ Collinear3 x v w1) (hnc2 : ¬ Collinear3 x v w2)
    (hlt : azim x v u w1 + azim x v w1 w2 < 2 * Real.pi) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  obtain ⟨n, hc3⟩ := azim_sum_core hxv hncu hnc1 hnc2
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  have hr1'0 : (0:ℝ) ≤ azim x v u w1 := azim_nonneg x v u w1
  have hr2'0 : (0:ℝ) ≤ azim x v w1 w2 := azim_nonneg x v w1 w2
  have hr3'0 : (0:ℝ) ≤ azim x v u w2 := azim_nonneg x v u w2
  have hr3'1 : azim x v u w2 < 2 * Real.pi := azim_lt_two_pi x v u w2
  rcases Int.lt_trichotomy n 0 with hneg | hzero | hpos
  · exfalso
    have hle2 : ((n:ℤ) : ℝ) ≤ -1 := by
      have := (by omega : (n : ℤ) ≤ -1)
      exact_mod_cast this
    have hmul : (n:ℝ) * (2 * Real.pi) ≤ (-1:ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hle2 h2pi.le
    linarith
  · rw [hzero] at hc3
    simp only [Int.cast_zero, zero_mul, add_zero] at hc3
    exact hc3
  · exfalso
    have hge : ((n:ℤ) : ℝ) ≥ 1 := by
      have := (by omega : (n : ℤ) ≥ 1)
      exact_mod_cast this
    have hmul : (n:ℝ) * (2 * Real.pi) ≥ (1:ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hge h2pi.le
    linarith

/-- HOL topology.hl:1237 `wedge3_fan`：if_azims 严格上/下界间的楔形
（开区间版 wedge2）。 -/
noncomputable def wedge3Fan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3)
    (i : ℕ) : Set V3 :=
  {y | ifAzimsFan x V E v u i < azim x v u y ∧
    azim x v u y < ifAzimsFan x V E v u (i + 1) ∧ y ∈ complementSet x v}

/-- HOL fan.hl:1755 `sum5_azim_fan`：三点角加法（`azim x v w1 w2 ≤
azim x v u w2` 版本，无 E 前提）。 -/
theorem sum5_azim_fan (hxv : v ≠ x) (hncu : ¬ Collinear3 x v u)
    (hnc1 : ¬ Collinear3 x v w1) (hnc2 : ¬ Collinear3 x v w2)
    (hle : azim x v w1 w2 ≤ azim x v u w2) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  obtain ⟨n, hc3⟩ := azim_sum_core hxv hncu hnc1 hnc2
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  have hr1'0 : (0:ℝ) ≤ azim x v u w1 := azim_nonneg x v u w1
  have hr1'1 : azim x v u w1 < 2 * Real.pi := azim_lt_two_pi x v u w1
  have hr2'0 : (0:ℝ) ≤ azim x v w1 w2 := azim_nonneg x v w1 w2
  have hr3'1 : azim x v u w2 < 2 * Real.pi := azim_lt_two_pi x v u w2
  rcases Int.lt_trichotomy n 0 with hneg | hzero | hpos
  · exfalso
    have hle2 : ((n:ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : (n : ℤ) ≤ -1)
    have hmul : (n:ℝ) * (2 * Real.pi) ≤ (-1:ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hle2 h2pi.le
    linarith [hle, hc3, hr1'1, hmul]
  · rw [hzero] at hc3
    simp only [Int.cast_zero, zero_mul, add_zero] at hc3
    exact hc3
  · exfalso
    have hge : ((n:ℤ) : ℝ) ≥ 1 := by exact_mod_cast (by omega : (n : ℤ) ≥ 1)
    have hmul : (n:ℝ) * (2 * Real.pi) ≥ (1:ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hge h2pi.le
    linarith [hr1'0, hr2'0, hr3'1, hmul, hc3]

/-- `i < CARD(soe)` 时 `ifAzims i = azim x v u (σ^i u)`（定义直接）。 -/
theorem ifAzimsFan_eq_azim (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3)
    (i : ℕ) (hin : i < (setOfEdge v V E).ncard) :
    ifAzimsFan x V E v u i = azim x v u ((sigmaFan x V E v)^[i] u) := by
  rw [ifAzimsFan, if_neg (by omega)]

/-- `w_dart_fan x V E (x,v,pm i,pm(SUC i))`（CARD > 1 时）展开为
`wedge x v (pm i) (pm(SUC i))`。 -/
theorem wDartFan_of_ncard_gt_one (hfan : FAN x V E) {v u : V3} (hvu : {v, u} ∈ E)
    (hcard : 1 < (setOfEdge v V E).ncard) (i : ℕ) :
    wDartFan x V E (x, v, (sigmaFan x V E v)^[i] u, (sigmaFan x V E v)^[i + 1] u)
      = wedge x v ((sigmaFan x V E v)^[i] u) ((sigmaFan x V E v)^[i + 1] u) := by
  rw [wDartFan, if_pos hcard]
  congr 2
  rw [Function.iterate_succ_apply']

/-- `i < CARD` 时 pm i 与 pm(SUC i) 的非共线（remark_power_map_points）。 -/
private theorem pm_noncollinear (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hin : i < (setOfEdge v V E).ncard) :
    ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u) :=
  (remark_power_map_points hfan hvu i).2.2.1

/-- `x ≠ v`（FAN 下的非退化，fan_not_collinear 的分量）。 -/
theorem TopologyInternal.fan_x_ne_v (hfan : FAN x V E) (hvu : {v, u} ∈ E) : x ≠ v := by
  intro he
  exact fan_not_collinear hfan hvu
    (collinear3_of_eq (v := x) (w := v) (w1 := u) he.symm)

/-- 非共线点与补集的互化（x ≠ v 时）。 -/
private theorem mem_complementSet_iff_noncollinear (hfan : FAN x V E)
    (hvu : {v, u} ∈ E) (y : V3) :
    y ∈ complementSet x v ↔ ¬ Collinear3 x v y := by
  have hxv : x ≠ v := fan_x_ne_v hfan hvu
  constructor
  · exact complementSet_noncollinear hxv
  · intro hnc
    intro hyaff
    exact hnc ((collinear3_iff_mem_affineSpan hxv).mpr hyaff)

/-- `azim_compl` when the azim is known nonzero: avoids the `ite` wrapper
and the expensive `rw [if_neg h]` tactic. -/
private theorem azim_compl_ne_zero {z w w1 w2 : V3}
    (hnc1 : ¬ Collinear3 z w w1) (hnc2 : ¬ Collinear3 z w w2)
    (h : azim z w w1 w2 ≠ 0) :
    azim z w w2 w1 = 2 * Real.pi - azim z w w1 w2 := by
  rw [azim_compl hnc1 hnc2, if_neg h]

/-- 三点角分解的换底引理（sum4）：`azim x v u y = azim x v u (pm i) + azim x v (pm i) y`
（给定 `azim x v u (pm i) ≤ azim x v u y`）。 -/
private theorem azim_translate_le (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hin : i < (setOfEdge v V E).ncard) (y : V3)
    (hyncol : ¬ Collinear3 x v y)
    (hle : azim x v u ((sigmaFan x V E v)^[i] u) ≤ azim x v u y) :
    azim x v u y =
      azim x v u ((sigmaFan x V E v)^[i] u) +
        azim x v ((sigmaFan x V E v)^[i] u) y := by
  have hnc_pm : ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u) := pm_noncollinear hfan hvu hin
  have hncu : ¬ Collinear3 x v u := fan_not_collinear hfan hvu
  have hvx : v ≠ x := (fan_x_ne_v hfan hvu).symm
  exact sum4_azim_fan hvx hncu hnc_pm hyncol hle

/-- 三点角分解（`azim x v u (pm i) + azim x v (pm i) y < 2π` 时，即 sum3
应用；用于方向 `0 < azim x v (pm i) y ⟹ ifAzims i < azim x v u y`）。 -/
private theorem azim_translate_lt (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hin : i < (setOfEdge v V E).ncard) (y : V3)
    (hyncol : ¬ Collinear3 x v y)
    (hlt : azim x v u ((sigmaFan x V E v)^[i] u) +
        azim x v ((sigmaFan x V E v)^[i] u) y < 2 * Real.pi) :
    azim x v u y =
      azim x v u ((sigmaFan x V E v)^[i] u) +
        azim x v ((sigmaFan x V E v)^[i] u) y := by
  have hnc_pm : ¬ Collinear3 x v ((sigmaFan x V E v)^[i] u) := pm_noncollinear hfan hvu hin
  have hncu : ¬ Collinear3 x v u := fan_not_collinear hfan hvu
  have hvx : v ≠ x := (fan_x_ne_v hfan hvu).symm
  exact sum3_azim_fan hvx hncu hnc_pm hyncol hlt

/-- 上界换底（⟹）：`azim x v u y < ifAzims (SUC i)`（配合下界
`ifAzims i < azim x v u y`）⟹ `azim x v (pm i) y < azim x v (pm i) (pm(SUC i))`。
下界保证 sum4 分解适用。 -/
private theorem azim_upper_translate_mp (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u}) (hcard : 1 < (setOfEdge v V E).ncard)
    (hin : i < (setOfEdge v V E).ncard) (y : V3)
    (hyncol : ¬ Collinear3 x v y)
    (hlo : ifAzimsFan x V E v u i < azim x v u y)
    (hhi : azim x v u y < ifAzimsFan x V E v u (i + 1)) :
    azim x v ((sigmaFan x V E v)^[i] u) y <
      azim x v ((sigmaFan x V E v)^[i] u) ((sigmaFan x V E v)^[i + 1] u) := by
  have hle_pm : azim x v u ((sigmaFan x V E v)^[i] u) ≤ azim x v u y := by
    rw [← ifAzimsFan_eq_azim x V E v u i hin]
    exact le_of_lt hlo
  have htrans := azim_translate_le hfan hvu hin y hyncol hle_pm
  by_cases hne_i : i + 1 = (setOfEdge v V E).ncard
  · -- SUC i = CARD：pm(SUC i) = u，ifAzims (SUC i) = 2π
    have hpm : (sigmaFan x V E v)^[i + 1] u = u :=
      order_power_sigmaFan x V E hfan hvu hne_i
    have hθ0 : azim x v u ((sigmaFan x V E v)^[i] u) ≠ 0 := by
      intro hθ
      exact key_lemma_cyclic x V E hfan hvu i (by omega : 0 < i)
        (by omega : i < (setOfEdge v V E).ncard)
        (unique_azim0_point_fan hfan hvu (in2_orbits_fan hfan hvu i) hθ).symm
    have hcomp1 : azim x v ((sigmaFan x V E v)^[i] u) u =
        2 * Real.pi - azim x v u ((sigmaFan x V E v)^[i] u) :=
      azim_compl_ne_zero (z := x) (w := v) (w1 := u)
        (w2 := (sigmaFan x V E v)^[i] u) (fan_not_collinear hfan hvu)
        (pm_noncollinear hfan hvu hin) hθ0
    rw [ifAzimsFan, if_pos hne_i] at hhi
    rw [hpm]
    linarith [htrans, hcomp1, hhi]
  · -- SUC i < CARD：常规链式分解
    have hsuc : i + 1 < (setOfEdge v V E).ncard := by omega
    have hstep := sum_azim_power_sigmaFan hfan hvu hne_u (i + 1) i (by omega) hsuc
    rw [ifAzimsFan_eq_azim x V E v u (i + 1) hsuc] at hhi
    linarith

/-- 无回绕前提：`azim x v u (pm i) + azim x v (pm i) y < 2π`
（由 `azim x v (pm i) y < azim x v (pm i) (pm(SUC i))` 与步长关系给出）。 -/
private theorem azim_no_wrap (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u}) (hcard : 1 < (setOfEdge v V E).ncard)
    (hin : i < (setOfEdge v V E).ncard) (y : V3)
    (hyncol : ¬ Collinear3 x v y)
    (hne : azim x v ((sigmaFan x V E v)^[i] u) y <
      azim x v ((sigmaFan x V E v)^[i] u) ((sigmaFan x V E v)^[i + 1] u)) :
    azim x v u ((sigmaFan x V E v)^[i] u) +
        azim x v ((sigmaFan x V E v)^[i] u) y < 2 * Real.pi := by
  by_cases hne_i : i + 1 = (setOfEdge v V E).ncard
  · -- SUC i = CARD：pm(SUC i) = u，补角给出 ≤ 2π
    have hpm : (sigmaFan x V E v)^[i + 1] u = u :=
      order_power_sigmaFan x V E hfan hvu hne_i
    have hθ0 : azim x v u ((sigmaFan x V E v)^[i] u) ≠ 0 := by
      intro hθ
      exact key_lemma_cyclic x V E hfan hvu i (by omega : 0 < i)
        (by omega : i < (setOfEdge v V E).ncard)
        (unique_azim0_point_fan hfan hvu (in2_orbits_fan hfan hvu i) hθ).symm
    have hcomp1 : azim x v ((sigmaFan x V E v)^[i] u) u =
        2 * Real.pi - azim x v u ((sigmaFan x V E v)^[i] u) :=
      azim_compl_ne_zero (z := x) (w := v) (w1 := u)
        (w2 := (sigmaFan x V E v)^[i] u) (fan_not_collinear hfan hvu)
        (pm_noncollinear hfan hvu hin) hθ0
    rw [hpm] at hne
    linarith [hcomp1, hne]
  · -- SUC i < CARD：步长 = 差，且 pm(SUC i) 的 azim < 2π
    have hsuc : i + 1 < (setOfEdge v V E).ncard := by omega
    have hstep := sum_azim_power_sigmaFan hfan hvu hne_u (i + 1) i (by omega) hsuc
    have hlt2 : azim x v u ((sigmaFan x V E v)^[i + 1] u) < 2 * Real.pi :=
      azim_lt_two_pi x v u ((sigmaFan x V E v)^[i + 1] u)
    linarith [hstep, hlt2, hne]

/-- 上界换底（⟸）：`azim x v (pm i) y < azim x v (pm i) (pm(SUC i))`
⟹ `azim x v u y < ifAzims (SUC i)`。用 sum3 分解（无回绕由
azim_no_wrap 保证）。 -/
private theorem azim_upper_translate_mpr (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hne_u : setOfEdge v V E ≠ {u}) (hcard : 1 < (setOfEdge v V E).ncard)
    (hin : i < (setOfEdge v V E).ncard) (y : V3)
    (hyncol : ¬ Collinear3 x v y)
    (hne : azim x v ((sigmaFan x V E v)^[i] u) y <
      azim x v ((sigmaFan x V E v)^[i] u) ((sigmaFan x V E v)^[i + 1] u)) :
    azim x v u y < ifAzimsFan x V E v u (i + 1) := by
  have hlt_sum := azim_no_wrap hfan hvu hne_u hcard hin y hyncol hne
  have htrans := azim_translate_lt hfan hvu hin y hyncol hlt_sum
  by_cases hne_i : i + 1 = (setOfEdge v V E).ncard
  · -- SUC i = CARD：ifAzims (SUC i) = 2π
    rw [ifAzimsFan, if_pos hne_i]
    linarith [htrans, hlt_sum]
  · -- SUC i < CARD：链式分解
    have hsuc : i + 1 < (setOfEdge v V E).ncard := by omega
    have hstep := sum_azim_power_sigmaFan hfan hvu hne_u (i + 1) i (by omega) hsuc
    rw [ifAzimsFan_eq_azim x V E v u (i + 1) hsuc]
    linarith [htrans, hstep, hne]

/-- HOL topology.hl:1248 `w_dart_eq_wedge3_fan`：w_dart（从 pm i 到
pm(SUC i) 的楔形）= wedge3（if_azims 区间楔形）。核心：两个换底
（下界 `0 < azim (pm i) y ⟺ ifAzims i < azim u y`、上界
`azim (pm i) y < azim (pm i) (pm(SUC i)) ⟺ azim u y < ifAzims (SUC i)`）
由 sum3/sum4/sum_azim_power + ifAzims 定义拼合。 -/
theorem wDart_eq_wedge3_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hin : i < (setOfEdge v V E).ncard)
    (hcard : 1 < (setOfEdge v V E).ncard) :
    wDartFan x V E (x, v, (sigmaFan x V E v)^[i] u, (sigmaFan x V E v)^[i + 1] u)
      = wedge3Fan x V E v u i := by
  have hne_u : setOfEdge v V E ≠ {u} := by
    intro he
    have h1n : (1:ℕ) < (setOfEdge v V E).ncard := hcard
    rw [he] at h1n
    simp at h1n
  rw [wDartFan_of_ncard_gt_one hfan hvu hcard i]
  ext y
  rw [wedge, wedge3Fan]
  constructor
  · -- y ∈ wedge ⟹ y ∈ wedge3
    rintro ⟨hnc, hlo, hhi⟩
    have hyncol : ¬ Collinear3 x v y := hnc
    -- 下界：无回绕（由 hhi 步长保证）⟹ sum3 分解 ⟹ ifAzims i < azim u y
    have hlt_sum := azim_no_wrap hfan hvu hne_u hcard hin y hyncol hhi
    have htrans := azim_translate_lt hfan hvu hin y hyncol hlt_sum
    constructor
    · rw [ifAzimsFan_eq_azim x V E v u i hin]
      linarith [htrans, hlo]
    constructor
    · exact azim_upper_translate_mpr hfan hvu hne_u hcard hin y hyncol hhi
    · exact (mem_complementSet_iff_noncollinear hfan hvu y).mpr hnc
  · -- y ∈ wedge3 ⟹ y ∈ wedge
    rintro ⟨hlo, hhi, hcomp⟩
    have hyncol : ¬ Collinear3 x v y :=
      (mem_complementSet_iff_noncollinear hfan hvu y).mp hcomp
    -- 下界反向：ifAzims i < azim u y ⟹ sum4 分解（hle 前提）
    have hle_pm : azim x v u ((sigmaFan x V E v)^[i] u) ≤ azim x v u y := by
      rw [← ifAzimsFan_eq_azim x V E v u i hin]
      exact le_of_lt hlo
    have htrans := azim_translate_le hfan hvu hin y hyncol hle_pm
    constructor
    · exact hyncol
    constructor
    · rw [ifAzimsFan_eq_azim x V E v u i hin] at hlo
      linarith [htrans, hlo]
    · exact azim_upper_translate_mp hfan hvu hne_u hcard hin y hyncol hlo hhi

/-- HOL topology.hl:1654 `aff_subset_aff_ge`：DISJOINT {x,v} {w} ⟹
aff {x,v} ⊆ aff_ge {x,v} {w}。 -/
theorem aff_subset_aff_ge {x v w : V3} (hdisj : Disjoint ({x, v} : Set V3) {w}) :
    (affineSpan ℝ ({x, v} : Set V3) : Set V3) ⊆ affGe {x, v} {w} := by
  intro y hy
  rw [affine_hull_2_fan] at hy
  obtain ⟨a, b, hab, rfl⟩ := hy
  have hfin : ({x, v} ∪ {w} : Set V3).Finite :=
    ((Set.finite_singleton v).insert x).union (Set.finite_singleton w)
  by_cases hvx : v = x
  · -- 退化情形 v = x：subst 消去 x（全替换为 v），取系数 v↦1、其余↦0
    subst hvx
    have hxw : v ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inl rfl) rfl
    have h2 : hfin.toFinset = ({v, w} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    refine ⟨fun z => if z = v then 1 else 0, hfin, ?_, ?_, ?_⟩
    · rw [h2, Finset.sum_insert (Finset.notMem_singleton.mpr hxw), Finset.sum_singleton]
      simp only [eq_self_iff_true, if_true, if_neg (Ne.symm hxw),
        one_smul, zero_smul, add_zero]
      rw [← add_smul, hab, one_smul]
    · intro z hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      simp only [if_neg (Ne.symm hxw), le_refl]
    · rw [h2, Finset.sum_insert (Finset.notMem_singleton.mpr hxw), Finset.sum_singleton]
      simp only [eq_self_iff_true, if_true, if_neg (Ne.symm hxw), add_zero]
  · -- 非退化：取系数 x↦a, v↦b, w↦0
    have hxw : x ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inl rfl) rfl
    have hvw : v ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inr rfl) rfl
    have h3 : hfin.toFinset = ({x, v, w} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hxnotmem : x ∉ ({v, w} : Finset V3) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hvx, hxw⟩
    refine ⟨fun z => if z = x then a else if z = v then b else 0, hfin, ?_, ?_, ?_⟩
    · rw [h3, Finset.sum_insert hxnotmem,
        Finset.sum_insert (Finset.notMem_singleton.mpr hvw), Finset.sum_singleton]
      simp only [eq_self_iff_true, if_true, if_neg hvx, if_neg (Ne.symm hxw),
        if_neg (Ne.symm hvw), zero_smul, add_zero]
    · intro z hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      simp only [if_neg (Ne.symm hxw), if_neg (Ne.symm hvw), le_refl]
    · rw [h3, Finset.sum_insert hxnotmem,
        Finset.sum_insert (Finset.notMem_singleton.mpr hvw), Finset.sum_singleton]
      simp only [eq_self_iff_true, if_true, if_neg hvx, if_neg (Ne.symm hxw),
        if_neg (Ne.symm hvw), add_zero]
      exact hab

/-- 非零 azim 的下界：azim ≥ 0 且 ≠ 0 则 > 0。 -/
private theorem azim_pos_of_ne_zero {x v u w : V3}
    (h : azim x v u w ≠ 0) : 0 < azim x v u w :=
  lt_of_le_of_ne (azim_nonneg x v u w) (Ne.symm h)

/-- HOL topology.hl:1344 `UNION_FAN`：UNIV = aff ∪ ⋃wedge3 ∪ ⋃wedge2。
核心思路：任一点 y，要么在 aff{x,v} 中（共线），要么在某个 wedge3 或 wedge2 中
（非共线时按 azim 角度确定区间）。 -/
theorem UNION_FAN (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (Set.univ : Set V3) =
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪
      (⋃ i ∈ {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard}, wedge3Fan x V E v u i) ∪
      (⋃ i ∈ {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard}, wedge2Fan x V E v u i) := by
  ext y; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, true_iff]
  have hn_pos : 0 < (setOfEdge v V E).ncard := by
    have hu_soe : u ∈ setOfEdge v V E :=
      (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
    exact Nat.pos_of_ne_zero (fun h =>
      Set.nonempty_iff_ne_empty.mp ⟨u, hu_soe⟩
        ((Set.ncard_eq_zero (remark_finite_fan1 v V E hfan.2.2.1.1)).mp h))
  by_cases hcoll : Collinear3 x v y
  · exact Or.inl (Or.inl ((collinear3_iff_mem_affineSpan (fan_x_ne_v hfan hvu)).mp hcoll))
  · have hncu : ¬ Collinear3 x v u := fan_not_collinear hfan hvu
    -- ifAzims 值在 [0,2π) 中：ifAzims 0 = 0，ifAzims n = 2π
    -- y 的 azim 角落入某个区间
    have hθ0 : 0 ≤ azim x v u y := azim_nonneg x v u y
    have hθ1 : azim x v u y < 2 * Real.pi := azim_lt_two_pi x v u y
    by_cases hθ : azim x v u y = 0
    · -- azim = 0：y 在 ifAzims 0 = 0 的等值面上，属于 wedge2Fan 0
      have hcomp : y ∈ complementSet x v :=
        (mem_complementSet_iff_noncollinear hfan hvu y).mpr hcoll
      -- ifAzimsFan 0 = azim x v u u = 0（因 0 ≠ ncard）
      have hif0 : ifAzimsFan x V E v u 0 = 0 := by
        rw [ifAzimsFan_eq_azim x V E v u 0 hn_pos]
        exact azim_self x v u
      right
      exact ⟨0, ⟨Nat.zero_le _, hn_pos⟩, hif0.trans hθ.symm, hcomp⟩
    · -- azim > 0：找区间
      have hθpos : 0 < azim x v u y := azim_pos_of_ne_zero hθ
      -- Nat.find 找到第一个 ifAzims > azim y 的索引
      have h_exists : ∃ i, i ≤ (setOfEdge v V E).ncard ∧
          ifAzimsFan x V E v u i > azim x v u y := by
        exact ⟨(setOfEdge v V E).ncard, le_refl _,
          by rw [ifAzimsFan, if_pos rfl]; exact hθ1⟩
      let i := Nat.find h_exists
      have hi_bound : i ≤ (setOfEdge v V E).ncard := (Nat.find_spec h_exists).1
      have hi_gt : ifAzimsFan x V E v u i > azim x v u y := (Nat.find_spec h_exists).2
      -- i > 0 因为 ifAzims 0 = 0 ≤ azim
      have hi0 : 0 < i := by
        by_contra hi0
        have h0 := Nat.eq_zero_of_not_pos hi0
        rw [h0] at hi_gt
        have haz0 : azim x v u ((sigmaFan x V E v)^[0] u) = 0 := azim_self x v u
        rw [ifAzimsFan_eq_azim x V E v u 0 hn_pos, haz0] at hi_gt
        exact absurd hi_gt (not_lt_of_ge hθ0)
      have hin : i - 1 < (setOfEdge v V E).ncard := by omega
      -- ifAzims (i-1) ≤ azim < ifAzims i
      have hle_prev : ifAzimsFan x V E v u (i - 1) ≤ azim x v u y := by
        by_contra hgt
        have hlt : azim x v u y < ifAzimsFan x V E v u (i - 1) := lt_of_not_ge hgt
        -- i-1 也满足条件，与 i 的最小性矛盾
        exact absurd ⟨by omega, hlt⟩ (Nat.find_min h_exists (by omega : i - 1 < i))
      -- y 在 complementSet 中（非共线）
      have hcomp : y ∈ complementSet x v :=
        (mem_complementSet_iff_noncollinear hfan hvu y).mpr hcoll
      -- 分情况：azim 恰好等于某个 ifAzims（边界）或在区间内（内部）
      by_cases heq : azim x v u y = ifAzimsFan x V E v u (i - 1)
      · -- 边界情况：azim = ifAzims (i-1)，y 在 wedge2Fan (i-1) 中
        right
        exact ⟨i - 1, ⟨by omega, by omega⟩, heq.symm, hcomp⟩
      · -- 内部情况：ifAzims (i-1) < azim < ifAzims i，y 在 wedge3Fan (i-1) 中
        left; right
        have hhi : azim x v u y < ifAzimsFan x V E v u (i - 1 + 1) := by
          rw [show i - 1 + 1 = i from by omega]
          exact hi_gt
        exact ⟨i - 1, ⟨by omega, by omega⟩,
          lt_of_le_of_ne hle_prev (Ne.symm heq), hhi, hcomp⟩

/-- HOL topology.hl:1670 `eq_set_wdart_fan` 证明内的 CARD = 1 分支
（HOL 第二 DISJ_CASES：ncard = 1 ⟹ soe = {u}、i = 0）：wDartFan 展开到
`UNIV \ aff_ge {x,v} {u}` 分支，wedge3Fan 0 因 ifAzims 0 = 0、ifAzims 1 = 2π
化为 `{y ∈ complementSet | azim ≠ 0}`；两者相等由 AZIM_EQ_0_GE_ALT
（`azim x v u y = 0 ⟺ y ∈ affGe {x,v} {u}`，非共线下）+ aff ⊆ aff_ge 给出。 -/
theorem wDart_eq_wedge3_of_ncard_eq_one (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hcard : (setOfEdge v V E).ncard = 1) :
    wDartFan x V E (x, v, u, sigmaFan x V E v u) = wedge3Fan x V E v u 0 := by
  have hu_soe : u ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hsoe : setOfEdge v V E = {u} := by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
    rw [ha, Set.mem_singleton_iff] at hu_soe
    rw [ha, hu_soe]
  have hncu : ¬ Collinear3 x v u := fan_not_collinear hfan hvu
  have hxv : x ≠ v := fan_x_ne_v hfan hvu
  have hif0 : ifAzimsFan x V E v u 0 = 0 := by
    rw [ifAzimsFan, if_neg (by omega : ¬ 0 = (setOfEdge v V E).ncard)]
    exact azim_self x v u
  have hif1 : ifAzimsFan x V E v u (0 + 1) = 2 * Real.pi := by
    rw [ifAzimsFan, if_pos (by omega : 0 + 1 = (setOfEdge v V E).ncard)]
  have hunfold : wDartFan x V E (x, v, u, sigmaFan x V E v u) =
      Set.univ \ affGe {x, v} {u} := by
    rw [wDartFan, if_neg (by omega : ¬ (setOfEdge v V E).ncard > 1), if_pos hsoe]
  have hdisj : Disjoint ({x, v} : Set V3) {u} := by
    rw [Set.disjoint_singleton_right]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun he => hncu (collinear3_pair_left he),
      fun he => hncu (collinear3_pair_right he)⟩
  -- AZIM_EQ_0_GE_ALT：非共线下 azim = 0 ⟺ y ∈ affGe
  have key : ∀ y : V3, ¬ Collinear3 x v y →
      (y ∈ affGe {x, v} {u} ↔ azim x v u y = 0) := by
    intro y hyncol
    constructor
    · rintro ⟨f, hfin, hsum, hpos, hone⟩
      have hxu : x ≠ u := fun he => hncu (collinear3_pair_left he.symm)
      have hvu' : v ≠ u := fun he => hncu (collinear3_pair_right he.symm)
      have h3 : hfin.toFinset = ({x, v, u} : Finset V3) := by
        ext z
        simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hxnotmem : x ∉ ({v, u} : Finset V3) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hxv, hxu⟩
      rw [h3, Finset.sum_insert hxnotmem,
        Finset.sum_insert (Finset.notMem_singleton.mpr hvu'),
        Finset.sum_singleton] at hsum hone
      -- f u = 0 时 y ∈ aff{x,v}，与非共线矛盾；故 f u > 0，y ∈ affGt
      have hfu0 : f u ≠ 0 := by
        intro h0
        apply hyncol
        rw [collinear3_iff_mem_affineSpan hxv, affine_hull_2_fan]
        exact ⟨f x, f v, by linarith, by rw [hsum, h0, zero_smul, add_zero]⟩
      have hfu : 0 < f u := lt_of_le_of_ne (hpos u (Set.mem_singleton u)) (Ne.symm hfu0)
      have hfx : f x = 1 - f v - f u := by linarith
      have hGt : y ∈ affGt {x, v} {u} :=
        (affGt_pair_iff hxv hxu.symm hvu'.symm).mpr ⟨f u, hfu, f v, by rw [hsum, hfx]; module⟩
      exact (azim_eq_zero_iff_alt hncu hyncol).mpr hGt
    · -- affGt ⊆ affGe（同一组系数，严格正 ⟹ 非负）
      intro h0
      obtain ⟨f, hfin, hsum, hpos, hone⟩ := (azim_eq_zero_iff_alt hncu hyncol).mp h0
      exact ⟨f, hfin, hsum, fun w hw => le_of_lt (hpos w hw), hone⟩
  rw [hunfold, wedge3Fan, hif0, hif1]
  ext y
  simp only [Set.mem_diff, Set.mem_univ, true_and, Set.mem_setOf_eq]
  constructor
  · intro hy
    have hyaff : y ∉ (affineSpan ℝ ({x, v} : Set V3) : Set V3) :=
      fun hya => hy (aff_subset_aff_ge hdisj hya)
    have hyncol : ¬ Collinear3 x v y :=
      fun hc => hyaff ((collinear3_iff_mem_affineSpan hxv).mp hc)
    have haz : azim x v u y ≠ 0 := fun h0 => hy ((key y hyncol).mpr h0)
    exact ⟨lt_of_le_of_ne (azim_nonneg x v u y) (Ne.symm haz),
      azim_lt_two_pi x v u y, hyaff⟩
  · rintro ⟨hlo, _hhi, hycomp⟩
    have hyncol : ¬ Collinear3 x v y :=
      fun hc => hycomp ((collinear3_iff_mem_affineSpan hxv).mp hc)
    intro hyge
    exact absurd ((key y hyncol).mp hyge) (ne_of_gt hlo)

/-- HOL topology.hl:1670 `eq_set_wdart_fan`：w_dart 集 = wedge3 集。
CARD > 1 时用 wDart_eq_wedge3_fan；CARD = 1（FAN 不排除一度顶点，
HOL 同定理的第二 DISJ_CASES 分支）时用 wDart_eq_wedge3_of_ncard_eq_one。 -/
theorem eq_set_wdart_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (fun w : V3 => wDartFan x V E (x, v, w, sigmaFan x V E v w)) '' {w | {v, w} ∈ E} =
      (fun i : ℕ => wedge3Fan x V E v u i) '' {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard} := by
  have hn_pos : 0 < (setOfEdge v V E).ncard := by
    have hu_soe : u ∈ setOfEdge v V E :=
      (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
    exact Nat.pos_of_ne_zero (fun h =>
      Set.nonempty_iff_ne_empty.mp ⟨u, hu_soe⟩
        ((Set.ncard_eq_zero (remark_finite_fan1 v V E hfan.2.2.1.1)).mp h))
  by_cases hcard : 1 < (setOfEdge v V E).ncard
  · -- CARD > 1（HOL 第一分支）
    ext y; constructor
    · rintro ⟨w, hwE, rfl⟩
      have hwc : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp hwE
      obtain ⟨j, hj, rfl⟩ := iterates_mem_sigmaFan hfan hvu hwc
      refine ⟨j, ⟨Nat.zero_le j, hj⟩, ?_⟩
      show wedge3Fan x V E v u j = wDartFan x V E (x, v, (sigmaFan x V E v)^[j] u,
        sigmaFan x V E v ((sigmaFan x V E v)^[j] u))
      have h := wDart_eq_wedge3_fan hfan hvu hj hcard
      rw [Function.iterate_succ_apply'] at h
      exact h.symm
    · rintro ⟨i, ⟨hi0, hi⟩, rfl⟩
      have hi_mem : (sigmaFan x V E v)^[i] u ∈ setOfEdge v V E :=
        iterates_mem_setOfEdge hfan v u
          ((properties_of_setOfEdge_fan x V E v u hfan).mp hvu) i
      have hwE : {v, (sigmaFan x V E v)^[i] u} ∈ E :=
        (properties_of_setOfEdge_fan x V E v _ hfan).mpr hi_mem
      refine ⟨(sigmaFan x V E v)^[i] u, hwE, ?_⟩
      show wDartFan x V E (x, v, (sigmaFan x V E v)^[i] u,
        sigmaFan x V E v ((sigmaFan x V E v)^[i] u)) = wedge3Fan x V E v u i
      have h := wDart_eq_wedge3_fan hfan hvu hi hcard
      rw [Function.iterate_succ_apply'] at h
      exact h
  · -- CARD = 1（HOL 第二分支：soe = {u}，i = j = 0，w = u）
    have hcard1 : (setOfEdge v V E).ncard = 1 := by omega
    ext y; constructor
    · rintro ⟨w, hwE, rfl⟩
      have hwc : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp hwE
      have hu_soe : u ∈ setOfEdge v V E :=
        (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
      have hsoe : setOfEdge v V E = {u} := by
        obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard1
        rw [ha, Set.mem_singleton_iff] at hu_soe
        rw [ha, hu_soe]
      rw [hsoe, Set.mem_singleton_iff] at hwc
      subst w
      refine ⟨0, ⟨Nat.zero_le 0, by omega⟩, ?_⟩
      show wedge3Fan x V E v u 0 = wDartFan x V E (x, v, u, sigmaFan x V E v u)
      exact (wDart_eq_wedge3_of_ncard_eq_one hfan hvu hcard1).symm
    · rintro ⟨i, ⟨hi0, hi⟩, rfl⟩
      have hi0' : i = 0 := by omega
      subst hi0'
      refine ⟨u, hvu, ?_⟩
      show wDartFan x V E (x, v, u, sigmaFan x V E v u) = wedge3Fan x V E v u 0
      exact wDart_eq_wedge3_of_ncard_eq_one hfan hvu hcard1

/-- HOL topology.hl:1774 `eq_set_aff_gt`：aff_gt 集 = wedge2 集。
利用 wedge2Fan_eq_affGt_fan（block 9）双包含。 -/
theorem eq_set_aff_gt (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (fun w : V3 => affGt {x, v} {w}) '' {w | {v, w} ∈ E} =
      (fun i : ℕ => wedge2Fan x V E v u i) '' {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard} := by
  ext y; constructor
  · rintro ⟨w, hwE, rfl⟩
    have hwc : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp hwE
    obtain ⟨j, hj, rfl⟩ := iterates_mem_sigmaFan hfan hvu hwc
    refine ⟨j, ⟨Nat.zero_le j, hj⟩, ?_⟩
    show wedge2Fan x V E v u j = affGt {x, v} {(sigmaFan x V E v)^[j] u}
    exact wedge2Fan_eq_affGt_fan hfan hvu j (Nat.ne_of_lt hj)
  · rintro ⟨i, ⟨hi0, hi⟩, rfl⟩
    have hi_mem : (sigmaFan x V E v)^[i] u ∈ setOfEdge v V E :=
      iterates_mem_setOfEdge hfan v u
        ((properties_of_setOfEdge_fan x V E v u hfan).mp hvu) i
    have hwE : {v, (sigmaFan x V E v)^[i] u} ∈ E :=
      (properties_of_setOfEdge_fan x V E v _ hfan).mpr hi_mem
    refine ⟨(sigmaFan x V E v)^[i] u, hwE, ?_⟩
    show affGt {x, v} {(sigmaFan x V E v)^[i] u} = wedge2Fan x V E v u i
    exact (wedge2Fan_eq_affGt_fan hfan hvu i (Nat.ne_of_lt hi)).symm

/-- HOL topology.hl:1814 `UNION1_FAN`：UNIV = aff ∪ ⋃wDart ∪ ⋃aff_gt。
由 UNION_FAN + eq_set_wdart_fan + eq_set_aff_gt 直接替换。 -/
theorem UNION1_FAN (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (Set.univ : Set V3) =
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪
      (⋃ w ∈ {w | {v, w} ∈ E},
        wDartFan x V E (x, v, w, sigmaFan x V E v w)) ∪
      (⋃ w ∈ {w | {v, w} ∈ E}, affGt {x, v} {w}) := by
  have h1 := UNION_FAN hfan hvu
  have h2 := eq_set_wdart_fan hfan hvu
  have h3 := eq_set_aff_gt hfan hvu
  have key3 : (⋃ w ∈ {w | {v, w} ∈ E},
        wDartFan x V E (x, v, w, sigmaFan x V E v w)) =
      ⋃ i ∈ {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard}, wedge3Fan x V E v u i := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, hy⟩
      have hmem : wDartFan x V E (x, v, w, sigmaFan x V E v w) ∈
          (fun w : V3 => wDartFan x V E (x, v, w, sigmaFan x V E v w)) ''
            {w | {v, w} ∈ E} := ⟨w, hw, rfl⟩
      rw [h2] at hmem
      simp only [Set.mem_image, Set.mem_setOf_eq] at hmem
      obtain ⟨i, hi, hiy⟩ := hmem
      exact ⟨i, hi, hiy ▸ hy⟩
    · rintro ⟨i, hi, hy⟩
      have hmem : wedge3Fan x V E v u i ∈
          (fun i : ℕ => wedge3Fan x V E v u i) ''
            {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard} := ⟨i, hi, rfl⟩
      rw [← h2] at hmem
      simp only [Set.mem_image, Set.mem_setOf_eq] at hmem
      obtain ⟨w, hw, hwy⟩ := hmem
      exact ⟨w, hw, hwy ▸ hy⟩
  have key2 : (⋃ w ∈ {w | {v, w} ∈ E}, affGt {x, v} {w}) =
      ⋃ i ∈ {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard}, wedge2Fan x V E v u i := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, hy⟩
      have hmem : affGt {x, v} {w} ∈ (fun w : V3 => affGt {x, v} {w}) ''
          {w | {v, w} ∈ E} := ⟨w, hw, rfl⟩
      rw [h3] at hmem
      simp only [Set.mem_image, Set.mem_setOf_eq] at hmem
      obtain ⟨i, hi, hiy⟩ := hmem
      exact ⟨i, hi, hiy ▸ hy⟩
    · rintro ⟨i, hi, hy⟩
      have hmem : wedge2Fan x V E v u i ∈
          (fun i : ℕ => wedge2Fan x V E v u i) ''
            {i | 0 ≤ i ∧ i < (setOfEdge v V E).ncard} := ⟨i, hi, rfl⟩
      rw [← h3] at hmem
      simp only [Set.mem_image, Set.mem_setOf_eq] at hmem
      obtain ⟨w, hw, hwy⟩ := hmem
      exact ⟨w, hw, hwy ▸ hy⟩
  rw [h1, key3, key2]

/-- HOL topology.hl:1944 `disjiont1_cor6dot1`：wedge3 ∩ aff = ∅
（complementSet 与 affineSpan 不交的直接推论）。 -/
theorem disjoint_wedge3_aff (x v u : V3) (V : Set V3) (E : Set (Set V3))
    (i : ℕ) :
    wedge3Fan x V E v u i ∩ affineSpan ℝ {x, v} = ∅ := by
  ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, _, hcomp⟩, _⟩
  exact hcomp ‹y ∈ affineSpan ℝ {x, v}›

/-- HOL topology.hl:1952 `disjoint_fan1`：w_dart ∩ aff = ∅。
按 wDartFan 定义分四支：CARD > 1 时 wedge 含非共线条件；soe = {w} 时
UNIV \ aff_ge 与 aff 不交（aff ⊆ aff_ge）；soe = ∅ 与 ∅ 两支平凡。 -/
theorem disjoint_fan1 (hfan : FAN x V E) (hvw : {v, w} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) = ∅ := by
  have hncw : ¬ Collinear3 x v w := fan_not_collinear hfan hvw
  rw [wDartFan]
  by_cases hcard : 1 < (setOfEdge v V E).ncard
  · -- wedge x v w (σw)：成员非共线，与 aff{x,v} 不交
    rw [if_pos hcard]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy hyaff
    exact (mem_complementSet_iff_noncollinear hfan hvw y).mpr hy.1 hyaff
  · rw [if_neg hcard]
    by_cases hsoe : setOfEdge v V E = {w}
    · -- UNIV \ aff_ge {x,v} {w}：aff{x,v} ⊆ aff_ge，故不交
      rw [if_pos hsoe]
      have hdisj : Disjoint ({x, v} : Set V3) {w} := by
        rw [Set.disjoint_singleton_right]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun he => hncw (collinear3_pair_left he),
          fun he => hncw (collinear3_pair_right he)⟩
      ext y
      simp only [Set.mem_diff, Set.mem_univ, true_and, Set.mem_inter_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hyge hyaff
      exact hyge (aff_subset_aff_ge hdisj hyaff)
    · rw [if_neg hsoe]
      by_cases hsoe0 : setOfEdge v V E = ∅
      · -- UNIV \ aff：自身不交
        rw [if_pos hsoe0]
        ext y
        simp only [Set.mem_diff, Set.mem_univ, true_and, Set.mem_inter_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact h1 h2
      · rw [if_neg hsoe0, Set.empty_inter]

/-- aff_gt ⊆ aff_ge：同一组系数，严格正 ⟹ 非负。 -/
theorem TopologyInternal.affGt_subset_affGe (s t : Set V3) : affGt s t ⊆ affGe s t := by
  rintro y ⟨f, hfin, hsum, hpos, hone⟩
  exact ⟨f, hfin, hsum, fun w hw => le_of_lt (hpos w hw), hone⟩

/-- `disjoint_set_fan` 的 w = w1 自交情形：w_dart(x,v,w,σw) 与
aff_gt {x,v} {w} 不交（CARD > 1 时 wedge3 0 与 wedge2 0 的 azim 下界
严格分离；CARD = 1 时 w_dart = UNIV \ aff_ge 而 aff_gt ⊆ aff_ge）。 -/
private theorem wDart_self_inter_affGt (hfan : FAN x V E) (hvw : {v, w} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩ affGt {x, v} {w} = ∅ := by
  have hEw : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v w hfan).mp hvw
  have hn_pos : 0 < (setOfEdge v V E).ncard :=
    Nat.pos_of_ne_zero (fun h =>
      Set.nonempty_iff_ne_empty.mp ⟨w, hEw⟩
        ((Set.ncard_eq_zero (remark_finite_fan1 v V E hfan.2.2.1.1)).mp h))
  by_cases hcard : 1 < (setOfEdge v V E).ncard
  · have hwDart0 := wDart_eq_wedge3_fan hfan hvw hn_pos hcard
    rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at hwDart0
    have hgt0 : affGt {x, v} {w} = wedge2Fan x V E v w 0 := by
      have h := (wedge2Fan_eq_affGt_fan hfan hvw 0
        (by omega : 0 ≠ (setOfEdge v V E).ncard)).symm
      rwa [Function.iterate_zero_apply] at h
    rw [hwDart0, hgt0]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hlo, -, -⟩ ⟨hz, -⟩
    linarith
  · -- CARD = 1：soe = {w}，wDart = UNIV \ aff_ge
    have hcard1 : (setOfEdge v V E).ncard = 1 := by omega
    have hsoe : setOfEdge v V E = {w} := by
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard1
      rw [ha, Set.mem_singleton_iff] at hEw
      rw [ha, hEw]
    have hunfold : wDartFan x V E (x, v, w, sigmaFan x V E v w) =
        Set.univ \ affGe {x, v} {w} := by
      rw [wDartFan, if_neg (by omega : ¬ (setOfEdge v V E).ncard > 1), if_pos hsoe]
    rw [hunfold]
    ext y
    simp only [Set.mem_diff, Set.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hyge hygt
    exact hyge (affGt_subset_affGe _ _ hygt)

/-- HOL topology.hl:1853 `disjoint_set_fan` 的 w ≠ w1 情形（block 13 原
`disjoint_set_fan`）：wedge3 与 wedge2 的 azim 区间严格分离。 -/
private theorem disjoint_set_fan_of_ne (hfan : FAN x V E) (hvw : {v, w} ∈ E)
    (hvw1 : {v, w1} ∈ E) (hw1ne : w ≠ w1) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩ affGt {x, v} {w1} = ∅ := by
  have hEw : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v w hfan).mp hvw
  have hEw1 : w1 ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v w1 hfan).mp hvw1
  obtain ⟨j, hj, rfl⟩ := iterates_mem_sigmaFan hfan hvw hEw1
  have hne_j0 : j ≠ 0 := fun he => hw1ne (by simp [he])
  have hcard : 1 < (setOfEdge v V E).ncard := by
    by_contra hle
    push_neg at hle
    have h01 : (setOfEdge v V E).ncard = 0 ∨ (setOfEdge v V E).ncard = 1 := by omega
    rcases h01 with h0 | h1
    · rw [Set.ncard_eq_zero (remark_finite_fan1 v V E hfan.2.2.1.1)] at h0
      rw [h0] at hEw
      exact (Set.mem_empty_iff_false w).mp hEw
    · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
      rw [ha, Set.mem_singleton_iff] at hEw hEw1
      exact hw1ne (hEw.trans hEw1.symm)
  have hne_u : setOfEdge v V E ≠ {w} := by
    intro he; rw [he] at hcard; simp at hcard
  have h0lt : (0 : ℕ) < (setOfEdge v V E).ncard := by omega
  have hwDart0 := wDart_eq_wedge3_fan hfan hvw h0lt hcard
  rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at hwDart0
  have haffgtj : affGt {x, v} {(sigmaFan x V E v)^[j] w} = wedge2Fan x V E v w j :=
    (wedge2Fan_eq_affGt_fan hfan hvw j (by omega : j ≠ (setOfEdge v V E).ncard)).symm
  rw [hwDart0, haffgtj]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_hlo, hhi, -⟩, hweq, -⟩
  have hhi1 : azim x v w y < ifAzimsFan x V E v w 1 := hhi
  by_cases hj1 : j = 1
  · subst hj1; linarith
  · have h1j : 1 < j := by omega
    have hstr := azim_lt_power_sigmaFan hfan hvw hne_u j 1 h1j hj
    rw [← ifAzimsFan_eq_azim x V E v w 1 (by omega : 1 < (setOfEdge v V E).ncard),
      ← ifAzimsFan_eq_azim x V E v w j hj] at hstr
    linarith

/-- HOL topology.hl:1853 `disjoint_set_fan`：w_dart ∩ aff_gt = ∅。
HOL 原文无 `w ≠ w1` 前提：w ≠ w1 时由 disjoint_set_fan_of_ne（azim 区间
严格分离），w = w1 时由 wDart_self_inter_affGt 给出。 -/
theorem disjoint_set_fan (hfan : FAN x V E) (hvw : {v, w} ∈ E)
    (hvw1 : {v, w1} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩ affGt {x, v} {w1} = ∅ := by
  by_cases hww1 : w = w1
  · subst hww1
    exact wDart_self_inter_affGt hfan hvw
  · exact disjoint_set_fan_of_ne hfan hvw hvw1 hww1

/-- HOL topology.hl:1977 `disjoint_fan2`：不同边的 w_dart 互不相交。
（wedge3Fan 的 azim 区间严格分离）。 -/
theorem disjoint_fan2 (hfan : FAN x V E) (hvw : {v, w} ∈ E)
    (hvw1 : {v, w1} ∈ E) (hw1ne : w ≠ w1) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
    wDartFan x V E (x, v, w1, sigmaFan x V E v w1) = ∅ := by
  have hEw : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v w hfan).mp hvw
  have hEw1 : w1 ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v w1 hfan).mp hvw1
  obtain ⟨j, hj, rfl⟩ := iterates_mem_sigmaFan hfan hvw hEw1
  have hne_j0 : j ≠ 0 := fun he => hw1ne (by simp [he])
  have hcard : 1 < (setOfEdge v V E).ncard := by
    by_contra hle
    push_neg at hle
    have h01 : (setOfEdge v V E).ncard = 0 ∨ (setOfEdge v V E).ncard = 1 := by omega
    rcases h01 with h0 | h1
    · rw [Set.ncard_eq_zero (remark_finite_fan1 v V E hfan.2.2.1.1)] at h0
      rw [h0] at hEw
      exact (Set.mem_empty_iff_false w).mp hEw
    · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp h1
      rw [ha, Set.mem_singleton_iff] at hEw hEw1
      exact hw1ne (hEw.trans hEw1.symm)
  have hne_u : setOfEdge v V E ≠ {w} := by
    intro he; rw [he] at hcard; simp at hcard
  have h0lt : (0 : ℕ) < (setOfEdge v V E).ncard := by omega
  have hwDart0 := wDart_eq_wedge3_fan hfan hvw h0lt hcard
  rw [Function.iterate_succ_apply', Function.iterate_zero_apply] at hwDart0
  have hwDartj := wDart_eq_wedge3_fan hfan hvw hj hcard
  rw [Function.iterate_succ_apply'] at hwDartj
  rw [hwDart0, hwDartj]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_hlo, hhi, -⟩, ⟨hloj, -, -⟩⟩
  have hhi1 : azim x v w y < ifAzimsFan x V E v w 1 := hhi
  have h1j : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hne_j0
  have hle1j : ifAzimsFan x V E v w 1 ≤ ifAzimsFan x V E v w j := by
    rcases Nat.eq_or_lt_of_le h1j with h1 | h1
    · rw [h1]
    · have hstr := azim_lt_power_sigmaFan hfan hvw hne_u j 1 h1 hj
      rw [← ifAzimsFan_eq_azim x V E v w 1 (by omega : 1 < (setOfEdge v V E).ncard),
        ← ifAzimsFan_eq_azim x V E v w j hj] at hstr
      exact le_of_lt hstr
  linarith

/-! ## Disjointness Family and `VBTIKLP` (`topology.hl:2033-2288`)

Pairwise disjointness of `aff` and `affGt` (`disjoint_fan3`, `remark3_fan`),
`VBTIKLP`, `disjiont_union_fan`, `aff_ge_subset_aff_gt_union_aff`, `IBZWFFH`,
and `aff_ge_inter_aff_ge`. -/

/-- HOL fan.hl:580 `AFF_GE_2_1`（成员形式）：y ∈ aff_ge {x,v} {w} ⟺
三点组合（仅 w 系数非负）。HOL 前提仅 DISJOINT {x,v} {w}（给出
x≠w、v≠w），此处另取 x ≠ v 以展开三点和（HOL 由 AFF_TAC 内部处理
x = v 退化）。 -/
theorem mem_affGe_pair {x v w : V3} (hdisj : Disjoint ({x, v} : Set V3) {w})
    (hxv : x ≠ v) {y : V3} :
    y ∈ affGe {x, v} {w} ↔
      ∃ t1 t2 t3 : ℝ, 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • w := by
  have hxw : x ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inl rfl) rfl
  have hvw' : v ≠ w := Set.disjoint_iff_forall_ne.mp hdisj (Or.inr rfl) rfl
  constructor
  · rintro ⟨f, hfin, hsum, hpos, hone⟩
    have h3 : hfin.toFinset = ({x, v, w} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hxnotmem : x ∉ ({v, w} : Finset V3) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxv, hxw⟩
    rw [h3, Finset.sum_insert hxnotmem,
      Finset.sum_insert (Finset.notMem_singleton.mpr hvw'),
      Finset.sum_singleton] at hsum hone
    exact ⟨f x, f v, f w, hpos w (Set.mem_singleton w), by linarith,
      by rw [hsum]; module⟩
  · rintro ⟨t1, t2, t3, ht3, hsum, hy⟩
    have hfin : ({x, v} ∪ {w} : Set V3).Finite :=
      ((Set.finite_singleton v).insert x).union (Set.finite_singleton w)
    have h3 : hfin.toFinset = ({x, v, w} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hxnotmem : x ∉ ({v, w} : Finset V3) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxv, hxw⟩
    rw [show t1 = 1 - t2 - t3 from by linarith] at hy
    refine ⟨fun z => if z = w then t3 else if z = v then t2 else 1 - t2 - t3,
      hfin, ?_, ?_, ?_⟩
    · rw [h3, Finset.sum_insert hxnotmem,
        Finset.sum_insert (Finset.notMem_singleton.mpr hvw'), Finset.sum_singleton]
      simp only [eq_self_iff_true, if_true, if_neg hxv, if_neg hxw, if_neg hvw']
      rw [hy]; module
    · intro z hz
      rcases Set.mem_singleton_iff.mp hz with rfl
      simp only [eq_self_iff_true, if_true]
      exact ht3
    · rw [h3, Finset.sum_insert hxnotmem,
        Finset.sum_insert (Finset.notMem_singleton.mpr hvw'), Finset.sum_singleton]
      simp only [eq_self_iff_true, if_true, if_neg hxv, if_neg hxw, if_neg hvw']
      ring

/-- HOL fan.hl:590 `AFF_GE_1_2`（成员形式）：y ∈ aff_ge {x} {v,w} ⟺
三点组合（v、w 系数非负）。HOL 前提仅 DISJOINT {x} {v,w}，此处另取
v ≠ w（HOL 由 AFF_TAC 内部处理 v = w 退化）。 -/
theorem mem_affGe_singleton_pair {x v w : V3}
    (hdisj : Disjoint ({x} : Set V3) {v, w}) (hvw' : v ≠ w) {y : V3} :
    y ∈ affGe {x} {v, w} ↔
      ∃ t1 t2 t3 : ℝ, 0 ≤ t2 ∧ 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • w := by
  have hxv : x ≠ v := Set.disjoint_iff_forall_ne.mp hdisj rfl (Or.inl rfl)
  have hxw : x ≠ w := Set.disjoint_iff_forall_ne.mp hdisj rfl (Or.inr rfl)
  constructor
  · rintro ⟨f, hfin, hsum, hpos, hone⟩
    have h3 : hfin.toFinset = ({x, v, w} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      try tauto
    have hxnotmem : x ∉ ({v, w} : Finset V3) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxv, hxw⟩
    rw [h3, Finset.sum_insert hxnotmem,
      Finset.sum_insert (Finset.notMem_singleton.mpr hvw'),
      Finset.sum_singleton] at hsum hone
    exact ⟨f x, f v, f w, hpos v (Set.mem_insert v {w}),
      hpos w (Set.mem_insert_of_mem v (Set.mem_singleton w)), by linarith,
      by rw [hsum]; module⟩
  · rintro ⟨t1, t2, t3, ht2, ht3, hsum, hy⟩
    rw [show t1 = 1 - t2 - t3 from by linarith] at hy
    exact Affsign.of_triple t2 t3 ht2 ht3 hy hxv hxw hvw'

/-- HOL topology.hl:2033 `disjoint_fan3`：aff{x,v} ∩ aff_gt {x,v} {w} = ∅。
aff 与 AFF_GT_2_1 两式相减得 t3•w = 仿射组合，t3 > 0 缩放后
w ∈ aff{x,v}，与 ¬collinear 矛盾。 -/
theorem disjoint_fan3 (hfan : FAN x V E) (hvw : {v, w} ∈ E) :
    (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∩ affGt {x, v} {w} = ∅ := by
  have hncw : ¬ Collinear3 x v w := fan_not_collinear hfan hvw
  have hxv : x ≠ v := fan_x_ne_v hfan hvw
  have hxw : x ≠ w := fun he => hncw (collinear3_pair_left he.symm)
  have hvw' : v ≠ w := fun he => hncw (collinear3_pair_right he.symm)
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hyaff hygt
  rw [affine_hull_2_fan] at hyaff
  obtain ⟨t1, t2, ht, rfl⟩ := hyaff
  rw [affGt_pair_iff hxv hxw.symm hvw'.symm] at hygt
  obtain ⟨c, hc, h, hy⟩ := hygt
  -- c • (w - x) = (t1 - 1 + h) • x + (t2 - h) • v
  have h1 : c • (w - x) = (t1 - 1 + h) • x + (t2 - h) • v := by
    have h2 : c • (w - x) = t1 • x + t2 • v - x - h • (v - x) := by
      rw [hy]; module
    rw [h2]; module
  have hmem : w ∈ (affineSpan ℝ ({x, v} : Set V3) : Set V3) := by
    rw [affine_hull_2_fan]
    have hc' : c ≠ 0 := ne_of_gt hc
    refine ⟨1 + c⁻¹ * (t1 - 1 + h), c⁻¹ * (t2 - h), ?_, ?_⟩
    · have hsum : t1 - 1 + h + (t2 - h) = 0 := by linarith
      linear_combination c⁻¹ * hsum
    · have h3 : w = x + c⁻¹ • (c • (w - x)) := by
        rw [inv_smul_smul₀ hc']; module
      rw [h3, h1]; module
  exact hncw ((collinear3_iff_mem_affineSpan hxv).mpr hmem)

/-- HOL topology.hl:2072 `remark3_fan`：不同边的 aff_gt 互不相交
（w1 = σ^i w，i > 0 时两侧化为 wedge2Fan 0 与 wedge2Fan i，交成员给
azim x v w w1 = 0，UNIQUE_AZIM_0_POINT_FAN 得 w = w1，矛盾）。 -/
theorem remark3_fan (hfan : FAN x V E) (hvw : {v, w} ∈ E)
    (hvw1 : {v, w1} ∈ E) (hww1 : w ≠ w1) :
    affGt {x, v} {w} ∩ affGt {x, v} {w1} = ∅ := by
  have hEw1 : w1 ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v w1 hfan).mp hvw1
  obtain ⟨i, hi, rfl⟩ := iterates_mem_sigmaFan hfan hvw hEw1
  have hne_i0 : i ≠ 0 := fun he => hww1 (by simp [he])
  have hn_pos : 0 < (setOfEdge v V E).ncard := by omega
  have hgt0 : affGt {x, v} {w} = wedge2Fan x V E v w 0 := by
    have h := (wedge2Fan_eq_affGt_fan hfan hvw 0
      (by omega : 0 ≠ (setOfEdge v V E).ncard)).symm
    rwa [Function.iterate_zero_apply] at h
  have hgti : affGt {x, v} {(sigmaFan x V E v)^[i] w} = wedge2Fan x V E v w i :=
    (wedge2Fan_eq_affGt_fan hfan hvw i (Nat.ne_of_lt hi)).symm
  rw [hgt0, hgti]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨hz0, -⟩ ⟨hzi, -⟩
  have haz0 : azim x v w ((sigmaFan x V E v)^[0] w) = 0 := azim_self x v w
  rw [ifAzimsFan_eq_azim x V E v w 0 hn_pos, haz0] at hz0
  rw [ifAzimsFan_eq_azim x V E v w i hi] at hzi
  have hazim : azim x v w ((sigmaFan x V E v)^[i] w) = 0 := hzi.trans hz0.symm
  exact hww1 (unique_azim0_point_fan hfan hvw hvw1 hazim)

/-- HOL topology.hl:2113 `VBTIKLP`：UNION1_FAN 与全部不交性的合取打包。 -/
theorem VBTIKLP (hfan : FAN x V E) :
    (∀ v u : V3, {v, u} ∈ E →
      (Set.univ : Set V3) =
        (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪
        (⋃ w ∈ {w | {v, w} ∈ E},
          wDartFan x V E (x, v, w, sigmaFan x V E v w)) ∪
        (⋃ w ∈ {w | {v, w} ∈ E}, affGt {x, v} {w})) ∧
    (∀ v w : V3, {v, w} ∈ E →
      wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
        (affineSpan ℝ ({x, v} : Set V3) : Set V3) = ∅) ∧
    (∀ v w w1 : V3, {v, w} ∈ E → {v, w1} ∈ E →
      wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩ affGt {x, v} {w1} = ∅) ∧
    (∀ v w w1 : V3, {v, w} ∈ E → {v, w1} ∈ E → w ≠ w1 →
      wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
      wDartFan x V E (x, v, w1, sigmaFan x V E v w1) = ∅) ∧
    (∀ v w w1 : V3, {v, w} ∈ E → {v, w1} ∈ E → w ≠ w1 →
      affGt {x, v} {w} ∩ affGt {x, v} {w1} = ∅) ∧
    (∀ v w : V3, {v, w} ∈ E →
      (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∩ affGt {x, v} {w} = ∅) :=
  ⟨fun v u h => UNION1_FAN hfan h,
   fun v w h => disjoint_fan1 hfan h,
   fun v w w1 h h1 => disjoint_set_fan hfan h h1,
   fun v w w1 h h1 hne => disjoint_fan2 hfan h h1 hne,
   fun v w w1 h h1 hne => remark3_fan hfan h h1 hne,
   fun v w h => disjoint_fan3 hfan h⟩

/-- HOL topology.hl:2155 `disjiont_union_fan`：w_dart ∩ (aff ∪ aff_gt) = ∅
（UNION_OVER_INTER + disjoint_set_fan + disjoint_fan1）。 -/
theorem disjiont_union_fan (hfan : FAN x V E) (hvw : {v, w} ∈ E)
    (hvw1 : {v, w1} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩
      ((affineSpan ℝ ({x, v} : Set V3) : Set V3) ∪ affGt {x, v} {w1}) = ∅ := by
  rw [Set.inter_union_distrib_left, disjoint_set_fan hfan hvw hvw1,
    disjoint_fan1 hfan hvw, Set.union_empty]

/-- HOL topology.hl:2167 `aff_ge_subset_aff_gt_union_aff`：
aff_ge {x} {v,w} ⊆ aff_gt {x,v} {w} ∪ aff{x,v}
（t3 = 0 时落入 aff，0 < t3 时落入 aff_gt）。 -/
theorem aff_ge_subset_aff_gt_union_aff (hfan : FAN x V E) (hvw : {v, w} ∈ E) :
    affGe {x} {v, w} ⊆
      affGt {x, v} {w} ∪ (affineSpan ℝ ({x, v} : Set V3) : Set V3) := by
  have hncw : ¬ Collinear3 x v w := fan_not_collinear hfan hvw
  have hxv : x ≠ v := fan_x_ne_v hfan hvw
  have hxw : x ≠ w := fun he => hncw (collinear3_pair_left he.symm)
  have hvw' : v ≠ w := fun he => hncw (collinear3_pair_right he.symm)
  have hdisj : Disjoint ({x} : Set V3) {v, w} := by
    rw [Set.disjoint_singleton_left]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hxv, hxw⟩
  intro y hy
  rw [mem_affGe_singleton_pair hdisj hvw'] at hy
  obtain ⟨t1, t2, t3, ht2, ht3, hsum, hy⟩ := hy
  by_cases ht3' : t3 = 0
  · -- t3 = 0：y ∈ aff{x,v}
    right
    rw [affine_hull_2_fan]
    exact ⟨t1, t2, by linarith, by rw [hy, ht3', zero_smul, add_zero]⟩
  · -- 0 < t3：y ∈ aff_gt {x,v} {w}
    left
    have ht3pos : 0 < t3 := lt_of_le_of_ne ht3 (Ne.symm ht3')
    rw [affGt_pair_iff hxv hxw.symm hvw'.symm]
    exact ⟨t3, ht3pos, t2, by
      rw [hy, show t1 = 1 - t2 - t3 from by linarith]; module⟩

/-- HOL topology.hl:2205 `IBZWFFH`：w_dart ∩ aff_ge {x} {v,w1} = ∅
（aff_ge ⊆ aff_gt ∪ aff 与 disjiont_union_fan 的推论）。 -/
theorem IBZWFFH (hfan : FAN x V E) (hvw : {v, w} ∈ E) (hvw1 : {v, w1} ∈ E) :
    wDartFan x V E (x, v, w, sigmaFan x V E v w) ∩ affGe {x} {v, w1} = ∅ := by
  have hsub := aff_ge_subset_aff_gt_union_aff hfan hvw1
  have hdis := disjiont_union_fan hfan hvw hvw1
  rw [Set.union_comm] at hsub
  exact Set.eq_empty_of_subset_empty
    ((Set.inter_subset_inter_right _ hsub).trans hdis.subset)

/-- HOL topology.hl:2227 `aff_ge_inter_aff_ge`：¬collinear {x,v,w} 时
aff_ge {x} {v,w} = aff_ge {x,v} {w} ∩ aff_ge {x,w} {v}。
反向：两式相减得 (t3 - t2')•w = 仿射组合；t3 ≠ t2' 时缩放给出
w ∈ aff{x,v}，与 ¬collinear 矛盾，故 t3 = t2'，直接读出三点组合。 -/
theorem aff_ge_inter_aff_ge {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    affGe {x} {v, w} = affGe {x, v} {w} ∩ affGe {x, w} {v} := by
  have hxv : x ≠ v := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := w)
    he.symm)
  have hxw : x ≠ w := fun he => hnc (collinear3_pair_left he.symm)
  have hvw' : v ≠ w := fun he => hnc (collinear3_pair_right he.symm)
  have hdisj1 : Disjoint ({x} : Set V3) {v, w} := by
    rw [Set.disjoint_singleton_left]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hxv, hxw⟩
  have hdisj2 : Disjoint ({x, v} : Set V3) {w} := by
    rw [Set.disjoint_singleton_right]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun he => hnc (collinear3_pair_left he),
      fun he => hnc (collinear3_pair_right he)⟩
  have hdisj3 : Disjoint ({x, w} : Set V3) {v} := by
    rw [Set.disjoint_singleton_right]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := w) he),
      fun he => hnc (collinear3_pair_right he.symm)⟩
  ext y
  constructor
  · intro hy
    rw [mem_affGe_singleton_pair hdisj1 hvw'] at hy
    obtain ⟨t1, t2, t3, ht2, ht3, hsum, hy⟩ := hy
    constructor
    · rw [mem_affGe_pair hdisj2 hxv]
      exact ⟨t1, t2, t3, ht3, hsum, hy⟩
    · rw [mem_affGe_pair hdisj3 hxw]
      exact ⟨t1, t3, t2, ht2, by linarith, by rw [hy]; module⟩
  · rintro ⟨hy1, hy2⟩
    rw [mem_affGe_pair hdisj2 hxv] at hy1
    rw [mem_affGe_pair hdisj3 hxw] at hy2
    obtain ⟨t1, t2, t3, ht3, hsum1, hy1⟩ := hy1
    obtain ⟨t1', t2', t3', ht3', hsum2, hy2⟩ := hy2
    -- 两式相减：(t3 - t2')•w = (t1' - t1)•x + (t3' - t2)•v
    have hsub : (t3 - t2') • w = (t1' - t1) • x + (t3' - t2) • v := by
      have h12 : t1 • x + t2 • v + t3 • w = t1' • x + t2' • w + t3' • v := by
        rw [← hy1, ← hy2]
      calc (t3 - t2') • w
          = (t1 • x + t2 • v + t3 • w) - (t1 • x + t2 • v + t2' • w) := by module
        _ = (t1' • x + t2' • w + t3' • v) - (t1 • x + t2 • v + t2' • w) := by
          rw [h12]
        _ = (t1' - t1) • x + (t3' - t2) • v := by module
    by_cases hz : t3 - t2' = 0
    · -- t3 = t2'：y 的三点组合由第二式系数读出
      -- （0 ≤ t3' 来自第二式，0 ≤ t2' = t3 来自第一式）
      rw [mem_affGe_singleton_pair hdisj1 hvw']
      have ht3eq : t3 = t2' := sub_eq_zero.mp hz
      exact ⟨t1', t3', t2', ht3', by linarith, by linarith, by rw [hy2]; module⟩
    · -- t3 ≠ t2'：w ∈ aff{x,v}，与 ¬collinear 矛盾
      exfalso
      have hwmem : w ∈ (affineSpan ℝ ({x, v} : Set V3) : Set V3) := by
        rw [affine_hull_2_fan]
        refine ⟨(t3 - t2')⁻¹ * (t1' - t1), (t3 - t2')⁻¹ * (t3' - t2), ?_, ?_⟩
        · have hsum3 : (t1' - t1) + (t3' - t2) = t3 - t2' := by linarith
          rw [← mul_add, hsum3, inv_mul_cancel₀ hz]
        · have h4 : w = (t3 - t2')⁻¹ • ((t3 - t2') • w) :=
            (inv_smul_smul₀ hz w).symm
          rw [h4, hsub]; module
      exact hnc ((collinear3_iff_mem_affineSpan hxv).mpr hwmem)

end Kepler.Text
