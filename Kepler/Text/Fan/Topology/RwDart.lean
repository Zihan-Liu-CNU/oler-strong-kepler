module

public import Kepler.Text.Fan.Topology.RconeFrame

/-!
# Kepler.Text.Fan.Topology.RwDart

Coordinate halfspace box `rFan`, spherical-coordinate azimuth expansion and
reconstruction, image characterization and connectedness of `rwDartFan`,
`JGIYDLE`, and `dartLeadsInto`.

HOL provenance: `fan/topology.hl:3580-4718`.
-/

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom
open Kepler.Text.Fan
open Complex
open TopologyInternal

variable {x v u w : V3} {V : Set V3} {E : Set (Set V3)}

/-! ## Coordinate Halfspaces and `rFan` (`topology.hl:3580-3650`)

Defines `rFan` as the intersection of coordinate halfspaces and proves its
convexity, openness, and connectedness (`r_is_connected_fan`). -/

/-- HOL topology.hl:3580 `r_fan`（HOL `y$1` 1-指标 ↔ `y 0` Fin 3 0-指标）。 -/
def rFan (a b c : ℝ) : Set V3 :=
  {y | y (0 : Fin 3) > 0 ∧ y (1 : Fin 3) > a ∧ y (1 : Fin 3) < b ∧
    y (2 : Fin 3) > 0 ∧ y (2 : Fin 3) < c}

/-- HOL topology.hl:3584 `r1_le_fan`。 -/
def r1LeFan (a : ℝ) : Set V3 := {y | y (0 : Fin 3) > a}

/-- HOL topology.hl:3587 `r2_le_fan`。 -/
def r2LeFan (a : ℝ) : Set V3 := {y | y (1 : Fin 3) > a}

/-- HOL topology.hl:3591 `r3_le_fan`。 -/
def r3LeFan (a : ℝ) : Set V3 := {y | y (2 : Fin 3) > a}

/-- HOL topology.hl:3595 `r1_ge_fan`。 -/
def r1GeFan (a : ℝ) : Set V3 := {y | y (0 : Fin 3) < a}

/-- HOL topology.hl:3598 `r2_ge_fan`。 -/
def r2GeFan (a : ℝ) : Set V3 := {y | y (1 : Fin 3) < a}

/-- HOL topology.hl:3600 `r3_ge_fan`。 -/
def r3GeFan (a : ℝ) : Set V3 := {y | y (2 : Fin 3) < a}

/-- HOL topology.hl:3605 `r_fan_is_inter_halfspace`。 -/
theorem r_fan_is_inter_halfspace (a b c : ℝ) :
    rFan a b c = r1LeFan 0 ∩ r2LeFan a ∩ r2GeFan b ∩ r3LeFan 0 ∩ r3GeFan c := by
  ext y
  simp only [rFan, r1LeFan, r2LeFan, r2GeFan, r3LeFan, r3GeFan, Set.mem_inter_iff,
    Set.mem_setOf_eq]
  tauto

/-- 分量半空间的凸性与开性（HOL CONVEX/OPEN_HALFSPACE_COMPONENT_LT 的
角色：{y | y i < a}）。 -/
private theorem convex_isOpen_component_lt (i : Fin 3) (a : ℝ) :
    Convex ℝ {y : V3 | y i < a} ∧ IsOpen {y : V3 | y i < a} := by
  refine ⟨?_, ?_⟩
  · intro y hy z hz p q hp hq hpq
    simp only [Set.mem_setOf_eq] at hy hz ⊢
    have h1 : ((p • y + q • z : V3) i) = p * (y i) + q * (z i) := by
      simp [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [h1]
    have hpa : p * (y i) ≤ p * a := mul_le_mul_of_nonneg_left hy.le hp
    have hqa : q * (z i) ≤ q * a := mul_le_mul_of_nonneg_left hz.le hq
    have hsum : p * a + q * a = a := by rw [← add_mul, hpq, one_mul]
    by_cases hp0 : p = 0
    · subst hp0
      have hq1 : q = 1 := by linarith
      subst hq1
      linarith [hz]
    · have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      have hpa' : p * (y i) < p * a := mul_lt_mul_of_pos_left hy hp'
      linarith [hpa', hqa, hsum]
  · have hcont : Continuous (fun y : V3 => y.ofLp i) :=
      PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) i
    exact isOpen_Iio.preimage hcont

/-- 分量半空间的凸性与开性（HOL CONVEX/OPEN_HALFSPACE_COMPONENT_GT 的
角色：{y | y i > a}）。 -/
private theorem convex_isOpen_component_gt (i : Fin 3) (a : ℝ) :
    Convex ℝ {y : V3 | y i > a} ∧ IsOpen {y : V3 | y i > a} := by
  refine ⟨?_, ?_⟩
  · intro y hy z hz p q hp hq hpq
    simp only [Set.mem_setOf_eq] at hy hz ⊢
    have h1 : ((p • y + q • z : V3) i) = p * (y i) + q * (z i) := by
      simp [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    rw [h1]
    have hpa : p * (y i) ≥ p * a := mul_le_mul_of_nonneg_left hy.le hp
    have hqa : q * (z i) ≥ q * a := mul_le_mul_of_nonneg_left hz.le hq
    have hsum : p * a + q * a = a := by rw [← add_mul, hpq, one_mul]
    by_cases hp0 : p = 0
    · subst hp0
      have hq1 : q = 1 := by linarith
      subst hq1
      linarith [hz]
    · have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      have hpa' : p * (y i) > p * a := mul_lt_mul_of_pos_left hy hp'
      linarith [hpa', hqa, hsum]
  · have hcont : Continuous (fun y : V3 => y.ofLp i) :=
      PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) i
    exact isOpen_Ioi.preimage hcont

/-- HOL topology.hl:3613 `r1_ge_is_convex_fan`。 -/
theorem r1_ge_is_convex_fan (a : ℝ) :
    Convex ℝ (r1GeFan a) ∧ IsOpen (r1GeFan a) :=
  convex_isOpen_component_lt 0 a

/-- HOL topology.hl:3616 `r2_ge_is_convex_fan`。 -/
theorem r2_ge_is_convex_fan (a : ℝ) :
    Convex ℝ (r2GeFan a) ∧ IsOpen (r2GeFan a) :=
  convex_isOpen_component_lt 1 a

/-- HOL topology.hl:3619 `r3_ge_is_convex_fan`。 -/
theorem r3_ge_is_convex_fan (a : ℝ) :
    Convex ℝ (r3GeFan a) ∧ IsOpen (r3GeFan a) :=
  convex_isOpen_component_lt 2 a

/-- HOL topology.hl:3622 `r1_le_is_convex_fan`。 -/
theorem r1_le_is_convex_fan (a : ℝ) :
    Convex ℝ (r1LeFan a) ∧ IsOpen (r1LeFan a) :=
  convex_isOpen_component_gt 0 a

/-- HOL topology.hl:3625 `r2_le_is_convex_fan`。 -/
theorem r2_le_is_convex_fan (a : ℝ) :
    Convex ℝ (r2LeFan a) ∧ IsOpen (r2LeFan a) :=
  convex_isOpen_component_gt 1 a

/-- HOL topology.hl:3628 `r3_le_is_convex_fan`。 -/
theorem r3_le_is_convex_fan (a : ℝ) :
    Convex ℝ (r3LeFan a) ∧ IsOpen (r3LeFan a) :=
  convex_isOpen_component_gt 2 a

/-- HOL topology.hl:3631 `r_is_connected_fan`。注意：HOL `connected` 在
空集上为真，Mathlib `IsConnected` 要求 Nonempty（rFan 在 a ≥ b 或 c ≤ 0
时为空）——故此处用无 Nonempty 前提的 `IsPreconnected`（HOL
`CONVEX_CONNECTED` ↔ Mathlib `Convex.isPreconnected`）。 -/
theorem r_is_connected_fan (a b c : ℝ) :
    IsPreconnected (rFan a b c) ∧ Convex ℝ (rFan a b c) ∧ IsOpen (rFan a b c) := by
  have hconv : Convex ℝ (rFan a b c) := by
    rw [r_fan_is_inter_halfspace]
    exact ((((convex_isOpen_component_gt 0 0).1.inter
      (convex_isOpen_component_gt 1 a).1).inter
      (convex_isOpen_component_lt 1 b).1).inter
      (convex_isOpen_component_gt 2 0).1).inter
      (convex_isOpen_component_lt 2 c).1
  exact ⟨hconv.isPreconnected, hconv, by
    rw [r_fan_is_inter_halfspace]
    exact ((((convex_isOpen_component_gt 0 0).2.inter
      (convex_isOpen_component_gt 1 a).2).inter
      (convex_isOpen_component_lt 1 b).2).inter
      (convex_isOpen_component_gt 2 0).2).inter
      (convex_isOpen_component_lt 2 c).2⟩

/-- HOL topology.hl:3652 `change_spherical_coordinate_fan`（HOL `t$1`=r、
`t$2`=θ、`t$3`=φ，1-指标 ↔ Fin 3 的 0/1/2）。 -/
noncomputable def changeSphericalCoordinateFan (x v u : V3) : V3 → V3 :=
  fun t => x + (t (0 : Fin 3) * Real.cos (t (1 : Fin 3)) * Real.sin (t (2 : Fin 3))) •
      e1Fan x v u +
    (t (0 : Fin 3) * Real.sin (t (1 : Fin 3)) * Real.sin (t (2 : Fin 3))) •
      e2Fan x v u +
    (t (0 : Fin 3) * Real.cos (t (2 : Fin 3))) • e3Fan x v u

/-! ## Spherical-Coordinate Azimuth Expansion (`topology.hl:3666-3814`)

One-edge fan lemma (`one_edge_fan`), `azimFan`, and `expand_elements_by_azim_fan`
via `azim_eq_of_spec` and `e`-frame axis rotation. -/

/-- HOL topology.hl:3692 `one_edge_fan`：CARD ≤ 1 时 set_of_edge = {u}。 -/
theorem one_edge_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (hcard : ¬ (1 < (setOfEdge v V E).ncard)) :
    setOfEdge v V E = {u} := by
  have hu_soe : u ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v u hfan).mp hvu
  have hle : (setOfEdge v V E).ncard ≤ 1 := by
    by_contra h; push_neg at h; exact hcard h
  have hsub : ({u} : Set V3) ⊆ setOfEdge v V E := Set.singleton_subset_iff.mpr hu_soe
  have h1 : (setOfEdge v V E).ncard ≤ ({u} : Set V3).ncard := by
    rw [Set.ncard_singleton]; exact hle
  exact (Set.eq_of_subset_of_ncard_le hsub h1
    (remark_finite_fan1 v V E hfan.2.2.1.1)).symm

/-- HOL topology.hl:3724 `azim_fan`。 -/
noncomputable def azimFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v w : V3) : ℝ :=
  if 1 < (setOfEdge v V E).ncard then azim x v w (sigmaFan x V E v w) else 2 * Real.pi

/-- HOL fan.hl:1197 `e1_cross_e2_dot_e3_fan`：e-标架右手系。 -/
theorem e1Fan_cross_e2Fan_dot (hnc : ¬ Collinear3 x v u) :
    0 < (cross3 (e1Fan x v u) (e2Fan x v u)) ⬝ᵥ (e3Fan x v u) := by
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have h : cross3 (e1Fan x v u) (e2Fan x v u) = e3Fan x v u := by
    rw [e1Fan, cross3_cross3, dot_coe, dot_coe, e2Fan_dot_self hnc,
      dot_comm (e3Fan x v u) (e2Fan x v u), e2Fan_dot_e3 hnc]
    module
  rw [h, e3Fan_dot_self hvx u]
  norm_num

/-- HOL fan.hl:1205 `orthonormal_e1_e2_e3_fan`。 -/
theorem orthonormal_e1Fan_e2Fan_e3Fan (hnc : ¬ Collinear3 x v u) :
    Orthonormal3 (e1Fan x v u) (e2Fan x v u) (e3Fan x v u) := by
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  exact ⟨e1Fan_dot_self hnc, e2Fan_dot_self hnc, e3Fan_dot_self hvx u,
    e1Fan_dot_e2 hnc, e1Fan_dot_e3 hnc, e2Fan_dot_e3 hnc, by
      rw [← coe_cross3, dot_coe]
      exact e1Fan_cross_e2Fan_dot hnc⟩

/-- HOL topology.hl:3729 `expand_elements_by_azim_fan`：球坐标点的 azim。
经 azim_eq_of_spec（AZIM_UNIQUE 的角色）：e-标架为基准，任意 aligned
标架由 on3_axis_change 的单位复数旋转传递（同 azimSpec_exists 的
桥接模式）。 -/
theorem expand_elements_by_azim_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (x1 x2 x3 : ℝ) (hx1 : 0 < x1) (hx2 : 0 ≤ x2) (hx2' : x2 < 2 * Real.pi)
    (hx3 : 0 < x3) (hx3' : x3 < Real.pi / 2) :
    azim x v u (x + (x1 * Real.cos x2 * Real.sin x3) • e1Fan x v u +
      (x1 * Real.sin x2 * Real.sin x3) • e2Fan x v u +
      (x1 * Real.cos x3) • e3Fan x v u) = x2 := by
  have hnc : ¬ Collinear3 x v u := fan_not_collinear hfan hvu
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have hnv : ‖v - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvx)
  have hframe : Orthonormal3 (e1Fan x v u) (e2Fan x v u) (e3Fan x v u) :=
    orthonormal_e1Fan_e2Fan_e3Fan hnc
  have haxf : (v - x : V3) = dist v x • e3Fan x v u := by
    rw [e3Fan, dist_eq_norm, smul_smul, mul_inv_cancel₀ hnv, one_smul]
  -- (v-x) ⬝ᵥ e3 = ‖v - x‖
  have hvxe3 : (v - x) ⬝ᵥ e3Fan x v u = ‖v - x‖ := by
    rw [e3Fan, coe_smul, dotProduct_smul, smul_eq_mul, ← norm_sq_eq_dot]
    have h2 : ‖v - x‖⁻¹ * ‖v - x‖ ^ 2 = ‖v - x‖ := by field_simp [hnv]
    exact h2
  -- 记 y 与标架点积分量
  set y : V3 := x + (x1 * Real.cos x2 * Real.sin x3) • e1Fan x v u +
    (x1 * Real.sin x2 * Real.sin x3) • e2Fan x v u +
    (x1 * Real.cos x3) • e3Fan x v u with hy
  -- y 的 rep（zOf_of_rep 的输入形）
  have hyrep : y - x = ((x1 * Real.sin x3) * Real.cos x2) • e1Fan x v u +
      ((x1 * Real.sin x3) * Real.sin x2) • e2Fan x v u +
      ((x1 * Real.cos x3) * ‖v - x‖⁻¹) • (v - x) := by
    have h3 : (x1 * Real.cos x3) • e3Fan x v u =
        ((x1 * Real.cos x3) * ‖v - x‖⁻¹) • (v - x) := by
      rw [e3Fan, smul_smul]
    rw [show y - x = (x1 * Real.cos x2 * Real.sin x3) • e1Fan x v u +
        (x1 * Real.sin x2 * Real.sin x3) • e2Fan x v u +
        (x1 * Real.cos x3) • e3Fan x v u from by rw [hy]; module, h3]
    module
  -- u 的 rep：u - x = T1•e1 + T3•e3（e2 分量为 0），ρ = T1，τ = 0
  have hurep : u - x = (((u - x) ⬝ᵥ e1Fan x v u) * Real.cos 0) • e1Fan x v u +
      (((u - x) ⬝ᵥ e1Fan x v u) * Real.sin 0) • e2Fan x v u +
      (((u - x) ⬝ᵥ e3Fan x v u) * ‖v - x‖⁻¹) • (v - x) := by
    have hcoord := coord_eq_sum (e1Fan_dot_self hnc) (e2Fan_dot_self hnc)
      (e3Fan_dot_self hvx u) (e1Fan_dot_e2 hnc) (e1Fan_dot_e3 hnc) (e2Fan_dot_e3 hnc)
      (u - x)
    rw [dot_e2Fan hnc, zero_smul, add_zero] at hcoord
    rw [Real.cos_zero, Real.sin_zero, mul_zero, zero_smul, add_zero, mul_one]
    conv_lhs => rw [hcoord]
    rw [show (((u - x) ⬝ᵥ e3Fan x v u) * ‖v - x‖⁻¹) • (v - x) =
        ((u - x) ⬝ᵥ e3Fan x v u) • e3Fan x v u from by
      rw [e3Fan, smul_smul]]
  -- zOf 计算
  have hzy_f : zOf (e1Fan x v u) (e2Fan x v u) (y - x) =
      ((x1 * Real.sin x3 : ℝ) : ℂ) * Complex.exp (x2 * I) :=
    zOf_of_rep hframe haxf hyrep
  have hzu_f : zOf (e1Fan x v u) (e2Fan x v u) (u - x) =
      (((u - x) ⬝ᵥ e1Fan x v u : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * I) :=
    zOf_of_rep hframe haxf hurep
  -- 非共线（azim_eq_of_spec 的前提）
  have h2 : ¬ Collinear3 x v y := by
    have h := (zOf_ne_zero_iff hframe haxf hvx y).mp ?_
    · exact h
    · rw [hzy_f]
      exact mul_ne_zero (by
        exact_mod_cast (mul_ne_zero hx1.ne'
          (Real.sin_pos_of_pos_of_lt_pi hx3 (by linarith [hx3', Real.pi_pos])).ne'))
        (Complex.exp_ne_zero _)
  -- 主目标经 azim_eq_of_spec
  apply azim_eq_of_spec (fan_not_collinear hfan hvu) h2
  refine ⟨hx2, hx2', ((u - x) ⬝ᵥ e3Fan x v u) / dist v x,
    (x1 * Real.cos x3) / dist v x, ?_⟩
  intro e1 e2 e3 he hax hw
  -- 同轴：e3 = e3Fan
  have he3f : e3 = e3Fan x v u := by
    have hc : dist v x ≠ 0 := dist_ne_zero.mpr hvx
    have hsub : dist v x • e3 - dist v x • e3Fan x v u = 0 := by
      rw [← hax, ← haxf, sub_self]
    rw [← smul_sub] at hsub
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hc)
  obtain ⟨urot, hurot1, hurot⟩ := on3_axis_change he hframe he3f
  set ψ := Complex.arg urot with hψ
  have hue : urot = Complex.exp (ψ * I) := by
    have hp := Complex.norm_mul_exp_arg_mul_I urot
    rw [hurot1, Complex.ofReal_one, one_mul] at hp
    rw [hψ]
    exact hp.symm
  -- u 侧 zOf
  have hz1e : zOf e1 e2 (u - x) =
      (((u - x) ⬝ᵥ e1Fan x v u : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * I) := by
    show (u - x : V3) ⬝ᵥ e1 + (u - x : V3) ⬝ᵥ e2 * I = _
    rw [hurot (u - x),
      show (u - x : V3) ⬝ᵥ e1Fan x v u + (u - x : V3) ⬝ᵥ e2Fan x v u * I
        = zOf (e1Fan x v u) (e2Fan x v u) (u - x) from rfl]
    rw [hzu_f, hue]
    rw [show ((0 : ℝ) : ℂ) * I = (0 : ℂ) from by simp]
    rw [Complex.exp_zero, mul_one]
    ring
  -- y 侧 zOf
  have hz2e : zOf e1 e2 (y - x) =
      ((x1 * Real.sin x3 : ℝ) : ℂ) * Complex.exp (((ψ + x2 : ℝ) : ℂ) * I) := by
    show (y - x : V3) ⬝ᵥ e1 + (y - x : V3) ⬝ᵥ e2 * I = _
    rw [hurot (y - x),
      show (y - x : V3) ⬝ᵥ e1Fan x v u + (y - x : V3) ⬝ᵥ e2Fan x v u * I
        = zOf (e1Fan x v u) (e2Fan x v u) (y - x) from rfl]
    rw [hzy_f, hue, mul_left_comm, ← Complex.exp_add]
    congr 1
    congr 1
    push_cast
    ring
  -- rep 回填
  have hT1 : 0 < (u - x) ⬝ᵥ e1Fan x v u := udot_e1Fan hnc
  have hr2 : 0 < x1 * Real.sin x3 :=
    mul_pos hx1 (Real.sin_pos_of_pos_of_lt_pi hx3 (by linarith [hx3', Real.pi_pos]))
  refine ⟨ψ, (u - x) ⬝ᵥ e1Fan x v u, x1 * Real.sin x3, ?_, ?_, hT1, hr2⟩
  · have hrep := rep_of_zOf he hax hw u ψ ((u - x) ⬝ᵥ e1Fan x v u) hz1e
    rw [he3f] at hrep
    exact hrep
  · have hrep := rep_of_zOf he hax hw y (ψ + x2) (x1 * Real.sin x3) hz2e
    have hye3 : (y - x) ⬝ᵥ e3Fan x v u = x1 * Real.cos x3 := by
      rw [hyrep]
      rw [← inner_eq_dot, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left]
      rw [inner_eq_dot, inner_eq_dot, inner_eq_dot, e1Fan_dot_e3 hnc,
        e2Fan_dot_e3 hnc, hvxe3]
      simp only [mul_zero, add_zero, zero_add]
      rw [mul_assoc, inv_mul_cancel₀ hnv, mul_one]
    rw [he3f, hye3] at hrep
    exact hrep

/-- azimFan ≤ 2π（两个分支：azim_lt_two_pi / 平凡）。 -/
private theorem azimFan_le_two_pi (x : V3) (V : Set V3) (E : Set (Set V3))
    (v w : V3) : azimFan x V E v w ≤ 2 * Real.pi := by
  rw [azimFan]
  by_cases hcard : 1 < (setOfEdge v V E).ncard
  · rw [if_pos hcard]
    exact le_of_lt (azim_lt_two_pi x v w _)
  · rw [if_neg hcard]

/-! ## Spherical Reconstruction and Image Characterization of `rwDartFan` (`topology.hl:3815-4436`)

`arcVFan`, `spherical_coordinates_eFan`, and
`rw_dart_is_image_set_spherical_coordinate`. -/

/-- HOL sphere.hl:375 `arcV`（HOL `acs` ↔ Mathlib `Real.arccos`；
HOL 用 norm，此处用 dist——dist v u = ‖v - u‖）。 -/
noncomputable def arcVFan (u v w : V3) : ℝ :=
  Real.arccos (((v - u) ⬝ᵥ (w - u)) / (dist v u * dist w u))

/-- 标准正交组合的范数平方（Parseval）。 -/
private theorem norm_sq_combo {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3)
    (a b c : ℝ) : ‖a • e1 + b • e2 + c • e3‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨h1, h2, h3, h12, h13, h23, -⟩ := he
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [inner_eq_dot, inner_eq_dot, inner_eq_dot, inner_eq_dot, inner_eq_dot,
    inner_eq_dot, inner_eq_dot, inner_eq_dot, inner_eq_dot]
  rw [h1, h2, h3, h12, h13, h23, dot_comm e2 e1, h12, dot_comm e3 e1, h13,
    dot_comm e3 e2, h23]
  ring

/-- HOL Multivariate-flyspeck.ml:3572 `SPHERICAL_COORDINATES` 的 e-标架
特化：y = x + dist•(cos θ sin φ e1 + sin θ sin φ e2 + cos φ e3)，
θ = azim x v u y，φ = arcVFan x y v。 -/
private theorem spherical_coordinates_eFan (hnc1 : ¬ Collinear3 x v u)
    (hnc2 : ¬ Collinear3 x v y) :
    y = x + (dist y x * Real.cos (azim x v u y) * Real.sin (arcVFan x y v)) •
        e1Fan x v u +
      (dist y x * Real.sin (azim x v u y) * Real.sin (arcVFan x y v)) •
        e2Fan x v u +
      (dist y x * Real.cos (arcVFan x y v)) • e3Fan x v u := by
  have hvx : v ≠ x := fun he => hnc1 (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have hnv : ‖v - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvx)
  have hyx0 : y ≠ x := fun he => hnc2 (collinear3_pair_left he)
  have hny : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx0)
  have hframe := orthonormal_e1Fan_e2Fan_e3Fan hnc1
  have haxf : (v - x : V3) = ‖v - x‖ • e3Fan x v u := by
    rw [e3Fan, smul_smul, mul_inv_cancel₀ hnv, one_smul]
  have haxf' : (v - x : V3) = dist v x • e3Fan x v u := by
    rw [dist_eq_norm]; exact haxf
  -- azim_master 在 e 标架取值：u 的 rep 角度为 ψ，y 的为 ψ + azim
  obtain ⟨-, -, h1, h2, hspec⟩ := azim_master x v u y
  obtain ⟨ψ, r1, r2, hu_rep, hy_rep, hr1, hr2⟩ :=
    hspec (e1Fan x v u) (e2Fan x v u) (e3Fan x v u) hframe haxf' hvx
  -- ψ = 0：u 的 rep 的 e2 分量 = 0（dot_e2Fan）、e1 分量 > 0（udot_e1Fan）
  have hue2 : inner ℝ (u - x) (e2Fan x v u) = 0 := by
    rw [inner_eq_dot]
    exact dot_e2Fan hnc1
  have hue2' : inner ℝ (u - x) (e2Fan x v u) = r1 * Real.sin ψ := by
    conv_lhs => rw [hu_rep]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, inner_eq_dot, inner_eq_dot, inner_eq_dot,
      e1Fan_dot_e2 hnc1, e2Fan_dot_self hnc1, vdot_e2Fan hnc1]
    ring
  have hue1' : inner ℝ (u - x) (e1Fan x v u) = r1 * Real.cos ψ := by
    conv_lhs => rw [hu_rep]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, inner_eq_dot, inner_eq_dot, inner_eq_dot,
      e1Fan_dot_self hnc1, dot_comm (e2Fan x v u) (e1Fan x v u),
      e1Fan_dot_e2 hnc1, vdot_e1Fan hnc1]
    ring
  have hT1 : 0 < inner ℝ (u - x) (e1Fan x v u) := by
    rw [inner_eq_dot]
    exact udot_e1Fan hnc1
  rw [hue1'] at hT1
  have hψ0 : Real.sin ψ = 0 := by
    have h : r1 * Real.sin ψ = 0 := hue2'.symm.trans hue2
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (hr1 hnc1))
  have hψ1 : Real.cos ψ = 1 := by
    have hsc := Real.sin_sq_add_cos_sq ψ
    rw [hψ0] at hsc
    have hcos2 : Real.cos ψ ^ 2 = 1 := by linarith [hsc]
    have hcos0 : 0 < Real.cos ψ :=
      pos_of_mul_pos_right hT1 (le_of_lt (hr1 hnc1))
    rcases (sq_eq_one_iff.mp hcos2) with h | h
    · exact h
    · linarith
  have hcos : Real.cos (ψ + azim x v u y) = Real.cos (azim x v u y) := by
    rw [Real.cos_add, hψ0, hψ1]; ring
  have hsin : Real.sin (ψ + azim x v u y) = Real.sin (azim x v u y) := by
    rw [Real.sin_add, hψ0, hψ1]; ring
  rw [hcos, hsin] at hy_rep
  -- 轴分量：(y-x)·e3Fan = h2 * ‖v-x‖
  have hvxe3 : (v - x) ⬝ᵥ e3Fan x v u = ‖v - x‖ := by
    rw [e3Fan, coe_smul, dotProduct_smul, smul_eq_mul, ← norm_sq_eq_dot]
    have h2 : ‖v - x‖⁻¹ * ‖v - x‖ ^ 2 = ‖v - x‖ := by field_simp [hnv]
    exact h2
  have hye3 : inner ℝ (y - x) (e3Fan x v u) = h2 * ‖v - x‖ := by
    conv_lhs => rw [hy_rep]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, inner_eq_dot, inner_eq_dot, inner_eq_dot,
      e1Fan_dot_e3 hnc1, e2Fan_dot_e3 hnc1, hvxe3]
    ring
  -- (y-x)·(v-x) = h2·‖v-x‖²
  have hyvx : (y - x) ⬝ᵥ (v - x) = h2 * ‖v - x‖ * ‖v - x‖ := by
    have haxf2 : (WithLp.toLp 2 (v.ofLp - x.ofLp) : V3) = ‖v - x‖ • e3Fan x v u :=
      haxf
    rw [← inner_eq_dot, haxf2, real_inner_smul_right, hye3]
    ring
  -- cos φ 与 Cauchy-Schwarz 界
  have hcb : |((y - x) ⬝ᵥ (v - x)) / (dist y x * dist v x)| ≤ 1 := by
    have hdpos : (0:ℝ) < dist y x * dist v x :=
      mul_pos (dist_pos.mpr hyx0) (dist_pos.mpr hvx)
    rw [abs_div, abs_of_pos hdpos, div_le_one hdpos,
      show dist y x * dist v x = ‖y - x‖ * ‖v - x‖ from by
        rw [dist_eq_norm, dist_eq_norm], ← inner_eq_dot]
    exact abs_real_inner_le_norm _ _
  obtain ⟨hcb1, hcb2⟩ := abs_le.mp hcb
  have hcosφ : Real.cos (arcVFan x y v) =
      ((y - x) ⬝ᵥ (v - x)) / (dist y x * dist v x) := by
    rw [arcVFan]
    exact Real.cos_arccos hcb1 hcb2
  -- dist y x · cos φ = h2·‖v-x‖
  have hrcos : dist y x * Real.cos (arcVFan x y v) = h2 * ‖v - x‖ := by
    rw [hcosφ, hyvx]
    rw [show dist y x * dist v x = ‖y - x‖ * ‖v - x‖ from by
      rw [dist_eq_norm, dist_eq_norm]]
    rw [show dist y x = ‖y - x‖ from by rw [dist_eq_norm]]
    field_simp [hny, hnv]
  -- ‖y-x‖² = r2² + (h2·‖v-x‖)²（Parseval）
  have haxial : h2 • (v - x) = (h2 * ‖v - x‖) • e3Fan x v u := by
    conv_lhs => rw [haxf]
    module
  have hnorm2 : ‖y - x‖ ^ 2 = r2 ^ 2 + (h2 * ‖v - x‖) ^ 2 := by
    have hrep : y - x = (r2 * Real.cos (azim x v u y)) • e1Fan x v u +
        (r2 * Real.sin (azim x v u y)) • e2Fan x v u +
        (h2 * ‖v - x‖) • e3Fan x v u := by
      rw [hy_rep, haxial]
    have h := norm_sq_combo hframe (r2 * Real.cos (azim x v u y))
      (r2 * Real.sin (azim x v u y)) (h2 * ‖v - x‖)
    rw [← hrep] at h
    rw [h, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  -- r2 = dist y x · sin φ
  have hr2 : r2 = dist y x * Real.sin (arcVFan x y v) := by
    have h1 : (h2 * ‖v - x‖) ^ 2 = (dist y x * Real.cos (arcVFan x y v)) ^ 2 := by
      rw [hrcos]
    have hsin2 : Real.sin (arcVFan x y v) ^ 2 = 1 - Real.cos (arcVFan x y v) ^ 2 :=
      Real.sin_sq _
    have hpos : 0 ≤ dist y x * Real.sin (arcVFan x y v) :=
      mul_nonneg dist_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _)
          (Real.arccos_le_pi _))
    have hrc : dist y x = ‖y - x‖ := by rw [dist_eq_norm]
    rw [← hrc] at hnorm2
    have hsq : r2 ^ 2 = (dist y x * Real.sin (arcVFan x y v)) ^ 2 := by
      have e2 : (dist y x * Real.sin (arcVFan x y v)) ^ 2 =
          dist y x ^ 2 - (dist y x * Real.cos (arcVFan x y v)) ^ 2 := by
        rw [mul_pow, mul_pow, hsin2]; ring
      rw [e2, ← h1]
      linarith [hnorm2]
    exact (sq_eq_sq₀ (le_of_lt (hr2 hnc2)) hpos).mp hsq
  -- 终组装
  have hyfinal : y - x =
      (dist y x * Real.cos (azim x v u y) * Real.sin (arcVFan x y v)) •
        e1Fan x v u +
      (dist y x * Real.sin (azim x v u y) * Real.sin (arcVFan x y v)) •
        e2Fan x v u +
      (dist y x * Real.cos (arcVFan x y v)) • e3Fan x v u := by
    rw [hy_rep, haxial, hr2, hrcos]
    module
  conv_lhs => rw [show y = x + (y - x) from by module]
  rw [hyfinal]
  module

/-- HOL topology.hl:3815 `rw_dart_is_image_set_spherical_coordinate`：
球坐标映射在 r_fan 上的像 = rw_dart（CARD > 1 时为 wedge ∩ rcone(cos h)，
CARD ≤ 1 时为 `univ \ aff_ge {x,v} {u}` ∩ rcone(cos h)）。
证明重构：正向用 expand_elements_by_azim_fan（azim = t 1）、
norm_sq_combo（dist = t 0）与 cos 在 [0,π] 严格递减（rcone 成员）；
CARD ≤ 1 分支用 AZIM_EQ_0_GE_ALT（azim_eq_zero_iff_alt）排除 affGe。
反向取证人 t = (dist y x, azim x v u y, arcVFan x y v)：arcV ∈ (0, h) 由
rcone 条件 + 严格 Cauchy–Schwarz（inner_lt_norm_mul_iff_real，非共线
给出严格性）+ arccos 在 [-1,1] 严格递减；重建等式即
spherical_coordinates_eFan。 -/
theorem rw_dart_is_image_set_spherical_coordinate (hfan : FAN x V E)
    (hvu : {v, u} ∈ E) (h0 : 0 < h) (h1 : h < Real.pi / 2) :
    changeSphericalCoordinateFan x v u ''
        rFan (azim x v u u) (azimFan x V E v u) h =
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos h) := by
  have hnc : ¬ Collinear3 x v u := fan_not_collinear hfan hvu
  have hvx : v ≠ x := fun he => hnc (collinear3_of_eq (v := x) (w := v) (w1 := u) he)
  have hxv : x ≠ v := fan_x_ne_v hfan hvu
  have hnv : ‖v - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hvx)
  have hnvpos : 0 < ‖v - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvx)
  have hframe := orthonormal_e1Fan_e2Fan_e3Fan hnc
  have haxf : (v - x : V3) = ‖v - x‖ • e3Fan x v u := by
    rw [e3Fan, smul_smul, mul_inv_cancel₀ hnv, one_smul]
  have hazu : azim x v u u = 0 := azim_self x v u
  have hdisj : Disjoint ({x, v} : Set V3) {u} := by
    rw [Set.disjoint_singleton_right]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun he => hnc (collinear3_pair_left he),
      fun he => hnc (collinear3_pair_right he)⟩
  ext y
  constructor
  · -- 正向：像 ⊆ rwDart
    rintro ⟨t, ht, rfl⟩
    simp only [rFan, Set.mem_setOf_eq] at ht
    obtain ⟨ht0, ht1lo, ht1hi, ht2lo, ht2hi⟩ := ht
    rw [hazu] at ht1lo
    have ht1lt : t 1 < 2 * Real.pi :=
      lt_of_lt_of_le ht1hi (azimFan_le_two_pi x V E v u)
    have ht2lt : t 2 < Real.pi / 2 := lt_trans ht2hi h1
    have hs2 : 0 < Real.sin (t 2) :=
      Real.sin_pos_of_pos_of_lt_pi ht2lo (by have := Real.pi_pos; linarith)
    -- y - x 的分量展开
    have hyrep : changeSphericalCoordinateFan x v u t - x =
        (t 0 * Real.cos (t 1) * Real.sin (t 2)) • e1Fan x v u +
        (t 0 * Real.sin (t 1) * Real.sin (t 2)) • e2Fan x v u +
        (t 0 * Real.cos (t 2)) • e3Fan x v u := by
      rw [show changeSphericalCoordinateFan x v u t = x +
          (t 0 * Real.cos (t 1) * Real.sin (t 2)) • e1Fan x v u +
          (t 0 * Real.sin (t 1) * Real.sin (t 2)) • e2Fan x v u +
          (t 0 * Real.cos (t 2)) • e3Fan x v u from rfl]
      module
    -- azim y = t 1
    have hyaz : azim x v u (changeSphericalCoordinateFan x v u t) = t 1 :=
      expand_elements_by_azim_fan hfan hvu (t 0) (t 1) (t 2) ht0 (le_of_lt ht1lo)
        ht1lt ht2lo ht2lt
    -- 非共线：共线 ⟹ y - x 平行 v - x ⟹ e1/e2 分量同零，与 sin²+cos²=1 矛盾
    have hncy : ¬ Collinear3 x v (changeSphericalCoordinateFan x v u t) := by
      intro hc
      obtain ⟨c, hc⟩ := (collinear3_iff_smul (w := v) (v := x) hvx).mp hc
      have hd1 : inner ℝ (changeSphericalCoordinateFan x v u t - x) (e1Fan x v u) =
          t 0 * Real.cos (t 1) * Real.sin (t 2) := by
        conv_lhs => rw [hyrep]
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, inner_eq_dot, inner_eq_dot, inner_eq_dot,
          e1Fan_dot_self hnc, dot_comm (e2Fan x v u) (e1Fan x v u), e1Fan_dot_e2 hnc,
          dot_comm (e3Fan x v u) (e1Fan x v u), e1Fan_dot_e3 hnc]
        ring
      have hd1' : inner ℝ (changeSphericalCoordinateFan x v u t - x) (e1Fan x v u) =
          0 := by
        conv_lhs => rw [hc]
        rw [real_inner_smul_left, inner_eq_dot, vdot_e1Fan hnc, mul_zero]
      have hcos0 : Real.cos (t 1) = 0 := by
        have hh := hd1.symm.trans hd1'
        rcases mul_eq_zero.mp hh with hh | hh
        · rcases mul_eq_zero.mp hh with hh | hh
          · exact absurd hh (ne_of_gt ht0)
          · exact hh
        · exact absurd hh (ne_of_gt hs2)
      have hd2 : inner ℝ (changeSphericalCoordinateFan x v u t - x) (e2Fan x v u) =
          t 0 * Real.sin (t 1) * Real.sin (t 2) := by
        conv_lhs => rw [hyrep]
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, inner_eq_dot, inner_eq_dot, inner_eq_dot,
          e1Fan_dot_e2 hnc, e2Fan_dot_self hnc,
          dot_comm (e3Fan x v u) (e2Fan x v u), e2Fan_dot_e3 hnc]
        ring
      have hd2' : inner ℝ (changeSphericalCoordinateFan x v u t - x) (e2Fan x v u) =
          0 := by
        conv_lhs => rw [hc]
        rw [real_inner_smul_left, inner_eq_dot, vdot_e2Fan hnc, mul_zero]
      have hsin0 : Real.sin (t 1) = 0 := by
        have hh := hd2.symm.trans hd2'
        rcases mul_eq_zero.mp hh with hh | hh
        · rcases mul_eq_zero.mp hh with hh | hh
          · exact absurd hh (ne_of_gt ht0)
          · exact hh
        · exact absurd hh (ne_of_gt hs2)
      have hsc := Real.sin_sq_add_cos_sq (t 1)
      rw [hsin0, hcos0] at hsc
      norm_num at hsc
    -- dist y x = t 0（Parseval + 三角恒等式）
    have hdist : dist (changeSphericalCoordinateFan x v u t) x = t 0 := by
      have h2 := norm_sq_combo hframe (t 0 * Real.cos (t 1) * Real.sin (t 2))
        (t 0 * Real.sin (t 1) * Real.sin (t 2)) (t 0 * Real.cos (t 2))
      rw [← hyrep] at h2
      have htrig : (t 0 * Real.cos (t 1) * Real.sin (t 2)) ^ 2 +
          (t 0 * Real.sin (t 1) * Real.sin (t 2)) ^ 2 + (t 0 * Real.cos (t 2)) ^ 2 =
          t 0 ^ 2 := by
        have e1 : (t 0 * Real.cos (t 1) * Real.sin (t 2)) ^ 2 +
            (t 0 * Real.sin (t 1) * Real.sin (t 2)) ^ 2 =
            t 0 ^ 2 * Real.sin (t 2) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← add_mul, ← mul_add,
            Real.cos_sq_add_sin_sq, mul_one]
        rw [e1, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
      rw [dist_eq_norm]
      exact (sq_eq_sq₀ (norm_nonneg _) (le_of_lt ht0)).mp (h2.trans htrig)
    -- e3 分量与 rcone 点积
    have hye3 : inner ℝ (changeSphericalCoordinateFan x v u t - x) (e3Fan x v u) =
        t 0 * Real.cos (t 2) := by
      conv_lhs => rw [hyrep]
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_eq_dot, inner_eq_dot, inner_eq_dot,
        e1Fan_dot_e3 hnc, e2Fan_dot_e3 hnc, e3Fan_dot_self hvx u]
      ring
    have hyvx : (changeSphericalCoordinateFan x v u t - x) ⬝ᵥ (v - x) =
        ‖v - x‖ * (t 0 * Real.cos (t 2)) := by
      have haxf2 : (WithLp.toLp 2 (v.ofLp - x.ofLp) : V3) = ‖v - x‖ • e3Fan x v u :=
        haxf
      rw [← inner_eq_dot, haxf2, real_inner_smul_right, hye3]
    -- 组装 wDart ∩ rcone
    rw [rwDartFan]
    refine ⟨?_, ?_⟩
    · rw [wDartFan]
      by_cases hcard : 1 < (setOfEdge v V E).ncard
      · rw [if_pos (show (setOfEdge v V E).ncard > 1 from hcard)]
        rw [wedge, Set.mem_setOf_eq]
        show ¬ Collinear3 x v (changeSphericalCoordinateFan x v u t) ∧
          0 < azim x v u (changeSphericalCoordinateFan x v u t) ∧
          azim x v u (changeSphericalCoordinateFan x v u t) <
            azim x v u (sigmaFan x V E v u)
        refine ⟨hncy, by rw [hyaz]; exact ht1lo, ?_⟩
        rw [hyaz]
        rw [azimFan, if_pos hcard] at ht1hi
        exact ht1hi
      · have hsoe := one_edge_fan hfan hvu hcard
        rw [if_neg (show ¬ (setOfEdge v V E).ncard > 1 from hcard), if_pos hsoe]
        rw [Set.mem_sdiff]
        refine ⟨Set.mem_univ _, fun hge => ?_⟩
        obtain ⟨t1, t2, t3, ht3, hsum, hycombo⟩ := (mem_affGe_pair hdisj hxv).mp hge
        rcases eq_or_lt_of_le ht3 with ht3 | ht3
        · subst ht3
          apply hncy
          rw [collinear3_iff_mem_affineSpan hxv, affine_hull_2_fan]
          refine ⟨t1, t2, by linarith, ?_⟩
          rw [hycombo, zero_smul, add_zero]
        · have hxu : x ≠ u := fun he => hnc (collinear3_pair_left he.symm)
          have hvu' : v ≠ u := fun he => hnc (collinear3_pair_right he.symm)
          have hgt := affGt_of_triple t1 t2 t3 ht3 hsum hycombo hxv hxu hvu'
          have haz0 := (azim_eq_zero_iff_alt hnc hncy).mpr hgt
          rw [hyaz] at haz0
          linarith
    · show (changeSphericalCoordinateFan x v u t - x) ⬝ᵥ (v - x) >
        dist (changeSphericalCoordinateFan x v u t) x * dist v x * Real.cos h
      rw [hyvx, hdist, show dist v x = ‖v - x‖ from by rw [dist_eq_norm]]
      have hcos : Real.cos h < Real.cos (t 2) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt ht2lo)
          (by have := Real.pi_pos; linarith) ht2hi
      calc t 0 * ‖v - x‖ * Real.cos h < t 0 * ‖v - x‖ * Real.cos (t 2) :=
            mul_lt_mul_of_pos_left hcos (mul_pos ht0 hnvpos)
        _ = ‖v - x‖ * (t 0 * Real.cos (t 2)) := by ring
  · -- 反向：rwDart ⊆ 像
    intro hy
    rw [rwDartFan, Set.mem_inter_iff] at hy
    obtain ⟨hyw, hyr⟩ := hy
    have hyr' : (y - x) ⬝ᵥ (v - x) > dist y x * dist v x * Real.cos h := hyr
    have hyx : y ≠ x := by
      intro he
      rw [he, sub_self, zero_dot, dist_self, zero_mul, zero_mul] at hyr'
      exact lt_irrefl 0 hyr'
    have hdy : 0 < dist y x := dist_pos.mpr hyx
    have hdpos : (0:ℝ) < dist y x * dist v x := mul_pos hdy (dist_pos.mpr hvx)
    rw [wDartFan] at hyw
    -- 公共尾段：给定非共线与 azim 界，构造证人
    have tail : ¬ Collinear3 x v y → azim x v u u < azim x v u y →
        azim x v u y < azimFan x V E v u →
        y ∈ changeSphericalCoordinateFan x v u ''
          rFan (azim x v u u) (azimFan x V E v u) h := by
      intro hncy hazlo hazhi
      -- Cauchy–Schwarz 界：比值 ∈ [-1, 1]
      have hzabs : |(y - x) ⬝ᵥ (v - x) / (dist y x * dist v x)| ≤ 1 := by
        rw [abs_div, abs_of_pos hdpos, div_le_one hdpos,
          show dist y x * dist v x = ‖y - x‖ * ‖v - x‖ from by
            rw [dist_eq_norm, dist_eq_norm], ← inner_eq_dot]
        exact abs_real_inner_le_norm _ _
      have hzmem : (y - x) ⬝ᵥ (v - x) / (dist y x * dist v x) ∈ Set.Icc (-1) 1 :=
        Set.mem_Icc.mpr (abs_le.mp hzabs)
      -- 严格 < 1（非共线 ⟹ 严格 Cauchy–Schwarz）
      have hzlt : (y - x) ⬝ᵥ (v - x) / (dist y x * dist v x) < 1 := by
        rw [div_lt_one hdpos,
          show dist y x * dist v x = ‖y - x‖ * ‖v - x‖ from by
            rw [dist_eq_norm, dist_eq_norm], ← inner_eq_dot,
          show (WithLp.toLp 2 (v.ofLp - x.ofLp) : V3) = v - x from rfl,
          inner_lt_norm_mul_iff_real]
        intro heq
        apply hncy
        refine (collinear3_iff_smul (w := v) (v := x) hvx).mpr ⟨‖y - x‖ / ‖v - x‖, ?_⟩
        have e2 : y - x = (‖y - x‖ / ‖v - x‖) • (v - x) := by
          have e3 : (‖y - x‖ / ‖v - x‖) • (v - x) = ‖v - x‖⁻¹ • (‖y - x‖ • (v - x)) := by
            rw [div_eq_mul_inv, mul_comm ‖y - x‖ ‖v - x‖⁻¹, ← smul_smul]
          rw [e3, ← heq, smul_smul, inv_mul_cancel₀ hnv, one_smul]
        exact e2
      -- arcV ∈ (0, h)
      have hpos_arc : 0 < arcVFan x y v := by
        show 0 < Real.arccos (((y - x) ⬝ᵥ (v - x)) / (dist y x * dist v x))
        have hanti := Real.strictAntiOn_arccos hzmem
          (show (1:ℝ) ∈ Set.Icc (-1) 1 from ⟨by norm_num, le_refl 1⟩) hzlt
        rw [Real.arccos_one] at hanti
        exact hanti
      have harclt : arcVFan x y v < h := by
        have hcoslt : Real.cos h < (y - x) ⬝ᵥ (v - x) / (dist y x * dist v x) := by
          rw [lt_div_iff₀ hdpos]
          calc Real.cos h * (dist y x * dist v x) = dist y x * dist v x * Real.cos h :=
                by ring
            _ < (y - x) ⬝ᵥ (v - x) := hyr'
        have hanti := Real.strictAntiOn_arccos
          (show Real.cos h ∈ Set.Icc (-1) 1 from ⟨Real.neg_one_le_cos h, Real.cos_le_one h⟩)
          hzmem hcoslt
        rw [Real.arccos_cos (le_of_lt h0) (by have := Real.pi_pos; linarith)] at hanti
        show Real.arccos (((y - x) ⬝ᵥ (v - x)) / (dist y x * dist v x)) < h
        exact hanti
      -- 证人与重建等式
      refine ⟨WithLp.toLp 2 ![dist y x, azim x v u y, arcVFan x y v], ?_, ?_⟩
      · simp only [rFan, Set.mem_setOf_eq]
        exact ⟨hdy, hazlo, hazhi, hpos_arc, harclt⟩
      · show x + (dist y x * Real.cos (azim x v u y) * Real.sin (arcVFan x y v)) •
            e1Fan x v u +
          (dist y x * Real.sin (azim x v u y) * Real.sin (arcVFan x y v)) •
            e2Fan x v u +
          (dist y x * Real.cos (arcVFan x y v)) • e3Fan x v u = y
        exact (spherical_coordinates_eFan hnc hncy).symm
    by_cases hcard : 1 < (setOfEdge v V E).ncard
    · rw [if_pos (show (setOfEdge v V E).ncard > 1 from hcard)] at hyw
      rw [wedge, Set.mem_setOf_eq] at hyw
      obtain ⟨hncy, hazlo, hazhi⟩ := hyw
      refine tail hncy (by rw [hazu]; exact hazlo) ?_
      rw [azimFan, if_pos hcard]
      exact hazhi
    · have hsoe := one_edge_fan hfan hvu hcard
      rw [if_neg (show ¬ (setOfEdge v V E).ncard > 1 from hcard), if_pos hsoe] at hyw
      rw [Set.mem_sdiff] at hyw
      obtain ⟨-, hyw⟩ := hyw
      have hncy : ¬ Collinear3 x v y := fun hc =>
        hyw (aff_subset_aff_ge hdisj ((collinear3_iff_mem_affineSpan hxv).mp hc))
      refine tail hncy ?_ ?_
      · rw [hazu]
        rcases eq_or_lt_of_le (azim_nonneg x v u y) with h0' | h0'
        · exfalso
          exact hyw (affGt_subset_affGe _ _ ((azim_eq_zero_iff_alt hnc hncy).mp h0'.symm))
        · exact h0'
      · rw [azimFan, if_neg hcard]
        exact azim_lt_two_pi x v u y

/-! ## Connectedness of `rwDartFan` and `dartLeadsInto` (`topology.hl:4436-4718`)

Continuity of spherical coordinates, connectedness and nonemptiness of
`rwDartFan`, `JGIYDLE`, `dartLeadsInto` specification and uniqueness, and
membership in `topologicalComponentYfan`. -/

/-- HOL topology.hl:3673 `continuous_change_spherical_coordinate_fan`
（HOL 逐点 `continuous at x`，此处取全局连续形；连通像论证只需
ContinuousOn）。分量映射连续（PiLp.continuous_apply）+ 三角/乘法/
数乘/加法封闭性。 -/
theorem continuous_changeSphericalCoordinateFan (x v u : V3) :
    Continuous (changeSphericalCoordinateFan x v u) := by
  have hc : ∀ i : Fin 3, Continuous fun t : V3 => t i :=
    fun i => PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) i
  show Continuous fun t : V3 => x + (t (0 : Fin 3) * Real.cos (t (1 : Fin 3)) *
      Real.sin (t (2 : Fin 3))) • e1Fan x v u +
    (t (0 : Fin 3) * Real.sin (t (1 : Fin 3)) * Real.sin (t (2 : Fin 3))) •
      e2Fan x v u +
    (t (0 : Fin 3) * Real.cos (t (2 : Fin 3))) • e3Fan x v u
  refine ((continuous_const.add ?_).add ?_).add ?_
  · exact (((hc 0).mul (Real.continuous_cos.comp (hc 1))).mul
      (Real.continuous_sin.comp (hc 2))).smul continuous_const
  · exact (((hc 0).mul (Real.continuous_sin.comp (hc 1))).mul
      (Real.continuous_sin.comp (hc 2))).smul continuous_const
  · exact ((hc 0).mul (Real.continuous_cos.comp (hc 2))).smul continuous_const

/-- HOL topology.hl:4436 `connected_rw_dart_fan`：0 < h < π/2 时
rw_dart(cos h) 预连通。经 rw_dart_is_image_set_spherical_coordinate 化为
rFan 的连续像；rFan 凸 ⟹ 预连通（r_is_connected_fan）。 -/
theorem connected_rw_dart_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (h0 : 0 < h) (h1 : h < Real.pi / 2) :
    IsPreconnected (rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos h)) := by
  rw [← rw_dart_is_image_set_spherical_coordinate hfan hvu h0 h1]
  exact (r_is_connected_fan _ _ _).1.image _
    (continuous_changeSphericalCoordinateFan x v u).continuousOn

/-- HOL topology.hl:4477 `not_empty_rw_dart_fan`：0 < h < π/2 时
rw_dart(cos h) 非空（HOL `~(... = {})` ↔ `Set.Nonempty`）。经像刻画化为
rFan 非空：CARD > 1 时 azimFan = azim x v u (σu) > 0（azim = 0 会导致
u = σu，与 key_lemma_cyclic 矛盾），证人 (1, azim/2, h/2)；CARD ≤ 1 时
azimFan = 2π，证人 (1, π, h/2)。 -/
theorem not_empty_rw_dart_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (h0 : 0 < h) (h1 : h < Real.pi / 2) :
    (rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos h)).Nonempty := by
  rw [← rw_dart_is_image_set_spherical_coordinate hfan hvu h0 h1]
  apply Set.Nonempty.image
  by_cases hcard : 1 < (setOfEdge v V E).ncard
  · -- CARD > 1：azimFan = azim x v u (σu)
    have hσedge : {v, sigmaFan x V E v u} ∈ E := by
      have hm := sigma_fan_in_setOfEdge hfan
        ((properties_of_setOfEdge_fan x V E v u hfan).mp hvu)
      simp only [setOfEdge, Set.mem_setOf_eq] at hm
      exact hm.1
    have hazim_pos : 0 < azim x v u (sigmaFan x V E v u) := by
      rcases eq_or_lt_of_le (azim_nonneg x v u (sigmaFan x V E v u)) with h0' | h0'
      · exfalso
        have hσu : u = sigmaFan x V E v u :=
          unique_azim0_point_fan hfan hvu hσedge h0'.symm
        have h1ne := key_lemma_cyclic x V E hfan hvu 1 (by norm_num) hcard
        apply h1ne
        show sigmaFan x V E v u = u
        exact hσu.symm
      · exact h0'
    refine ⟨WithLp.toLp 2 ![1, azim x v u (sigmaFan x V E v u) / 2, h / 2], ?_⟩
    rw [rFan, azimFan, if_pos hcard, azim_self]
    simp only [Set.mem_setOf_eq]
    exact ⟨zero_lt_one, half_pos hazim_pos, half_lt_self hazim_pos,
      half_pos h0, half_lt_self h0⟩
  · -- CARD ≤ 1：azimFan = 2π
    refine ⟨WithLp.toLp 2 ![1, Real.pi, h / 2], ?_⟩
    rw [rFan, azimFan, if_neg hcard, azim_self]
    simp only [Set.mem_setOf_eq]
    exact ⟨zero_lt_one, Real.pi_pos, lt_two_mul_self Real.pi_pos,
      half_pos h0, half_lt_self h0⟩

/-- HOL topology.hl:4526 `JGIYDLE`：rw_dart 的四项性质打包（非空、
随半径单调缩小、某半径避开 yfan、预连通）。 -/
theorem jgiydle (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    (∀ h : ℝ, 0 < h → h < Real.pi / 2 →
      (rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos h)).Nonempty) ∧
    (∀ h h1 : ℝ, h1 ≤ h →
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) h ⊆
        rwDartFan x V E (x, v, u, sigmaFan x V E v u) h1) ∧
    (∃ h : ℝ, 1 > h ∧ h > 0 ∧
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) h ⊆ yfan x V E) ∧
    (∀ h : ℝ, 0 < h → h < Real.pi / 2 →
      IsPreconnected (rwDartFan x V E (x, v, u, sigmaFan x V E v u)
        (Real.cos h))) :=
  ⟨fun h h0 h1 => not_empty_rw_dart_fan hfan hvu h0 h1,
   fun h h1 hle => continuous_set_fan hfan hvu h h1 hle,
   rw_dart_avoids_fan hfan hvu,
   fun h h0 h1 => connected_rw_dart_fan hfan hvu h0 h1⟩

/-- HOL topology.hl:4555 `dart_leads_into`（HOL `@U` 选择算子 ↔
`Classical.epsilon`）：dart (x,v,u) 引导进入的 yfan 连通分量。 -/
noncomputable def dartLeadsInto (x : V3) (V : Set V3) (E : Set (Set V3))
    (v u : V3) : Set V3 :=
  Classical.epsilon (fun U : Set V3 => ∃ h : ℝ, 0 < h ∧ ∀ (s : ℝ) (y : V3),
    0 < s → s < h →
      y ∈ rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) →
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) ⊆ U ∧
        connectedComponentIn (yfan x V E) y = U)

/-- HOL topology.hl:4565 `exists_leads_into_fan`：dart_leads_into 的
刻画性质可满足。取 h'（rw_dart_avoids_fan 的半径）的 arccos 作为阈值：
s < arccos h' ⟹ cos s > h' ⟹ rwDart(cos s) ⊆ rwDart(h') ⊆ yfan；
rwDart(cos s) 预连通 ⟹ 落在 y 的连通分量里。 -/
theorem exists_leads_into_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    ∃ U : Set V3, ∃ h : ℝ, 0 < h ∧ ∀ (s : ℝ) (y : V3),
      0 < s → s < h →
        y ∈ rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) →
        rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) ⊆ U ∧
          connectedComponentIn (yfan x V E) y = U := by
  obtain ⟨hEM, hmono, ⟨h, hh1, hh0, hsuby⟩, hconn⟩ := jgiydle hfan hvu
  have hb1 : -1 ≤ h := by linarith [hh0]
  have hb2 : h ≤ 1 := le_of_lt hh1
  have hac0 : 0 < Real.arccos h := Real.arccos_pos.mpr hh1
  have haclt : Real.arccos h < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hh0
  have hcosac : Real.cos (Real.arccos h) = h := Real.cos_arccos hb1 hb2
  obtain ⟨x', hx'⟩ := hEM (Real.arccos h) hac0 haclt
  rw [hcosac] at hx'
  refine ⟨connectedComponentIn (yfan x V E) x', Real.arccos h, hac0, ?_⟩
  intro s y hs0 hslt hy
  -- h < cos s（cos 在 [0,π] 严格递减）
  have hcos : h < Real.cos s := by
    have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hs0)
      (Real.arccos_le_pi h) hslt
    rw [hcosac] at h2
    exact h2
  have hsub1 : rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) ⊆
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) h :=
    hmono _ _ (le_of_lt hcos)
  -- rwDart(h) ⊆ component x'
  have hxg : rwDartFan x V E (x, v, u, sigmaFan x V E v u) h ⊆
      connectedComponentIn (yfan x V E) x' := by
    have hpre : IsPreconnected (rwDartFan x V E (x, v, u, sigmaFan x V E v u) h) := by
      have hh := hconn (Real.arccos h) hac0 haclt
      rwa [hcosac] at hh
    exact hpre.subset_connectedComponentIn hx' hsuby
  have hymem : y ∈ connectedComponentIn (yfan x V E) x' := hxg (hsub1 hy)
  refine ⟨?_, (connectedComponentIn_eq hymem).symm⟩
  have hpre2 := hconn s hs0 (lt_trans hslt haclt)
  have hsub2 : rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) ⊆
      yfan x V E := fun z hz => hsuby (hsub1 hz)
  have hthis := hpre2.subset_connectedComponentIn hy hsub2
  rwa [← connectedComponentIn_eq hymem] at hthis

/-- HOL topology.hl:4619 `DART_LEADS_INTO`：dartLeadsInto 满足其
刻画性质（ε-算子规范）。 -/
theorem dartLeadsInto_spec (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    ∃ h : ℝ, 0 < h ∧ ∀ (s : ℝ) (y : V3), 0 < s → s < h →
      y ∈ rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) →
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) ⊆
        dartLeadsInto x V E v u ∧
        connectedComponentIn (yfan x V E) y = dartLeadsInto x V E v u :=
  Classical.epsilon_spec (exists_leads_into_fan hfan hvu)

/-- HOL topology.hl:4632 `unique_dart_leads_into`：满足刻画性质的集合
唯一（取 s = min (min h h'/2) (π/3)，落在两个阈值之内，用非空公共点
的连通分量传递相等）。 -/
theorem unique_dart_leads_into (hfan : FAN x V E) (hvu : {v, u} ∈ E)
    (U : Set V3)
    (hU : ∃ h : ℝ, 0 < h ∧ ∀ (s : ℝ) (y : V3), 0 < s → s < h →
      y ∈ rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) →
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) (Real.cos s) ⊆ U ∧
        connectedComponentIn (yfan x V E) y = U) :
    dartLeadsInto x V E v u = U := by
  obtain ⟨h', hh'0, hU'⟩ := hU
  obtain ⟨h, hh0, hspec⟩ := dartLeadsInto_spec hfan hvu
  have hEM := (jgiydle hfan hvu).1
  have hpi : 0 < Real.pi := Real.pi_pos
  set s := min (min h h' / 2) (Real.pi / 3) with hsdef
  have hs0 : 0 < s := by
    rw [hsdef]
    exact lt_min (div_pos (lt_min hh0 hh'0) two_pos) (by positivity)
  have hslt_h : s < h := by
    rw [hsdef]
    exact lt_of_le_of_lt (min_le_left _ _)
      (lt_of_lt_of_le (half_lt_self (lt_min hh0 hh'0)) (min_le_left _ _))
  have hslt_h' : s < h' := by
    rw [hsdef]
    exact lt_of_le_of_lt (min_le_left _ _)
      (lt_of_lt_of_le (half_lt_self (lt_min hh0 hh'0)) (min_le_right _ _))
  have hslt_pi2 : s < Real.pi / 2 := by
    rw [hsdef]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  obtain ⟨x', hx'⟩ := hEM s hs0 hslt_pi2
  obtain ⟨-, heq1⟩ := hspec s x' hs0 hslt_h hx'
  obtain ⟨-, heq2⟩ := hU' s x' hs0 hslt_h' hx'
  exact heq1.symm.trans heq2

/-- HOL topology.hl:4670
`dart_leads_into_fan_in_topological_component_yfan`：dartLeadsInto 是
yfan 的一个拓扑分量（取 h1 = min h (arccos h')/2 使 cos h1 > h'，
rwDart(cos h1) ⊆ rwDart(h') ⊆ yfan，其中的点 y 落在 yfan 且其分量
正是 dartLeadsInto）。 -/
theorem dart_leads_into_mem_topologicalComponentYfan (hfan : FAN x V E)
    (hvu : {v, u} ∈ E) :
    dartLeadsInto x V E v u ∈ topologicalComponentYfan x V E := by
  obtain ⟨h', hh'1, hh'0, hsub'⟩ := rw_dart_avoids_fan hfan hvu
  obtain ⟨h, hh0, hspec⟩ := dartLeadsInto_spec hfan hvu
  have hEM := (jgiydle hfan hvu).1
  have hb'1 : -1 ≤ h' := by linarith [hh'0]
  have hb'2 : h' ≤ 1 := le_of_lt hh'1
  have hac0 : 0 < Real.arccos h' := Real.arccos_pos.mpr hh'1
  have haclt : Real.arccos h' < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hh'0
  have hcosac : Real.cos (Real.arccos h') = h' := Real.cos_arccos hb'1 hb'2
  -- h1 := min h (arccos h') / 2
  have hh10 : 0 < min h (Real.arccos h') / 2 :=
    div_pos (lt_min hh0 hac0) two_pos
  have hh1lt : min h (Real.arccos h') / 2 < h :=
    lt_of_lt_of_le (half_lt_self (lt_min hh0 hac0)) (min_le_left _ _)
  have hh1ac : min h (Real.arccos h') / 2 < Real.arccos h' :=
    lt_of_lt_of_le (half_lt_self (lt_min hh0 hac0)) (min_le_right _ _)
  have hh1pi : min h (Real.arccos h') / 2 < Real.pi / 2 := lt_trans hh1ac haclt
  -- h' ≤ cos h1
  have hle : h' ≤ Real.cos (min h (Real.arccos h') / 2) := by
    have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hh10)
      (Real.arccos_le_pi h') hh1ac
    rw [hcosac] at h2
    exact le_of_lt h2
  obtain ⟨y, hy⟩ := hEM _ hh10 hh1pi
  have hsub1 : rwDartFan x V E (x, v, u, sigmaFan x V E v u)
        (Real.cos (min h (Real.arccos h') / 2)) ⊆
      rwDartFan x V E (x, v, u, sigmaFan x V E v u) h' :=
    (jgiydle hfan hvu).2.1 _ _ hle
  obtain ⟨-, heq⟩ := hspec _ y hh10 hh1lt hy
  have hyg : y ∈ yfan x V E := hsub' (hsub1 hy)
  exact ⟨y, hyg, heq⟩

/-- HOL topology.hl:4704 `in_topological_component_yfan_is_connected`。 -/
theorem isPreconnected_of_mem_topologicalComponentYfan {U : Set V3}
    (h : U ∈ topologicalComponentYfan x V E) : IsPreconnected U := by
  obtain ⟨b, -, rfl⟩ := h
  exact isPreconnected_connectedComponentIn

/-- HOL topology.hl:4711 `connected_dart_leads_into_fan`。 -/
theorem connected_dart_leads_into_fan (hfan : FAN x V E) (hvu : {v, u} ∈ E) :
    IsPreconnected (dartLeadsInto x V E v u) :=
  isPreconnected_of_mem_topologicalComponentYfan
    (dart_leads_into_mem_topologicalComponentYfan hfan hvu)


end Kepler.Text
