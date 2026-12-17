module

public import Oler.Fifteen

/-! Integrate the moving shadow of the distinguished ball rather than bounding it by its final aperture. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric Edge Slicing

local instance : IsProbabilityMeasure angular := angular_prob

theorem close_cap {l v : ℝ} (hl : 0 < l) (h₀ : R < l)
    (ht : l-R ≤ v) (hu : v ≤ u) :
    max 0 ((1-cosine l v)/2) * gp v ≤ slope/l * (v-(l-R)) := by
  have hr := scales.2.2.2
  have hρ : 0 < rho := by linarith [rho_bounds.1]
  have hv := (sub_pos.mpr h₀).trans_le ht
  have ha := sub_nonneg.mpr ht
  have he : 0 ≤ R+v-l := by linarith
  have hb : 0 ≤ R+l-v := by linarith [scales.2.2.1]
  rcases le_total ((1-cosine l v)/2) 0 with h|h
  · rw [max_eq_left h,zero_mul]
    unfold slope u
    positivity
  rw [max_eq_right h]
  calc
    _ = (v-(l-R))*(R+l-v)*(rho*v+21106/100000)/(4*l) := by
      unfold cosine gp
      field_simp
      ring
    _ ≤ (v-(l-R))*(2*R)*(rho*u+21106/100000)/(4*l) := by
      gcongr
      linarith
    _ = _ := by unfold slope; field_simp; ring

theorem close_shadow {d : Space} {l : ℝ} (hd : ‖d‖ = l)
    (hl : 782/1000 ≤ l) (hu : l ≤ 1) :
    single angular d ≤ slope/l * (u-(l-R))^2/2 := by
  have hp : 0 < l := by linarith
  have hr : R < l := by unfold R; linarith [rho_bounds.2]
  have he : l-R ≤ u := by unfold u R; linarith [rho_bounds.1]
  have hh := intervalIntegral.integral_mono_on he
    (charge_int (μ := angular) (hit_mono d) (l-R) u)
    ((show Continuous (fun v : ℝ => slope/l*(v-(l-R))) by fun_prop).intervalIntegrable _ _)
    (by
      intro v hv
      have h₀ := (sub_pos.mpr hr).trans_le hv.1
      have ha : R^2+v^2 ≤ ‖d‖^2 := by
        have h₁ := hv.2
        unfold u at h₁
        nlinarith [R_sq]
      have ht := cone angular_cap h₀ ha
      rw [hd] at ht
      exact (mul_le_mul_of_nonneg_right ht (speed h₀.le)).trans (close_cap hp hr hv.1 hv.2))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,
    smul_eq_mul] at hh
  rw [single,← intervalIntegral.integral_add_adjacent_intervals
    (charge_int (hit_mono d) 0 (l-R)) (charge_int (hit_mono d) (l-R) u)]
  have ha := before (μ := angular) (d := d) (sub_nonneg.mpr hr.le) (by rw [hd])
  linarith only [hh,ha]

theorem slope_upper : 0 ≤ 4*π*slope/2 ∧ 4*π*slope/2 ≤ 15056/10000 := by
  have hρ := rho_bounds.2
  have h₀ : 0 < rho := by linarith [rho_bounds.1]
  have hp : π ≤ 31416/10000 := by linarith [pi_bounds.2]
  unfold slope R u
  constructor
  · positivity
  calc
    _ ≤ 4*(31416:ℝ)/10000*(1414214/1000000/2*((1414214/1000000)*(33/100)+21106/100000)/2)/2 := by
      rw [show (4:ℝ)*31416/10000 = 4*(31416/10000) by ring]
      gcongr
    _ ≤ _ := by norm_num

theorem distant_cost : 4*π*(slope*(u-start)^2/2) ≤ 2074/1000000 := by
  have hh : u-start ≤ 37107/1000000 := by unfold start u R; linarith [rho_bounds.2]
  have hh' := pow_le_pow_left₀ (sub_nonneg.mpr scales.2.1) hh 2
  linarith only [mul_le_mul slope_upper.2 hh' (sq_nonneg _) (by norm_num)]

theorem close_cost {z : ℝ} (hl : 391/1000 ≤ z) (hu : z ≤ 1/2) :
    4*π*(slope/(2*z)*(u-(2*z-R))^2/2) ≤ 2074/1000000 + 13/10*(1/2-z) := by
  let d := 1/2-z
  have hd : 0 ≤ d := by unfold d; linarith
  have he : d ≤ 109/1000 := by unfold d; linarith
  have ha : 0 < 2*z := by linarith
  have h₁ : 0 ≤ u-(2*z-R) := by unfold u R; linarith [rho_bounds.1]
  have h₂ : u-(2*z-R) ≤ 37107/1000000 + 2*d := by unfold u R d; linarith [rho_bounds.2]
  have h₃ := pow_le_pow_left₀ h₁ h₂ 2
  have hh := mul_le_mul slope_upper.2 h₃ (sq_nonneg _) (by norm_num)
  rw [show 4*π*(slope/(2*z)*(u-(2*z-R))^2/2) =
    (4*π*slope/2*(u-(2*z-R))^2)/(2*z) by ring, div_le_iff₀ ha]
  apply hh.trans
  change _ ≤ (2074/1000000 + 13/10*d)*(2*z)
  rw [show 2*z = 1-2*d by unfold d; ring]
  linarith only [hd,mul_nonneg hd (sub_nonneg.mpr he)]

end Oler.Rays
