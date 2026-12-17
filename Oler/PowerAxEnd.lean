module

public import Oler.PowerAxVolume

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge
namespace Axial
variable {Y : Finset Space} {e : Edge} {u : ℝ} {y : Plane}

open Slicing

theorem volume_left (g : Good e Y) :
    volume.real (germ (L e) (K e Y)) = 2*N e Y*(1-e.a/R)/3 := by
  let f := area (germ (L e) (K e Y))
  have hs : (∫ x in (0:ℝ)..cut e, f x) = N e Y * (1-(cut e)^2) * cut e/3 := by
    have hr := slope e (cut e)
    rw [div_self (cut_pos e).ne',one_pow,mul_pow] at hr
    calc
      _ = ∫ x in (0:ℝ)..cut e, (N e Y*(e.m/e.a)^2)*x^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (cut_pos e).le] at hx
        dsimp [f]
        rw [ar_small g hx,mul_pow,mul_assoc]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,integral_pow,← eq_sub_of_add_eq' hr]
        norm_num
        ring
  have hb : (∫ x in cut e..1, f x) = N e Y*(1-cut e-(1^3-(cut e)^3)/3) := by
    rw [← parabolic]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (cut_one e)] at hx
    exact ar_big g hx
  obtain ⟨hi,he⟩ := integrate (end_meas g (p := L e) (by simp)) (germ_finite _ _)
  rw [← he,← setIntegral_eq_integral_of_forall_compl_eq_zero (out_end g),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (a := 0) (b := cut e)) hi.intervalIntegrable,hs,hb]
  unfold cut
  ring

theorem volume_right (g : Good e Y) :
    volume.real (germ (H e) (K e Y)) = 2*N e Y*(1-e.a/R)/3 := by
  rw [← volume_left g,
    ← (integrate (end_meas g (p := H e) (by simp)) (germ_finite _ _)).2,
    ← (integrate (end_meas g (p := L e) (by simp)) (germ_finite _ _)).2,
    funext (reflected g),integral_neg_eq_self]

theorem theta_value (g : Good e Y) :
    theta Y (two (L e) (H e)) (L e) (H e) = 2*N e Y := by
  rw [theta,fan,ite_eq_left (by simp [two]),origin]
  change 3/2 * volume.real (germ 0 (K e Y)) = _
  rw [volume_mid g]
  ring

theorem omega_value (g : Good e Y) :
    omega Y (two (L e) (H e)) (L e) + omega Y (two (L e) (H e)) (H e)
      = 4*N e Y*(1-e.a/R) := by
  rw [omega,omega,fan,fan,ite_eq_left (by simp [two]),ite_eq_left (by simp [two])]
  change 3 * volume.real (germ (L e) (K e Y)) + 3 * volume.real (germ (H e) (K e Y)) = _
  rw [volume_left g,volume_right g]
  ring

end Axial

end Oler.Power
