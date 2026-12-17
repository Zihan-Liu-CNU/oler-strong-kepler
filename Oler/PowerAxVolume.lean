module

public import Oler.PowerAxSlice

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

theorem volume_K (g : Good e Y) :
    volume.real (K e Y) = 2*N e Y*e.a*e.m^2/3 := by
  let f := area (K e Y)
  have ha := ap e
  have ht : (∫ x in (0:ℝ)..e.a, f x) = N e Y*e.a*e.m^2/3 := by
    calc
      _ = ∫ x in (0:ℝ)..e.a, (N e Y * (e.m/e.a)^2) * (e.a-x)^2 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le ha.le] at hx
        dsimp [f]
        rw [ar_K g (by rw [abs_of_nonneg hx.1]; exact hx.2),abs_of_nonneg hx.1]
        field_simp
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^2),integral_pow]
        norm_num
        field_simp
  have hn : (∫ x in (-e.a)..0, f x) = N e Y*e.a*e.m^2/3 := by
    rw [← ht]
    have he := intervalIntegral.integral_comp_neg (a := 0) (b := e.a) f
    rw [neg_zero] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (ha.le)] at hx
    have hx' : 0 ≤ x := by simpa using hx.1
    have hu : |x| ≤ e.a := by rw [abs_of_nonneg hx']; exact hx.2
    dsimp [f]
    rw [ar_K g hu,ar_K g (by rwa [abs_neg]),abs_neg]
  obtain ⟨hi,he⟩ := integrate (region_measurable g.unit {L e,H e}) (region_finite _ _)
  change (∫ x, f x) = _ at he
  rw [← he,← setIntegral_eq_integral_of_forall_compl_eq_zero (out_K g),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -e.a ≤ e.a),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (a := -e.a) (b := 0)) hi.intervalIntegrable,hn,ht]
  ring

theorem origin (e : Edge) : avg {L e,H e} = 0 := by
  rw [avg_pair (ne e),L,H,left,right,la,neg_add_cancel,zero_add,Rays.loc_zero,smul_zero]

theorem mid_meas (g : Good e Y) : MeasurableSet (germ 0 (K e Y)) := by
  have hl : L e ∈ (two (L e) (H e)).1 := by simp [two]
  have hr : H e ∈ (two (L e) (H e)).1 := by simp [two]
  have hc := (pair_base g.unit (g.pair.data.1 hl) (g.pair.data.1 hr) (ne e)
      (g.pair.data.2.2.2 _ hl _ hr (ne e))).convex
  rw [origin] at hc
  exact (g.pair.stable g.unit hc).measurable (body_measurable g.unit _)

theorem end_meas (g : Good e Y) {p : Space} (hp : p ∈ ({L e,H e} : Finset Space)) :
    MeasurableSet (germ p (K e Y)) := by
  exact (g.pair.stable g.unit (subset_convexHull ℝ _ hp)).measurable (body_measurable g.unit _)

theorem parabolic (w a b : ℝ) :
    (∫ x in a..b, w*(1-x^2)) = w*(b-a-(b^3-a^3)/3) := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_pow,smul_eq_mul]
  norm_num

theorem volume_mid (g : Good e Y) : volume.real (germ 0 (K e Y)) = 4*N e Y/3 := by
  have he := (integrate (mid_meas g) (germ_finite _ _)).2
  rw [← he,← setIntegral_eq_integral_of_forall_compl_eq_zero (out_mid g),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  calc
    _ = ∫ x in (-1:ℝ)..1, N e Y*(1-x^2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
      exact ar_mid g hx
    _ = _ := by rw [parabolic]; ring

end Axial

end Oler.Power
