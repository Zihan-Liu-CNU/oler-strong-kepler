module

public import Oler.Shadow

/-! Actual ray hit events. Integrating the cap comparison over the
radius gives the loss in (5.5) for each of the other centers. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler.Rays
open MeasureTheory Real Set

theorem gp_int (a b : ℝ) : (∫ v in a..b, gp v) = g b - g a := by
  have he : gp = fun v => rho*v^2 + 21106/100000*v := by ext; unfold gp; ring
  rw [he,intervalIntegral.integral_add
    ((show Continuous (fun v : ℝ => rho*v^2) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun v : ℝ => 21106/100000*v) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_pow,integral_id]
  unfold g
  norm_num
  ring

theorem gp_cont : Continuous gp := by unfold gp; fun_prop

def charge (μ : Measure Space) (A : ℝ → Set Space) (v : ℝ) := μ.real (A v) * gp v

theorem charge_int {μ : Measure Space} [IsFiniteMeasure μ] {A : ℝ → Set Space}
    (ha : Monotone A) (a b : ℝ) : IntervalIntegrable (charge μ A) volume a b := by
  have hm : Monotone (fun v => μ.real (A v)) :=
    fun _ _ h => measureReal_mono (ha h)
  exact hm.intervalIntegrable.mul_continuousOn gp_cont.continuousOn

theorem hit_mono (d : Space) : Monotone (hit d) := by
  intro v w h n hn
  obtain ⟨hl,t,ht,he⟩ := hn
  exact ⟨hl,t,⟨ht.1,ht.2.trans h⟩,he⟩

def CapLaw (μ : Measure Space) :=
  ∀ d : Space, 0 < ‖d‖ → ∀ c : ℝ, 0 ≤ c → μ.real (polarCap d c) ≤ max 0 ((1-c)/2)

variable {μ : Measure Space} [IsFiniteMeasure μ]

theorem before {d : Space} {t : ℝ} (ht : 0 ≤ t) (hd : t ≤ ‖d‖-R) :
    (∫ v in (0:ℝ)..t, charge μ (hit d) v) ≤ 0 := by
  have he := intervalIntegral.integral_mono_on_of_le_Ioo ht
    (charge_int (μ := μ) (hit_mono d) 0 t)
    ((show Continuous (fun _ : ℝ => (0:ℝ)) from continuous_const).intervalIntegrable _ _)
    (fun v hv => by rw [charge,miss (hv.2.trans_le hd),measureReal_empty,zero_mul])
  simpa using he

theorem cone {d : Space} {v : ℝ} (law : CapLaw μ)
    (hv : 0 < v) (hd : R^2+v^2 ≤ ‖d‖^2) :
    μ.real (hit d v) ≤ max 0 ((1-cosine ‖d‖ v)/2) := by
  have hp : 0 < ‖d‖ := by nlinarith [norm_nonneg d]
  have hc : 0 ≤ cosine ‖d‖ v := div_nonneg (by nlinarith) (by positivity)
  exact (measureReal_mono (shadow hv hd)).trans (law d hp _ hc)

theorem distant {d : Space} (law : CapLaw μ) (hd : 1 ≤ ‖d‖) :
    (∫ v in (0:ℝ)..u, charge μ (hit d) v) ≤
      slope*(u-start)^2/2 * kiss ‖d‖ := by
  have h := intervalIntegral.integral_mono_on scales.2.1
    (charge_int (μ := μ) (hit_mono d) start u)
    ((show Continuous (fun v : ℝ => slope*(v-start)*kiss ‖d‖) by fun_prop).intervalIntegrable _ _)
    (by
      intro v hv
      have hp := scales.1.trans_le hv.1
      have he : R^2+v^2 ≤ ‖d‖^2 := by
        have hv' := hv.2
        unfold u at hv'
        nlinarith [R_sq]
      exact (mul_le_mul_of_nonneg_right (cone law hp he) (speed hp.le)).trans
        (weighted_cap hd hv.1 hv.2))
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,
    smul_eq_mul] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (charge_int (hit_mono d) 0 start) (charge_int (hit_mono d) start u)]
  have he := before (μ := μ) (d := d) scales.1.le (by unfold start; linarith)
  linarith only [h,he]

theorem near_aux {d : Space} {t k : ℝ} (ht : 0 ≤ t) (hu : t ≤ u)
    (hd : t ≤ ‖d‖-R) (hc : μ.real (hit d u) ≤ k) :
    (∫ v in (0:ℝ)..u, charge μ (hit d) v) ≤ k*(g u-g t) := by
  have h := intervalIntegral.integral_mono_on hu
    (charge_int (μ := μ) (hit_mono d) t u) ((gp_cont.intervalIntegrable t u).const_mul k)
    (fun _ hv => mul_le_mul_of_nonneg_right
      ((measureReal_mono (hit_mono d hv.2)).trans hc) (speed (ht.trans hv.1)))
  rw [intervalIntegral.integral_const_mul,gp_int] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (charge_int (hit_mono d) 0 t) (charge_int (hit_mono d) t u)]
  linarith only [h,before (μ := μ) ht hd]

def penalty (z : ℝ) :=
  if z < 391/1000 then g u/2 else cap (2*z)*(g u-g (2*z-R))

theorem near {z : ℝ} {d : Space} (law : CapLaw μ) (hd : ‖d‖ = 2*z)
    (hl : 355/1000 ≤ z) (hu : z ≤ 1/2) :
    (∫ v in (0:ℝ)..u, charge μ (hit d) v) ≤ penalty z := by
  have h : R < ‖d‖ := by unfold R; linarith [rho_bounds.2]
  have hp := scales.2.2.2.trans h
  have h₀ := scales.1.trans_le scales.2.1
  unfold penalty
  split
  · have hc : μ.real (hit d u) ≤ 1/2 := by
      have he := (measureReal_mono (hemisphere h u)).trans (law d hp 0 le_rfl)
      norm_num at he
      exact he
    have he := near_aux (t := 0) le_rfl h₀.le (sub_nonneg.mpr h.le) hc
    have hg : g 0 = 0 := by norm_num [g]
    linarith only [he,hg]
  · rename_i hl'
    have hb : R^2 + u^2 ≤ ‖d‖^2 := by unfold u; nlinarith [R_sq]
    have hc := cone law h₀ hb
    rw [hd,max_eq_right (show 0 ≤ (1-cosine (2*z) u)/2 from
      (cap_affine (le_of_not_gt hl') hu).1)] at hc
    apply near_aux _ _ _ hc
    · linarith
    · unfold u R; linarith [rho_bounds.1]
    · linarith

end Oler.Rays
