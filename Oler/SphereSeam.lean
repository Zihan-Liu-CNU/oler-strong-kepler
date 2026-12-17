module

public import Oler.SphereExact

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open scoped ENNReal NNReal Pointwise
open Rays
local instance : IsProbabilityMeasure angular := angular_prob

theorem scaled (p : Space) {r : ℝ} (hr : 0 < r) (U : Set Space) :
    (μH[2] : Measure Space).real (onSphere p r '' U) =
    r^2 * (μH[2] : Measure Space).real U := by
  have he : onSphere p r '' U = IsometryEquiv.addRight p '' (r • U) := by
    change _ = IsometryEquiv.addRight p '' ((fun x : Space => r • x) '' U)
    rw [Set.image_image]
    rfl
  rw [measureReal_def,he,(IsometryEquiv.addRight p).hausdorffMeasure_image,
    Measure.hausdorffMeasure_smul₀ (by norm_num) hr.ne',NNReal.rpow_two,
    ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.coe_pow,ENNReal.toReal_pow,
    ENNReal.coe_toReal,coe_nnNorm,Real.norm_eq_abs,abs_of_pos hr]
  rfl

theorem scaled_area (p : Space) {r : ℝ} (hr : 0 < r) {U : Set Space} (hu : U ⊆ unit) :
    π/4 * (μH[2] : Measure Space).real (onSphere p r '' U) = 4*π*r^2*angular.real U := by
  rw [scaled p hr,sphere_exact hu]
  ring

def latitude (d : Space) (c : ℝ) := {n : Space | ‖n‖ = 1 ∧ c*‖d‖ = ⟪n,d⟫}

theorem latitude_unit (d : Space) (c : ℝ) : latitude d c ⊆ unit :=
  fun _ h => by simpa [unit,mem_sphere] using h.1

theorem latitude_null {d : Space} {c : ℝ} (hd : 0 < ‖d‖) (hc : 0 < c) :
    angular.real (latitude d c) = 0 := by
  have hs : latitude d c ⊆ polarCap d c := fun _ h => ⟨h.1,h.2.le⟩
  refine le_antisymm ?_ measureReal_nonneg
  rcases lt_or_ge c 1 with hl|hl
  · by_contra! h
    let t := min 1 (c + angular.real (latitude d c))
    have ht : c < t := lt_min hl (by linarith)
    have ht' : t ≤ 1 := min_le_left ..
    have hsub : polarCap d t ⊆ polarCap d c := fun _ hv =>
      ⟨hv.1,(mul_le_mul_of_nonneg_right ht.le hd.le).trans hv.2⟩
    have ht₁ : latitude d c ⊆ polarCap d c \ polarCap d t := by
      intro n hn
      exact ⟨hs hn,fun he => (mul_lt_mul_of_pos_right ht hd).not_ge (he.2.trans_eq hn.2.symm)⟩
    have hle := measureReal_mono (μ := angular) ht₁
    rw [measureReal_sdiff hsub (cap_meas ..),cap_mass hd hc hl.le,cap_mass hd (hc.trans ht) ht'] at hle
    have hu : t ≤ c + angular.real (latitude d c) := min_le_right ..
    linarith
  · exact (measureReal_mono hs).trans ((angular_cap d hd c hc.le).trans
      (max_le le_rfl (by linarith)))

theorem sphere_inter_null {p q : Space} (hne : p ≠ q) :
    μH[2] (sphere p R ∩ sphere q R) = 0 := by
  have hr : 0 < R := by unfold R; linarith [rho_bounds.1]
  let d := q-p
  let c := ‖d‖/(2*R)
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hc : 0 < c := div_pos hd (by positivity)
  have hu : onSphere p R '' latitude d c ⊆ sphere p R := by
    rintro _ ⟨n,hn,rfl⟩
    rw [mem_sphere,dist_eq_norm,onSphere,add_sub_cancel_right,norm_smul,hn.1,
      Real.norm_eq_abs,abs_of_pos hr,mul_one]
  have hs : sphere p R ∩ sphere q R ⊆ onSphere p R '' latitude d c := by
    rintro x ⟨hx,hy⟩
    rw [mem_sphere,dist_eq_norm] at hx hy
    let n := R⁻¹ • (x-p)
    have he : R • n = x-p := smul_inv_smul₀ hr.ne' _
    have hn : ‖n‖ = 1 := by
      rw [show n = R⁻¹ • (x-p) from rfl,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr),hx,inv_mul_cancel₀ hr.ne']
    refine ⟨n,⟨hn,?_⟩,by rw [onSphere,he,sub_add_cancel]⟩
    have h := squared x p q
    rw [hx,hy,← he,real_inner_smul_left] at h
    change ‖q-p‖/(2*R)*‖q-p‖ = ⟪n,q-p⟫
    field_simp
    linarith only [h]
  refine measure_mono_null hs ?_
  apply (measureReal_eq_zero_iff (ne_top_of_le_ne_top (sphere_finite p hr) (measure_mono hu))).mp
  rw [scaled p hr,sphere_exact (latitude_unit ..),latitude_null hd hc,mul_zero,mul_zero]

end Oler.Power
