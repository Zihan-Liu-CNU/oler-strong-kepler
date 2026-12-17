module

public import Oler.NarrowCone

/-! Compare angular probability and Hausdorff area with a sharp constant. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric Edge Slicing

open Filter Topology
local instance : IsProbabilityMeasure angular := angular_prob

def unit := sphere (0:Space) 1

theorem unit_meas : MeasurableSet unit := isClosed_sphere.measurableSet

theorem unit_mem {x : Space} (hx : x ≠ 0) : direction x ∈ unit := by
  rw [unit,mem_sphere,dist_zero_right,direction,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem off_unit : angular.real unitᶜ = 0 := by
  rw [angular_real unit_meas.compl]
  have hs : direction ⁻¹' unitᶜ ∩ ball (0:Space) 1 ⊆ ({0} : Set Space) := by
    intro x hx
    by_contra h
    exact hx.1 (unit_mem h)
  have h₀ : volume ({0} : Set Space) = 0 := measure_singleton _
  rw [measureReal_mono_null (μ := volume) hs (by rw [measureReal_def,h₀,ENNReal.toReal_zero]) (by rw [h₀]; exact ENNReal.zero_ne_top),mul_zero]

theorem unit_mass : angular.real unit = 1 := by
  have h := off_unit
  rw [measureReal_compl unit_meas,measureReal_def,measure_univ,ENNReal.toReal_one] at h
  linarith

theorem restrict_unit (S : Set Space) : angular.real (S ∩ unit) = angular.real S := by
  have hh := measureReal_inter_add_sdiff (μ := angular) (s := S) unit_meas
  have hz : angular.real (S \ unit) = 0 := measureReal_mono_null (fun _ hx => hx.2) off_unit
  rwa [hz,add_zero] at hh

theorem direction_map (T : Space ≃ₗᵢ[ℝ] Space) (x : Space) :
    direction (T x) = T (direction x) := by rw [direction,direction,T.norm_map,map_smul]

theorem small_solid {S : Set Space} {δ D : ℝ} (hm : MeasurableSet S) (hs : S ⊆ unit)
    (hd : 0 ≤ D) (he : D ≤ δ) (hu : δ < 1)
    (hh : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    16*(1-δ)^4 * angular.real S ≤ D^2 := by
  rcases S.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,measureReal_empty,mul_zero]; positivity
  have hnorm : ‖p‖ = 1 := by simpa [unit,mem_sphere] using hs hp
  let T := (ℝ ∙ (pole-p))ᗮ.reflection
  have ht : T pole = p := Submodule.reflection_sub (pole_norm.trans hnorm.symm)
  let A := direction ⁻¹' S ∩ ball (0:Space) 1
  have ha : MeasurableSet A := (direction_meas hm).inter measurableSet_ball
  have hs' : T ⁻¹' A ⊆ ball (0:Space) 1 := by
    intro x hx
    simpa [mem_ball] using hx.2
  have hd' (x) (hx : x ∈ T ⁻¹' A) : T (direction x) ∈ S := by
    rw [← direction_map]; exact hx.1
  have hb (x) (hx : x ∈ T ⁻¹' A) : ‖direction x - pole‖ ≤ δ := by
    rw [← T.norm_map, map_sub,ht,← dist_eq_norm]
    exact (hh _ (hd' x hx) p hp).trans he
  have hc (x) (hx : x ∈ T ⁻¹' A) (y) (hy : y ∈ T ⁻¹' A) :
      ‖direction x - direction y‖ ≤ D := by
    rw [← T.norm_map, map_sub,← dist_eq_norm]
    exact hh _ (hd' x hx) _ (hd' y hy)
  have hv := cone_volume (T.continuous.measurable ha) hs' hd (hd.trans he) hu hb hc
  rw [T.measurePreserving.measureReal_preimage ha.nullMeasurableSet] at hv
  rw [angular_real hm]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 3/(4*π))) (by positivity : 0 ≤ 16*(1-δ)^4)).trans
  apply le_of_eq
  have h₀ := sub_pos.mpr hu
  field_simp
  ring

theorem angular_approx {δ : ℝ} (hδ : 0 < δ) (hu : δ < 1) :
    ENNReal.ofReal (16*(1-δ)^4) • angular ≤ μH[2] := by
  apply Measure.le_hausdorffMeasure 2 _ (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  intro S hS
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
  have hne' : ediam (closure S) ≠ ⊤ := by rwa [ediam_closure]
  have hs : diam S ≤ δ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS).trans (ENNReal.toReal_ofReal hδ.le).le
  have he := small_solid (isClosed_closure.measurableSet.inter unit_meas)
    inter_subset_right diam_nonneg hs hu
    (fun _ hx _ hy => (dist_le_diam_of_mem' hne' hx.1 hy.1).trans (diam_closure S).le)
  rw [restrict_unit] at he
  rw [smul_apply,smul_eq_mul,ENNReal.rpow_two,
    ← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.pow_ne_top hne),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_pow]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono subset_closure) (by positivity)).trans he

theorem solid_area {S : Set Space} (hf : (μH[2] : Measure Space) S ≠ ⊤) :
    16 * angular.real S ≤ (μH[2] : Measure Space).real S := by
  have h : Continuous (fun δ : ℝ => 16*(1-δ)^4*angular.real S) := by fun_prop
  have he : 16*(1-(0:ℝ))^4*angular.real S ≤ (μH[2] : Measure Space).real S := by
    apply le_of_tendsto (h.continuousWithinAt (s := Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with δ hd hu
    have ht := ENNReal.toReal_mono hf (angular_approx hd hu S)
    rwa [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at ht
  simpa using he

end Oler.Rays
