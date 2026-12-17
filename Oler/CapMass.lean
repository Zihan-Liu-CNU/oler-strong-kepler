module

public import Oler.FirstHit

/-! The reverse cap inequality by an inscribed disk in each slice. This gives the exact probability of a spherical cap. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric Edge Slicing

local instance : IsProbabilityMeasure angular := angular_prob

theorem inside_slice {l x c : ℝ} (hl : 0 < l) (hc : 0 < c) (hx : 0 ≤ x)
    {y : Plane} (hy : ‖y‖^2 < 1-x^2) (ht : c^2*(x^2+‖y‖^2) ≤ x^2) :
    y ∈ slice (wedge (loc (l,0)) c) x := by
  refine ⟨?_,?_⟩
  · rw [mem_ball,dist_zero_right]
    nlinarith [loc_norm x y,norm_nonneg (loc (x,y))]
  · change c*‖loc (x,y)‖*‖loc (l,0)‖ ≤ ⟪loc (x,y),loc (l,0)⟫
    rw [axis_inner,axis_norm hl.le,mul_le_mul_iff_left₀ hl,
      ← sq_le_sq₀ (by positivity) hx,mul_pow,loc_norm]
    exact ht

theorem below {l c x : ℝ} (hl : 0 < l) (hc : 0 < c) (hu : c ≤ 1) (hx : x ∈ Icc 0 c) :
    (π*((1-c^2)/c^2))*x^2 ≤ area (wedge (loc (l,0)) c) x := by
  let a := (1-c^2)/c^2*x^2
  have h : ball 0 (√a) ⊆ slice (wedge (loc (l,0)) c) x := by
    intro y hy
    rw [mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _)] at hy
    unfold a at hy
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at hy
    apply inside_slice hl hc hx.1
    · apply lt_of_mul_lt_mul_left _ (sq_nonneg c)
      linarith only [hy,pow_le_pow_left₀ hx.1 hx.2 2]
    · linarith only [hy]
  have h₀ : 0 ≤ a := mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (by positivity)
  have hs : slice (wedge (loc (l,0)) c) x ⊆ ball (0:Plane) 1 := by
    intro y hy
    rw [mem_ball,dist_zero_right]
    nlinarith [(in_slice hl hy).1,sq_nonneg x]
  have he := measureReal_mono (μ := volume) h
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hs))
  rw [disk,max_eq_left h₀] at he
  simpa only [a,area,mul_assoc] using he

theorem above {l c x : ℝ} (hl : 0 < l) (hc : 0 < c) (hx : x ∈ Icc c 1) :
    π*(1-x^2) ≤ area (wedge (loc (l,0)) c) x := by
  have hs : slice (wedge (loc (l,0)) c) x = ball 0 (√(1-x^2)) := by
    ext y
    rw [mem_ball,dist_zero_right,Real.lt_sqrt (norm_nonneg _)]
    constructor
    · intro hy; linarith [(in_slice hl hy).1]
    · intro hy
      apply inside_slice hl hc (hc.le.trans hx.1) hy
      exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith)).trans
        (pow_le_pow_left₀ hc.le hx.1 2)
  rw [area,hs,disk]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) pi_pos.le

theorem wedge_lower {d : Space} {c : ℝ} (hd : 0 < ‖d‖) (hc : 0 < c) (hu : c ≤ 1) :
    2*π*(1-c)/3 ≤ volume.real (wedge d c) := by
  let A := wedge (loc (‖d‖,0)) c
  obtain ⟨hi,he⟩ := integrate (wedge_meas (loc (‖d‖,0)) c) (wedge_finite _ _)
  have hh : π*(1-c^2)*c/3 ≤ (∫ x in (0:ℝ)..c, area A x) := by
    have hx := intervalIntegral.integral_mono_on hc.le
      ((show Continuous (fun x : ℝ => (π*((1-c^2)/c^2))*x^2) by fun_prop).intervalIntegrable _ _)
      hi.intervalIntegrable (fun _ hx => below hd hc hu hx)
    rw [intervalIntegral.integral_const_mul,integral_pow] at hx
    refine le_trans (le_of_eq ?_) hx
    norm_num
    field_simp
  have ht := intervalIntegral.integral_mono_on hu
    ((show Continuous (fun x : ℝ => π*(1-x^2)) by fun_prop).intervalIntegrable _ _)
    hi.intervalIntegrable (fun _ hx => above hd hc hx)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_pow,smul_eq_mul] at ht
  rw [align d c,← he,← setIntegral_eq_integral_of_forall_compl_eq_zero (outside hd hc.le),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (a := 0) (b := c)) hi.intervalIntegrable]
  norm_num at ht
  unfold A at hh
  linarith only [hh,ht]

theorem cap_meas (d : Space) (c : ℝ) : MeasurableSet (polarCap d c) :=
  (isClosed_eq (continuous_norm (E := Space)) (continuous_const (y := (1:ℝ)))).measurableSet.inter
    (isClosed_le (continuous_const (y := c*‖d‖)) (continuous_id.inner
      (continuous_const (y := d)))).measurableSet

theorem cap_mass {d : Space} {c : ℝ} (hd : 0 < ‖d‖) (hc : 0 < c) (hu : c ≤ 1) :
    angular.real (polarCap d c) = (1-c)/2 := by
  refine le_antisymm ((angular_cap d hd c hc.le).trans (max_le (by linarith) le_rfl)) ?_
  have hs : wedge d c \ {0} ⊆ direction ⁻¹' polarCap d c ∩ ball (0:Space) 1 := by
    rintro x ⟨⟨hb,h⟩,hx⟩
    have h₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ⟨⟨by simpa [unit,mem_sphere] using unit_mem (x := x) hx,?_⟩,hb⟩
    change c*‖d‖ ≤ ⟪direction x,d⟫
    rw [direction,real_inner_smul_left,le_inv_mul_iff₀ h₀]
    change c*‖x‖*‖d‖ ≤ ⟪x,d⟫ at h
    linarith
  have he := measureReal_mono (μ := volume) hs
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right))
  have hz := measureReal_inter_add_sdiff (measurableSet_singleton (0:Space)) (wedge_finite d c)
  have hn : volume.real (wedge d c ∩ {0}) = 0 := measureReal_mono_null inter_subset_right
    (by rw [measureReal_def,measure_singleton,ENNReal.toReal_zero])
    (by rw [measure_singleton]; exact ENNReal.zero_ne_top)
  rw [hn,zero_add] at hz
  rw [hz] at he
  rw [angular_real (cap_meas _ _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left ((wedge_lower hd hc hu).trans he) (by positivity))
  exact le_of_eq (by field_simp; ring)

end Oler.Rays
