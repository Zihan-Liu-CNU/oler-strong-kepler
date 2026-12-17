module

public import Oler.Visibility

/-! The cap estimate for the actual solid-angle measure. Slice a unit
ball intersected with a cone at heights below and above the cutoff c. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric Edge Slicing

def wedge (d : Space) (c : ℝ) := ball (0:Space) 1 ∩ {x | c*‖x‖*‖d‖ ≤ ⟪x,d⟫}

theorem wedge_meas (d : Space) (c : ℝ) : MeasurableSet (wedge d c) :=
  measurableSet_ball.inter (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

theorem wedge_finite (d : Space) (c : ℝ) : volume (wedge d c) ≠ ⊤ :=
  ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left)

theorem loc_zero : loc (0,0) = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem loc_norm (x : ℝ) (v : Plane) : ‖loc (x,v)‖^2 = x^2 + ‖v‖^2 := by
  simpa only [loc_zero,sub_zero,d2] using loc_sq (x,v) (0,0)

theorem axis_norm {l : ℝ} (hl : 0 ≤ l) : ‖loc (l,0)‖ = l := by
  apply (sq_eq_sq₀ (norm_nonneg _) hl).mp
  simp [loc_norm]

theorem axis_inner (l x : ℝ) (y : Plane) : ⟪loc (x,y),loc (l,0)⟫ = x*l := by
  have h := loc_sq (x,y) (l,0)
  simp only [norm_sub_sq_real,loc_norm,norm_zero,d2,sub_zero] at h
  linarith

theorem align (d : Space) (c : ℝ) :
    volume.real (wedge d c) = volume.real (wedge (loc (‖d‖,0)) c) := by
  let v := loc (‖d‖,0)
  let T := (ℝ ∙ (d-v))ᗮ.reflection
  have ht : T d = v := Submodule.reflection_sub (axis_norm (norm_nonneg d)).symm
  have he : T ⁻¹' wedge v c = wedge d c := by
    ext x
    simp only [wedge,mem_preimage,mem_inter_iff,mem_ball,dist_zero_right,mem_ofPred_eq,
      ← ht,T.norm_map,T.inner_map_map]
  rw [← he]
  exact T.measurePreserving.measureReal_preimage (wedge_meas v c).nullMeasurableSet

theorem in_slice {l c x : ℝ} (hl : 0 < l) {y}
    (hy : y ∈ slice (wedge (loc (l,0)) c) x) :
    x^2 + ‖y‖^2 < 1 ∧ c*‖loc (x,y)‖ ≤ x := by
  obtain ⟨hb,hc⟩ := hy
  rw [mem_ball,dist_zero_right] at hb
  change c*‖loc (x,y)‖*‖loc (l,0)‖ ≤ ⟪loc (x,y),loc (l,0)⟫ at hc
  rw [axis_norm hl.le,axis_inner] at hc
  exact ⟨by nlinarith [loc_norm x y,norm_nonneg (loc (x,y))],(mul_le_mul_iff_left₀ hl).mp hc⟩

theorem outside {l c : ℝ} (hl : 0 < l) (hc : 0 ≤ c) (x : ℝ) (hx : x ∉ Icc (0:ℝ) 1) :
    area (wedge (loc (l,0)) c) x = 0 := by
  have he : slice (wedge (loc (l,0)) c) x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨h₁,h₂⟩ := in_slice hl hy
    exact hx ⟨(by positivity : 0 ≤ c*‖loc (x,y)‖).trans h₂,by nlinarith [sq_nonneg ‖y‖]⟩
  rw [area,he,measureReal_empty]

theorem upper_slice {l c x : ℝ} (hl : 0 < l) (hx : x ∈ Icc (0:ℝ) 1) :
    area (wedge (loc (l,0)) c) x ≤ π*(1-x^2) := by
  have h : slice (wedge (loc (l,0)) c) x ⊆ ball 0 (√(1-x^2)) := by
    intro y hy
    rw [mem_ball,dist_zero_right]
    exact lt_sqrt_of_sq_lt (by linarith [(in_slice hl hy).1])
  have he := measureReal_mono (μ := volume) h measure_ball_lt_top.ne
  rw [disk,max_eq_left (by nlinarith [hx.1,hx.2] : 0 ≤ 1-x^2)] at he
  exact he

theorem lower_slice {l c x : ℝ} (hl : 0 < l) (hc : 0 < c) (hu : c ≤ 1) :
    area (wedge (loc (l,0)) c) x ≤ (π*((1-c^2)/c^2))*x^2 := by
  let a := (1-c^2)/c^2*x^2
  have h : slice (wedge (loc (l,0)) c) x ⊆ closedBall 0 (√a) := by
    intro y hy
    have ht := pow_le_pow_left₀ (by positivity) (in_slice hl hy).2 2
    rw [mul_pow,loc_norm] at ht
    rw [mem_closedBall,dist_zero_right]
    apply le_sqrt_of_sq_le
    unfold a
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [ht]
  have h₀ : 0 ≤ a := mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (by positivity)
  have he := measureReal_mono (μ := volume) h measure_closedBall_lt_top.ne
  rw [closed_disk,max_eq_left h₀] at he
  simpa only [a,area,mul_assoc] using he

theorem wedge_bound {d : Space} {c : ℝ} (hd : 0 < ‖d‖) (hc : 0 ≤ c) (hu : c ≤ 1) :
    volume.real (wedge d c) ≤ 2*π*(1-c)/3 := by
  let A := wedge (loc (‖d‖,0)) c
  obtain ⟨hi,he⟩ := integrate (wedge_meas (loc (‖d‖,0)) c) (wedge_finite _ _)
  have hh : (∫ x in (0:ℝ)..c, area A x) ≤ π*(1-c^2)*c/3 := by
    rcases hc.eq_or_lt with h|h
    · rw [← h]; simp
    have hx := intervalIntegral.integral_mono_on hc hi.intervalIntegrable
      ((show Continuous (fun x : ℝ => (π*((1-c^2)/c^2))*x^2) by fun_prop).intervalIntegrable _ _)
      (fun x _ => lower_slice hd h hu)
    rw [intervalIntegral.integral_const_mul,integral_pow] at hx
    apply hx.trans
    apply le_of_eq
    norm_num
    field_simp
  have ht := intervalIntegral.integral_mono_on hu hi.intervalIntegrable
    ((show Continuous (fun x : ℝ => π*(1-x^2)) by fun_prop).intervalIntegrable _ _)
    (fun x hx => upper_slice hd ⟨hc.trans hx.1,hx.2⟩)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_pow,smul_eq_mul] at ht
  rw [align d c,← he,← setIntegral_eq_integral_of_forall_compl_eq_zero (outside hd hc),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (a := 0) (b := c)) hi.intervalIntegrable]
  norm_num at ht
  unfold A at hh
  linarith only [hh,ht]

end Oler.Rays
