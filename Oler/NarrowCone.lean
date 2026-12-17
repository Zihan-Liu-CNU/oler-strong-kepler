module

public import Oler.Isodiametric

/-! The volume of a cone over a set of small diameter on the sphere. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric Edge Slicing

def pole := loc (1,0)

theorem pole_norm : ‖pole‖ = 1 := axis_norm zero_le_one

theorem radial_id (x : Space) : ‖x‖ • direction x = x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [direction,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

theorem axis_coord (x : ℝ) (y : Plane) : ⟪loc (x,y),pole⟫ = x := by
  rw [pole,axis_inner,mul_one]

theorem height_range {δ x : ℝ} {y : Plane} (hu : δ < 1) (hb : ‖loc (x,y)‖ < 1)
    (hh : ‖direction (loc (x,y)) - pole‖ ≤ δ) :
    (1-δ)*‖loc (x,y)‖ ≤ x ∧ x ∈ Icc (0:ℝ) 1 := by
  let z := loc (x,y)
  have h : ‖z - ‖z‖ • pole‖ ≤ ‖z‖*δ := by
    have he := mul_le_mul_of_nonneg_left hh (norm_nonneg z)
    rw [← Real.norm_of_nonneg (norm_nonneg z),← norm_smul,smul_sub,radial_id] at he
    simpa using he
  have ht := real_inner_le_norm (‖z‖ • pole - z) pole
  rw [norm_sub_rev,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    pole_norm,mul_one] at ht
  have h₁ : (1-δ)*‖z‖ ≤ x := by
    have hx : ⟪z,pole⟫ = x := axis_coord x y
    linarith only [ht,h,hx]
  refine ⟨h₁,(mul_nonneg (sub_nonneg.mpr hu.le) (norm_nonneg z)).trans h₁,?_⟩
  have he := real_inner_le_norm (loc (x,y)) pole
  rw [axis_coord,pole_norm,mul_one] at he
  exact he.trans hb.le

theorem lateral (X Y : Space) (t : ℝ) (h : ⟪X,pole⟫ = ⟪Y,pole⟫) :
    ‖X-Y‖ ≤ ‖X-Y-t • pole‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real (X-Y),
    real_inner_smul_right,inner_sub_left,h,sub_self,mul_zero,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem separation {X Y : Space} {δ D x : ℝ} (hd : 0 ≤ D) (_hδ : 0 ≤ δ) (hu : δ < 1)
    (hx : (1-δ)*‖X‖ ≤ x) (ht : ⟪X,pole⟫ = ⟪Y,pole⟫)
    (hy : ‖direction Y - pole‖ ≤ δ) (hh : ‖direction X-direction Y‖ ≤ D) :
    ‖X-Y‖ ≤ x*D/(1-δ)^2 := by
  have he : X-Y-(‖X‖-‖Y‖) • pole =
      ‖X‖ • (direction X-direction Y) + (‖X‖-‖Y‖) • (direction Y-pole) := by
    rw [smul_sub,smul_sub,sub_smul,sub_smul,radial_id,radial_id]
    simp only [sub_eq_add_neg,neg_add_rev,neg_neg]
    abel

  have ha := lateral X Y (‖X‖-‖Y‖) ht
  rw [he] at ha
  have hb := ha.trans (norm_add_le _ _)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),Real.norm_eq_abs] at hb
  have hc := hb.trans (add_le_add (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
    (mul_le_mul (abs_norm_sub_norm_le X Y) hy (norm_nonneg _) (norm_nonneg _)))
  have hd' : (1-δ)*‖X-Y‖ ≤ ‖X‖*D := by linarith only [hc]
  rw [le_div_iff₀ (by positivity : 0 < (1-δ)^2)]
  linarith only [mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr hu.le),
    mul_le_mul_of_nonneg_right hx hd]

theorem cone_volume {A : Set Space} {δ D : ℝ} (hm : MeasurableSet A)
    (hs : A ⊆ ball 0 1) (hd : 0 ≤ D) (_hδ : 0 ≤ δ) (hu : δ < 1)
    (hn : ∀ z ∈ A, ‖direction z - pole‖ ≤ δ)
    (hp : ∀ z ∈ A, ∀ w ∈ A, ‖direction z-direction w‖ ≤ D) :
    volume.real A ≤ π/12 * (D/(1-δ)^2)^2 := by
  have hh (x : ℝ) (y) (hy : y ∈ slice A x) := height_range hu
    (show ‖loc (x,y)‖ < 1 by simpa [mem_ball] using hs hy) (hn _ hy)
  have hz (x) (hx : x ∉ Icc (0:ℝ) 1) : area A x = 0 := by
    have he : slice A x = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy => hx (hh x y hy).2
    rw [area,he,measureReal_empty]
  have hh' (x) (hx : x ∈ Icc (0:ℝ) 1) : area A x ≤ (π/4*(D/(1-δ)^2)^2)*x^2 := by
    rw [show π/4*(D/(1-δ)^2)^2*x^2 = π/4*(x*D/(1-δ)^2)^2 by ring]
    apply Isodiametric.planar (div_nonneg (mul_nonneg hx.1 hd) (sq_nonneg _))
    intro y hy v hv
    have he := separation hd _hδ hu (hh x y hy).1
      ((axis_coord x y).trans (axis_coord x v).symm) (hn _ hv) (hp _ hy _ hv)
    simpa [dist_eq_norm,loc_dist,d2,Real.sqrt_sq] using he
  obtain ⟨hi,he⟩ := integrate hm (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hs))
  rw [← he,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have ht := intervalIntegral.integral_mono_on zero_le_one hi.intervalIntegrable
    ((show Continuous (fun x : ℝ => π/4*(D/(1-δ)^2)^2*x^2) by fun_prop).intervalIntegrable _ _) hh'
  rw [intervalIntegral.integral_const_mul,integral_pow] at ht
  refine ht.trans (le_of_eq ?_)
  norm_num
  ring

end Oler.Rays
