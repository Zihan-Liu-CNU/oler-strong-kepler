module

public import Oler.Projection
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Removing the side count, equation (4.5). The polygon area
comparison itself is kept separate from the scalar inequalities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler.Polygon
open Finset Real Set

theorem tan_convex : ConvexOn ℝ (Ioo 0 (π/2)) tan := by
  have c (x : ℝ) (hx : x ∈ Ioo 0 (π/2)) : 0 < cos x :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1,pi_pos],hx.2⟩
  have d : DifferentiableOn ℝ tan (Ioo 0 (π/2)) :=
    fun x hx => (hasDerivAt_tan (c x hx).ne').differentiableAt.differentiableWithinAt
  refine MonotoneOn.convexOn_of_deriv (convex_Ioo _ _) d.continuousOn
    (d.mono interior_subset) ?_
  intro x hx y hy h
  have hx' := interior_subset hx
  have hy' := interior_subset hy
  rw [deriv_tan,deriv_tan]
  exact one_div_le_one_div_of_le (pow_pos (c y hy') 2)
    (pow_le_pow_left₀ (c y hy').le
      (cos_le_cos_of_nonneg_of_le_pi hx'.1.le (by linarith [hy'.2,pi_pos]) h) 2)

def B (m : ℝ) := m*tan (π/m)

theorem arg {m : ℝ} (hm : 2 < m) : π/m ∈ Ioo 0 (π/2) :=
  ⟨div_pos pi_pos (by linarith),div_lt_div_of_pos_left pi_pos (by norm_num) hm⟩

theorem chord {x y z : ℝ} (hx : 2 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hxz : x < z) :
    (z-x)*B y ≤ (z-y)*B x + (y-x)*B z := by
  have a : 0 < x := by linarith
  have b : 0 < y := by linarith
  have c : 0 < z := by linarith
  have d : 0 < z-x := by linarith
  have e : 0 < (z-x)*y := mul_pos d b
  have h := tan_convex.2 (arg hx) (arg (show 2 < z by linarith))
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hyz) a.le) e.le)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hxy) c.le) e.le) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  rw [show (z-y)*x/((z-x)*y)*(π/x)+(y-x)*z/((z-x)*y)*(π/z) = π/y by
    field_simp; ring] at h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ e] at h
  unfold B
  linarith only [h]

theorem jensen {m : ℕ} (hm : 3 ≤ m) (a : Fin m → ℝ)
    (ha : ∀ i, a i ∈ Ioo 0 (π/2)) (hs : ∑ i, a i = π) :
    B m ≤ ∑ i, tan (a i) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h := tan_convex.map_sum_le (t := Finset.univ) (w := fun _ => 1/(m:ℝ))
    (fun _ _ => by positivity) (by simp [hp.ne']) (fun i _ => ha i)
  simp only [smul_eq_mul, ← sum_div,hs,one_div,inv_mul_eq_div] at h
  unfold B
  linarith only [(le_div_iff₀ hp).mp h]

theorem by_cos {m a c : ℝ} (hm : 2 < m) (hc : cos (π/m) ≤ c)
    (he : (m^2+a^2)*c^2 ≤ m^2) : a ≤ B m := by
  have hp : 0 < m := by linarith
  have hd := arg hm
  have hcos : 0 < cos (π/m) := cos_pos_of_mem_Ioo ⟨by linarith [hd.1,pi_pos],hd.2⟩
  have hsin := sin_pos_of_pos_of_lt_pi hd.1 (by linarith [hd.2,pi_pos])
  unfold B
  rw [tan_eq_sin_div_cos,← mul_div_assoc,le_div_iff₀ hcos]
  have h1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcos.le hc 2)
    (show 0 ≤ m^2+a^2 by positivity)).trans he
  have h2 : (a*cos (π/m))^2 ≤ (m*sin (π/m))^2 := by
    nlinarith only [h1,congrArg (fun u : ℝ => m^2*u) (sin_sq_add_cos_sq (π/m))]
  nlinarith only [h2, mul_pos hp hsin]

theorem five : 36325/10000 ≤ B 5 := by
  refine by_cos (c := 80902/100000) (by norm_num) ?_ (by norm_num)
  have h := cos_lt_sum (x := 31415926/10000000/5) (by norm_num) (n := 5)
    (by decide) (by decide)
  norm_num [sum_range_succ] at h
  apply le_trans (cos_le_cos_of_nonneg_of_le_pi (x := 31415926/10000000/5)
    (by norm_num) (by linarith [pi_pos]) (by linarith [pi_bounds.1]))
  norm_num; linarith

theorem seven : 33703/10000 ≤ B 7 := by
  refine by_cos (c := 90098/100000) (by norm_num) ?_ (by norm_num)
  have h := cos_lt_sum (x := 31415926/10000000/7) (by norm_num) (n := 5)
    (by decide) (by decide)
  norm_num [sum_range_succ] at h
  apply le_trans (cos_le_cos_of_nonneg_of_le_pi (x := 31415926/10000000/7)
    (by norm_num) (by linarith [pi_pos]) (by linarith [pi_bounds.1]))
  norm_num; linarith

theorem six : B 6 = 2*√3 := by
  unfold B
  rw [tan_pi_div_six]
  field_simp
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem side_bounds {m : ℕ} (hm : 3 ≤ m) :
    ((m:ℝ) ≤ 5 ∧ 1683/10000*(6-(m:ℝ)) ≤ B m - 2*√3) ∨
    (6 ≤ (m:ℝ) ∧ 94/1000*(6-(m:ℝ)) ≤ B m - 2*√3) := by
  have hs : 2*√3 ≤ 34642/10000 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hh : 2 < (m:ℝ) := by exact_mod_cast (show 2 < m by omega)
  by_cases h : m ≤ 5
  · have h5 : (m:ℝ) ≤ 5 := by exact_mod_cast h
    have hd : 1683/10000 ≤ B 5-B 6 := by linarith only [five,six,hs]
    have ha := chord hh h5 (show (5:ℝ) ≤ 6 by norm_num) (by linarith)
    left; refine ⟨h5,?_⟩
    linarith only [six,ha,mul_le_mul_of_nonneg_left hd (show 0 ≤ 6-(m:ℝ) by linarith)]
  · right
    refine ⟨by exact_mod_cast (show 6 ≤ m by omega),?_⟩
    by_cases he : m = 6
    · subst m; norm_num [six]
    have h7 : (7:ℝ) ≤ m := by exact_mod_cast (show 7 ≤ m by omega)
    have hd : -(94/1000) ≤ B 7-B 6 := by linarith only [seven,six,hs]
    have ha := chord (by norm_num : (2:ℝ) < 6) (by norm_num : (6:ℝ) ≤ 7) h7 (by linarith)
    linarith only [six,ha,mul_le_mul_of_nonneg_left hd (show 0 ≤ (m:ℝ)-6 by linarith)]

/-- Equation (4.5), for every possible integer number of sides. -/
theorem eq45 {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/2) {m : ℕ} (hm : 3 ≤ m) :
    2*√3*W z + 94/1000*(6-(m:ℝ)) ≤ B m * radius z ^ 2 := by
  have h0 : 0 ≤ eta z := by unfold eta; positivity
  have hw : 0 ≤ 2*√3*(1/250)*eta z := by positivity
  obtain ⟨hl,hh,he⟩ := d_bounds hz hu
  have hr : radius z = 2*d z-1 := rfl
  unfold W
  rcases side_bounds hm with ⟨hlow,h⟩|⟨hhigh,h⟩
  · have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg (radius z))
    have h2 : 0 ≤ 6-(m:ℝ) := by linarith
    by_cases hv : z ≤ 2/5
    · have h3 : 916/1000 ≤ d z := by nlinarith
      have h4 : 94/1000 ≤ 1683/10000*radius z^2 := by nlinarith
      linarith only [hw,h1,mul_le_mul_of_nonneg_right h4 h2]
    · have h3 : 866/1000 ≤ d z := by nlinarith
      have h4 : 90/1000 ≤ 1683/10000*radius z^2 := by nlinarith
      have he' : eta z = 1 := by
        unfold eta
        rw [max_eq_right (by linarith),min_eq_left (by linarith)]
      have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
      have hs : 3/2 ≤ √3 := by
        nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sqrt_nonneg 3]
      rw [he']
      linarith only [h1,mul_le_mul_of_nonneg_right h4 h2,hm',hs]
  · have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg (radius z))
    have h2 : radius z ^ 2 ≤ 1 := by nlinarith
    linarith only [hw,h1,mul_le_mul_of_nonneg_left h2
      (show 0 ≤ (m:ℝ)-6 by linarith)]

structure Fan (z area : ℝ) where
  m : ℕ
  three : 3 ≤ m
  halfGap : Fin m → ℝ
  range : ∀ i, halfGap i ∈ Ioo 0 (π/2)
  sum : ∑ i, halfGap i = π
  tangent : (∑ i, tan (halfGap i)) * radius z^2 ≤ 4*area

theorem Fan.lower {z area : ℝ} (f : Fan z area) (hz : 0 ≤ z) (hu : z ≤ 1/2) :
    2*√3*W z + 94/1000*(6-(f.m:ℝ)) ≤ 4*area :=
  (eq45 hz hu f.three).trans ((mul_le_mul_of_nonneg_right
    (jensen f.three f.halfGap f.range f.sum) (sq_nonneg (radius z))).trans f.tangent)
end Oler.Polygon
