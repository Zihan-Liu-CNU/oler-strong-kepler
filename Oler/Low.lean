module

public import Oler.Constants
public import Oler.Reflection
public import Oler.Polynomial

/-! Low and intermediate heights of Lemma 5.1. The later Lens
module supplies the geometric input from actual uncovered volume. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open Real

def radius (z : ℝ) : ℝ := 2 * √(1-z^2) - 1
def eta (z : ℝ) : ℝ := min 1 (max 0 (z-391/1000) / (9/1000))
def W (z : ℝ) : ℝ := radius z ^ 2 - (1/250)*eta z
def cstar : ℝ := 194076/1000000
def contactMin (z : ℝ) := (27/5)*b*(1-factor z)/(1+factor z)

def lens (z : ℝ) := rho * (4*π*(1-R)^3/3 -
  π*(1-2*z)^2*((2*z)^2 + 4*z - 3*(1-R-R)^2)/(24*z))

theorem deficit_bound {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 391/1000) :
    1 - W z ≤ 2*z^2 - z^4/2 := by
  have h : eta z = 0 := by
    unfold eta
    rw [max_eq_left (by linarith)]
    norm_num
  unfold W radius
  rw [h]
  have hs := sq_sqrt (show 0 ≤ 1-z^2 by nlinarith)
  have ht : z^2/2 ≤ 1-√(1-z^2) := by nlinarith [sq_nonneg (1-√(1-z^2))]
  nlinarith only [hs, pow_le_pow_left₀ (by positivity) ht 2]

theorem contact_flat {z : ℝ} (hz : 2938/10000 ≤ z) : cstar ≤ contactMin z := by
  have hf : factor z = 0 := by
    have hr : 63/50 ≤ √(1+2*z) := le_sqrt_of_sq_le (by linarith)
    exact max_eq_left (by linarith)
  unfold contactMin cstar
  rw [hf]
  linarith [contact_constant]

theorem contact_low {z x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 13/50)
    (he : x = √(1+2*z)-1) : cstar*x ≤ contactMin z * (13/25-x) := by
  have hf : factor z = (13/50-x)/(13/50) := by
    unfold factor kiss
    rw [max_eq_right (by linarith)]
    linarith
  have hd : 0 < 1 + (13/50-x)/(13/50) := by linarith
  have heq : contactMin z * (13/25-x) = (27/5)*b*x := by
    unfold contactMin
    rw [hf, div_mul_eq_mul_div, div_eq_iff hd.ne']
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right contact_constant.le hx

theorem lens_factored {z : ℝ} (hz : 0 < z) :
    3*z*lens z =
    2*rho*π*(z-(rho-1)/2)^2*(3/4-z^2-(rho-1)*z) := by
  unfold lens R
  field_simp
  ring

theorem lens_floor {z y : ℝ} (hl : 23205/100000 ≤ z) (hu : z ≤ 355/1000)
    (h : 3*z*y ≤ 2*(1414213/1000000)*(31415926/10000000)*(z-207107/1000000)^2*
      (3/4 - z^2 - (414214/1000000)*z)) : y ≤ lens z := by
  have hz : 0 < z := by linarith
  obtain ⟨ha,hb⟩ := rho_bounds
  have hp := pi_bounds.1
  have h1 : 0 ≤ z-207107/1000000 := by linarith
  have h2 : 0 ≤ 3/4-z^2-(414214/1000000)*z := by nlinarith
  have h3 : z-207107/1000000 ≤ z-(rho-1)/2 := by linarith
  have h4 : 3/4-z^2-(414214/1000000)*z ≤ 3/4-z^2-(rho-1)*z := by nlinarith
  have h5 : 0 < rho := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 3*z by positivity)
  rw [lens_factored hz]
  refine h.trans ?_
  gcongr

theorem low_compensation {z C E : ℝ} (hz : 0 ≤ z) (hu : z ≤ 355/1000)
    (hc : contactMin z ≤ C) (he : 0 ≤ E)
    (hv : 23205/100000 ≤ z → lens z ≤ E) :
    1-W z + z/10 ≤ C+E := by
  have hd := deficit_bound hz (show z ≤ 391/1000 by linarith)
  by_cases h : 2938/10000 ≤ z
  · have hl : 23205/100000 ≤ z := by linarith
    have h1 := (lens_floor hl hu (Bernstein.lens2 z (by linarith) (by linarith))).trans (hv hl)
    have h2 := (contact_flat h).trans hc
    unfold cstar at h2
    linarith
  let x := √(1+2*z)-1
  have hx : 0 ≤ x := sub_nonneg.mpr (le_sqrt_of_sq_le (by linarith))
  have hx' : x ≤ 13/50 := by
    have : √(1+2*z) ≤ 63/50 := (sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
    unfold x; linarith
  have hz' : z = x+x^2/2 := by unfold x; nlinarith [sq_sqrt (show 0 ≤ 1+2*z by linarith)]
  have hk := (contact_low hx hx' (z := z) rfl).trans
    (mul_le_mul_of_nonneg_right hc (show 0 ≤ 13/25-x by linarith))
  unfold cstar at hk
  have aux : ∀ v : ℝ, v ≤ E →
      (2*(x+x^2/2)^2+(x+x^2/2)/10-v)*(13/25-x) ≤ (194076/1000000)*x →
      1-W z+z/10 ≤ C+E := by
    intro v hv' hpoly
    rw [← hz'] at hpoly
    have hg := le_of_mul_le_mul_right (hpoly.trans hk) (show 0 < 13/25-x by linarith)
    linarith [show 0 ≤ z^4 by positivity]
  rcases le_total x (21/100) with h0|h0
  · exact aux 0 he (Bernstein.contact0 x hx h0)
  have hl : 23205/100000 ≤ z := by nlinarith
  rcases le_total x (23/100) with h1|h1
  · have h2 : z ≤ 25645/100000 := by nlinarith
    exact aux _ ((lens_floor hl hu (Bernstein.lens0 z (by linarith) (by linarith))).trans (hv hl))
      (Bernstein.contact1 x h0 h1)
  · have h2 : 25645/100000 ≤ z := by nlinarith
    exact aux _ ((lens_floor hl hu (Bernstein.lens1 z (by linarith) (by linarith))).trans (hv hl))
      (Bernstein.contact2 x h1 hx')
end Oler
