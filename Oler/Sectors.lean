module

public import Oler.Transfer

/-! Nonnegative sector scores for every possible edge and every nonnegative width. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Edge
open MeasureTheory Real Metric Set


def factor (x : ℝ) := π*x*(rho+x)/6 - (1+12*b)

theorem factor_lower {x : ℝ} (hx : 1 ≤ x) :
    -(17/100) + (17/10)*(x-1) ≤ factor x := by
  have hr : 1414/1000 ≤ rho := by linarith [rho_bounds.1]
  have ha : 3141/1000 ≤ π := by linarith [pi_bounds.1]
  have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ x*(rho+x) by
    exact mul_nonneg (by linarith) (by linarith))
  have hc := mul_le_mul_of_nonneg_left hr (show 0 ≤ x by linarith)
  unfold factor
  linarith only [hx, hb, hc, sq_nonneg (x-1), b_bounds.2]

theorem slope_bound {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ rho) :
    0 ≤ (rho-x)*factor x + 2*rho*b*kiss x := by
  have hb : 1/10 ≤ 2*rho*b := by
    have h := mul_le_mul_of_nonneg_left b_bounds.1.le (show 0 ≤ rho by linarith)
    linarith [rho_bounds.1]
  have hk : 0 ≤ kiss x := le_max_left _ _
  have hm := mul_le_mul_of_nonneg_right hb hk
  by_cases h : 0 ≤ factor x
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) h) (by linarith only [hm,hk])
  have hl := mul_le_mul_of_nonpos_right (show rho-x ≤ 415/1000 by linarith [rho_bounds.2])
    (le_of_not_ge h)
  have hq : (63/50-x)/(13/50) ≤ kiss x := le_max_right _ _
  linarith only [factor_lower hx,hx,hl,hq,hm]

variable (e : Edge)

theorem slope_eq : 2*π*rho * e.slope =
    (rho-2*e.a)*factor (2*e.a) + 2*rho*b*kiss (2*e.a) := by
  have hr : 0 < rho := by linarith [rho_bounds.1]
  unfold slope R factor
  field_simp
  ring_nf
  rw [rho_sq]
  linarith [congrArg (fun x : ℝ => π*e.a*x) e.radii]

theorem slope_nonneg : 0 ≤ e.slope := by
  have hl : 1 ≤ 2*e.a := by linarith [e.amin]
  have hu : 2*e.a ≤ rho := by nlinarith [rho_sq,e.radii,sq_nonneg e.m,rho_bounds.1]
  have hr : 0 < rho := by linarith [rho_bounds.1]
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*π*rho)
  rw [e.slope_eq]
  exact slope_bound hl hu

theorem sector_nonneg {θ : ℝ} (h : 0 ≤ θ) : 0 ≤ e.sector θ := by
  rw [sector_linear]
  exact mul_nonneg e.slope_nonneg h

end Oler.Edge
