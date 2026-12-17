module

public import Oler.Transfer

/-! The lower critical cutoff, including uniqueness on the full choice interval. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Marchal
open MeasureTheory Real Metric Set


open Bump

def poly (x : ℝ) := 17*x-9*x^2-3
def denom := (rho-1)*5*(hi-1)
def quartic (x : ℝ) := (rho-x)*(x-hi)*(9*x^2-17*x+3)/denom
def root (x : ℝ) := 6/5 ≤ x ∧ x < 13/10 ∧ quartic x = kiss x
def hminus := Classical.epsilon root
def gap (x : ℝ) := (rho-x)*(hi-x)*poly x - denom*((63/50-x)/(13/50))

theorem denom_bound : 52/100 < denom := by
  unfold denom hi
  linarith [rho_bounds.1]

theorem below {x : ℝ} (hx : x ≤ 63/50) : quartic x = kiss x ↔ gap x = 0 := by
  have h : 0 ≤ (63/50-x)/(13/50) := by linarith
  rw [quartic,kiss,max_eq_right h,div_eq_iff (by linarith [denom_bound] : denom ≠ 0)]
  unfold gap poly
  constructor <;> intro h' <;> linarith only [h']

theorem poly_bounds {x : ℝ} (hl : 6/5 ≤ x) (hu : x ≤ 13/10) :
    0 < poly x ∧ poly x ≤ 5 := by
  unfold poly
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  · nlinarith [sq_nonneg (x-6/5)]

theorem small {x : ℝ} (hx : root x) : x < 63/50 := by
  obtain ⟨hl,hu,he⟩ := hx
  by_contra! hv
  rw [kiss,max_eq_left (by linarith : (63/50-x)/(13/50) ≤ 0)] at he
  have h : 0 < quartic x := by
    rw [quartic,show (rho-x)*(x-hi)*(9*x^2-17*x+3) = (rho-x)*(hi-x)*poly x by unfold poly; ring]
    exact div_pos (mul_pos (mul_pos (by linarith [rho_bounds.1])
      (by unfold hi; linarith)) (poly_bounds hl hu.le).1) (by linarith [denom_bound])
  linarith

set_option maxHeartbeats 700000 in
theorem increasing : StrictMonoOn gap (Icc (6/5) (63/50)) := by
  intro x hx y hy hxy
  have hx' := hx.1
  have hy' := hy.1
  have hyu := hy.2
  have ht := (poly_bounds hx' (by linarith)).2
  have hp : hi-x ≤ 13/100 := by unfold hi; linarith
  have hq : rho-y ≤ 22/100 := by linarith [rho_bounds.2]
  have hn : 0 ≤ rho-y := by linarith [rho_bounds.1]
  have hu : hi-y ≤ 13/100 := by linarith
  have hm : 0 ≤ hi-y := by unfold hi; linarith
  have u := mul_le_mul_of_nonneg_left ht (show 0 ≤ hi-x by linarith)
  have v := mul_le_mul_of_nonneg_left ht hn
  have w := mul_le_mul_of_nonneg_left (show 9*(x+y)-17 ≤ 6 by linarith) (mul_nonneg hn hm)
  have z := mul_le_mul_of_nonneg_left hu hn
  have l : 0 < denom/(13/50) - ((hi-x)*poly x + (rho-y)*poly x +
      (rho-y)*(hi-y)*(9*(x+y)-17)) := by
    linarith only [u,v,w,z,hp,hq,denom_bound]
  have hl := mul_pos (sub_pos.mpr hxy) l
  unfold gap poly at *
  linarith only [hl]


theorem unique {x y : ℝ} (hx : root x) (hy : root y) : x = y := by
  exact increasing.injOn ⟨hx.1,(small hx).le⟩ ⟨hy.1,(small hy).le⟩
    (((below (small hx).le).mp hx.2.2).trans ((below (small hy).le).mp hy.2.2).symm)

theorem in_range : ∃ x, root x ∧ 1231/1000 < x ∧ x < 1232/1000 := by
  have hc : Continuous gap := by unfold gap poly; fun_prop
  have hl : gap (1231/1000) < 0 := by
    unfold gap poly denom hi
    linarith [rho_bounds.1,rho_bounds.2]
  have hu : 0 < gap (1232/1000) := by
    unfold gap poly denom hi
    linarith [rho_bounds.1,rho_bounds.2]
  obtain ⟨x,⟨h1,h2⟩,he⟩ := intermediate_value_Icc (by norm_num : (1231:ℝ)/1000 ≤ 1232/1000)
    hc.continuousOn (show 0 ∈ Icc _ _ from ⟨hl.le,hu.le⟩)
  refine ⟨x,⟨by linarith,by linarith,(below (by linarith : x ≤ 63/50)).mpr he⟩,?_,?_⟩
  · exact lt_of_le_of_ne h1 (fun h => by rw [h,he] at hl; exact lt_irrefl _ hl)
  · exact lt_of_le_of_ne h2 (fun h => by rw [← h,he] at hu; exact lt_irrefl _ hu)

theorem unique_root : ∃! x, root x := by
  obtain ⟨x,h,_⟩ := in_range
  exact ⟨x,h,fun _ hy => unique hy h⟩

theorem spec : root hminus := Classical.epsilon_spec unique_root.exists

theorem bounds : 1231/1000 < hminus ∧ hminus < 1232/1000 := by
  obtain ⟨x,h,hx⟩ := in_range
  exact unique h spec ▸ hx

end Oler.Marchal
