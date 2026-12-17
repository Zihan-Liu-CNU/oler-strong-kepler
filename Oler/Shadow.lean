module

public import Oler.Lens

/-! Geometric shadow estimates used after (5.3). The variable t in
'hit' ranges over the full closed segment, including grazing rays. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set

def hit (d : Space) (v : ℝ) := {n : Space | ‖n‖ = 1 ∧
  ∃ t ∈ Icc 0 v, ‖t • n - d‖ ≤ R}
def polarCap (d : Space) (c : ℝ) := {n : Space | ‖n‖ = 1 ∧ c*‖d‖ ≤ ⟪n,d⟫}
def cosine (l v : ℝ) := (l^2+v^2-R^2)/(2*l*v)
def gp (v : ℝ) := v*(rho*v + 21106/100000)
def slope := R*(rho*u + 21106/100000)/2
def start := 1-R

theorem scales : 0 < start ∧ start ≤ u ∧ u < R ∧ 0 < R := by
  unfold start u R
  constructor
  · linarith [rho_bounds.2]
  refine ⟨?_,?_,?_⟩ <;> linarith [rho_bounds.1]

theorem speed {v : ℝ} (hv : 0 ≤ v) : 0 ≤ gp v := by
  have : 0 < rho := by linarith [rho_bounds.1]
  unfold gp
  positivity

theorem miss {d : Space} {v : ℝ} (hv : v < ‖d‖-R) : hit d v = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro n ⟨hn,t,ht,h⟩
  have he := norm_sub_le (t • n) (t • n - d)
  rw [sub_sub_cancel,norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_nonneg ht.1] at he
  linarith [ht.2]

theorem front {d n : Space} {t : ℝ} (hn : ‖n‖ = 1) (_ht : 0 ≤ t)
    (h : ‖t • n - d‖ ≤ R) :
    t^2 + ‖d‖^2 - R^2 ≤ 2*t*⟪n,d⟫ := by
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs] at he
  linarith only [he]

theorem hemisphere {d : Space} (hd : R < ‖d‖) (v : ℝ) : hit d v ⊆ polarCap d 0 := by
  rintro n ⟨hn,t,ht,h⟩
  refine ⟨hn,?_⟩
  have he := front hn ht.1 h
  by_contra! hb
  rw [zero_mul] at hb
  nlinarith [scales.2.2.2,mul_nonpos_of_nonneg_of_nonpos ht.1 hb.le]

theorem shadow {d : Space} {v : ℝ} (hv : 0 < v) (hd : R^2+v^2 ≤ ‖d‖^2) :
    hit d v ⊆ polarCap d (cosine ‖d‖ v) := by
  rintro n ⟨hn,t,ht,h⟩
  have hf := front hn ht.1 h
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (by intro he; subst t; nlinarith)
  have h₁ : 0 < ‖d‖ := by nlinarith [norm_nonneg d]
  have h₂ : 0 ≤ (v-t)*(‖d‖^2-R^2-t*v) :=
    mul_nonneg (sub_nonneg.mpr ht.2) (by nlinarith [ht.2])
  refine ⟨hn,?_⟩
  rw [cosine,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht'
  apply le_of_mul_le_mul_left _ h₁
  have h₃ : ‖d‖^2+v^2-R^2 ≤ 2*v*⟪n,d⟫ := by
    apply le_of_mul_le_mul_left _ ht'
    linarith only [h₂,mul_le_mul_of_nonneg_left hf hv.le]
  linarith only [mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ ‖d‖^2*t by positivity)]

/-- Factoring the shadow formula avoids differentiating in the center
distance. The spare length R+v-1 is smaller than the weight cutoff. -/
theorem weighted_cap {l v : ℝ} (hl : 1 ≤ l) (hv : start ≤ v) (hu : v ≤ u) :
    max 0 ((1-cosine l v)/2) * gp v ≤ slope * (v-start) * kiss l := by
  have hr := scales.2.2.2
  have hp := scales.1.trans_le hv
  have hrho : 0 < rho := by linarith [rho_bounds.1]
  have h₀ : 0 ≤ slope := by unfold slope u; positivity
  have hd := sub_nonneg.mpr hv
  have hk := kiss_nonneg l
  have h₁ : 0 ≤ slope*(v-start)*kiss l := by positivity
  have hm : u-start ≤ 13/50 := by unfold u start R; linarith [rho_bounds.2]
  have h₂ : R+v-l ≤ (v-start)*kiss l := by
    have he : (63/50-l)/(13/50) ≤ kiss l := le_max_right _ _
    have he' : R+v-l ≤ (v-start)*((63/50-l)/(13/50)) := by
      have h := mul_nonneg (show 0 ≤ 13/50-(v-start) by linarith) (sub_nonneg.mpr hl)
      unfold start at *
      linarith only [h]
    exact he'.trans (mul_le_mul_of_nonneg_left he hd)
  have h₃ : 0 < l := by linarith
  rcases le_total ((1-cosine l v)/2) 0 with h|h
  · rwa [max_eq_left h,zero_mul]
  rw [max_eq_right h]
  have he : (1-cosine l v)/2 * gp v =
      (R+v-l)*((R+l-v)/l)*(rho*v+21106/100000)/4 := by
    unfold cosine gp
    field_simp
    ring
  rw [he]
  have h₄ : (R+l-v)/l ≤ 2*R := by
    rw [div_le_iff₀ h₃]
    have hh : 1 ≤ 2*R := by unfold R; linarith [rho_bounds.1]
    unfold start at hv
    nlinarith
  have h₅ : 0 ≤ (R+l-v)/l := div_nonneg (by linarith [scales.2.2.1]) h₃.le
  calc
    _ ≤ ((v-start)*kiss l)*(2*R)*(rho*u+21106/100000)/4 := by
      have h₆ : 0 ≤ (v-start)*kiss l := mul_nonneg hd hk
      exact div_le_div_of_nonneg_right (mul_le_mul
        (mul_le_mul h₂ h₄ h₅ h₆) (by gcongr) (by positivity)
        (by positivity)) (by norm_num)
    _ = _ := by unfold slope; ring

end Oler.Rays
