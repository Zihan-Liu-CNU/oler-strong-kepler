module

public import Oler.Interior

/-! The foot of a cutting bisector is the circumcenter of the three
centers. It is strictly feasible for every other center. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace Oler.Edge
variable (e : Edge)

def coeff (p : Point) := (p.1^2 + ‖p.2‖^2 - e.a^2)/(2*‖p.2‖^2)
def foot (p : Point) : Plane := e.coeff p • p.2

structure Regular (X : Set Point) (p : Point) : Prop where
  extra : e.extra X p
  transverse : 0 < ‖p.2‖
  axial : |p.1| ≤ e.a
  pos : 0 < e.coeff p
  small : e.coeff p ≤ 1/2
  touch : e.tight p (e.foot p)
  inside : ‖e.foot p‖ < e.m

theorem foot_sq {p : Point} : ‖e.foot p‖^2 = e.coeff p^2 * ‖p.2‖^2 := by
  rw [foot,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem pythagoras {p : Point} (h : e.tight p (e.foot p))
    {z : Plane} (ht : e.tight p z) :
    ‖z‖^2 = ‖e.foot p‖^2 + ‖z-e.foot p‖^2 := by
  rw [tight_iff] at h ht
  unfold slack at h ht
  have hh : ⟪p.2,z⟫ = ⟪p.2,e.foot p⟫ := by linarith
  have h₁ : ⟪z,e.foot p⟫ = ‖e.foot p‖^2 := by
    rw [← real_inner_self_eq_norm_sq, real_inner_comm (e.foot p) z]
    exact (real_inner_smul_left p.2 z (e.coeff p)).trans
      ((congrArg (fun t => e.coeff p*t) hh).trans (real_inner_smul_left _ _ _).symm)
  rw [norm_sub_sq_real,h₁]
  ring

theorem regular_of_cut {X : Set Point} (hX : Packing X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) {p : Point} (hp : e.extra X p) (hc : p ∈ e.active) :
    e.Regular X p := by
  have hn := e.near_end (hX hp.1 hl hp.2.1) (hX hp.1 hr hp.2.2)
  have hk : e.cost p < 1/2 := hc
  have ht := e.transverse_pos hk.le hn
  have ha := (e.axial hk.le hn).trans (e.m_le.trans e.amin)
  have hs := e.center_strict hX hl hr hp
  simp only [slack,inner_zero_right,mul_zero,sub_zero] at hs
  have hp' : 0 < e.coeff p := div_pos hs (by positivity)
  have hm : e.coeff p ≤ 1/2 := by
    unfold coeff
    rw [div_le_iff₀ (by positivity : 0 < 2*‖p.2‖^2)]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) ha 2,sq_abs p.1]
  have he : p.1^2 + ‖p.2‖^2 - e.a^2 = e.coeff p*(2*‖p.2‖^2) :=
    (div_mul_cancel₀ _ (by positivity : 2*‖p.2‖^2 ≠ 0)).symm
  have hf : e.tight p (e.foot p) := by
    rw [tight_iff,slack,foot,inner_smul_right,real_inner_self_eq_norm_sq,he]
    ring
  have hm' : ‖e.foot p‖ < e.m := by
    rw [foot,norm_smul,Real.norm_eq_abs,abs_of_pos hp']
    apply lt_of_mul_lt_mul_right _ ht.le
    unfold cost at hk
    linarith only [hk,he,e.radii]
  exact ⟨hp,ht,ha,hp',hm,hf,hm'⟩

theorem foot_strict {X : Set Point} (hX : Packing X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) {p : Point} (hp : e.Regular X p)
    {q : Point} (hq : e.extra X q) (hne : p ≠ q) :
    0 < e.slack q (e.foot p) := by
  have ht := hp.touch
  rw [tight_iff,slack,foot,inner_smul_right,real_inner_self_eq_norm_sq] at ht
  have hq' := e.near hX hl hr hq
  have hsep : 1 ≤ d2 p q := hX hp.extra.1 hq.1 hne
  rw [d2,norm_sub_sq_real,real_inner_comm q.2 p.2] at hsep
  have h1 := mul_le_mul_of_nonneg_left hsep hp.pos.le
  have h2 := mul_le_mul_of_nonneg_left hq' (show 0 ≤ 1-e.coeff p by linarith [hp.small])
  have h3 : -(e.coeff p*p.1*q.1) ≤ (1-e.coeff p)*e.a*|q.1| := by
    have ha : -(p.1*q.1) ≤ e.a*|q.1| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hp.axial (abs_nonneg q.1)
    have hb := mul_le_mul_of_nonneg_right (show e.coeff p ≤ 1-e.coeff p by linarith [hp.small])
      (mul_nonneg (show 0 ≤ e.a by linarith [e.amin]) (abs_nonneg q.1))
    linarith only [mul_le_mul_of_nonneg_left ha hp.pos.le,hb]
  have h4 : ‖e.foot p‖^2 < e.m^2 := by nlinarith [hp.inside,norm_nonneg (e.foot p)]
  rw [foot_sq] at h4
  rw [slack,foot,inner_smul_right]
  linarith only [h1,h2,h3,h4,e.radii,congrArg (fun x : ℝ => e.coeff p*x) ht]

theorem regular_face {X : Set Point} (hX : Packing X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) {p : Point} (hp : e.Regular X p) : e.foot p ∈ e.face X := by
  refine ⟨hp.inside.le, ?_⟩
  intro q hq
  rw [← sub_nonneg, ← slack_eq]
  by_cases h₁ : q = e.left
  · rw [h₁,left_zero]
  by_cases h₂ : q = e.right
  · rw [h₂,right_zero]
  by_cases h₃ : p = q
  · rw [← h₃,(e.tight_iff _ _).mp hp.touch]
  exact (e.foot_strict hX hl hr hp ⟨hq,h₁,h₂⟩ h₃).le

end Oler.Edge
