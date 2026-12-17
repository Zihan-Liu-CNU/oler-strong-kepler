module

public import Oler.Isodiametric
public import Oler.Planar

/-! Cost of one planar circular segment, via the cosine substitution. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Diagram
open MeasureTheory Real Metric Set Isodiametric

theorem segment_integral {R θ : ℝ} (hr : 0 < R) (ha : 0 ≤ θ) (hb : θ ≤ π) :
    (∫ x in (R*cos θ)..R, 2*√(R^2-x^2)) = R^2*(θ-sin θ*cos θ) := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := θ) (b := 0)
    (f := fun x => R*cos x) (f' := fun x => R*(-sin x))
    (g := fun x => 2*√(R^2-x^2)) (fun x _ => (hasDerivAt_cos x).const_mul R)
    (by fun_prop) (by fun_prop)
  simp only [cos_zero,mul_one] at h
  rw [← h]
  calc
    _ = ∫ x in θ..0, (-2*R^2) * sin x ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_ge ha] at hx
      have hs := sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans hb)
      have he : R^2 - (R*cos x)^2 = (R*sin x)^2 := by
        linarith only [congrArg (fun y => R^2*y) (sin_sq_add_cos_sq x)]
      simp only [Function.comp_apply,he,Real.sqrt_sq (mul_nonneg hr.le hs)]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,integral_sin_sq,sin_zero]; ring

def cap (R r : ℝ) := closedBall (0:Plane) R ∩ {v | r ≤ v 0}

theorem cap_compact (R r) : IsCompact (cap R r) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))

theorem cap_cost {R θ : ℝ} (hr : 0 < R) (ha : 0 ≤ θ) (hb : θ ≤ π) :
    volume.real (cap R (R*cos θ)) ≤ R^2*(θ-sin θ*cos θ) := by
  let r := R*cos θ
  let U := cap R r
  have hle : r ≤ R := mul_le_of_le_one_right hr.le (cos_le_one θ)
  have hk := cap_compact R r
  obtain ⟨hi,he⟩ := integrate hk
  have hf (x : ℝ) {y : ℝ} (h : y ∈ fiber U x) : r ≤ x ∧ x^2+y^2 ≤ R^2 := by
    refine ⟨h.2,?_⟩
    have h₁ := mem_closedBall.mp h.1
    have h₀ : xy (0,0) = 0 := by apply PiLp.ext; intro i; fin_cases i <;> simp [xy]
    have h₂ := pow_le_pow_left₀ dist_nonneg h₁ 2
    rw [← h₀,pair_sq,sub_zero,sub_zero] at h₂
    exact h₂
  have ht : ∫ x in Icc r R, width U x = volume.real U := by
    rw [← he,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Icc r R
    · rw [indicator_of_mem hx]
    · have hh : fiber U x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨h₁,h₂⟩ := hf x hy
        exact hx ⟨h₁,by nlinarith [sq_nonneg y]⟩
      rw [indicator_of_notMem hx,width,hh,measureReal_empty]
  rw [← ht,← segment_integral hr ha hb,intervalIntegral.integral_of_le hle,
    ← integral_Icc_eq_integral_Ioc]
  have hg : Continuous (fun x : ℝ => 2*√(R^2-x^2)) := by fun_prop
  apply setIntegral_mono_on hi.integrableOn (hg.integrableOn_Icc) measurableSet_Icc
  intro x _
  rcases (fiber U x).eq_empty_or_nonempty with hh|hh
  · rw [width,hh,measureReal_empty]; positivity
  obtain ⟨u,hu,v,hv,h⟩ := endpoints hk hh
  have hu' : |u| ≤ √(R^2-x^2) := by rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; linarith [(hf x hu).2]
  have hv' : |v| ≤ √(R^2-x^2) := by rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; linarith [(hf x hv).2]
  exact h.trans (by linarith [(abs_le.mp hu').1,(abs_le.mp hv').2])


theorem sep_proj {p q : Point} (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2)
    (hq : 0 ≤ q.1 ∧ q.1 ≤ 1/2) (hd : 1 ≤ d2 p q) : 0 < ‖q.2-p.2‖ := by
  rw [norm_sub_rev]
  unfold d2 at hd
  nlinarith [hp.1,hp.2,hq.1,hq.2,norm_nonneg (p.2-q.2)]

theorem power_gap (p q : Point) (x : Plane) :
    power q x - power p x = ‖q.2-p.2‖^2 + weight q.1 - weight p.1 -
      2*⟪x-p.2,q.2-p.2⟫ := by
  unfold power
  rw [show x-q.2 = (x-p.2)-(q.2-p.2) by abel,norm_sub_sq_real]
  ring

theorem boundary_cap {p q : Point} (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2)
    (hq : 0 ≤ q.1 ∧ q.1 ≤ 1/2) (hd : 1 ≤ d2 p q)
    {R θ : ℝ} (hr : 0 < R) (ha : 0 ≤ θ) (hb : θ ≤ π) (ht : R*cos θ ≤ radius p.1/2) :
    volume.real (closedBall p.2 R ∩ {x | power q x ≤ power p x}) ≤
      R^2 * (θ-sin θ*cos θ) := by
  let l := ‖q.2-p.2‖
  have hl : 0 < l := sep_proj hp hq hd
  let w := xy (l,0)
  have hw : ‖w‖ = l := by simp [w,xy,EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sqrt_sq_eq_abs,abs_of_pos hl]
  let T := (ℝ ∙ ((q.2-p.2)-w))ᗮ.reflection
  have he : T (q.2-p.2) = w := Submodule.reflection_sub hw.symm
  let f := fun x => T (x-p.2)
  have hf : MeasurePreserving f volume volume :=
    T.measurePreserving.comp (measurePreserving_sub_right volume p.2)
  have hi (x : Plane) : ⟪x-p.2,q.2-p.2⟫ = l * f x 0 := by
    rw [← T.inner_map_map,he]
    simp [w,xy,f,PiLp.inner_apply,Fin.sum_univ_two,mul_comm]
  have h₁ := bisector hp.1 hp.2 hq.1 hq.2 (norm_nonneg (q.2-p.2)) (by rw [norm_sub_rev]; exact hd)
  have hsub : closedBall p.2 R ∩ {x | power q x ≤ power p x} ⊆ f ⁻¹' cap R (R*cos θ) := by
    rintro x ⟨hx,h⟩
    refine ⟨?_,?_⟩
    · rw [mem_closedBall,dist_zero_right,show f x = T (x-p.2) from rfl,T.norm_map,← dist_eq_norm]
      exact hx
    · have hg := sub_nonpos.mpr (show power q x ≤ power p x from h)
      rw [power_gap,hi] at hg
      change R*cos θ ≤ f x 0
      apply le_of_mul_le_mul_left _ hl
      unfold l at *
      linarith only [hg,h₁,mul_le_mul_of_nonneg_left ht hl.le]
  have hm := (cap_compact R (R*cos θ)).measurableSet.nullMeasurableSet (μ := volume)
  exact (measureReal_mono hsub (by rw [hf.measure_preimage hm]; exact (cap_compact _ _).measure_lt_top.ne)).trans
    ((hf.measureReal_preimage hm).le.trans (cap_cost hr ha hb))
end Oler.Diagram
