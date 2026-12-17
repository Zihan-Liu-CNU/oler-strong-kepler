module

public import Oler.Boundary

/-! Explicit ball kernels for signed boundary averaging, Section 6.
The geometric patch and rim estimates are inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open MeasureTheory Real Set

def patch (t L : ℝ) (y : Space) := {x : Space | dist y (t • x) ≤ L}
def nearby (t L : ℝ) (x : Space) := Metric.closedBall (t • x) L
def patchArea (μ : Measure Space) (t L : ℝ) (y : Space) := μ.real (patch t L y)
def ballKernel (μ : Measure Space) (t L : ℝ) (x y : Space) : ℝ :=
  (patch t L y).indicator (fun _ => (patchArea μ t L y)⁻¹) x

theorem patch_measurable (t L : ℝ) (y : Space) : MeasurableSet (patch t L y) :=
  by
    have hc : Continuous (fun x : Space => dist y (t • x)) := by fun_prop
    exact (isClosed_le hc (continuous_const (y := L))).measurableSet

theorem normalize_ball {μ : Measure Space} {t L : ℝ} {y : Space}
    (h : 0 < patchArea μ t L y) :
    (∫ x, ballKernel μ t L x y ∂μ) = 1 := by
  unfold ballKernel
  rw [integral_indicator_const _ (patch_measurable t L y),smul_eq_mul]
  exact mul_inv_cancel₀ h.ne'

theorem ball_eval (μ : Measure Space) (t L : ℝ) (x y : Space) :
    ballKernel μ t L x y =
      (nearby t L x).indicator (fun z => (patchArea μ t L z)⁻¹) y := by
  by_cases h : y ∈ nearby t L x
  · have hh : x ∈ patch t L y := h
    simp only [ballKernel,indicator_of_mem hh,indicator_of_mem h]
  · have hh : x ∉ patch t L y := h
    simp only [ballKernel,indicator_of_notMem hh,indicator_of_notMem h]

/-- The error in approximating a positive component by its mass divided
by the nominal patch area. The two signs are combined only afterwards. -/
theorem sample_bounds {μ σ : Measure Space} [IsFiniteMeasure σ] {t L k d : ℝ}
    {x : Space} (hi : Integrable (ballKernel μ t L x) σ)
    (h : ∀ᵐ y ∂σ, y ∈ nearby t L x → |(patchArea μ t L y)⁻¹ - k| ≤ d) :
    σ.real (nearby t L x) * (k-d) ≤ sample (ballKernel μ t L) σ x ∧
    sample (ballKernel μ t L) σ x ≤ σ.real (nearby t L x) * (k+d) := by
  have hm : MeasurableSet (nearby t L x) := measurableSet_closedBall
  have hlo := (integrable_const (μ := σ) (k-d)).indicator hm
  have hhi := (integrable_const (μ := σ) (k+d)).indicator hm
  have hb : ∀ᵐ y ∂σ, (nearby t L x).indicator (fun _ => k-d) y ≤ ballKernel μ t L x y ∧
      ballKernel μ t L x y ≤ (nearby t L x).indicator (fun _ => k+d) y := by
    refine h.mono fun y hy => ?_
    rw [ball_eval]
    by_cases hy' : y ∈ nearby t L x
    · obtain ⟨h₁,h₂⟩ := abs_le.mp (hy hy')
      simp only [indicator_of_mem hy']
      constructor <;> linarith
    · simp only [indicator_of_notMem hy', le_refl, and_self]
  have hl := integral_mono_ae hlo hi (hb.mono fun _ h => h.1)
  have hu := integral_mono_ae hi hhi (hb.mono fun _ h => h.2)
  rw [integral_indicator_const _ hm, smul_eq_mul] at hl hu
  exact ⟨hl,hu⟩

def area₀ (t L : ℝ) := π * L^2 / t^2
def rate (L e : ℝ) := 1/L + e
def allowance (C t L e : ℝ) := (C^3+10*C) * t^2 * rate L e

theorem reciprocal {A a C r : ℝ} (hA : 0 < A) (ha : 0 < a) (hc : 0 ≤ C)
    (hr : 0 ≤ r) (hl : A ≤ C*a) (he : |a-A| ≤ C*A*r) :
    |a⁻¹ - A⁻¹| ≤ C^2 * A⁻¹ * r := by
  have hh : |a-A| ≤ C^2 * a * r := he.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hc hr)])
  rw [← one_div,← one_div,div_sub_div _ _ ha.ne' hA.ne',one_mul,mul_one,
    abs_div,abs_of_pos (mul_pos ha hA),abs_sub_comm,div_le_iff₀ (mul_pos ha hA)]
  refine hh.trans_eq ?_
  field_simp

/-- Variation enters only the error term. Bad patches cost at most
ten times the deviation since e > 1/10 there. -/
theorem compare_ball {t L C e P N p n : ℝ}
    (ht : 0 < t) (hl : 0 < L) (hc : 0 ≤ C) (he : 0 ≤ e)
    (hn : 0 ≤ N) (hv : P+N ≤ C*(π*L^2))
    (hp' : p ≤ P * ((area₀ t L)⁻¹ + C^2*(area₀ t L)⁻¹*rate L e))
    (hn' : N * ((area₀ t L)⁻¹ - C^2*(area₀ t L)⁻¹*rate L e) ≤ n)
    (hw : e ≤ 1/10 → ∃ w : Window, w.area ≤ π*L^2 ∧
      P-N-w.charge+w.error ≤ C*(π*L^2)*rate L e) :
    LocalEstimate t (p-n) (allowance C t L e) := by
  let k := (area₀ t L)⁻¹
  have hk : 0 < k := by unfold k area₀; positivity
  have hr : 0 ≤ rate L e := by unfold rate; positivity
  have hA : k * (π * L^2) = t^2 := by unfold k area₀; field_simp
  have hv' : k*(P+N) ≤ C*t^2 := by
    rw [← hA]
    linarith only [mul_le_mul_of_nonneg_left hv hk.le]
  have ha : p-n-k*(P-N) ≤ C^3*t^2*rate L e := by
    change p ≤ P * (k + C^2*k*rate L e) at hp'
    change N * (k - C^2*k*rate L e) ≤ n at hn'
    linarith only [hp',hn',mul_le_mul_of_nonneg_left hv'
      (show 0 ≤ C^2*rate L e by positivity)]
  unfold allowance
  by_cases h : e ≤ 1/10
  · obtain ⟨w,harea,hwin⟩ := hw h
    right
    refine ⟨w,k,hk.le,(mul_le_mul_of_nonneg_left harea hk.le).trans_eq hA,?_⟩
    have hx := mul_le_mul_of_nonneg_left hwin hk.le
    rw [show k*(C*(π*L^2)*rate L e) = C*t^2*rate L e by rw [← hA]; ring] at hx
    linarith only [ha,hx,show 0 ≤ C*t^2*rate L e by positivity]
  · left
    have hr' : 1 ≤ 10*rate L e := by unfold rate; linarith [one_div_pos.mpr hl]
    linarith only [ha,hv',mul_nonneg hk.le hn,
      mul_le_mul_of_nonneg_left hr' (show 0 ≤ C*t^2 by positivity)]

theorem kernel_measurable (μ : Measure Space) [IsFiniteMeasure μ] (t L : ℝ) :
    Measurable (Function.uncurry (ballKernel μ t L)) := by
  let B := {z : Space × Space | dist z.2 (t • z.1) ≤ L}
  have hm : MeasurableSet B := by
    have hc : Continuous (fun z : Space × Space => dist z.2 (t • z.1)) := by fun_prop
    exact (isClosed_le hc (continuous_const (y := L))).measurableSet
  have h : Measurable (patchArea μ t L) :=
    (measurable_measure_prodMk_right (μ := μ) hm).ennreal_toReal
  have hh : Function.uncurry (ballKernel μ t L) =
      B.indicator (fun z => (patchArea μ t L z.2)⁻¹) := by
    funext z
    by_cases hz : z ∈ B
    · have hy : z.1 ∈ patch t L z.2 := hz
      simp only [Function.uncurry, ballKernel, indicator_of_mem hz, indicator_of_mem hy]
    · have hy : z.1 ∉ patch t L z.2 := hz
      simp only [Function.uncurry, ballKernel, indicator_of_notMem hz, indicator_of_notMem hy]
  rw [hh]
  exact (h.comp measurable_snd).inv.indicator hm

theorem kernel_integrable {μ σ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {t L : ℝ} (h : ∀ᵐ y ∂σ, 0 < patchArea μ t L y) :
    Integrable (Function.uncurry (ballKernel μ t L)) (μ.prod σ) := by
  apply (integrable_prod_iff' (kernel_measurable μ t L).aestronglyMeasurable).mpr
  constructor
  · exact h.mono fun y _ =>
      (integrable_const (μ := μ) (patchArea μ t L y)⁻¹).indicator (patch_measurable t L y)
  · apply (integrable_const (μ := σ) (1:ℝ)).congr
    refine h.mono fun y hy => ?_
    change 1 = ∫ x, ‖ballKernel μ t L x y‖ ∂μ
    rw [← normalize_ball hy]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    have hh : 0 ≤ ballKernel μ t L x y :=
      indicator_nonneg (fun _ _ => inv_nonneg.mpr hy.le) _
    simp only [Real.norm_eq_abs, abs_of_nonneg hh]

def scaleFactor (C : ℝ) := (C^3 + 10*C)*C

theorem integrated_allowance {μ : Measure Space} [IsFiniteMeasure μ] {e : Space → ℝ}
    {C t L : ℝ} (ht : 0 < t) (hl : 0 < L) (hc : 0 ≤ C)
    (hi : Integrable e μ) (hs : μ.real univ ≤ C)
    (he : (∫ x, e x ∂μ) ≤ C*L^2/t) :
    Integrable (fun x => allowance C t L (e x)) μ ∧
    (∫ x, allowance C t L (e x) ∂μ) ≤ scaleFactor C * scaleCost t L := by
  have h1 := integrable_const (μ := μ) (1/L)
  unfold allowance rate
  refine ⟨(h1.add hi).const_mul _,?_⟩
  rw [integral_const_mul, integral_add h1 hi, integral_const, smul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1/L)) he)
      (by positivity)) (le_of_eq ?_)
  unfold scaleFactor scaleCost
  field_simp
end Oler
