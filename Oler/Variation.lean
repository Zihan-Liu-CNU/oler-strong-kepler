module

public import Oler.PatchUpper
public import Oler.CutSupport

/-! Lemma 6.2, uniform variation growth. Average the mass in small
balls over the surface instead of choosing a discrete covering. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler
open MeasureTheory Real Set Metric

theorem patch_double_count (μ σ : Measure Space) [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    {t L B A C : ℝ} (hb : B ≤ L) (x : Space)
    (ha : ∀ᵐ y ∂σ, A ≤ patchArea μ t B y)
    (hc : ∀ z, σ.real (nearby t B z) ≤ C) :
    σ.real (nearby t L x) * A ≤ patchArea μ t (2*L) (t • x) * C := by
  let ν := σ.restrict (nearby t L x)
  let U := patch t (2*L) (t • x)
  let f (z y : Space) := (patch t B y).indicator (fun _ => (1:ℝ)) z
  let D := {p : Space × Space | dist p.2 (t • p.1) ≤ B}
  have hm : MeasurableSet D := (isClosed_le
    (show Continuous (fun p : Space × Space => dist p.2 (t • p.1)) by fun_prop)
    continuous_const).measurableSet
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    have he : Function.uncurry f = D.indicator (fun _ => (1:ℝ)) := by
      funext p
      by_cases h : p ∈ D
      · have h' : p.1 ∈ patch t B p.2 := h
        simp only [Function.uncurry,f,indicator_of_mem h,indicator_of_mem h']
      · have h' : p.1 ∉ patch t B p.2 := h
        simp only [Function.uncurry,f,indicator_of_notMem h,indicator_of_notMem h']
    rw [he]
    exact (integrable_const _).indicator hm
  have hu : MeasurableSet U := patch_measurable _ _ _
  calc
    _ = ∫ _y, A ∂ν := by
      rw [integral_const,smul_eq_mul,show ν = σ.restrict (nearby t L x) from rfl,
        measureReal_restrict_apply MeasurableSet.univ,univ_inter]
    _ ≤ ∫ y, ∫ z, f z y ∂μ ∂ν := by
      apply integral_mono_ae (integrable_const A) hi.integral_prod_right
      filter_upwards [ae_restrict_of_ae ha] with y hy
      simpa only [patchArea,Function.uncurry,f,integral_indicator_const _ (patch_measurable _ _ _),
        smul_eq_mul,mul_one] using hy
    _ = ∫ z, ∫ y, f z y ∂ν ∂μ := (integral_integral_swap hi).symm
    _ ≤ ∫ z, U.indicator (fun _ => C) z ∂μ := by
      apply integral_mono hi.integral_prod_left ((integrable_const _).indicator hu)
      intro z
      have he : (fun y => f z y) = (nearby t B z).indicator (fun _ => (1:ℝ)) := by
        funext y
        by_cases h : y ∈ nearby t B z
        · have h' : z ∈ patch t B y := h
          simp only [f,indicator_of_mem h,indicator_of_mem h']
        · have h' : z ∉ patch t B y := h
          simp only [f,indicator_of_notMem h,indicator_of_notMem h']
      change (∫ y, f z y ∂σ.restrict (nearby t L x)) ≤ _
      have hmz : MeasurableSet (nearby t B z) := measurableSet_closedBall
      rw [he,integral_indicator_const _ hmz,smul_eq_mul,mul_one,
        measureReal_restrict_apply hmz]
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz]
        exact (measureReal_mono inter_subset_left).trans (hc z)
      · have hh : nearby t B z ∩ nearby t L x = ∅ := by
          apply eq_empty_of_forall_notMem
          rintro y ⟨hy,hy'⟩
          apply hz
          have h₁ : dist y (t • z) ≤ B := hy
          have h₂ : dist y (t • x) ≤ L := hy'
          exact (dist_triangle_left _ _ y).trans (by linarith)
        rw [indicator_of_notMem hz,hh,measureReal_empty]
    _ = _ := by rw [integral_indicator_const _ hu,smul_eq_mul]; rfl

def growth (r s C : ℝ) := 4 * surfaceBudget 1 * C * patchCoeff r s / π^2

theorem quadratic_growth {K : Set Space} {t L B C r s : ℝ} (hk : Body K)
    (hr : 0 < r) (hrs : r < s) (h : Roundness r s K)
    (hb : 1 ≤ B) (hbl : B ≤ L) (hl : L ≤ t) (hc : 0 ≤ C)
    (σ : Measure Space) [IsFiniteMeasure σ]
    (hn : ∀ᵐ y ∂σ, ∃ z ∈ frontier K, dist y (t • z) ≤ B/2)
    (hv : ∀ z, σ.real (nearby t B z) ≤ C) (x : Space) :
    σ.real (nearby t L x) ≤ growth r s C * (π*L^2) := by
  have hp : 0 < B := by linarith
  have hp' := hp.trans_le hbl
  have ht := hp'.trans_le hl
  have hs := hr.trans hrs
  have := (area_of_body hk hs h.choose_spec.2).1
  have hd : 0 < patchCoeff r s := by unfold patchCoeff; positivity
  have ha : ∀ᵐ y ∂σ, area₀ t B / patchCoeff r s ≤ patchArea (surfaceMeasure K) t B y := by
    filter_upwards [hn] with y hy
    obtain ⟨z,hz,hy⟩ := hy
    rw [div_le_iff₀ hd,mul_comm]
    exact patch_lower hk hr hrs h ht hp (hbl.trans hl) hz hy
  have he := (patch_double_count (surfaceMeasure K) σ hbl x ha hv).trans
    (mul_le_mul_of_nonneg_right (patch_upper hk ht (by positivity) _) hc)
  have h₀ : 0 < area₀ t 1 / patchCoeff r s := by unfold area₀; positivity
  apply le_of_mul_le_mul_right _ h₀
  calc
    _ ≤ σ.real (nearby t L x) * (area₀ t B / patchCoeff r s) := by
      have h₁ : 0 ≤ σ.real (nearby t L x) := measureReal_nonneg
      unfold area₀
      gcongr
    _ ≤ _ := he
    _ = _ := by unfold area₀ growth surfaceBudget; field_simp; norm_num

end Oler
