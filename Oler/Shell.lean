module

public import Oler.Gauge

/-! Shell comparison for the boundary measure by a diameter estimate.
The radial coordinate is the gauge. No smooth boundary is needed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler

open MeasureTheory Real Set Metric

theorem on_frontier (K : Set Space) : ∀ᵐ x ∂surfaceMeasure K, x ∈ frontier K := by
  have h : ∀ᵐ x ∂(μH[2] : Measure Space).restrict (frontier K), x ∈ frontier K :=
    ae_restrict_mem isClosed_frontier.measurableSet
  rw [ae_iff] at h ⊢
  rw [surfaceMeasure,smul_apply,smul_eq_mul,h,mul_zero]

def interval : Measure ℝ := volume.restrict (Icc 1 2)
instance interval_finite : IsFiniteMeasure interval := by
  constructor
  rw [interval,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact isCompact_Icc.measure_lt_top

theorem interval_one : interval.real univ = 1 := by
  rw [interval,measureReal_restrict_apply MeasurableSet.univ,univ_inter,Real.volume_real_Icc]
  norm_num

def shellCoeff (r s : ℝ) := 1 + surfaceBudget 1 * (1+s/r)^2 * (2/r)

theorem shellCoeff_pos {r : ℝ} (hr : 0 < r) (s : ℝ) : 0 < shellCoeff r s := by
  have := surfaceBudget_nonneg 1
  unfold shellCoeff
  positivity

namespace Round
variable {K : Set Space} {r s : ℝ} (k : Round K r s)

include k in
theorem finite : IsFiniteMeasure (surfaceMeasure K) := (area_of_body k.body (k.pos.trans k.lt) k.outer).1

def polar (p : Space × ℝ) := p.2 • (p.1 - k.center)
def shell := ((surfaceMeasure K).prod interval).map k.polar

theorem polar_cont : Continuous k.polar := by unfold polar; fun_prop
theorem polar_ae : ∀ᵐ p ∂(surfaceMeasure K).prod interval, p ∈ frontier K ×ˢ Icc (1:ℝ) 2 :=
  (Measure.quasiMeasurePreserving_fst.ae (on_frontier K)).and
    (Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ a ∂interval, a ∈ Icc (1:ℝ) 2 from
      ae_restrict_mem measurableSet_Icc))

theorem polar_near {p q : Space × ℝ} (hp : p ∈ frontier K ×ˢ Icc (1:ℝ) 2)
    (hq : q ∈ frontier K ×ˢ Icc (1:ℝ) 2) {D : ℝ} (hd : dist (k.polar q) (k.polar p) ≤ D) :
    q ∈ closedBall p.1 ((1+s/r)*D) ×ˢ Icc (p.2-D/r) (p.2+D/r) := by
  have hr := k.pos
  have hs := hr.trans k.lt
  have h₁ : 0 ≤ p.2 := by linarith [hp.2.1]
  have h₂ : 0 ≤ q.2 := by linarith [hq.2.1]
  have hh := (k.lip _ _).trans (div_le_div_of_nonneg_right hd hr.le)
  rw [polar,polar,k.scale h₁,k.scale h₂,k.one hp.1,k.one hq.1,mul_one,mul_one] at hh
  have hg := abs_le.mp hh
  refine ⟨?_,by constructor <;> linarith⟩
  rw [mem_closedBall,dist_eq_norm]
  have he : q.2 • (q.1-p.1) = (k.polar q - k.polar p) - (q.2-p.2) • (p.1-k.center) := by
    unfold polar
    module
  calc
    _ ≤ ‖q.2 • (q.1-p.1)‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h₂]
      exact le_mul_of_one_le_left (norm_nonneg _) hq.2.1
    _ ≤ _ := by
      rw [he]
      apply (norm_sub_le _ _).trans
      rw [← dist_eq_norm,norm_smul,Real.norm_eq_abs]
      apply (add_le_add hd (mul_le_mul hh (k.bounded hp.1) (norm_nonneg _)
        (div_nonneg (dist_nonneg.trans hd) hr.le))).trans_eq
      ring

theorem shell_diam {U : Set Space} (hn : ediam U ≠ ⊤) :
    k.shell.real U ≤ shellCoeff r s * (diam U)^3 := by
  let := k.finite
  have hr := k.pos
  have hs := hr.trans k.lt
  let W := k.polar ⁻¹' closure U
  let V := W ∩ (frontier K ×ˢ Icc (1:ℝ) 2)
  let μ := (surfaceMeasure K).prod interval
  have : IsFiniteMeasure k.shell := by unfold shell; infer_instance
  have h₀ : k.shell.real U ≤ μ.real V := by
    have h : k.shell.real U ≤ k.shell.real (closure U) := measureReal_mono subset_closure
    apply h.trans_eq
    rw [measureReal_def,shell,Measure.map_apply k.polar_cont.measurable isClosed_closure.measurableSet]
    apply measureReal_congr (μ := μ)
    filter_upwards [polar_ae (K := K)] with p hp
    exact ⟨fun h' => ⟨h',hp⟩,fun h' => h'.1⟩
  apply h₀.trans
  have hd : 0 ≤ diam U := diam_nonneg
  have hc := shellCoeff_pos hr s
  rcases V.eq_empty_or_nonempty with he|⟨p,hp⟩
  · rw [he,measureReal_empty]; positivity
  let d := (1+s/r)*diam U
  let I := Icc (p.2-diam U/r) (p.2+diam U/r)
  have hsub : V ⊆ closedBall p.1 d ×ˢ I := by
    intro q hq
    exact k.polar_near hp.2 hq.2 ((dist_le_diam_of_mem'
      (by rwa [ediam_closure] : ediam (closure U) ≠ ⊤) hq.1 hp.1).trans (diam_closure U).le)
  apply (measureReal_mono (μ := μ) hsub).trans
  unfold μ
  rw [measureReal_prod_prod]
  have hi : interval.real I ≤ 2*diam U/r := by
    rw [interval,measureReal_restrict_apply measurableSet_Icc]
    have h := measureReal_mono (μ := volume) (s₁ := I ∩ Icc 1 2) inter_subset_left
      (show volume I ≠ ⊤ from isCompact_Icc.measure_lt_top.ne)
    apply h.trans
    rw [Real.volume_real_Icc]
    apply max_le
    · exact le_of_eq (by ring)
    · positivity
  rcases hd.eq_or_lt with hz|hz
  · rw [← hz] at hi ⊢
    simp only [mul_zero,zero_div] at hi
    rw [le_antisymm hi measureReal_nonneg,mul_zero,zero_pow (by decide),mul_zero]
  have hd' : 0 < d := by unfold d; positivity
  have hb := patch_upper k.body (by norm_num : (0:ℝ) < 1) hd' p.1
  rw [patchArea,patch_ball (by norm_num),inv_one,one_smul,div_one] at hb
  apply (mul_le_mul hb hi measureReal_nonneg (surfaceBudget_nonneg _)).trans
  unfold d shellCoeff surfaceBudget
  rw [show π/4 * (((1 + s / r) * diam U) ^ 2 * (μH[2] : Measure Space).real Rays.unit) * (2 * diam U / r) = (π/4 * (1^2 * (μH[2] : Measure Space).real Rays.unit) * (1+s/r)^2 * (2/r)) * diam U^3 by ring]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)


theorem shell_compare : k.shell ≤ ENNReal.ofReal (shellCoeff r s) • (μH[3] : Measure Space) := by
  have hc := shellCoeff_pos k.pos s
  have := k.finite
  have : IsFiniteMeasure k.shell := by unfold shell; infer_instance
  have h : ENNReal.ofReal (shellCoeff r s)⁻¹ • k.shell ≤ μH[3] := by
    apply Measure.le_hausdorffMeasure 3 _ 1 (by norm_num)
    intro U hu
    have hn := ne_top_of_le_ne_top ENNReal.one_ne_top hu
    rw [smul_apply,smul_eq_mul,ENNReal.rpow_ofNat,
      ← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.pow_ne_top hn),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_pow,inv_mul_le_iff₀ hc]
    exact k.shell_diam hn
  intro U
  have he := mul_le_mul_right (h U) (ENNReal.ofReal (shellCoeff r s))
  rw [smul_apply,smul_eq_mul,← mul_assoc,← ENNReal.ofReal_mul hc.le,
    mul_inv_cancel₀ hc.ne',ENNReal.ofReal_one,one_mul] at he
  exact he

end Round
end Oler
