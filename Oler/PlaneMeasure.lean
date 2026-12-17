module

public import Oler.Deviation
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! Sharp normalization of the Euclidean plane. The reverse bound
uses small Besicovitch covers with arbitrarily small excess cost. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler
open MeasureTheory Real Set Metric Filter Topology

theorem plane_equal : (μH[2] : Measure Plane) = ENNReal.ofReal (4/π) • volume := by
  apply le_antisymm _ Transverse.plane_measure
  let μ : Measure Plane := ENNReal.ofReal (4/π) • volume
  have hμ (x : Plane) {r : ℝ} (hr : 0 < r) :
      ediam (closedBall x r) ^ (2:ℝ) ≤ μ (closedBall x r) := by
    have hd := Slicing.closed_disk x (r^2)
    rw [Real.sqrt_sq hr.le,max_eq_left (sq_nonneg _)] at hd
    rw [ENNReal.rpow_two]
    apply (pow_le_pow_left₀ zero_le ediam_closedBall_le 2).trans
    have hf : μ (closedBall x r) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      measure_closedBall_lt_top.ne
    apply le_of_eq
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) hf).mp
    unfold μ
    rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofNat]
    change (2*r)^2 = 4/π * volume.real (closedBall x r)
    rw [hd]
    field_simp
    ring
  intro U
  change μH[2] U ≤ μ U
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let d (a : ℝ) := if 0 < a then a else 1
  have hd (a) : 0 < d a := by unfold d; split <;> positivity
  have hf (a : ℝ) (x : Plane) (_ : x ∈ U) (δ : ℝ) (hδ : 0 < δ) :
      (Ioo 0 (d a) ∩ Ioo 0 δ).Nonempty := by
    obtain ⟨u,hu,hu'⟩ := exists_between (lt_min (hd a) hδ)
    exact ⟨u,⟨hu,(lt_min_iff.mp hu').1⟩,hu,(lt_min_iff.mp hu').2⟩
  have : μ.OuterRegular := Measure.OuterRegular.smul volume ENNReal.ofReal_ne_top
  choose S r hcnt _ hr hcover hcost using fun a =>
    Besicovitch.exists_closedBall_covering_tsum_measure_le μ
      (ENNReal.coe_ne_zero.mpr hε.ne') (fun _ => Ioo 0 (d a)) U (hf a)
  have hcount (a : ℝ) : Countable ↥(S a) := (hcnt a).to_subtype
  let B (a : ℝ) (x : ↥(S a)) := closedBall (x:Plane) (r a x)
  have ht : Tendsto (fun a : ℝ => 2 * ENNReal.ofReal a) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal (show Tendsto (fun a : ℝ => 2*a)
      (𝓝[>] 0) (𝓝 (2*0)) from (continuous_const.mul continuous_id).continuousWithinAt))
  have h₁ : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x, ediam (B a x) ≤ 2 * ENNReal.ofReal a := by
    filter_upwards [self_mem_nhdsWithin] with a ha x
    apply ediam_closedBall_le.trans
    have h := (hr a x x.property).2
    rw [show d a = a from ite_eq_left ha] at h
    gcongr
  have h₂ : ∀ᶠ a in 𝓝[>] (0:ℝ), U ⊆ ⋃ x, B a x :=
    Eventually.of_forall fun a => by rw [iUnion_subtype]; exact hcover a
  apply (Measure.hausdorffMeasure_le_liminf_tsum 2 U _ ht B h₁ h₂).trans
  refine liminf_le_of_le (h := ?_)
  intro b hb
  obtain ⟨a,ha⟩ := hb.exists
  exact ha.trans ((tsum_le_tsum (fun x : ↥(S a) =>
    hμ x (hr a x x.property).1)).trans (hcost a))

theorem plane_disk (v : Plane) {a : ℝ} (ha : 0 ≤ a) :
    (μH[2] : Measure Plane).real (closedBall v a) = 4*a^2 := by
  have hd := Slicing.closed_disk v (a^2)
  rw [Real.sqrt_sq ha,max_eq_left (sq_nonneg _)] at hd
  rw [plane_equal,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity),hd]
  field_simp

end Oler
