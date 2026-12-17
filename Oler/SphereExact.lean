module

public import Oler.PowerPieces
public import Oler.CapMass
public import Oler.PlaneMeasure
public import Oler.SphereArea

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open scoped ENNReal
open Rays
local instance : IsProbabilityMeasure angular := angular_prob

theorem cap_in_ball {x : Space} (hx : x ∈ unit) {r : ℝ} (hr : 0 < r) :
    polarCap x (1-r^2/2) ⊆ closedBall x r := by
  have hn : ‖x‖ = 1 := by simpa [unit,mem_sphere] using hx
  rintro y ⟨hy,hh⟩
  rw [mem_closedBall,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) hr.le,norm_sub_sq_real,hy,hn]
  rw [hn] at hh
  linarith

/-- Sharp upper bound using a Besicovitch covering by small spherical caps. -/
theorem sphere_upper {U : Set Space} (hs : U ⊆ unit) :
    μH[2] U ≤ ((16:ℝ≥0∞) • angular) U := by
  let μ : Measure Space := (16:ℝ≥0∞) • angular
  have hμ (x : Space) (hx : x ∈ unit) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
      ediam (closedBall x r) ^ (2:ℝ) ≤ μ (closedBall x r) := by
    have hn : ‖x‖ = 1 := by simpa [unit,mem_sphere] using hx
    have hc := cap_mass (d := x) (c := 1-r^2/2) (by linarith) (by nlinarith) (by nlinarith)
    rw [ENNReal.rpow_two]
    apply (pow_le_pow_left₀ zero_le ediam_closedBall_le 2).trans
    refine le_trans ?_ (measure_mono (μ := μ) (cap_in_ball hx hr))
    have hf : μ (polarCap x (1-r^2/2)) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) (measure_ne_top angular _)
    apply le_of_eq
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) hf).mp
    unfold μ
    rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hr.le,ENNReal.toReal_ofNat,ENNReal.toReal_ofNat]
    change (2*r)^2 = 16 * angular.real (polarCap x (1-r^2/2))
    rw [hc]
    ring
  change μH[2] U ≤ μ U
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let d (a : ℝ) := if 0 < a then min a 1 else 1
  have hd (a) : 0 < d a := by unfold d; split <;> positivity
  have hf (a : ℝ) (x : Space) (_ : x ∈ U) (δ : ℝ) (hδ : 0 < δ) :
      (Ioo 0 (d a) ∩ Ioo 0 δ).Nonempty := by
    obtain ⟨u,hu,hu'⟩ := exists_between (lt_min (hd a) hδ)
    exact ⟨u,⟨hu,(lt_min_iff.mp hu').1⟩,hu,(lt_min_iff.mp hu').2⟩
  have : μ.OuterRegular := Measure.OuterRegular.smul angular (by norm_num)
  choose S r hcnt hsub hr hcover hcost using fun a =>
    Besicovitch.exists_closedBall_covering_tsum_measure_le μ
      (ENNReal.coe_ne_zero.mpr hε.ne') (fun _ => Ioo 0 (d a)) U (hf a)
  have hcount (a : ℝ) : Countable ↥(S a) := (hcnt a).to_subtype
  let B (a : ℝ) (x : ↥(S a)) := closedBall (x:Space) (r a x)
  have ht : Tendsto (fun a : ℝ => 2 * ENNReal.ofReal a) (𝓝[>] 0) (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal (show Tendsto (fun a : ℝ => 2*a)
      (𝓝[>] 0) (𝓝 (2*0)) from (continuous_const.mul continuous_id).continuousWithinAt))
  have h₁ : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x, ediam (B a x) ≤ 2 * ENNReal.ofReal a := by
    filter_upwards [self_mem_nhdsWithin] with a ha x
    apply ediam_closedBall_le.trans
    have h := (hr a x x.property).2
    rw [show d a = min a 1 from ite_eq_left ha] at h
    have ht' := (lt_min_iff.mp h).1
    gcongr
  have h₂ : ∀ᶠ a in 𝓝[>] (0:ℝ), U ⊆ ⋃ x, B a x :=
    Eventually.of_forall fun a => by rw [iUnion_subtype]; exact hcover a
  apply (Measure.hausdorffMeasure_le_liminf_tsum 2 U _ ht B h₁ h₂).trans
  refine liminf_le_of_le (h := ?_)
  intro b hb
  obtain ⟨a,ha⟩ := hb.exists
  exact ha.trans ((tsum_le_tsum (fun x : ↥(S a) =>
    hμ x (hs (hsub a x.property)) (hr a x x.property).1 
      ((hr a x x.property).2.le.trans (by unfold d; split; exact min_le_right ..; exact le_rfl)))).trans (hcost a))


theorem sphere_exact {U : Set Space} (hs : U ⊆ unit) :
    (μH[2] : Measure Space).real U = 16 * angular.real U := by
  have hf := ne_top_of_le_ne_top unit_finite (measure_mono hs)
  refine le_antisymm ?_ (solid_area hf)
  have h := ENNReal.toReal_mono (show ((16:ℝ≥0∞) • angular) U ≠ ⊤ from
    ENNReal.mul_ne_top (by norm_num) (measure_ne_top angular _)) (sphere_upper hs)
  rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofNat] at h
  exact h

end Oler.Power
