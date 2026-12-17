module

public import Oler.RadialMass

/-! First hit inequality (5.3) by increments in the radius. No surface charts, regularity of seams or measurable choice of hit times are needed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric Edge Slicing

open Local Filter Topology
local instance : IsProbabilityMeasure angular := angular_prob

theorem increment {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ u) :
    g b - g a ≤ b-a := by
  have he := intervalIntegral.integral_mono_on (μ := volume) hab (gp_cont.intervalIntegrable a b)
    ((show Continuous (fun _ : ℝ => (1:ℝ)) from continuous_const).intervalIntegrable _ _)
    (by
      intro v hv
      have h₁ := ha.trans hv.1
      have h₂ := hv.2.trans hb
      have h₃ : rho*v ≤ 2*u :=
        mul_le_mul (by linarith [rho_bounds.2]) h₂ h₁ (by norm_num)
      have h₄ := mul_le_mul h₂ (add_le_add h₃ (le_refl (21106/100000:ℝ)))
        (add_nonneg (mul_nonneg (by linarith [rho_bounds.1]) h₁) (by norm_num))
        (by unfold u; norm_num)
      unfold gp
      unfold u at h₄
      linarith only [h₄])
  rw [gp_int,intervalIntegral.integral_const,smul_eq_mul,mul_one] at he
  exact he

def remaining (Y : Finset Space) (h : Space) (ε b : ℝ) :=
  4*π*((g b - ε)*angular.real (blocked Y h b) - ∫ v in (0:ℝ)..b, charge angular (blocked Y h) v)

variable {Y : Finset Space} [IsFiniteMeasure (surface Y)] {h : Space}

theorem advance {ε a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ u) (he : b-a ≤ ε)
    (prev : remaining Y h ε a ≤ fund Y h (blocked Y h a)) :
    remaining Y h ε b ≤ fund Y h (blocked Y h b) := by
  let A := blocked Y h a
  let B := blocked Y h b
  have hm := blocked_mono Y h
  have hA : MeasurableSet A := (blocked_compact Y h _).measurableSet
  have hB : MeasurableSet B := (blocked_compact Y h _).measurableSet
  have hs : A ⊆ B := hm hab
  have heq := fund_add (Y := Y) (h := h) hA (hB.diff hA) Set.disjoint_sdiff_right
  rw [union_sdiff_cancel hs] at heq
  have hf := fund_hit ha hab (hb.trans_lt (by unfold u; norm_num))
    (hB.diff hA) (show B \ A ⊆ blocked Y h b \ blocked Y h a from Set.Subset.rfl)
  rw [measureReal_sdiff hs hA] at hf
  have hi := intervalIntegral.integral_mono_on hab
    ((gp_cont.intervalIntegrable a b).const_mul (angular.real A))
    (charge_int (μ := angular) hm a b)
    (fun _ hv => mul_le_mul_of_nonneg_right (measureReal_mono (hm hv.1))
      (speed (ha.trans hv.1)))
  rw [intervalIntegral.integral_const_mul,gp_int] at hi
  have ht := mul_le_mul_of_nonneg_right ((increment ha hab hb).trans he)
    (sub_nonneg.mpr (measureReal_mono (μ := angular) hs))
  unfold remaining at prev ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (charge_int hm 0 a) (charge_int hm a b)]
  simp only [A,B] at heq hf hi ht
  linarith only [prev,heq,hf,mul_le_mul_of_nonneg_left hi pi_pos.le,
    mul_le_mul_of_nonneg_left ht pi_pos.le]

theorem mesh_bound {ε : ℝ} (he : 0 < ε) (n : ℕ) {b : ℝ}
    (hb : b ∈ Icc 0 u) (hn : b ≤ n*ε) :
    remaining Y h ε b ≤ fund Y h (blocked Y h b) := by
  induction n generalizing b with
  | zero =>
    have h₀ : b = 0 := by simp at hn; exact le_antisymm hn hb.1
    rw [h₀]
    apply le_trans _ (fund_nonneg _ _ _)
    simp only [remaining,intervalIntegral.integral_same,sub_zero,show g 0 = 0 by norm_num [g],
      zero_sub,neg_mul,mul_neg,neg_nonpos]
    positivity
  | succ n ih =>
    let a := max 0 (b-ε)
    have hab : a ≤ b := max_le hb.1 (by linarith)
    have ha : 0 ≤ a := le_max_left _ _
    have ht : a ≤ n*ε := by
      apply max_le (by positivity)
      push_cast at hn
      linarith
    exact advance ha hab hb.2 (by linarith [show b-ε ≤ a from le_max_right _ _])
      (ih ⟨ha,hab.trans hb.2⟩ ht)

theorem contacted :
    4*π*(g u*angular.real (blocked Y h u)-deduction angular Y h) ≤ fund Y h (blocked Y h u) := by
  have hc : Continuous (fun ε => remaining Y h ε u) := by unfold remaining; fun_prop
  have he : remaining Y h 0 u ≤ fund Y h (blocked Y h u) := by
    apply le_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨n,hn⟩ := exists_nat_ge (u/ε)
    exact mesh_bound hε n ⟨by unfold u; norm_num,le_rfl⟩ ((div_le_iff₀ hε).mp hn)
  simpa only [remaining,sub_zero,deduction] using he

theorem total_bound (Y : Finset Space) [IsFiniteMeasure (surface Y)] (h : Space) :
    4*π*(g u - deduction angular Y h) ≤ fund Y h unit := by
  have hA := (blocked_compact Y h u).measurableSet
  have hs := blocked_unit Y h u
  have he := fund_add (Y := Y) (h := h) hA (unit_meas.diff hA) Set.disjoint_sdiff_right
  rw [union_sdiff_cancel hs] at he
  have ht := fund_tail (Y := Y) (h := h)
  rw [measureReal_sdiff hs hA,unit_mass] at ht
  linarith only [he,ht,contacted (Y := Y) (h := h)]

theorem first_hit (w : ReflectedMesh) (p : Point) : FirstHit angular w p := by
  let := (show IsFiniteMeasure (surface w.Y) from ⟨by
    rw [← measure_congr w.mesh.exposed.cover]
    exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top
      (ENNReal.sum_ne_top.mpr (fun i _ => w.mesh.exposed.finite i))
      (measure_iUnion_fintype_le _ _))⟩)
  have hs : patch (loc (mirror p)) unit ⊆ omittedBall p := inter_subset_left
  have hf : volume (omittedBall p \ covered w.Y) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
  exact (total_bound w.Y (loc (mirror p))).trans (add_le_add
    (mul_le_mul_of_nonneg_left (measureReal_mono (Set.sdiff_subset_sdiff_left hs) hf)
      (by linarith [rho_bounds.1]))
    (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by linarith [tau_lower])))

end Oler.Rays
