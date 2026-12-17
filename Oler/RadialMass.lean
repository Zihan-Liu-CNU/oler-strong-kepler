module

public import Oler.ProjectionArea

/-! Charge any measurable set of directions. Volumes and areas are restricted to the same angular sector, so the charges add over disjoint sets. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric Edge Slicing

open Local
open scoped Pointwise
local instance : IsProbabilityMeasure angular := angular_prob

theorem direction_smul (x : Space) {a : ℝ} (ha : 0 < a) :
    direction (a • x) = direction x := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos ha,smul_smul,
    mul_inv_rev, mul_assoc,inv_mul_cancel₀ ha.ne',mul_one]
  rfl

theorem volume_lower {Y : Finset Space} {h : Space} {S : Set Space} {a : ℝ}
    (ha : 0 ≤ a) (hb : a ≤ 1/2) (hm : MeasurableSet S) (hu : S ⊆ unit)
    (hs : ∀ n ∈ S, n ∉ blocked Y h a) :
    4*π * (a^3/3 * angular.real S) ≤ volume.real (patch h S \ covered Y) := by
  rcases ha.eq_or_lt with hz|hp
  · rw [← hz,zero_pow (by norm_num : 3 ≠ 0),zero_div,zero_mul,mul_zero]
    exact measureReal_nonneg
  let F := patch h S \ covered Y
  let A := (direction ⁻¹' S) ∩ ball (0:Space) 1
  have he : a • A ⊆ (fun x => x+h) ⁻¹' F := by
    rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    have ht : radial h (a • x+h) ∈ S := by
      rwa [radial,add_sub_cancel_right,direction_smul x hp]
    have h₁ : ‖a • x‖ < a := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
      exact (mul_lt_mul_of_pos_left (show ‖x‖ < 1 by simpa [mem_ball] using hx') hp).trans_eq
        (mul_one a)
    refine ⟨⟨?_,ht⟩,?_⟩
    · change a • x+h ∈ ball h (1/2)
      rw [mem_ball,dist_eq_norm,add_sub_cancel_right]
      exact h₁.trans_le hb
    · intro hc
      rw [radial,add_sub_cancel_right] at ht
      apply hs _ ht
      rw [blocked_iff]
      exact ⟨by simpa [unit,mem_sphere] using hu ht,‖a • x‖,
        ⟨norm_nonneg _,h₁.le⟩,by rwa [radial_id]⟩
  have hf : MeasurableSet F :=
    (patch_meas h hm).diff (covered_compact Y).measurableSet
  have ht : volume F ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne
    (measure_mono (sdiff_subset.trans (inter_subset_left (s := ball h (1/2)))))
  have heq := (measurePreserving_add_right volume h).measure_preimage hf.nullMeasurableSet
  have hv := measureReal_mono he (heq ▸ ht)
  rw [measureReal_def,Measure.addHaar_smul_of_nonneg _ ha,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),measureReal_def,heq] at hv
  rw [angular_real hm]
  apply le_trans _ hv
  apply le_of_eq
  unfold A
  rw [measureReal_def]
  field_simp

def fund (Y : Finset Space) (h : Space) (S : Set Space) :=
  rho * volume.real (patch h S \ covered Y) + tau * (surface Y).real (patch h S)

theorem fund_nonneg (Y : Finset Space) (h : Space) (S : Set Space) : 0 ≤ fund Y h S :=
  add_nonneg (mul_nonneg (by linarith [rho_bounds.1]) measureReal_nonneg)
    (mul_nonneg (by linarith [tau_lower]) measureReal_nonneg)

variable {Y : Finset Space} [IsFiniteMeasure (surface Y)] {h : Space}

theorem fund_add {A B : Set Space} (_ha : MeasurableSet A) (hb : MeasurableSet B)
    (hd : Disjoint A B) : fund Y h (A ∪ B) = fund Y h A + fund Y h B := by
  have he : patch h (A ∪ B) = patch h A ∪ patch h B := by
    simp only [patch,preimage_union,inter_union_distrib_left]
  have hf (S : Set Space) : volume (patch h S \ covered Y) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono
      (sdiff_subset.trans (inter_subset_left (s := ball h (1/2)))))
  have h₁ : Disjoint (patch h A) (patch h B) :=
    Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hd hx.2 hy.2)
  rw [fund,he,union_sdiff_distrib,measureReal_union (h₁.mono sdiff_subset sdiff_subset)
    ((patch_meas h hb).diff (covered_compact Y).measurableSet) (hf A) (hf B),
    measureReal_union h₁ (patch_meas h hb),fund,fund]
  ring

theorem fund_hit {S : Set Space} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1/2)
    (hm : MeasurableSet S) (hs : S ⊆ blocked Y h b \ blocked Y h a) :
    4*π * (g a * angular.real S) ≤ fund Y h S := by
  have hv := volume_lower ha (hab.trans hb.le) hm (hs.trans (sdiff_subset.trans (blocked_unit _ _ _)))
    (fun _ hx => (hs hx).2)
  have hh := visible_area ha hb hm hs
  have ht := mul_le_mul hh tau_lower.le (by positivity) measureReal_nonneg
  unfold fund g
  linarith only [ht,mul_le_mul_of_nonneg_left hv (by linarith [rho_bounds.1] : 0 ≤ rho)]

omit [IsFiniteMeasure (surface Y)] in
theorem fund_clear {S : Set Space} (hm : MeasurableSet S) (hu : S ⊆ unit)
    (hs : ∀ n ∈ S, n ∉ blocked Y h (49/100)) :
    4*π*(g u * angular.real S) ≤ fund Y h S := by
  have hv := volume_lower (by norm_num : (0:ℝ) ≤ 49/100) (by norm_num) hm hu hs
  have hg : g u ≤ rho*((49/100)^3/3) := by linarith only [rho_bounds.1,g_bounds.2]
  unfold fund
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (by linarith [tau_lower] : 0 ≤ tau)
    measureReal_nonneg))
  linarith only [mul_le_mul_of_nonneg_left hv (by linarith [rho_bounds.1] : 0 ≤ rho),
    mul_le_mul_of_nonneg_right hg (show 0 ≤ 4*π*angular.real S by positivity)]

theorem fund_tail :
    4*π*(g u * angular.real (unit \ blocked Y h u)) ≤ fund Y h (unit \ blocked Y h u) := by
  let A := unit \ blocked Y h u
  let B := blocked Y h (49/100)
  have ha : MeasurableSet A := unit_meas.diff (blocked_compact Y h u).measurableSet
  have hb : MeasurableSet B := (blocked_compact Y h _).measurableSet
  have hd : Disjoint (A ∩ B) (A \ B) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  have hs : A ∩ B ⊆ blocked Y h (49/100) \ blocked Y h u := fun _ he => ⟨he.2,he.1.2⟩
  have hh := fund_hit (by unfold u; norm_num) (by unfold u; norm_num)
    (by norm_num) (ha.inter hb) hs
  have ht := fund_clear (Y := Y) (h := h) (ha.diff hb)
    (sdiff_subset.trans (sdiff_subset (s := unit))) (fun _ hx => hx.2)
  have hv := fund_add (Y := Y) (h := h) (ha.inter hb) (ha.diff hb) hd
  rw [inter_union_sdiff] at hv
  change 4*π*(g u * angular.real A) ≤ fund Y h A
  rw [hv,← measureReal_inter_add_sdiff hb (measure_ne_top angular A)]
  linarith only [hh,ht]

end Oler.Rays
