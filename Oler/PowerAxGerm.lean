module

public import Oler.PowerAxOut

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge
namespace Axial
variable {Y : Finset Space} {e : Edge} {u : ℝ} {y : Plane}

theorem scaled {t : ℝ} (ht : 0 < t) : t • y ∈ C e Y ↔ y ∈ C e Y := by
  have hh : (e.m/‖t • y‖) • t • y = (e.m/‖y‖) • y := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul,mul_comm t,div_mul_eq_div_div,
      div_mul_cancel₀ _ ht.ne']
  simp only [C,Set.mem_ofPred_eq,hh]

theorem tiny (w : ℝ) {c : ℝ} (hc : 0 < c) : ∃ t : ℝ, 0 < t ∧ t*w < c := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, t*w < c :=
    (show ContinuousWithinAt (fun t : ℝ => t*w) (Ioi 0) 0 by fun_prop)
      (gt_mem_nhds (by simpa))
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and hh).exists

theorem mem_mid (g : Good e Y) (hy : y ≠ 0) :
    loc (u,y) ∈ germ 0 (K e Y) ↔ u^2+‖y‖^2 ≤ 1 ∧ y ∈ C e Y := by
  have hn : ‖loc (u,y)‖ ≤ 1 ↔ u^2+‖y‖^2 ≤ 1 := by
    rw [← Rays.loc_norm,← sq_le_sq₀ (norm_nonneg _) zero_le_one,one_pow]
  constructor
  · rintro ⟨h,t,ht,hx⟩
    rw [add_zero,lm,mem_K g (smul_ne_zero ht.ne' hy),scaled ht] at hx
    exact ⟨hn.mp h,hx.1⟩
  · rintro ⟨h,hc⟩
    obtain ⟨t,ht,hh⟩ := tiny (|u|/e.a+‖y‖/e.m) zero_lt_one
    refine ⟨hn.mpr h,t,ht,?_⟩
    rw [add_zero,lm,mem_K g (smul_ne_zero ht.ne' hy),scaled ht,norm_smul,
      Real.norm_eq_abs,abs_mul,abs_of_pos ht]
    exact ⟨hc,by rwa [mul_add,← mul_div_assoc,← mul_div_assoc] at hh⟩

theorem mem_end (g : Good e Y) (hy : y ≠ 0) :
    loc (u,y) ∈ germ (L e) (K e Y) ↔
      u^2+‖y‖^2 ≤ 1 ∧ y ∈ C e Y ∧ ‖y‖ < e.m/e.a*u := by
  have hn : ‖loc (u,y)‖ ≤ 1 ↔ u^2+‖y‖^2 ≤ 1 := by
    rw [← Rays.loc_norm,← sq_le_sq₀ (norm_nonneg _) zero_le_one,one_pow]
  have hh (t : ℝ) (ht : 0 < t) : t • loc (u,y) + L e ∈ K e Y ↔
      y ∈ C e Y ∧ ‖y‖ < e.m/e.a*u ∧ t*(e.m*u + e.a*‖y‖) < 2*e.a*e.m := by
    rw [lm,L,left,la,add_zero,mem_K g (smul_ne_zero ht.ne' hy),scaled ht,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht]
    refine and_congr_right fun _ => ?_
    have ha := ap e
    have hm := e.mpos
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ ha,abs_lt]
    apply and_congr
    · rw [div_mul_eq_mul_div,lt_div_iff₀ ha]
      field_simp
      conv_rhs => rw [← mul_lt_mul_iff_right₀ ht]
      constructor <;> intro h <;> linarith only [h]
    · field_simp
      constructor <;> intro h <;> linarith only [h]
  constructor
  · rintro ⟨h,t,ht,hx⟩
    rw [hh t ht] at hx
    exact ⟨hn.mp h,hx.1,hx.2.1⟩
  · rintro ⟨h,hc,hd⟩
    obtain ⟨t,ht,hr⟩ := tiny (e.m*u+e.a*‖y‖) (mul_pos (mul_pos zero_lt_two (ap e)) e.mpos)
    exact ⟨hn.mpr h,t,ht,(hh t ht).mpr ⟨hc,hd,hr⟩⟩

end Axial

end Oler.Power
