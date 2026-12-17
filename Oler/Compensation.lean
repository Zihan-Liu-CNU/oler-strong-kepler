module

public import Oler.SphereArea

/-! A version of Lemma 5.1 that uses only the kissing estimate at the original site. The high interval needs no weighted kissing input. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric Edge Slicing

open Local
local instance : IsProbabilityMeasure angular := angular_prob

def energy (a : HalfPacking) (p : Point) :=
  rho * volume.real (omittedBall p \ covered a.Y) + tau * (surface a.Y).real (omittedBall p)

theorem available (a : HalfPacking) (p : Point) :
    4*π*(g u - deduction angular a.Y (loc (mirror p))) ≤ energy a p := by
  let := covered_finite a.Y
  have hs : patch (loc (mirror p)) unit ⊆ omittedBall p := inter_subset_left
  have hf : volume (omittedBall p \ covered a.Y) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
  exact (total_bound a.Y (loc (mirror p))).trans (add_le_add
    (mul_le_mul_of_nonneg_left (measureReal_mono (Set.sdiff_subset_sdiff_left hs) hf)
      (by linarith [rho_bounds.1]))
    (mul_le_mul_of_nonneg_left (measureReal_mono hs) (by linarith [tau_lower])))

theorem reserve (a : HalfPacking) {p} (hp : p ∈ a.S) :
    326189/1000000 ≤ energy a p + 4*π*single angular (loc p-loc (mirror p)) := by
  have hh := union_bound angular a.Y (loc (mirror p))
  rw [← Finset.sum_erase_add _ _ (a.shallow_in hp)] at hh
  have hg := mul_le_mul pi_bounds.1.le g_bounds.1 (by norm_num) pi_pos.le
  linarith only [available a p,hg,distant_cost,mul_le_mul_of_nonneg_left hh pi_pos.le,
    mul_le_mul_of_nonneg_left (distant_total a hp) pi_pos.le]

theorem high_energy (a : HalfPacking) {p} (hp : p ∈ a.S) (hl : 355/1000 ≤ p.1) :
    1-W p.1+p.1/10 ≤ cstar + energy a p := by
  have hu := (a.slab p hp).2
  have hd := self_dist p (a.low p hp).1
  rcases lt_or_ge p.1 (391/1000) with h|h
  · have he := near angular_cap hd hl hu
    rw [penalty,ite_eq_left h] at he
    have ht := mul_le_mul (pi_bounds.2.le) g_bounds.2
      (by linarith [g_bounds.1]) (by norm_num)
    have hf := deficit_bound (a.low p hp).1 h.le
    have hz := pow_le_pow_left₀ (by norm_num) hl 4
    have hs := pow_le_pow_left₀ (a.low p hp).1 h.le 2
    unfold cstar
    change single angular (loc p-loc (mirror p)) ≤ g u / 2 at he
    linarith only [hf,hz,hs,h,ht,reserve a hp,mul_le_mul_of_nonneg_left he pi_pos.le]
  · have he := close_shadow hd (by linarith) (by linarith)
    linarith only [reserve a hp,close_cost h hu,need_affine h hu,
      mul_le_mul_of_nonneg_left he pi_pos.le]

theorem deep_distance (a : HalfPacking) {p} (hp : p ∈ a.S) {q} (hq : q ∈ a.G) :
    1 ≤ d2 p q :=
  a.sep (Finset.mem_union_left _ hp) (Finset.mem_union_right _ hq)
    (fun e => Finset.disjoint_left.mp a.distinct hp (e.symm ▸ hq))

theorem high_contact (a : HalfPacking) {p} (hp : p ∈ a.S) (hl : 355/1000 ≤ p.1) :
    cstar ≤ contact a.G (shallowSum a.S) p := by
  have hz : reflected a.G p = 0 := by
    refine Finset.sum_eq_zero (fun q hq => ?_)
    have hh := deep_distance a hp hq
    have ht := a.far q hq
    have he : 63/50 ≤ √(d2 p (mirror q)) := by
      apply Real.le_sqrt_of_sq_le
      rw [mirror_formula]
      nlinarith
    exact max_eq_left (by linarith)
  rw [contact,hz,mul_zero,sub_zero]
  exact (show cstar ≤ b*(12-33/5) by unfold cstar; linarith [contact_constant]).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (shallow_bound a.S a.pack a.slab hp) 12)
      (by linarith [b_bounds.1]))

theorem high_compensation_direct (a : HalfPacking) {p} (hp : p ∈ a.S)
    (hl : 355/1000 ≤ p.1) :
    1-W p.1+p.1/10 ≤ contact a.G (shallowSum a.S) p + energy a p :=
  (high_energy a hp hl).trans (add_le_add (high_contact a hp hl) le_rfl)

theorem compensation_local (a : HalfPacking) {p} (hp : p ∈ a.S)
    (hk : 0 ≤ kappa a.Y (loc p)) :
    1-W p.1+p.1/10 ≤ contact a.G (shallowSum a.S) p + energy a p := by
  rcases le_total (355/1000) p.1 with h|h
  · exact high_compensation_direct a hp h
  have ht : 0 ≤ tau := by linarith [tau_lower]
  have hr : 0 ≤ rho := by linarith [rho_bounds.1]
  have hn := (a.low p hp).1
  rw [a.shallow_eq hp] at hk
  have hc := contact_at (p := p) (G := a.G) (H := shallowSum a.S) hn
    (shallow_bound a.S a.pack a.slab hp)
    (fun q hq => ⟨a.far q hq,deep_distance a hp hq⟩) (by linarith only [hk])
  apply low_compensation hn h hc
  · exact add_nonneg (mul_nonneg hr measureReal_nonneg) (mul_nonneg ht measureReal_nonneg)
  intro hl
  have hb : volume (omittedBall p) ≠ ⊤ := measure_ball_lt_top.ne
  exact (crescent_volume p hl h).trans ((mul_le_mul_of_nonneg_left
    (measureReal_mono (free a hp) (ne_top_of_le_ne_top hb (measure_mono sdiff_subset)))
    hr).trans (le_add_of_nonneg_right (mul_nonneg ht measureReal_nonneg)))

end Oler.Rays
