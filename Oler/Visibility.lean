module

public import Oler.Radial

/-! Total loss after (5.3), allowing overlaps of the caps. The weighted
kissing inequality is applied at the omitted center after a replacement. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler
open MeasureTheory Finset Local Edge Real

namespace Rays

def blocked (Y : Finset Space) (h : Space) (v : ℝ) := ⋃ q ∈ Y, hit (q-h) v
def deduction (μ : Measure Space) (Y : Finset Space) (h : Space) :=
  ∫ v in (0:ℝ)..u, charge μ (blocked Y h) v
def single (μ : Measure Space) (d : Space) :=
  ∫ v in (0:ℝ)..u, charge μ (hit d) v

theorem union_bound (μ : Measure Space) [IsFiniteMeasure μ] (Y : Finset Space) (h : Space) :
    deduction μ Y h ≤ ∑ q ∈ Y, single μ (q-h) := by
  have hm : Monotone (blocked Y h) := by
    intro v v' hh
    exact Set.iUnion₂_mono fun q _ => hit_mono (q-h) hh
  have hi (q) (_hq : q ∈ Y) : IntervalIntegrable (charge μ (hit (q-h))) volume 0 u :=
    charge_int (hit_mono _) _ _
  have hs : IntervalIntegrable (fun v => ∑ q ∈ Y, charge μ (hit (q-h)) v) volume 0 u := by
    convert IntervalIntegrable.sum Y hi using 1
    ext v; simp only [Finset.sum_apply]
  unfold deduction single
  rw [← intervalIntegral.integral_finsetSum hi]
  apply intervalIntegral.integral_mono_on (by unfold u; norm_num) (charge_int hm _ _) hs
  intro v hv
  simp only [charge,← sum_mul]
  exact mul_le_mul_of_nonneg_right (measureReal_biUnion_finset_le _ _) (speed hv.1)

theorem far_sum (law : WeightedKissing) {Y : Finset Space} (hy : UnitSet Y) {h : Space}
    (sep : ∀ q ∈ Y, 1 ≤ ‖q-h‖) : (∑ q ∈ Y, kiss ‖q-h‖) ≤ 12 := by
  have hh : h ∉ Y := fun he => by have h₀ := sep h he; norm_num at h₀
  have hu : UnitSet (insert h Y) := by
    unfold UnitSet
    rw [coe_insert,Set.pairwise_insert]
    refine ⟨hy,fun q hq _ => ?_⟩
    rw [norm_sub_rev]
    exact ⟨by nlinarith [sep q hq],by nlinarith [sep q hq]⟩
  have he := law _ hu h (mem_insert_self _ _)
  rw [kappa,erase_insert hh] at he
  apply le_trans _ (sub_nonneg.mp he)
  refine le_of_eq (sum_congr rfl fun q _ => ?_)
  rw [value,norm_sub_rev]

theorem self_dist (p : Point) (hp : 0 ≤ p.1) :
    ‖loc p-loc (mirror p)‖ = 2*p.1 := by
  rw [loc_dist,mirror_formula,d2_self,show 0+4*p.1*p.1 = (2*p.1)^2 by ring,
    Real.sqrt_sq (by positivity)]

theorem all_centers (law : WeightedKissing) {μ : Measure Space} [IsFiniteMeasure μ]
    (hc : CapLaw μ) (a : HalfPacking) {p} (hp : p ∈ a.S) (hl : 355/1000 ≤ p.1) :
    deduction μ a.Y (loc (mirror p)) ≤
      3*R*(rho*u+21106/100000)*(u-(1-R))^2 + penalty p.1 := by
  let h := loc (mirror p)
  let B := a.Y.erase (loc p)
  have sep (q) (hq : q ∈ B) : 1 ≤ ‖q-h‖ := by
    obtain ⟨hn,hm⟩ := mem_erase.mp hq
    rw [norm_sub_rev,← dist_eq_norm]
    exact Slicing.clearance a hp hm hn
  have hu : UnitSet B := fun _ h₁ _ h₂ =>
    a.packingY (mem_of_mem_erase h₁) (mem_of_mem_erase h₂)
  have hk := far_sum law hu sep
  have hs : (∑ q ∈ B, single μ (q-h)) ≤ 3*R*(rho*u+21106/100000)*(u-(1-R))^2 := by
    have hx := sum_le_sum (fun q hq => distant hc (sep q hq))
    rw [← mul_sum] at hx
    apply hx.trans
    have h₀ : 0 ≤ slope := by
      have := scales.2.2.2
      have : 0 < rho := by linarith [rho_bounds.1]
      unfold slope u; positivity
    apply (mul_le_mul_of_nonneg_left hk (show 0 ≤ slope*(u-start)^2/2 by positivity)).trans
    exact le_of_eq (by unfold slope start; ring)
  apply (union_bound μ a.Y h).trans
  rw [← sum_erase_add _ _ (a.shallow_in hp)]
  exact add_le_add hs (near hc (self_dist p (a.low _ hp).1) hl (a.slab p hp).2)

/-- The remaining geometric comparison in this formulation of (5.3).
The integral counts all directions already blocked by radius v, once
per direction. There is no disjointness assumption on the shadows. -/
def FirstHit (μ : Measure Space) (w : ReflectedMesh) (p : Point) : Prop :=
  4*π*(g u - deduction μ w.Y (loc (mirror p))) ≤ w.E p

theorem ray_bound (law : WeightedKissing) {μ : Measure Space} [IsFiniteMeasure μ]
    (hc : CapLaw μ) (w : ReflectedMesh) {p} (hp : p ∈ w.S)
    (hl : 355/1000 ≤ p.1) (hf : FirstHit μ w p) : ray p.1 ≤ w.E p := by
  have h := mul_le_mul_of_nonneg_left (all_centers law hc w.toHalfPacking hp hl)
    (by positivity : 0 ≤ 4*π)
  unfold FirstHit at hf
  unfold ray base
  unfold penalty at h
  split <;> rename_i h₁ <;> simp only [h₁,↓reduceIte] at h <;> linarith only [h,hf]

end Rays
end Oler
