module

public import Oler.Mean

/-! A supporting plane in dual coordinates. The normal coordinate uses
a norm-one real continuous linear functional. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler.Round
open MeasureTheory Real Set Metric
variable {K : Set Space} {r s : ℝ} (k : Round K r s)

theorem member (y : Space) : k.j y ≤ 1 ↔ k.center + y ∈ K := by
  have hc : IsClosed k.A := k.body.1.isClosed.preimage (continuous_const.add continuous_id)
  rw [j,gauge_le_one_iff_mem_closure k.convex k.zero_mem,hc.closure_eq]
  rfl

structure Support (x : Space) where
  n : Space →L[ℝ] ℝ
  unit : ‖n‖ = 1
  pos : 0 < n (x-k.center)
  dominates : ∀ y, n y ≤ k.j y * n (x-k.center)

theorem support_exists {x} (hx : x ∈ frontier K) : Nonempty (k.Support x) := by
  let z := x-k.center
  have hz : z ∉ interior k.A := by
    intro h
    exact (k.one hx).not_lt ((gauge_lt_one_iff_mem_interior k.convex k.zero_mem).mpr h)
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point k.convex.interior isOpen_interior hz
  have hp : 0 < f z := by simpa using hf 0 (mem_interior_iff_mem_nhds.mpr k.zero_mem)
  have hn : f ≠ 0 := by intro h; simp [h] at hp
  have hh : 0 < ‖f‖ := norm_pos_iff.mpr hn
  let n := ‖f‖⁻¹ • f
  have eval (y) : n y = ‖f‖⁻¹ * f y := rfl
  have hd : 0 < n z := by rw [eval]; positivity
  refine ⟨n,?_,hd,?_⟩
  · rw [show n = ‖f‖⁻¹ • f from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ hh.ne']
  intro y
  change n y ≤ k.j y * n z
  by_contra! h
  let a := (k.j y+n y/n z)/2
  have he := (lt_div_iff₀ hd).mpr h
  have ha : k.j y < a := by unfold a; linarith
  have ha' := (show 0 ≤ k.j y from gauge_nonneg _).trans_lt ha
  have hy : a⁻¹ • y ∈ interior k.A := by
    apply (gauge_lt_one_iff_mem_interior k.convex k.zero_mem).mp
    change k.j _ < 1
    rw [k.scale (by positivity),inv_mul_lt_iff₀ ha',mul_one]
    exact ha
  have hny : n (a⁻¹ • y) < n z := by
    rw [eval,eval]
    exact mul_lt_mul_of_pos_left (hf _ hy) (by positivity)
  rw [map_smul,smul_eq_mul,inv_mul_lt_iff₀ ha'] at hny
  have hu := (div_lt_iff₀ hd).mpr hny
  unfold a at hu
  linarith

namespace Support

variable {k} {x : Space} (p : k.Support x)

theorem height_le (hx : x ∈ frontier K) : p.n (x-k.center) ≤ s := by
  have h := p.n.le_opNorm (x-k.center)
  rw [p.unit,one_mul,Real.norm_eq_abs,abs_of_pos p.pos] at h
  exact h.trans (k.bounded hx)

theorem outside (y : Space) (hy : y ∈ K) : p.n (y-x) ≤ 0 := by
  have h : k.j (y-k.center) ≤ 1 := (k.member _).mpr (by simpa using hy)
  have he := (p.dominates _).trans (mul_le_mul_of_nonneg_right h p.pos.le)
  rw [show y-x = (y-k.center) - (x-k.center) by abel,map_sub]
  linarith

def rem (v : Space) := k.j (x-k.center+v) - 1 - p.n v / p.n (x-k.center)

theorem rem_nonneg (v : Space) : 0 ≤ p.rem v := by
  have h := p.dominates (x-k.center+v)
  rw [map_add] at h
  rw [rem,sub_nonneg,div_le_iff₀ p.pos]
  linarith

theorem rem_pair (hx : x ∈ frontier K) (v) : p.rem v + p.rem (-v) = k.defect v x := by
  rw [rem,rem,map_neg,← sub_eq_add_neg (x-k.center) v,defect,second,k.one hx]
  ring

theorem rem_scale (hx : x ∈ frontier K) {a : ℝ} (hl : 0 ≤ a) (hh : a ≤ 1) (v) :
    p.rem (a • v) ≤ p.rem v := by
  have he := k.add ((1-a) • (x-k.center)) (a • (x-k.center+v))
  rw [show (1-a) • (x-k.center) + a • (x-k.center+v) = x-k.center + a • v by module,
    k.scale (sub_nonneg.mpr hh),k.scale hl,k.one hx] at he
  apply le_trans _ (mul_le_of_le_one_left (p.rem_nonneg v) hh)
  unfold rem
  rw [map_smul,smul_eq_mul,mul_div_assoc]
  linarith

theorem rem_segment (hx : x ∈ frontier K) {a : ℝ} (ha : |a| ≤ 1) (v) :
    p.rem (a • v) ≤ k.defect v x := by
  rw [← p.rem_pair hx]
  rcases le_total 0 a with h|h
  · exact (p.rem_scale hx h (abs_le.mp ha).2 v).trans (le_add_of_nonneg_right (p.rem_nonneg _))
  · have he := p.rem_scale hx (neg_nonneg.mpr h) (by linarith [(abs_le.mp ha).1] : -a ≤ 1) (-v)
    rw [neg_smul,smul_neg,neg_neg] at he
    exact he.trans (le_add_of_nonneg_left (p.rem_nonneg _))

end Support
end Oler.Round
