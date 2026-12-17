module

public import Oler.PowerCell

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable {Y s t : Finset Space} {z w u : Space} {d : ℝ}

theorem Free.total (h : Free s z) (hs : s.card = 3)
    (ho : ∀ p ∈ s, ⟪p-z,u⟫ = 0) : u = 0 := by
  have ht := LinearIndependent.span_eq_top_of_card_eq_finrank' h (by simpa [Space] using hs)
  have hv (v : Space) : ⟪v,u⟫ = 0 := by
    have hm : v ∈ Submodule.span ℝ (Set.range (fun p : ↥s => (p:Space)-z)) := by
      rw [ht]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem y hy => obtain ⟨p,rfl⟩ := hy; exact ho p p.property
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
    | smul a x _ hx => rw [real_inner_smul_left,hx,mul_zero]
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (hv u)

theorem Empty.three (h : Empty Y s z d) (hs : s.card = 3) (hf : Free s z)
    (hw : Empty Y s w d) (hu : Empty Y s u d) (hn : w ≠ z) (hn' : u ≠ z) : w = u := by
  have he : ‖u-z‖^2 • (w-z) - ‖w-z‖^2 • (u-z) = 0 := by
    apply hf.total hs
    intro p hp
    have h₁ := squared p z w
    have h₂ := squared p z u
    rw [hw.on p hp,h.on p hp] at h₁
    rw [hu.on p hp,h.on p hp] at h₂
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    linear_combination (‖u-z‖^2 / 2)*h₁ - (‖w-z‖^2 / 2)*h₂
  have he' := sub_eq_zero.mp he
  have hn₁ : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hn₂ : 0 < ‖u-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn')
  have hd := congrArg norm he'
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (sq_nonneg _)] at hd
  have hv : ‖u-z‖ = ‖w-z‖ := by
    apply mul_left_cancel₀ (mul_pos hn₁ hn₂).ne'
    linarith only [hd]
  rw [hv] at he'
  exact sub_left_inj.mp (smul_right_injective Space (pow_ne_zero 2 hn₁.ne') he')

theorem Empty.full (h : Empty Y s z d) (hy : UnitSet Y) (hd : d < R^2) :
    ∃ x a, Least Y x z a ∧ supp Y a = s := by
  have hn : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr h.nonempty
  let a := fun p : Space => if p ∈ s then (s.card:ℝ)⁻¹ else 0
  let x := z + ∑ p ∈ Y, a p • (p-z)
  have hm : ∑ p ∈ Y, a p = 1 := by
    rw [← sum_subset h.sub (f := a) (fun p _ hn' => by simp [a,hn'])]
    rw [sum_congr rfl (show ∀ p ∈ s, a p = (s.card:ℝ)⁻¹ from fun _ hp => ite_eq_left hp),
      sum_const,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']
  have ha : Weights Y x z a := by
    refine ⟨fun p _ => ?_,hm.le,fun he => (he hm).elim,?_,by simp [x]⟩
    · unfold a; split <;> positivity
    · intro p _ he
      exact (h.on p (by_contra fun hh => he (ite_eq_right hh))).trans (h.radius _).symm
  refine ⟨x,a,⟨ha,fun _ hb => sum_le_sum fun p hp =>
    interior_le hy ha hb ((h.radius _).trans_lt hd).ne hp⟩,?_⟩
  ext p
  by_cases hp : p ∈ s
  · simp [supp,a,hp,h.sub hp,hn]
  simp [supp,a,hp]

theorem Empty.four (h : Empty Y s z d) (hy : UnitSet Y) (hd : d < R^2)
    (hs : s.card = 4) {d' : ℝ} (hw : Empty Y s w d') : z = w := by
  obtain ⟨x,a,ha,he⟩ := h.full hy hd
  have hf := ha.affine hy
  rw [he] at hf
  have ht := hf.span_eq_top_of_card_eq_finrank' (by simpa [Module.finrank_prod,Space] using hs)
  let c := d + ‖w-z‖^2 - d'
  have hv (v : Space × ℝ) : 2*⟪v.1,w-z⟫ = v.2*c := by
    have hm : v ∈ Submodule.span ℝ (Set.range (fun p : ↥s => ((p:Space)-z,(1:ℝ)))) := by
      rw [ht]; exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p,rfl⟩ := hy
      have hh := squared p z w
      rw [hw.on p p.property,h.on p p.property] at hh
      change 2*⟪(p:Space)-z,w-z⟫ = 1*c
      unfold c
      linarith only [hh]
    | zero => simp
    | add p q _ _ hp hq =>
      simp only [Prod.fst_add,Prod.snd_add,inner_add_left]
      linarith only [hp,hq]
    | smul t p _ hp =>
      simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,smul_eq_mul]
      linear_combination t * hp
  have he' := hv (w-z,0)
  simp only [real_inner_self_eq_norm_sq,zero_mul] at he'
  exact (sub_eq_zero.mp (norm_eq_zero.mp (show ‖w-z‖ = 0 by nlinarith only [he']))).symm

end Oler.Power
