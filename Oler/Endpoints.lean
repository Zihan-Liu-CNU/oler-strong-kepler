module

public import Oler.Sides

/-! Directed endpoints inject the sides of each cell into the power vertices. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Diagram
open MeasureTheory Real Metric Set

def rot (v : Plane) : Plane := !₂[-v 1,v 0]

theorem skew (v w : Plane) : ⟪rot v,w⟫ = -⟪rot w,v⟫ := by
  simp [rot,PiLp.inner_apply,Fin.sum_univ_two]
  ring

theorem rot_ne {v : Plane} (hv : v ≠ 0) : rot v ≠ 0 := by
  intro h
  have h₁ := congrArg (fun u : Plane => u 0) h
  have h₂ := congrArg (fun u : Plane => u 1) h
  simp [rot] at h₁ h₂
  apply hv
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [h₁,h₂]

def ties (Y : Finset Point) (v : Plane) := Y.filter (fun p => v ∈ powerCell Y p)

namespace System
variable {Y : Finset Point} {p : Point} (d : System Y p)

theorem escape {u : Plane} (hu : u ≠ 0) : ∃ q ∈ d.S, 0 < ⟪u,q.2-p.2⟫ := by
  by_contra! h
  obtain ⟨R,hR⟩ := d.bounded.subset_closedBall p.2
  let a := (|R|+1)/‖u‖
  have ha : 0 < a := by unfold a; positivity
  have hh : p.2 + a • u ∈ region p d.S := by
    intro q hq
    rw [shift]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (h q hq)).trans
      (d.strict q (d.sub hq)).le)
  rw [d.equal] at hh
  have hr := mem_closedBall.mp (hR hh)
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
    show a * ‖u‖ = |R|+1 from div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)] at hr
  linarith [le_abs_self R]

theorem proj_ne {q} (hq : q ∈ d.S) : q.2-p.2 ≠ 0 := by
  intro h
  have he := d.strict q (d.sub hq)
  obtain ⟨x,hx,_⟩ := d.witness q hq
  rw [diff p q x p.2,h,inner_zero_right,mul_zero,sub_zero] at hx
  exact he.ne' hx

theorem three : 3 ≤ d.S.card := by
  obtain ⟨q,hq,_⟩ := d.escape (u := !₂[1,0]) (by
    intro h; have hh := congrArg (fun z : Plane => z 0) h; simp at hh)
  have hn := rot_ne (d.proj_ne hq)
  obtain ⟨r,hr,hr'⟩ := d.escape hn
  obtain ⟨s,hs,hs'⟩ := d.escape (neg_ne_zero.mpr hn)
  rw [inner_neg_left] at hs'
  have h₀ := skew (q.2-p.2) (q.2-p.2)
  have h₁ : q ≠ r := by rintro rfl; linarith
  have h₂ : q ≠ s := by rintro rfl; linarith
  have h₃ : r ≠ s := by rintro rfl; linarith
  have hsub : ({q,r,s} : Finset Point) ⊆ d.S := by simp [Finset.insert_subset_iff,hq,hr,hs]
  simpa [h₁,h₂,h₃] using Finset.card_le_card hsub

theorem endpoint {q} (hq : q ∈ d.S) :
    ∃ z ∈ region p d.S, gap p q z = 0 ∧
      (∃ r ∈ d.S, gap p r z = 0 ∧ 0 < ⟪rot (q.2-p.2),r.2-p.2⟫) ∧
      ∀ r ∈ d.S, r ≠ q → gap p r z = 0 → 0 < ⟪rot (q.2-p.2),r.2-p.2⟫ := by
  obtain ⟨x,hx,hh⟩ := d.witness q hq
  let u := rot (q.2-p.2)
  have hu : ⟪u,q.2-p.2⟫ = 0 := by unfold u; linarith [skew (q.2-p.2) (q.2-p.2)]
  let T := d.S.filter (fun r => 0 < ⟪u,r.2-p.2⟫)
  let f (r : Point) := gap p r x / (2*⟪u,r.2-p.2⟫)
  obtain ⟨v,hv,hv'⟩ := d.escape (rot_ne (d.proj_ne hq))
  obtain ⟨r,hr,hmin⟩ := T.exists_min_image f ⟨v,Finset.mem_filter.mpr ⟨hv,hv'⟩⟩
  obtain ⟨hr₁,hr₂⟩ := Finset.mem_filter.mp hr
  have hrq : r ≠ q := by intro h; rw [h,hu] at hr₂; exact lt_irrefl _ hr₂
  have hf : 0 < f r := div_pos (hh r hr₁ hrq) (by positivity)
  refine ⟨x + f r • u,?_,?_,⟨r,hr₁,?_,hr₂⟩,?_⟩
  · intro s hs
    rw [shift,sub_nonneg]
    by_cases h : 0 < ⟪u,s.2-p.2⟫
    · have he := (le_div_iff₀ (show 0 < 2*⟪u,s.2-p.2⟫ by positivity)).mp
        (hmin s (Finset.mem_filter.mpr ⟨hs,h⟩))
      linarith only [he]
    have hn : 0 ≤ gap p s x := by
      by_cases h' : s = q
      · rw [h',hx]
      exact (hh s hs h').le
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt h)).trans hn
  · rw [shift,hu,hx,mul_zero,sub_zero]
  · rw [shift]
    have he : f r * (2*⟪u,r.2-p.2⟫) = gap p r x :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [he]
  · intro s hs hn he
    rw [shift] at he
    exact pos_of_mul_pos_right (show 0 < 2*f r*⟪u,s.2-p.2⟫ by linarith [hh s hs hn])
      (by positivity)


theorem three_ties {q r : Point} {z : Plane} (hp : p ∈ Y)
    (hz : z ∈ region p d.S) (hq : q ∈ d.S) (hr : r ∈ d.S) (hne : q ≠ r)
    (he : gap p q z = 0) (he' : gap p r z = 0) :
    p ∈ ties Y z ∧ 3 ≤ (ties Y z).card := by
  rw [d.equal] at hz
  have h (w) (hw : w ∈ d.S) (he : gap p w z = 0) : w ∈ ties Y z :=
    Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (d.sub hw),
      fun u hu => (sub_eq_zero.mp he).trans_le (hz u hu)⟩
  have hp' : p ∈ ties Y z := Finset.mem_filter.mpr ⟨hp,hz⟩
  have hq' := h q hq he
  have hr' := h r hr he'
  have h₁ := (Finset.mem_erase.mp (d.sub hq)).1.symm
  have h₂ := (Finset.mem_erase.mp (d.sub hr)).1.symm
  have hs : ({p,q,r} : Finset Point) ⊆ ties Y z := by simp [Finset.insert_subset_iff,hp',hq',hr']
  exact ⟨hp',by simpa [h₁,h₂,hne] using Finset.card_le_card hs⟩

theorem vertices (hp : p ∈ Y) :
    ∃ V : Finset Plane, V.card = d.S.card ∧ ∀ z ∈ V, p ∈ ties Y z ∧ 3 ≤ (ties Y z).card := by
  choose! f hf he ha hm using fun q hq => d.endpoint (q := q) hq
  have hinj : InjOn f ↑d.S := by
    intro q hq r hr h
    by_contra hn
    have h₁ := hm q hq r hr (Ne.symm hn) (by rw [h]; exact he r hr)
    have h₂ := hm r hr q hq hn (by rw [← h]; exact he q hq)
    linarith only [h₁,h₂,skew (q.2-p.2) (r.2-p.2)]
  refine ⟨d.S.image f,Finset.card_image_of_injOn hinj,?_⟩
  intro z hz
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨r,hr,he',hh⟩ := ha q hq
  have hne : q ≠ r := by rintro rfl; linarith [skew (q.2-p.2) (q.2-p.2)]
  exact d.three_ties hp (hf q hq) hq hr hne (he q hq) he'

end System
end Oler.Diagram
