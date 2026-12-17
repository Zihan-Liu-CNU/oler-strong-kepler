module

public import Oler.Transfer

/-! Separating directions for distinct records, including coincident circle crossings. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Edge
open MeasureTheory Real Metric Set


variable (e : Edge) {X : Set Point} {r s : Record}

def faces (r : Record) (v : Plane) :=
  (∀ p ∈ r.1, 0 ≤ ⟪p.2,v⟫) ∧ (‖r.2‖ = e.m → 0 ≤ ⟪r.2,v⟫)

theorem labelled (h : r ∈ e.core X) {p : Point} (hp : p ∈ r.1) :
    e.extra X p ∧ e.tight p r.2 := by
  rcases h.2 with ⟨_,q,hq,he,ht⟩|⟨_,q,hq,u,hu,h1,h2,h3,h4,_,he,ht,hv⟩
  · rw [he,mem_singleton_iff] at hp
    exact hp.symm ▸ (show e.extra X q ∧ e.tight q r.2 from ⟨⟨hq.1,hq.2.1,hq.2.2.1⟩,ht⟩)
  · rw [he,mem_insert_iff,mem_singleton_iff] at hp
    rcases hp with rfl|rfl
    · exact ⟨⟨hq,h1,h2⟩,ht⟩
    · exact ⟨⟨hu,h3,h4⟩,hv⟩

theorem interior_full (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (hd : ‖r.2‖ < e.m) {v : Point}
    (hv : e.extra X v) (ht : e.tight v r.2) : v ∈ r.1 := by
  rcases h.2 with ⟨he,_⟩|⟨_,p,hp,q,hq,h1,h2,h3,h4,hn,he,ha,hb⟩
  · exact (hd.ne he).elim
  rw [he,mem_insert_iff,mem_singleton_iff]
  exact (((e.no_fifth hx hl hr ⟨hp,h1,h2⟩ ⟨hq,h3,h4⟩ hn hd ha hb hv.1 ht).resolve_left
    hv.2.1).resolve_left hv.2.2)

theorem faces_diff (h : r ∈ e.core X) (k : s ∈ e.core X) : e.faces r (r.2-s.2) := by
  constructor
  · intro p hp
    obtain ⟨ha,hb⟩ := e.labelled h hp
    have hc := ((e.face_iff _ _).mp k.1).2 p ha.1
    rw [tight_iff] at hb
    unfold slack at hb hc
    rw [inner_sub_right]
    linarith only [hb,hc]
  · intro he
    rw [inner_sub_right,real_inner_self_eq_norm_sq]
    have hm : ‖s.2‖ ≤ ‖r.2‖ := he.symm ▸ k.1.1
    nlinarith [real_inner_le_norm r.2 s.2, mul_le_mul_of_nonneg_left hm (norm_nonneg r.2)]

def divider (p q : Point) (z : Plane) :=
  ⟪q.2,z⟫ • p.2 - ⟪p.2,z⟫ • q.2

theorem side_strict (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    {p q : Point} (hp : p ∈ e.labels X) (hq : q ∈ e.labels X) (hn : p ≠ q)
    {z : Plane} (ha : e.tight p z) (hb : e.tight q z) :
    0 < ⟪p.2,divider p q z⟫ := by
  have h := e.regular_of_cut hx hl hr ⟨hp.1,hp.2.1,hp.2.2.1⟩ (e.label_active hx hl hr hp)
  have hs := e.foot_strict hx hl hr h ⟨hq.1,hq.2.1,hq.2.2.1⟩ hn
  have ht := e.same_line ha h.touch
  rw [inner_sub_right,foot,inner_smul_right,real_inner_self_eq_norm_sq] at ht
  rw [tight_iff,slack] at hb
  rw [slack,foot,inner_smul_right] at hs
  rw [divider,inner_sub_right,inner_smul_right,inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm q.2 p.2]
  have hv : e.coeff p * ⟪q.2,p.2⟫ < ⟪q.2,z⟫ := by linarith only [hb,hs]
  rw [sub_eq_zero.mp ht]
  linarith only [mul_lt_mul_of_pos_right hv (pow_pos h.transverse 2)]


theorem fan_separate (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (k : s ∈ e.core X) (hn : r ≠ s) :
    ∃ v : Plane, v ≠ 0 ∧ e.faces r v ∧ e.faces s (-v) := by
  by_cases he : r.2 = s.2
  · have hc : ‖r.2‖ = e.m := by
      apply (h.1.1).eq_or_lt.resolve_right
      intro hi
      apply hn
      refine Prod.ext (Set.Subset.antisymm ?_ ?_) he
      · intro p hp
        obtain ⟨h1,h2⟩ := e.labelled h hp
        exact e.interior_full hx hl hr k (by rwa [← he]) h1 (by rwa [← he])
      · intro p hp
        obtain ⟨h1,h2⟩ := e.labelled k hp
        exact e.interior_full hx hl hr h hi h1 (by rwa [he])
    obtain ⟨_,p,hp,hp',ha⟩ := h.2.resolve_right (fun h' => h'.1.ne hc)
    obtain ⟨_,q,hq,hq',hb⟩ := k.2.resolve_right (fun h' => h'.1.ne (he ▸ hc))
    have hne : p ≠ q := by
      intro h'
      apply hn
      exact Prod.ext (hp'.trans ((congrArg singleton h').trans hq'.symm)) he
    rw [← he] at hb
    have hd := e.side_strict hx hl hr hp hq hne ha hb
    have hd' := e.side_strict hx hl hr hq hp hne.symm hb ha
    have hu : ⟪r.2,divider p q r.2⟫ = 0 := by
      rw [divider,inner_sub_right,inner_smul_right,inner_smul_right,
        real_inner_comm p.2 r.2, real_inner_comm q.2 r.2]
      ring
    refine ⟨divider p q r.2,?_,⟨?_,fun _ => hu.ge⟩,?_,?_⟩
    · intro hz
      rw [hz,inner_zero_right] at hd
      exact lt_irrefl _ hd
    · simpa only [hp',Set.forall_mem_singleton] using
        (show ∀ a ∈ ({p} : Set Point), 0 ≤ ⟪a.2,divider p q r.2⟫ from
          Set.forall_mem_singleton.mpr hd.le)
    · rw [hq',Set.forall_mem_singleton,divider,neg_sub]
      exact hd'.le
    · intro _
      rw [← he,inner_neg_right,hu,neg_zero]
  · refine ⟨r.2-s.2,sub_ne_zero.mpr he,e.faces_diff h k,?_⟩
    rw [neg_sub]
    exact e.faces_diff k h

end Oler.Edge
