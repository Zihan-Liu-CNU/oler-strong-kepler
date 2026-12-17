module

public import Oler.PlanarBound

/-! Remove the constant due to the four bounding sites by taking separated translates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Diagram
open MeasureTheory Real Metric Set


def surplus (P : Finset Point) :=
  (∑ p ∈ P, W p.1) - 2/√3 * volume.real (spread P)

theorem copy_pair (P : Finset Point) (hy : Packing P) (hs : Slab P) :
    ∃ Q : Finset Point, Packing Q ∧ Slab Q ∧ 2*surplus P ≤ surplus Q := by
  let B := ∑ p ∈ P, ‖p.2‖
  have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB (p) (hp : p ∈ P) : ‖p.2‖ ≤ B :=
    Finset.single_le_sum (f := fun p : Point => ‖p.2‖) (fun _ _ => norm_nonneg _) hp
  let v := Isodiametric.xy (2*B+1,0)
  have hv : ‖v‖ = 2*B+1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [show v = _ from rfl,corner_sq]; ring
  let f := fun p : Point => (p.1,p.2+v)
  have hf : Function.Injective f := by
    intro p q h
    simp only [f,Prod.mk.injEq,add_left_inj] at h
    exact Prod.ext h.1 h.2
  have hh (p) (hp : p ∈ P) (q) (hq : q ∈ P) : 1 ≤ d2 p (f q) := by
    have h : 1 ≤ ‖p.2 - (q.2+v)‖ := by
      rw [norm_sub_rev]
      have hm := norm_sub_norm_le (q.2+v) p.2
      have hn := norm_sub_norm_le v (-q.2)
      rw [norm_neg,sub_neg_eq_add,add_comm v] at hn
      linarith [hB p hp,hB q hq]
    change 1 ≤ (p.1-q.1)^2 + ‖p.2-(q.2+v)‖^2
    nlinarith [sq_nonneg (p.1-q.1)]
  have hdis : Disjoint P (P.image f) := by
    apply Finset.disjoint_left.mpr
    intro p hp h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    have h' := hh _ hp _ hq
    norm_num at h'
  refine ⟨P ∪ P.image f,?_,?_,?_⟩
  · intro p hp q hq hn
    rcases Finset.mem_union.mp hp with h|h <;> rcases Finset.mem_union.mp hq with g|g
    · exact hy h g hn
    · obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp g
      exact hh _ h _ hq'
    · obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp h
      rw [d2_comm]; exact hh _ g _ hp'
    · obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp h
      obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp g
      simpa only [d2,f,add_sub_add_right_eq_sub] using hy hp' hq' (mt (congrArg f) hn)
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact hs p h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    exact hs q hq
  · let A := (fun x => x-v) ⁻¹' spread P
    have he : volume.real A = volume.real (spread P) :=
      (measurePreserving_sub_right volume v).measureReal_preimage
        (compact_spread P).measurableSet.nullMeasurableSet
    have hu : spread (P ∪ P.image f) = spread P ∪ A := by
      ext x
      simp only [spread,mem_iUnion₂,Finset.mem_union,Finset.mem_image,mem_union,
        A,mem_preimage,mem_closedBall,f]
      constructor
      · rintro ⟨p,h|⟨q,hq,rfl⟩,hx⟩
        · exact Or.inl ⟨_,h,hx⟩
        · exact Or.inr ⟨_,hq,by rwa [← dist_sub_right _ _ v,add_sub_cancel_right] at hx⟩
      · rintro (⟨p,h,hx⟩|⟨p,h,hx⟩)
        · exact ⟨_,Or.inl h,hx⟩
        · exact ⟨f p,Or.inr ⟨p,h,rfl⟩,by rw [← dist_sub_right _ _ v]; simpa [f] using hx⟩
    unfold surplus
    rw [Finset.sum_union hdis,Finset.sum_image hf.injOn,hu]
    have hi := measureReal_union_le (μ := volume) (spread P) A
    rw [he] at hi
    simp only [f]
    linarith only [mul_le_mul_of_nonneg_left hi (show 0 ≤ 2/√3 by positivity)]

theorem replicated (P : Finset Point) (hy : Packing P) (hs : Slab P) (n : ℕ) :
    ∃ Q : Finset Point, Packing Q ∧ Slab Q ∧ 2^n*surplus P ≤ surplus Q := by
  induction n with
  | zero => exact ⟨P,hy,hs,by simp⟩
  | succ n ih =>
    obtain ⟨Q,hq,hq',hi⟩ := ih
    obtain ⟨T,ht,ht',he⟩ := copy_pair Q hq hq'
    exact ⟨T,ht,ht',by rw [pow_succ]; linarith⟩

/-- The planar estimate, with zero additive constant, for any finite packing. -/
theorem planar (P : Finset Point) (hy : Packing P) (hs : Slab P) :
    (∑ p ∈ P, W p.1) ≤ 2/√3 * volume.real (spread P) := by
  by_contra! h
  have hp : 0 < surplus P := sub_pos.mpr h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((2/√3 * (94/4000*24)) / surplus P)
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨Q,hq,hq',hi⟩ := replicated P hy hs n
  have hh := (div_lt_iff₀ hp).mp hn
  apply (hh.trans_le hi).not_ge
  unfold surplus
  linarith only [planar_bound Q hq hq']

theorem spread_disk (P : Finset Point) {y : Plane} {L : ℝ} (hl : 0 ≤ L)
    (hd : ∀ p ∈ P, dist p.2 y ≤ L) :
    volume.real (spread P) ≤ π*(L+1)^2 := by
  have h : spread P ⊆ closedBall y (L+1) := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
    exact (dist_triangle x p.2 y).trans (by linarith [mem_closedBall.mp hx,hd _ hp])
  have he := Slicing.closed_disk y ((L+1)^2)
  rw [Real.sqrt_sq (by linarith),max_eq_left (sq_nonneg _)] at he
  exact (measureReal_mono h measure_closedBall_lt_top.ne).trans_eq he

theorem disk (P : Finset Point) (hy : Packing P) (hs : Slab P)
    {y : Plane} {L : ℝ} (hl : 0 ≤ L) (hd : ∀ p ∈ P, dist p.2 y ≤ L) :
    (∑ p ∈ P, W p.1) ≤ 2/√3 * (π*(L+1)^2) :=
  (planar P hy hs).trans (mul_le_mul_of_nonneg_left (spread_disk P hl hd) (by positivity))
end Oler.Diagram
