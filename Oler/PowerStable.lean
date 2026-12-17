module

public import Oler.PowerGerm

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable {Y s : Finset Space} {x z o : Space} {a b : Space → ℝ}

theorem Weights.lowest (h : Weights Y x z a) (hy : UnitSet Y)
    (hc : (supp Y a).card ≤ 2) (hs : Short (supp Y a)) : Least Y x z a := by
  refine ⟨h,fun b hb => sum_le_sum fun p hp => ?_⟩
  by_cases hr : radiusSq Y x z = R^2
  · by_contra! hn
    have hp' : p ∈ supp Y a := Finset.mem_filter.mpr ⟨hp,(hb.pos p hp).trans_lt hn⟩
    have ht : ∀ q ∈ supp Y a, ‖q-z‖^2 = R^2 :=
      fun q hq => ((Finset.mem_filter.mp (h.supp_ties hq)).2).trans hr
    obtain ⟨v,hv⟩ : ∃ v : Space, ∀ q ∈ supp Y a, 0 < ⟪q-z,v⟫ := by
      have hpos : 0 < (supp Y a).card := card_pos.mpr ⟨_,hp'⟩
      rcases (show (supp Y a).card = 1 ∨ (supp Y a).card = 2 by omega) with h₁|h₂
      · obtain ⟨u,hu⟩ := card_eq_one.mp h₁
        refine ⟨u-z,fun q hq => ?_⟩
        have he : q = u := by simpa [hu] using hq
        rw [← he,real_inner_self_eq_norm_sq,ht _ hq,R_sq]
        norm_num
      obtain ⟨u,v,hne,he⟩ := card_eq_two.mp h₂
      have hu : u ∈ supp Y a := by simp [he]
      have hv : v ∈ supp Y a := by simp [he]
      have hd := pow_lt_pow_left₀ (hs u hu v hv hne) (norm_nonneg _) (show 2 ≠ 0 by decide)
      rw [← sub_sub_sub_cancel_right u v z,norm_sub_sq_real,ht _ hu,ht _ hv] at hd
      refine ⟨(u-z)+(v-z),fun q hq => ?_⟩
      rw [inner_add_right]
      rw [he,Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl
      · rw [real_inner_self_eq_norm_sq,ht _ hu]
        linarith only [hd]
      · rw [real_inner_self_eq_norm_sq,ht _ hv,real_inner_comm]
        linarith only [hd]
    have hh : ⟪residue Y z a b,v⟫ = 0 := by rw [residue_zero hy h hb,inner_zero_left]
    rw [residue,sum_inner] at hh
    have he : ∀ q ∈ Y, 0 ≤ ⟪rem a b q • (q-z),v⟫ := by
      intro q hq
      rcases (rem_nonneg a b q).eq_or_lt with he|he
      · simp [← he]
      rw [real_inner_smul_left]
      exact mul_nonneg he.le (hv q (Finset.mem_filter.mpr ⟨hq,
        (hb.pos q hq).trans_lt (rem_iff.mp he)⟩)).le
    have h₀ := (sum_eq_zero_iff_of_nonneg he).mp hh p hp
    rw [real_inner_smul_left] at h₀
    exact (mul_pos (rem_iff.mpr hn) (hv p hp')).ne' h₀
  exact interior_le hy h hb hr hp

theorem Weights.mix (ha : Weights Y x z a) (hb : Weights Y o z b)
    (hs : supp Y b ⊆ supp Y a) {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    ∃ c, Weights Y (t • (x-o)+o) z c ∧ supp Y c = supp Y a := by
  let c := fun p => t * a p + (1-t) * b p
  let y := t • (x-o)+o
  have hb' := sub_pos.mpr hu
  have hsum : ∑ p ∈ Y, c p = t * (∑ p ∈ Y, a p) + (1-t) * (∑ p ∈ Y, b p) := by
    simp only [c,sum_add_distrib,← mul_sum]
  have he : supp Y c = supp Y a := by
    ext p
    rw [supp,supp,Finset.mem_filter,Finset.mem_filter]
    refine and_congr_right fun hp => ⟨?_,fun h =>
      add_pos_of_pos_of_nonneg (mul_pos ht h) (mul_nonneg hb'.le (hb.pos p hp))⟩
    intro h
    by_contra! hn
    have hn' : b p ≤ 0 := le_of_not_gt fun hg =>
      (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hp,hg⟩))).2.not_ge hn
    exact h.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht.le hn)
      (mul_nonpos_of_nonneg_of_nonpos hb'.le hn'))
  have hrad : radiusSq Y x z = radiusSq Y y z := by
    rcases (supp Y a).eq_empty_or_nonempty with hm|hm
    · rw [(ha.zero_case hm).2]
      exact (radius_max y (fun p hp => by
        rw [dist_comm,dist_eq_norm,← sq_le_sq₀ Rpos.le (norm_nonneg _)]
        exact (ha.zero_case hm).2.symm.trans_le (empty_ball _ _ hp))).symm
    exact ((ha.empty hm).radius y).symm
  refine ⟨c,⟨fun p hp => add_nonneg (mul_nonneg ht.le (ha.pos p hp))
    (mul_nonneg hb'.le (hb.pos p hp)),?_,?_,?_,?_⟩,he⟩
  · rw [hsum]
    linarith only [mul_le_mul_of_nonneg_left ha.mass ht.le,mul_le_mul_of_nonneg_left hb.mass hb'.le]
  · intro hn
    by_contra hr
    have he' : radiusSq Y o z = radiusSq Y x z := by
      have hh : (supp Y a).Nonempty := by
        by_contra h
        exact hr (hrad.symm.trans (ha.zero_case (not_nonempty_iff_eq_empty.mp h)).2)
      exact (ha.empty hh).radius o
    have h₁ : ∑ p ∈ Y,a p = 1 := by_contra fun h => hr (hrad.symm.trans (ha.boundary h))
    have h₂ : ∑ p ∈ Y,b p = 1 :=
      by_contra fun h => hr (hrad.symm.trans (he'.symm.trans (hb.boundary h)))
    apply hn
    rw [hsum,h₁,h₂]; ring
  · intro p hp hn
    apply Eq.trans _ hrad
    apply ha.tight _ hp
    intro hg
    have hb0 : b p = 0 := by
      by_contra h
      have hh := hs (show p ∈ supp Y b from Finset.mem_filter.mpr
        ⟨hp,(hb.pos p hp).lt_of_ne (Ne.symm h)⟩)
      exact (Finset.mem_filter.mp hh).2.ne' hg
    exact hn (by simp [c,hg,hb0])
  · simp only [c,add_smul,mul_smul,sum_add_distrib,← smul_sum,ha.repr,hb.repr]
    simp only [sub_smul,one_smul,smul_sub]
    abel

variable {k : Key}

theorem Valid.carrier (h : Valid Y k) : body Y k ⊆ Power.carrier Y k.1 := by
  intro x hx
  refine ⟨h.subset hx,?_⟩
  obtain ⟨s,_|w⟩ := k
  · obtain ⟨_,z,a,ha,he⟩ := (show x ∈ region Y s from hx)
    exact ⟨z,a,ha.1,he.subset⟩
  exact ⟨w,Cell.cert h hx⟩

theorem Valid.stable (h : Valid Y k) (hy : UnitSet Y) (ho : o ∈ convexHull ℝ (k.1 : Set Space)) :
    Stable o (body Y k) := by
  obtain ⟨s,_|w⟩ := k
  · change s ⊆ Y ∧ s.Nonempty ∧ s.card ≤ 2 ∧ Short s at h
    change o ∈ convexHull ℝ (s : Set Space) at ho
    change Stable o (region Y s)
    rintro y ⟨_,z,a,ha,rfl⟩ t ht hu
    have hr := ha.1.empty h.2.1
    obtain ⟨b,hb,hs⟩ := hr.hull ho
    obtain ⟨c,hc,he⟩ := ha.1.mix hb hs ht hu
    have hl := hc.lowest hy (by rw [he]; exact h.2.2.1) (by rw [he]; exact h.2.2.2)
    exact ⟨hc.covered_iff.mpr ((he.symm ▸ h.2.1 : (supp Y c).Nonempty).mono hc.supp_ties),
      z,c,hl,he⟩
  · change Stable o (shape s w)
    apply stable_convex _ (convex_convexHull ..)
    split
    · exact convexHull_mono (Set.subset_insert _ _) ho
    exact ho

end Oler.Power
