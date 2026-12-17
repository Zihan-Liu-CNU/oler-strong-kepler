module

public import Oler.PowerGap

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset

variable {Y : Finset Space} {x z p q : Space} {a b : Space → ℝ}

theorem obtuse (hy : UnitSet Y) (hp : p ∈ Y) (hq : q ∈ Y) (hn : p ≠ q)
    (ht : ‖p-z‖^2 = radiusSq Y x z) (hu : ‖q-z‖^2 = radiusSq Y x z) :
    ⟪p-z,q-z⟫ ≤ radiusSq Y x z - R^2 := by
  have h : 1 ≤ ‖p-q‖^2 := hy hp hq hn
  rw [← sub_sub_sub_cancel_right p q z,norm_sub_sq_real] at h
  linarith only [ht,hu,h,R_sq]

def rem (a b : Space → ℝ) (p : Space) := a p - min (a p) (b p)

theorem rem_nonneg (a b : Space → ℝ) (p : Space) : 0 ≤ rem a b p :=
  sub_nonneg.mpr (min_le_left ..)

theorem rem_iff : 0 < rem a b p ↔ b p < a p := by simp [rem]

theorem cross (hy : UnitSet Y) (ha : Weights Y x z a) (hb : Weights Y x z b)
    (hp : p ∈ Y) (hq : q ∈ Y) (hi : 0 < rem a b p) (hj : 0 < rem b a q) :
    ⟪p-z,q-z⟫ ≤ radiusSq Y x z - R^2 := by
  have hs := rem_iff.mp hi
  have ht := rem_iff.mp hj
  refine obtuse hy hp hq ?_ (ha.tight p hp ((hb.pos p hp).trans_lt hs).ne')
    (hb.tight q hq ((ha.pos q hq).trans_lt ht).ne')
  rintro rfl
  exact hs.not_ge ht.le

def residue (Y : Finset Space) (z : Space) (a b : Space → ℝ) :=
  ∑ p ∈ Y, rem a b p • (p-z)

theorem residue_zero (hy : UnitSet Y) (ha : Weights Y x z a) (hb : Weights Y x z b) :
    residue Y z a b = 0 := by
  have he : residue Y z a b = residue Y z b a := by
    simp only [residue,rem,sub_smul,sum_sub_distrib,ha.repr,hb.repr,min_comm]
  have hi : ⟪residue Y z a b,residue Y z b a⟫ ≤ 0 := by
    rw [residue,residue,sum_inner]
    refine sum_nonpos fun p hp => ?_
    rw [inner_sum]
    refine sum_nonpos fun q hq => ?_
    rw [real_inner_smul_left,real_inner_smul_right]
    rcases (rem_nonneg a b p).eq_or_lt with hi|hi
    · simp [← hi]
    rcases (rem_nonneg b a q).eq_or_lt with hj|hj
    · simp [← hj]
    exact mul_nonpos_of_nonneg_of_nonpos hi.le (mul_nonpos_of_nonneg_of_nonpos hj.le
      ((cross hy ha hb hp hq hi hj).trans (sub_nonpos.mpr (small ..))))
  rw [← he,real_inner_self_eq_norm_sq] at hi
  exact norm_eq_zero.mp (by nlinarith)

theorem interior_le (hy : UnitSet Y) (ha : Weights Y x z a) (hb : Weights Y x z b)
    (hr : radiusSq Y x z ≠ R^2) (hp : p ∈ Y) : a p ≤ b p := by
  by_contra! hz
  have hma : ∑ p ∈ Y, a p = 1 := by_contra (fun h => hr (ha.boundary h))
  have hmb : ∑ p ∈ Y, b p = 1 := by_contra (fun h => hr (hb.boundary h))
  obtain ⟨q,hq,hq'⟩ : ∃ q ∈ Y, a q < b q := by
    by_contra! hn
    have h := sum_lt_sum hn ⟨p,hp,hz⟩
    linarith only [hma,hmb,h]
  have hneg (u : Space) (hu : u ∈ Y) (h : 0 < rem a b u) :
      ⟪rem a b u • (u-z),q-z⟫ < 0 := by
    rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg h
      ((cross hy ha hb hu hq h (rem_iff.mpr hq')).trans_lt
        (sub_neg.mpr ((small ..).lt_of_ne hr)))
  have ht : ⟪residue Y z a b,q-z⟫ < 0 := by
    rw [residue,sum_inner,← sum_const_zero (s := Y)]
    refine sum_lt_sum (fun u hu => ?_) ⟨p,hp,hneg p hp (rem_iff.mpr hz)⟩
    rcases (rem_nonneg a b u).eq_or_lt with h|h
    · simp [← h]
    exact (hneg u hu h).le
  simp [residue_zero hy ha hb] at ht

theorem meet (hy : UnitSet Y) (ha : Weights Y x z a) (hb : Weights Y x z b) :
    Weights Y x z (fun p => min (a p) (b p)) := by
  refine ⟨fun p hp => le_min (ha.pos p hp) (hb.pos p hp),
    (sum_le_sum (fun p _ => min_le_left _ _)).trans ha.mass,?_,?_,?_⟩
  · intro hn
    by_contra hr
    have he := sum_congr (s₁ := Y) rfl
      (fun p hp => min_eq_left (interior_le hy ha hb hr hp))
    exact hr (ha.boundary (fun hm => hn (he.trans hm)))
  · intro p hp hn
    apply ha.tight p hp
    intro he
    exact hn (by rw [he,min_eq_left (hb.pos p hp)])
  · have he := residue_zero hy ha hb
    simp only [residue,rem,sub_smul,sum_sub_distrib,ha.repr] at he
    exact (sub_eq_zero.mp he).symm

end Oler.Power
