module

public import Oler.PowerPortion

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge Local
variable {Y : Finset Space} {v w : Space} {k : Key}

def two (v w : Space) : Key := ({v,w},none)

structure Wheel (Y : Finset Space) (v w : Space) where
  F : Euclid.Frame v w
  unit : UnitSet Y
  left : v ∈ Y
  right : w ∈ Y

theorem wheel_exists (hy : UnitSet Y) (hv : v ∈ Y) (hw : w ∈ Y)
    (hn : v ≠ w) (hd : ‖v-w‖ < 2*R) : Nonempty (Wheel Y v w) := by
  obtain ⟨F⟩ := Euclid.frame_exists (show 1 ≤ ‖v-w‖ by
    nlinarith only [hy hv hw hn,norm_nonneg (v-w)]) (by unfold R rho at hd; linarith)
  exact ⟨F,hy,hv,hw⟩

namespace Wheel
variable (D : Wheel Y v w)
include D in
theorem short : ‖v-w‖ < 2*R := by
  rw [axis_length D.F]
  have ha := D.F.e.radii
  have hm := D.F.e.mpos
  nlinarith only [Rpos,R_sq,ha,sq_pos_of_pos hm,norm_nonneg (v-w),D.F.e.amin]

include D in
theorem pair : Valid Y (two v w) := by
  refine ⟨Finset.insert_subset D.left (Finset.singleton_subset_iff.mpr D.right),by simp [two],
    Finset.card_le_two,?_⟩
  intro p hp q hq hn
  simp only [two,Finset.mem_insert,Finset.mem_singleton] at hp hq
  rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> first
    | exact (hn rfl).elim
    | exact D.short
    | rw [norm_sub_rev]; exact D.short

def records := listOf (D.F.e.core (D.F.f '' (Y : Set Space)))

theorem mem (r : ↥D.records) : r.val ∈ D.F.e.core (D.F.f '' (Y : Set Space)) := by
  have hf := D.F.e.core_finite (packed D.F D.unit) ⟨_,D.left,D.F.l⟩ ⟨_,D.right,D.F.r⟩
  exact (listOf_coe hf).subset r.property

abbrev Items := ↥D.records ⊕ Fin 1

def key : D.Items → Key
  | .inl r => recKey D.F r
  | .inr _ => two v w

theorem valid (a : D.Items) : Valid Y (D.key a) := by
  cases a with
  | inl r => exact record_valid D.F D.unit D.left D.right (D.mem r)
  | inr _ => exact D.pair

theorem includes (a : D.Items) : ({v,w} : Finset Space) ⊆ (D.key a).1 := by
  cases a with
  | inl r => exact rec_ends D.F r
  | inr _ => exact Finset.Subset.refl _

theorem inj : Function.Injective D.key := by
  rintro (r|i) (t|j) he
  · exact congrArg Sum.inl (Subtype.ext (rec_inj D.F (D.mem r) (D.mem t) he))
  · exact False.elim (Option.some_ne_none _ (show some (D.F.lift r.val.2) = (none : Option Space)
      from congrArg Prod.snd he))
  · exact False.elim (Option.some_ne_none _ (show some (D.F.lift t.val.2) = (none : Option Space)
      from congrArg Prod.snd he.symm))
  exact congrArg Sum.inr (Subsingleton.elim i j)

theorem onto (hk : Valid Y k) (hs : ({v,w} : Finset Space) ⊆ k.1) :
    ∃ a, D.key a = k := by
  obtain ⟨s,_|z⟩ := k
  · change s ⊆ Y ∧ s.Nonempty ∧ s.card ≤ 2 ∧ _ at hk
    have he : ({v,w} : Finset Space) = s := Finset.eq_of_subset_of_card_le hs
      (hk.2.2.1.trans_eq (card_pair (frame_ne D.F)).symm)
    exact ⟨.inr 0,congrArg (fun t => (t,none)) he⟩
  obtain ⟨r,hr,he⟩ := rec_back D.F D.unit (show Cell Y s z from hk) hs
  have hf := D.F.e.core_finite (packed D.F D.unit) ⟨_,D.left,D.F.l⟩ ⟨_,D.right,D.F.r⟩
  exact ⟨.inl ⟨r,(listOf_coe hf).symm.subset hr⟩,he⟩

theorem whole : (∑ a : D.Items, theta Y (D.key a) v w) = 2*π := by
  let S := (keys Y).filter fun k => ({v,w} : Finset Space) ⊆ k.1
  have he : (∑ a : D.Items, theta Y (D.key a) v w) = ∑ k ∈ S, theta Y k v w := by
    apply sum_bij (fun a _ => D.key a)
    · exact fun a _ => Finset.mem_filter.mpr ⟨(mem_keys D.unit).mpr (D.valid a),D.includes a⟩
    · exact fun _ _ _ _ h => D.inj h
    · intro k hk
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hk
      obtain ⟨a,ha⟩ := D.onto ((mem_keys D.unit).mp h) h'
      exact ⟨a,mem_univ _,ha⟩
    · exact fun _ _ => rfl
  rw [he]
  have hh := sum_around D.unit D.left
    (Finset.mem_erase.mpr ⟨(frame_ne D.F).symm,D.right⟩) D.short
  rw [sum_idx Y (fun k => theta Y k v w)] at hh
  apply Eq.trans _ hh
  refine sum_subset (Finset.filter_subset ..) (fun k hk hn => ?_)
  have ht : ¬ ({v,w} : Finset Space) ⊆ k.1 := fun h => hn (Finset.mem_filter.mpr ⟨hk,h⟩)
  simp [theta,fan,ht]

theorem widths : D.F.e.widths (D.F.e.core (D.F.f '' (Y : Set Space)))
    (fun _ : Fin 1 => theta Y (two v w) v w) := by
  refine ⟨fun _ => mul_nonneg (by norm_num) measureReal_nonneg,?_⟩
  have h := D.whole
  rw [Fintype.sum_sum_type,Fintype.sum_unique (ι := Fin 1)] at h
  rw [Fintype.sum_unique (ι := Fin 1)]
  have he : (∑ r : ↥D.records, theta Y (D.key (.inl r)) v w) =
      D.F.e.angleSum (D.F.e.core (D.F.f '' (Y : Set Space))) := by
    unfold angleSum
    conv_rhs => rw [← Finset.sum_coe_sort]
    exact sum_congr rfl fun r _ => rec_angle D.F D.unit (D.valid (.inl r))
  rw [he] at h
  exact h

def chart : EdgeChart Y := ⟨v,w,D.left,D.right,D.F,1,_,D.widths⟩
end Wheel

end Oler.Power
