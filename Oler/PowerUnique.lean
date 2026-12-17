module

public import Oler.PowerMeet

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset

variable {Y : Finset Space} {x z w p : Space} {a b : Space → ℝ}

def Least (Y : Finset Space) (x z : Space) (a : Space → ℝ) : Prop :=
  Weights Y x z a ∧ ∀ b, Weights Y x z b → (∑ p ∈ Y, a p) ≤ ∑ p ∈ Y, b p

theorem Weights.shrink (h : Weights Y x z a) (hr : radiusSq Y x z = R^2)
    (hb : ∀ p ∈ Y, 0 ≤ b p) (hle : ∀ p ∈ Y, b p ≤ a p)
    (he : ∑ p ∈ Y, b p • (p-z) = x-z) : Weights Y x z b := by
  refine ⟨hb,(sum_le_sum hle).trans h.mass,fun _ => hr,?_,he⟩
  intro p hp hn
  exact h.tight p hp ((hb p hp).lt_of_ne (Ne.symm hn) |>.trans_le (hle p hp)).ne'

theorem Weights.reduce (hy : UnitSet Y) (h : Weights Y x z a) : ∃ b, Least Y x z b := by
  by_cases hr : radiusSq Y x z = R^2
  · let A : Space → ℝ := fun p => if p ∈ Y then a p else 0
    have ha : ∀ p ∈ Y, A p = a p := fun _ hp => ite_eq_left hp
    let K := Set.Icc (0 : Space → ℝ) A ∩
      {b : Space → ℝ | ∑ p ∈ Y, b p • (p-z) = x-z}
    have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_eq
      (continuous_finsetSum Y (fun p _ => (continuous_apply p).smul continuous_const))
      continuous_const)
    have hA : A ∈ K := by
      refine ⟨⟨fun p => ?_,le_rfl⟩,?_⟩
      · change 0 ≤ A p
        unfold A
        split
        · exact h.pos _ (by assumption)
        · exact le_rfl
      · exact (sum_congr rfl (fun p hp => congrArg (· • (p-z)) (ha p hp))).trans h.repr
    obtain ⟨b,hb,hm⟩ := hk.exists_isMinOn ⟨A,hA⟩
      (continuous_finsetSum (f := fun p b => b p) Y
        (fun p _ => continuous_apply p)).continuousOn
    have hw : Weights Y x z b := h.shrink hr (fun p _ => hb.1.1 p)
      (fun p hp => (hb.1.2 p).trans_eq (ha p hp)) hb.2
    refine ⟨b,hw,fun c hc => ?_⟩
    let f := fun p => if p ∈ Y then min (a p) (c p) else 0
    have hf : ∀ p ∈ Y, f p = min (a p) (c p) := fun _ hp => ite_eq_left hp
    have hd := meet hy h hc
    have hfk : f ∈ K := by
      refine ⟨⟨fun p => ?_,fun p => ?_⟩,?_⟩
      · change 0 ≤ f p
        unfold f
        split
        · exact hd.pos _ (by assumption)
        · exact le_rfl
      · simp only [f,A]
        split
        · exact min_le_left .. 
        · exact le_rfl
      · exact (sum_congr rfl (fun p hp => congrArg (· • (p-z)) (hf p hp))).trans hd.repr
    exact (hm hfk).trans (sum_le_sum (fun p hp => (hf p hp).trans_le (min_le_right ..)))
  · exact ⟨a,h,fun _ hb => sum_le_sum fun _ hp => interior_le hy h hb hr hp⟩

theorem exists_least (hy : UnitSet Y) (x : Space) : ∃ z a, Least Y x z a := by
  obtain ⟨z,hz⟩ := minimize Y x
  obtain ⟨a,ha⟩ := has_weights hz
  exact ⟨z,ha.reduce hy⟩

theorem Least.le (ha : Least Y x z a) (hy : UnitSet Y) (hb : Weights Y x w b)
    (hp : p ∈ Y) : a p ≤ b p := by
  have hc := meet hy ha.1 (hb.move ((hb.minimal z).antisymm (ha.1.minimal w)).symm)
  have hle : ∀ u ∈ Y, min (a u) (b u) ≤ a u := fun _ _ => min_le_left ..
  have he := (sum_eq_sum_iff_of_le hle).mp ((sum_le_sum hle).antisymm (ha.2 _ hc))
  exact min_eq_left_iff.mp (he p hp)

theorem Least.unique (ha : Least Y x z a) (hy : UnitSet Y) (hb : Least Y x w b)
    (hp : p ∈ Y) : a p = b p := (ha.le hy hb.1 hp).antisymm (hb.le hy ha.1 hp)

theorem Least.center_unique (ha : Least Y x z a) (hb : Weights Y x w b)
    (hm : (∑ p ∈ Y, a p) ≠ 1) : z = w :=
  by_contra fun hn => hm (ha.1.full ((hb.minimal z).antisymm (ha.1.minimal w)) (Ne.symm hn))

end Oler.Power
