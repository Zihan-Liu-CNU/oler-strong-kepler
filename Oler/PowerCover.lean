module

public import Oler.PowerUnique

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable {Y : Finset Space} {x z p : Space} {a : Space → ℝ}

def supp (Y : Finset Space) (a : Space → ℝ) := Y.filter fun p => 0 < a p

theorem supp_sub (Y : Finset Space) (a : Space → ℝ) : supp Y a ⊆ Y := filter_subset .. 

theorem Weights.restrict_sum {A : Type} [AddCommMonoid A] (h : Weights Y x z a)
    (f : Space → A) (hf : ∀ p, a p = 0 → f p = 0) :
    ∑ p ∈ supp Y a, f p = ∑ p ∈ Y, f p := by
  refine sum_subset (supp_sub ..) fun p hp hn => hf p ?_
  exact (h.pos p hp).eq_of_not_lt (fun hh => hn (Finset.mem_filter.mpr ⟨hp,hh⟩)) |>.symm

theorem Weights.supp_ties (h : Weights Y x z a) : supp Y a ⊆ ties Y x z := by
  intro p hp
  obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hp,h.tight p hp ht.ne'⟩

theorem Weights.vertex (h : Weights Y x z a) (hne : (supp Y a).Nonempty) :
    ∃ p ∈ supp Y a, ‖p-x‖^2 + ‖x-z‖^2 ≤ radiusSq Y x z := by
  have hex : ∃ p ∈ supp Y a, 0 ≤ ⟪p-x,x-z⟫ := by
    by_contra! hn
    have hneg : ⟪∑ p ∈ Y, a p • (p-x),x-z⟫ < 0 := by
      rw [← h.restrict_sum _ (fun p he => by simp [he]),sum_inner]
      refine sum_neg (fun p hp => ?_) hne
      rw [real_inner_smul_left]
      exact mul_neg_of_pos_of_neg (Finset.mem_filter.mp hp).2 (hn p hp)
    have he : ∑ p ∈ Y, a p • (p-x) = (1-∑ p ∈ Y,a p) • (x-z) := by
      have hr := h.repr
      simp only [smul_sub,sum_sub_distrib,← sum_smul] at hr ⊢
      rw [sub_smul,sub_smul,one_smul,one_smul]
      rw [show (∑ p ∈ Y,a p • p) = x-z + (∑ p ∈ Y,a p) • z from sub_eq_iff_eq_add.mp hr]
      abel
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq] at hneg
    exact hneg.not_ge (mul_nonneg (sub_nonneg.mpr h.mass) (sq_nonneg _))
  obtain ⟨p,hp,hd⟩ := hex
  refine ⟨p,hp,?_⟩
  have he := (Finset.mem_filter.mp (h.supp_ties hp)).2
  rw [squared p z x,he]
  rw [show p-x = (p-z)-(x-z) by abel,inner_sub_left,real_inner_self_eq_norm_sq] at hd
  linarith

theorem Weights.zero_case (h : Weights Y x z a) (he : supp Y a = ∅) :
    x = z ∧ radiusSq Y x z = R^2 := by
  have hf := h.restrict_sum (fun p => a p • (p-z)) (fun p e => by simp [e])
  have ha := h.restrict_sum a (fun _ e => e)
  rw [he,sum_empty,h.repr] at hf
  rw [he,sum_empty] at ha
  exact ⟨sub_eq_zero.mp hf.symm,h.boundary (by linarith only [ha])⟩

theorem closed_iff : x ∈ closedBall p R ↔ ‖p-x‖^2 ≤ R^2 := by
  rw [mem_closedBall,dist_comm,dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (by unfold R; linarith [rho_bounds.1])).symm

theorem Weights.covered_iff (h : Weights Y x z a) :
    x ∈ Local.covered Y ↔ (ties Y x z).Nonempty := by
  rw [Local.covered,Set.mem_iUnion₂]
  rcases (supp Y a).eq_empty_or_nonempty with he|he
  · obtain ⟨rfl,hr⟩ := h.zero_case he
    constructor
    · rintro ⟨p,hp,hd⟩
      exact ⟨p,Finset.mem_filter.mpr ⟨hp,
        ((closed_iff.mp hd).trans_eq hr.symm).antisymm (empty_ball _ _ hp)⟩⟩
    · rintro ⟨p,hp⟩
      obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hp
      exact ⟨p,hp,closed_iff.mpr (ht.trans hr).le⟩
  · refine iff_of_true ?_ (he.mono h.supp_ties)
    obtain ⟨p,hp,hh⟩ := h.vertex he
    exact ⟨p,supp_sub _ _ hp,closed_iff.mpr (by linarith only [hh,small Y x z,sq_nonneg ‖x-z‖])⟩

theorem Least.supp_unique {w : Space} {b : Space → ℝ}
    (ha : Least Y x z a) (hy : UnitSet Y) (hb : Least Y x w b) :
    supp Y a = supp Y b := filter_congr fun _ hp => by rw [ha.unique hy hb hp]

def region (Y s : Finset Space) : Set Space :=
  {x | x ∈ Local.covered Y ∧ ∃ z a, Least Y x z a ∧ supp Y a = s}

theorem regions_cover (hy : UnitSet Y) :
    (⋃ s ∈ Y.powerset, region Y s) = Local.covered Y := by
  ext x
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨_,_,h⟩
    exact h.1
  · intro hx
    obtain ⟨z,a,ha⟩ := exists_least hy x
    exact ⟨_,mem_powerset.mpr (supp_sub Y a),hx,z,a,ha,rfl⟩

theorem regions_disjoint (hy : UnitSet Y) {s t : Finset Space} (hn : s ≠ t) :
    Disjoint (region Y s) (region Y t) := by
  rw [Set.disjoint_left]
  rintro x ⟨_,z,a,ha,rfl⟩ ⟨_,w,b,hb,rfl⟩
  exact hn (ha.supp_unique hy hb)

end Oler.Power
