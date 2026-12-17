module

public import Oler.PowerSkin

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Rays Local Finset
variable {Y : Finset Space} {x z p : Space} {a : Space → ℝ}

theorem Rpos : 0 < R := by unfold R; linarith [rho_bounds.1]

theorem radius_max (x : Space) (hf : ∀ q ∈ Y, R ≤ dist z q) : radiusSq Y x z = R^2 := by
  refine (small ..).antisymm ?_
  have hh : cost Y x z ≤ ‖x-z‖^2 := by
    refine (Finset.sup'_le_iff (entries_ne Y) (test x z)).mpr ?_
    rintro (_|q) hq
    · exact le_rfl
    · have h := hf q (some_mem.mp hq)
      rw [dist_comm,dist_eq_norm] at h
      simp only [test]
      linarith only [pow_le_pow_left₀ Rpos.le h 2]
  unfold radiusSq
  linarith only [hh]

theorem Weights.one_site (h : Weights Y x z a) (hs : supp Y a = {p}) (hne : x ≠ p) :
    z ∈ clear Y p ∧ x-p = (1-a p) • (z-p) ∧ 0 < a p ∧ a p < 1 := by
  have hp : p ∈ supp Y a := hs.symm ▸ mem_singleton_self p
  have ht := (Finset.mem_filter.mp hp).2
  have ha := h.restrict_sum a (fun _ he => he)
  have hb := h.restrict_sum (fun q => a q • (q-z)) (fun q he => by simp [he])
  rw [hs,sum_singleton] at ha
  rw [hs,sum_singleton,h.repr] at hb
  have hn : a p < 1 := by
    refine (ha.trans_le h.mass).lt_of_ne fun he => hne ?_
    rw [he,one_smul] at hb
    exact (sub_left_inj.mp hb).symm
  have hr := h.boundary (fun he => hn.ne (ha.trans he))
  have he : ‖p-z‖^2 = R^2 := ((Finset.mem_filter.mp (h.supp_ties hp)).2).trans hr
  refine ⟨⟨?_,?_⟩,?_,ht,hn⟩
  · rw [mem_sphere,dist_comm,dist_eq_norm]
    nlinarith [norm_nonneg (p-z),Rpos]
  · intro q hq
    rw [dist_comm,dist_eq_norm]
    exact (sq_le_sq₀ Rpos.le (norm_nonneg _)).mp (hr.symm.trans_le (empty_ball _ _ hq))
  · rw [sub_smul,one_smul,← neg_sub p z,smul_neg,hb]
    abel

theorem ray_forward (hx : x ∈ region Y {p}) (hne : x ≠ p) :
    x ∈ ball p R ∧ direction (x-p) ∈ sky Y p := by
  obtain ⟨_,z,a,ha,hs⟩ := hx
  obtain ⟨hc,he,hp,hu⟩ := ha.1.one_site hs hne
  have hd : ‖z-p‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp hc.1
  have ht : 0 < 1-a p := sub_pos.mpr hu
  constructor
  · rw [mem_ball,dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hd]
    nlinarith only [mul_pos hp Rpos]
  refine ⟨unit_mem (sub_ne_zero.mpr hne),?_⟩
  change onSphere p R (direction (x-p)) ∈ clear Y p
  rwa [he,direction_smul _ ht,onSphere,← hd,radial_id,sub_add_cancel]

theorem ray_cert (hp : p ∈ Y) (hc : z ∈ clear Y p) {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (he : x-p = t • (z-p)) :
    ∃ a, Weights Y x z a ∧ supp Y a = {p} ∧ (∑ p ∈ Y, a p) ≠ 1 := by
  let a : Space → ℝ := fun q => if q = p then 1-t else 0
  have hm : (∑ q ∈ Y, a q) = 1-t := by simp [a,hp]
  have hr := radius_max x hc.2
  refine ⟨a,⟨?_,by rw [hm]; linarith,fun _ => hr,?_,?_⟩,?_,by rw [hm]; linarith⟩
  · intro q _
    unfold a
    split <;> linarith
  · intro q _ hn
    have hq : q = p := by_contra fun h => hn (ite_eq_right h)
    rw [hq,hr,← dist_eq_norm,dist_comm,mem_sphere.mp hc.1]
  · have h : a p • (p-z) = x-z := by
      rw [show a p = 1-t from ite_eq_left rfl,sub_smul,one_smul,← neg_sub z p,smul_neg,← he]
      abel
    rw [sum_eq_single_of_mem p hp (fun q _ hq => by simp [a,hq])]
    exact h
  · ext q
    by_cases hq : q = p
    · simp [supp,a,hq,hp,hu]
    · simp [supp,a,hq]

theorem ray_reverse (hy : UnitSet Y) (hp : p ∈ Y) (hx : x ∈ ball p R)
    (hn : direction (x-p) ∈ sky Y p) :
    x ∈ region Y {p} := by
  have hh : x-p ≠ 0 := by
    intro he
    have h : ‖direction (x-p)‖ = 1 := by simpa [unit,mem_sphere] using hn.1
    simp [he,direction] at h
  have hh' := norm_pos_iff.mpr hh
  have ht : ‖x-p‖/R < 1 := (div_lt_one Rpos).mpr (by rwa [← dist_eq_norm,← mem_ball])
  let z := onSphere p R (direction (x-p))
  have he : x-p = (‖x-p‖/R) • (z-p) := by
    unfold z onSphere
    rw [add_sub_cancel_right,smul_smul,div_mul_cancel₀ _ Rpos.ne',radial_id]
  obtain ⟨a,ha,hs,_⟩ := ray_cert hp (show z ∈ clear Y p from hn.2) (div_pos hh' Rpos) ht he
  obtain ⟨b,hb⟩ := ha.reduce hy
  refine ⟨Set.mem_iUnion₂.mpr ⟨p,hp,ball_subset_closedBall hx⟩,z,b,hb,?_⟩
  have hsub : supp Y b ⊆ ({p} : Finset Space) := by
    rw [← hs]
    intro q hq
    obtain ⟨hq,h⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hq,h.trans_le (hb.le hy ha hq)⟩
  rcases (Finset.subset_singleton_iff.mp hsub) with h|h
  · have he' := (hb.1.zero_case h).1
    have hdist : dist z p = R := mem_sphere.mp (show z ∈ clear Y p from hn.2).1
    exact ((mem_ball.mp hx).ne (he' ▸ hdist)).elim
  · exact h

end Oler.Power
