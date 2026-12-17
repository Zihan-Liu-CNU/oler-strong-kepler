module

public import Oler.SphereSeam

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Rays Local
variable {Y s t : Finset Space} {x p q : Space}

def skin (s : Finset Space) := {x | ∃ p, s = {p} ∧ x ∈ sphere p R}

theorem skin_single (p : Space) : skin {p} = sphere p R := by
  ext x
  simp [skin]

theorem skin_empty (hs : ∀ p, s ≠ {p}) : skin s = ∅ := by
  ext x
  simp [skin,hs]

theorem skin_measurable (s : Finset Space) : MeasurableSet (skin s) := by
  by_cases he : ∃ p, s = {p}
  · obtain ⟨p,rfl⟩ := he
    rw [skin_single]
    exact isClosed_sphere.measurableSet
  rw [skin_empty (not_exists.mp he)]
  exact MeasurableSet.empty

theorem skin_disjoint (Y : Finset Space) (hn : s ≠ t) :
    AEDisjoint (surface Y) (skin s) (skin t) := by
  change surface Y (skin s ∩ skin t) = 0
  rw [surface,surfaceMeasure,smul_apply,smul_eq_mul]
  suffices he : μH[2] (skin s ∩ skin t) = 0 by
    rw [measure_mono_null (subset_refl _) (show (μH[2].restrict (frontier (covered Y)))
      (skin s ∩ skin t) = 0 from nonpos_iff_eq_zero.mp
        ((Measure.restrict_le_self _).trans_eq he)),mul_zero]
  by_cases he : ∃ p, s = {p}
  · obtain ⟨p,rfl⟩ := he
    by_cases hf : ∃ q, t = {q}
    · obtain ⟨q,rfl⟩ := hf
      rw [skin_single,skin_single]
      exact sphere_inter_null (fun h => hn (by rw [h]))
    simp [skin_empty (not_exists.mp hf)]
  simp [skin_empty (not_exists.mp he)]

theorem cover_surface (Y : Finset Space) {A : Set Space}
    (hA : frontier (covered Y) ⊆ A) : A =ᵐ[surface Y] Set.univ := by
  refine ae_eq_set.mpr ⟨by simp,?_⟩
  rw [surface,surfaceMeasure,smul_apply,smul_eq_mul,
    Measure.restrict_apply' isClosed_frontier.measurableSet]
  have he : (Set.univ \ A) ∩ frontier (covered Y) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => h.1.2 (hA h.2)
  rw [he,measure_empty,mul_zero]

/-- The measure is already restricted to the frontier. Its pieces use
exactly the same indices as the support partition of volume. -/
def surfaces (Y : Finset Space) : Pieces Y.powerset.card (surface Y) Set.univ where
  body i := skin (Y.powerset.equivFin.symm i)
  measurable _ := skin_measurable _
  finite _ := by
    let := covered_finite Y
    exact measure_ne_top _ _
  disjoint := fun _ _ hn => skin_disjoint Y (fun he => hn
    (Y.powerset.equivFin.symm.injective (Subtype.ext he)))
  cover := by
    apply cover_surface
    intro x hx
    obtain ⟨p,hp,hs⟩ := Set.mem_iUnion₂.mp (covered_frontier Y hx)
    let i : ↥Y.powerset := ⟨{p},Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hp)⟩
    exact Set.mem_iUnion.mpr ⟨Y.powerset.equivFin i,⟨p,by simp [i],hs⟩⟩

theorem frontier_far (hx : x ∈ frontier (covered Y)) (hp : p ∈ Y) : R ≤ dist x p := by
  have hs : ball p R ⊆ covered Y :=
    fun _ ht => Set.mem_iUnion₂.mpr ⟨p,hp,ball_subset_closedBall ht⟩
  exact le_of_not_gt fun h => hx.2 (interior_maximal hs isOpen_ball (mem_ball.mpr h))

def clear (Y : Finset Space) (p : Space) :=
  {x | x ∈ sphere p R ∧ ∀ q ∈ Y, R ≤ dist x q}

theorem clear_closed (Y : Finset Space) (p : Space) : IsClosed (clear Y p) := by
  unfold clear
  refine IsClosed.and isClosed_sphere ?_
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro q
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

theorem clear_near (hp : p ∈ Y) (hx : x ∈ clear Y p)
    (hn : x ∉ frontier (covered Y)) : ∃ q ∈ Y.erase p, x ∈ sphere q R := by
  have hc : x ∈ covered Y := Set.mem_iUnion₂.mpr ⟨p,hp,sphere_subset_closedBall hx.1⟩
  have hi : x ∈ interior (covered Y) := by_contra fun h => hn ⟨subset_closure hc,h⟩
  by_contra h
  have hd : x ∉ covered (Y.erase p) := by
    intro he
    obtain ⟨q,hq,hd⟩ := Set.mem_iUnion₂.mp he
    exact h ⟨q,hq,mem_sphere.mpr ((mem_closedBall.mp hd).antisymm
      (hx.2 _ (Finset.mem_of_mem_erase hq)))⟩
  have ho := (covered_compact (Y.erase p)).isClosed.isOpen_compl
  have hs : interior (covered Y) ∩ (covered (Y.erase p))ᶜ ⊆ closedBall p R := by
    rintro y ⟨hy,hy'⟩
    obtain ⟨q,hq,hqy⟩ := Set.mem_iUnion₂.mp (interior_subset hy : y ∈ covered Y)
    by_cases he : q = p
    · rwa [← he]
    exact (hy' (Set.mem_iUnion₂.mpr ⟨q,Finset.mem_erase.mpr ⟨he,hq⟩,hqy⟩)).elim
  have hi' := interior_maximal hs (isOpen_interior.inter ho) (show
    x ∈ interior (covered Y) ∩ (covered (Y.erase p))ᶜ from ⟨hi,hd⟩)
  have hs' : x ∈ frontier (closedBall p R) := by
    rw [frontier_closedBall p (by unfold R; linarith [rho_bounds.1])]
    exact hx.1
  exact hs'.2 hi'

theorem clear_ae (hp : p ∈ Y) :
    clear Y p =ᵐ[μH[2]] sphere p R ∩ frontier (covered Y) := by
  refine ae_eq_set.mpr ⟨?_,?_⟩
  · have hh : μH[2] (⋃ q ∈ Y.erase p, sphere p R ∩ sphere q R) = 0 :=
      (measure_biUnion_null_iff (Y.erase p).finite_toSet.countable).mpr
        (fun _ h => sphere_inter_null (Finset.mem_erase.mp h).1.symm)
    refine measure_mono_null (fun x h => ?_) hh
    obtain ⟨q,hq,hs⟩ := clear_near hp h.1 (fun hx => h.2 ⟨h.1.1,hx⟩)
    exact Set.mem_iUnion₂.mpr ⟨q,hq,h.1.1,hs⟩
  · have hh : sphere p R ∩ frontier (covered Y) ⊆ clear Y p :=
      fun _ h => ⟨h.1,fun _ hq => frontier_far h.2 hq⟩
    rw [Set.sdiff_eq_empty.mpr hh,measure_empty]

def sky (Y : Finset Space) (p : Space) := unit ∩ onSphere p R ⁻¹' clear Y p

theorem sky_meas (Y : Finset Space) (p : Space) : MeasurableSet (sky Y p) :=
  unit_meas.inter (((clear_closed Y p).preimage
    (by unfold onSphere; fun_prop : Continuous (onSphere p R))).measurableSet)

theorem sky_image (Y : Finset Space) (p : Space) : onSphere p R '' sky Y p = clear Y p := by
  refine Set.Subset.antisymm (by rintro _ ⟨n,hn,rfl⟩; exact hn.2) ?_
  intro x hx
  have he : ‖x-p‖ = R := by rw [← dist_eq_norm]; exact mem_sphere.mp hx.1
  have ht : onSphere p R (direction (x-p)) = x := by rw [onSphere,← he,radial_id,sub_add_cancel]
  have hr : 0 < R := by unfold R; linarith [rho_bounds.1]
  exact ⟨_,⟨unit_mem (norm_pos_iff.mp (he.trans_gt hr)),show
    onSphere p R (direction (x-p)) ∈ clear Y p from ht.symm ▸ hx⟩,ht⟩

theorem surface_area (hp : p ∈ Y) :
    (surface Y).real (skin {p}) = 4*π*R^2*angular.real (sky Y p) := by
  have hr : 0 < R := by unfold R; linarith [rho_bounds.1]
  rw [skin_single,surface,surfaceMeasure,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by positivity),measureReal_restrict_apply isClosed_sphere.measurableSet,
    ← measureReal_congr (clear_ae hp),← sky_image Y p]
  exact scaled_area p hr Set.inter_subset_left

end Oler.Power
