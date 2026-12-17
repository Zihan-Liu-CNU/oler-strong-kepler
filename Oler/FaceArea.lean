module

public import Oler.FaceWindow

/-! Sharp surface budget by Lipschitz projection of disjoint patches. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

namespace System
variable {K : Set Space} (D : System K) {i : Wall} {t B R : ℝ}

def patch (B t : ℝ) (i : Wall) := (fun x : Space => t • x) ⁻¹' D.piece B t i ∩ frontier K

theorem patch_meas (B t i) : MeasurableSet (D.patch B t i) :=
  ((show Measurable (fun x : Space => t • x) by fun_prop) (D.measurable B t i)).inter
    isClosed_frontier.measurableSet

theorem shadow (ht : 0 < t) (hb : 1 ≤ B) (hi : i ∈ D.walls) :
    D.base B t i ⊆ (fun x => foot ((i.frame t).symm (t • x))) '' D.patch B t i := by
  intro w hw
  obtain ⟨x,hx,he⟩ := D.anchor ht hb hw
  change t • x = i.lift t w at he
  have hz : i.h 1 x = 0 := by
    have h := i.scale t x
    rw [he,i.lift_eq] at h
    exact (mul_eq_zero.mp h.symm).resolve_left ht.ne'
  have hf : x ∈ frontier K := ⟨subset_closure hx,fun h => (D.strict hi h).ne' hz⟩
  have he' : (i.frame t).symm (t • x) = basePt w := by
    rw [he,Wall.lift,(i.frame t).symm_apply_apply]
  refine ⟨x,⟨?_,hf⟩,by dsimp only; rw [he',basePt,foot_loc]⟩
  change (i.frame t).symm (t • x) ∈ prism (D.base B t i) B
  rw [he',basePt]
  exact ⟨by rw [foot_loc];exact hw,by rw [level_loc];simp; linarith⟩

theorem face_area (ht : 0 < t) (hb : 1 ≤ B) (hi : i ∈ D.walls)
    (hf : μH[2] (frontier K) ≠ ⊤) :
    volume.real (D.base B t i) ≤ (π/4)*(μH[2] : Measure Space).real (D.patch B t i)*t^2 := by
  let f := fun x : Space => foot ((i.frame t).symm (t • x))
  let a : NNReal := ⟨t,ht.le⟩
  have hh : LipschitzWith a f := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    refine (foot_dist _ _).trans ?_
    rw [(i.frame t).symm.dist_eq,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos ht,dist_eq_norm]
    exact le_rfl
  have hu := hh.hausdorffMeasure_image_le (d := 2) (by norm_num) (D.patch B t i)
  rw [ENNReal.rpow_two] at hu
  have he := (Transverse.plane_measure (D.base B t i)).trans
    ((measure_mono (D.shadow ht hb hi)).trans hu)
  have hp : μH[2] (D.patch B t i) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (measure_mono Set.inter_subset_right)
  have hm := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hp) he
  rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity)] at hm
  change 4/π * volume.real (D.base B t i) ≤ t^2*(μH[2] : Measure Space).real (D.patch B t i) at hm
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hm
  linarith only [hm]

theorem area_sum (hr : K ⊆ closedBall 0 R) (hr' : 0 < R) (ht : 0 < t) (hb : 1 ≤ B) :
    ∑ i ∈ D.walls, volume.real (D.base B t i) ≤ S K * t^2 := by
  have hf : μH[2] (frontier K) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) Rays.unit_finite)
    (frontier_bound D.body hr' hr)
  have hd : (D.walls : Set Wall).PairwiseDisjoint (D.patch B t) := by
    intro i hi j hj hn
    exact Set.disjoint_left.mpr fun _ h g =>
      Set.disjoint_left.mp (D.unique hb t hi hj hn) h.1 g.1
  have hs : (⋃ i ∈ D.walls, D.patch B t i) ⊆ frontier K :=
    iUnion₂_subset fun _ _ => Set.inter_subset_right
  apply (Finset.sum_le_sum (s := D.walls) (fun _ hi => D.face_area ht hb hi hf)).trans
  rw [← Finset.sum_mul,← Finset.mul_sum,← measureReal_biUnion_finset hd
    (fun i _ => D.patch_meas B t i) (fun _ _ => ne_top_of_le_ne_top hf
      (measure_mono Set.inter_subset_right)),S,surfaceMeasure,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by positivity),measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (measureReal_mono hs hf)
    (by positivity)) (sq_nonneg _)
end System
end Oler.Facets
