module

public import Oler.PanelCost

/-! Trim each supporting plane by the slacks of the other walls. The resulting prisms are disjoint. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

def basePt (w : Plane) := loc (0,w)
theorem base_isometry : Isometry basePt := by
  apply Isometry.of_dist_eq
  intro p q
  unfold basePt
  rw [dist_eq_norm,loc_dist,d2,sub_self,zero_pow (by decide),zero_add,
    Real.sqrt_sq (norm_nonneg _),dist_eq_norm]
theorem dist_base (x : Space) : dist x (basePt (foot x)) = |level x| := by
  obtain ⟨p,rfl⟩ := Euclid.splitSpace.symm.surjective x
  change dist (loc p) (basePt (foot (loc p))) = |level (loc p)|
  rw [foot_loc,level_loc,basePt,dist_eq_norm,loc_dist,d2,sub_zero,sub_self,norm_zero,
    zero_pow (by decide),add_zero,Real.sqrt_sq_eq_abs]

namespace Wall
def lift (i : Wall) (t : ℝ) (w : Plane) := i.frame t (basePt w)
theorem lift_iso (i : Wall) (t : ℝ) : Isometry (i.lift t) :=
  (i.frame t).isometry.comp base_isometry
theorem lift_eq (i : Wall) (t : ℝ) (w : Plane) : i.h t (i.lift t w) = 0 := by
  rw [lift,i.at_frame,basePt,level_loc]
end Wall

namespace System
variable {K : Set Space} (D : System K) {i j : Wall} {t B R : ℝ}

def base (B t : ℝ) (i : Wall) :=
  {w : Plane | ∀ j ∈ D.walls, i ≠ j → 40*B ≤ j.h t (i.lift t w)}
def piece (B t : ℝ) (i : Wall) :=
  (i.frame t).symm ⁻¹' prism (D.base B t i) B

theorem closed (B t i) : IsClosed (D.base B t i) := by
  rw [base,Set.ofPred_forall]
  refine isClosed_iInter fun j => ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((j.cont t).comp (i.lift_iso t).continuous)

theorem measurable (B t i) : MeasurableSet (D.piece B t i) :=
  (i.frame t).symm.continuous.measurable (prism_closed (D.closed _ _ _) B).measurableSet

theorem anchor (ht : 0 < t) (hb : 1 ≤ B) {w} (hw : w ∈ D.base B t i) :
    i.lift t w ∈ dilate K t := by
  rw [D.scaled ht]
  intro j hj
  by_cases h : i = j
  · rw [← h,i.lift_eq]
  linarith [hw j hj h]

theorem other {z} (hz : foot z ∈ D.base B t i) (hj : j ∈ D.walls) (hn : i ≠ j) :
    40*B - |level z| ≤ j.h t (i.frame t z) := by
  have h := (abs_le.mp (j.lip t (i.lift t (foot z)) (i.frame t z))).2
  rw [Wall.lift,(i.frame t).dist_eq,dist_comm,dist_base] at h
  rw [← show i.lift t (foot z) = i.frame t (basePt (foot z)) from rfl] at h
  linarith [hz _ hj hn]

theorem unique (hb : 1 ≤ B) (t : ℝ) :
    (D.walls : Set Wall).PairwiseDisjoint (D.piece B t) := by
  intro i _ j hj hn
  apply Set.disjoint_left.mpr
  rintro p ⟨h,h'⟩ ⟨_,hj'⟩
  have hu := D.other h hj hn
  have he := j.at_frame t ((j.frame t).symm p)
  rw [(j.frame t).apply_symm_apply] at he
  rw [(i.frame t).apply_symm_apply,he] at hu
  linarith [abs_le.mp hj']

theorem size {R : ℝ} (hr : K ⊆ closedBall 0 R) (ht : 0 < t)
    {x} (hx : x ∈ dilate K t) : ‖x‖ ≤ R*t := by
  obtain ⟨y,hy,rfl⟩ := hx
  have hv := hr hy
  rw [mem_closedBall,dist_zero_right] at hv
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm]
  gcongr

theorem base_finite (hr : K ⊆ closedBall 0 R) (ht : 0 < t) (hb : 1 ≤ B) (i) :
    volume (D.base B t i) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Plane))
    (r := R*t + ‖i.lift t 0‖) (μ := volume)).ne
  apply measure_mono
  intro w hw
  rw [mem_closedBall,← (i.lift_iso t).dist_eq w 0,dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (size hr ht (D.anchor ht hb hw)) le_rfl)

theorem prism_finite (hr : K ⊆ closedBall 0 R) (ht : 0 < t) (hb : 1 ≤ B) (i) :
    volume (prism (D.base B t i) B) ≠ ⊤ := by
  have hs : loc ⁻¹' prism (D.base B t i) B ⊆ Icc (-(8*B)) (8*B) ×ˢ D.base B t i := by
    rintro p ⟨hh,hv⟩
    rw [foot_loc] at hh
    rw [level_loc] at hv
    exact ⟨abs_le.mp hv,hh⟩
  rw [← Slicing.loc_preserving.measure_preimage
    (prism_closed (D.closed B t i) B).measurableSet.nullMeasurableSet,Measure.volume_eq_prod ℝ Plane]
  apply ne_top_of_le_ne_top _ (measure_mono hs)
  rw [Measure.prod_prod,Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (D.base_finite hr ht hb i)
end System
end Oler.Facets
