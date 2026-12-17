module

public import Verified.CellMap
public import Oler.Sectors
public import Kepler.Text.Packing.Ox3q1h.RealModel

/-! The cluster correspondence is geometric. All numerical score implications are derived from the external nonlinear inequalities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text

variable {X : Set Point} {e : Edge}

theorem combined_eq (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (he : Bump.critical Marchal.hminus (2*e.a)) :
    e.combined Marchal.hminus X = rho/8 * clusterGamma (site '' X) (imageSites e.ends)
      (cellCluster (site '' X) (imageSites e.ends)) := by
  have ha := turns e (sat hx) (pack hx.1) (mem_image_of_mem site hl) (mem_image_of_mem site hr)
  have hf : (around e (site '' X)).Finite := by
    by_contra hn
    rw [setSum,dite_eq_right hn] at ha
    linarith [pi_pos]
  have hs := sum_records hx hl hr he hf.toFinset hf.coe_toFinset
  rw [crit_all e he,clusterGamma,setSum,dite_eq_left hf]
  rw [setSum,dite_eq_left hf] at ha
  simp only [remainderTerm,Finset.sum_sub_distrib,← Finset.mul_sum,ha] at hs
  rw [combined,sector_linear]
  unfold piece at hs
  linarith only [hs]


theorem scores (hnl : pack_nonlinear_non_ox3q1h) (hox : ox3q1hP25) :
    SaturatedScores Marchal.hminus := by
  intro e X hx hl hr
  have hm := correspondence hx hl hr
  rw [e.records_eq hx hl hr]
  let w := fun _ : Fin 1 => 2*π - e.angleSum (e.core X)
  have hn (i : Fin 1) : 0 ≤ w i := sub_nonneg.mpr (e.angle_bound hx.1 hl hr)
  refine ⟨1,w,⟨hn,by simp [w]⟩,fun r h ht => gamma_nonneg hnl hx hl hr h
    (hm.records r h) ht,fun _ i => e.sector_nonneg (hn i),fun he => ?_⟩
  have h := OXLZLEZ _ hnl hox (pack hx.1) (sat hx) (imageSites e.ends)
  have hp : 0 ≤ e.combined Marchal.hminus X := by
    rw [combined_eq hx hl hr he]
    exact mul_nonneg (by linarith [rho_bounds.1]) h
  simpa [w,combined] using hp

end Oler.KeplerLink
