module

public import Oler.PowerAxial

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge
namespace Axial
variable {Y : Finset Space} {e : Edge} {u : ℝ} {y : Plane}

theorem inward (hy : y ≠ 0) (hx : loc (u,y) ∈ K e Y) :
    y ∈ C e Y ∧ |u|/e.a + ‖y‖/e.m < 1 := by
  obtain ⟨_,z,a,⟨h,_⟩,hs⟩ := hx
  have hb := (Finset.mem_filter.mp (show L e ∈ supp Y a by simp [hs])).2
  have hd := (Finset.mem_filter.mp (show H e ∈ supp Y a by simp [hs])).2
  have he := h.empty (by simp [hs])
  rw [hs] at he
  have hl := he.on (L e) (by simp)
  have hr := he.on (H e) (by simp)
  obtain ⟨r,rfl⟩ := bisector e z (hl.trans hr.symm)
  rw [(radial e r).1] at hl
  have hsum := h.restrict_sum a (fun _ ht => ht)
  have hh := h.restrict_sum (fun p => a p • (p-loc (0,r))) (fun p ht => by simp [ht])
  rw [hs,sum_pair (ne e)] at hsum
  rw [hs,sum_pair (ne e),h.repr,weights_eq] at hh
  let t := 1-(a (L e)+a (H e))
  have ht : 0 < t := by
    refine lt_of_le_of_ne (sub_nonneg.mpr (hsum.trans_le h.mass)) fun hz => hy ?_
    rw [show y = t • r from hh.2,← hz,zero_smul]
  have hR := h.boundary (by rw [← hsum]; exact (sub_pos.mp ht).ne)
  have hm : ‖r‖ = e.m := by
    apply (sq_eq_sq₀ (norm_nonneg _) e.mpos.le).mp
    linarith only [hl,hR,R_sq,e.radii]
  have ht' : ‖y‖/e.m = t := by
    apply (div_eq_iff e.mpos.ne').mpr
    calc
      ‖y‖ = ‖t • r‖ := congrArg norm hh.2
      _ = _ := by rw [norm_smul,hm,Real.norm_eq_abs,abs_of_pos ht]
  constructor
  · intro p hp
    have hnorm : (e.m/‖y‖) • y = r := by
      rw [← inv_div,ht',show y = t • r from hh.2,inv_smul_smul₀ ht.ne']
    rw [hnorm,dist_comm,dist_eq_norm]
    apply (sq_le_sq₀ Rpos.le (norm_nonneg _)).mp
    rw [← hR]
    exact he.far _ hp
  · rw [ht',hh.1,abs_mul,abs_of_pos (ap e),mul_div_cancel_left₀ _ (ap e).ne']
    dsimp [t]
    rw [← lt_sub_iff_add_lt,abs_lt]
    constructor <;> linarith only [hb,hd]

end Axial

end Oler.Power
