module
import all Kepler.Text.Packing.Grutoti.CapWedgeVol
import all Kepler.Text.Packing.PA21.ConvexBisector

public import Verified.RecordCell

/-! The closed and open dihedral wedges differ only on two null planes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text Kepler.Geom
variable {u v a b : Space}

theorem disjoint_lune (h : ¬Kepler.Geom.Coplanar {u,v,a,b}) :
    Disjoint ({u,v} : Set Space) ({a,b} : Set Space) := by
  obtain ⟨_,h₁,h₂,h₃,h₄,_⟩ := p21_ne_of_notCoplanar h
  rw [Set.disjoint_left]
  simp [h₁,h₂,h₃,h₄]

theorem no_plane (hn : ¬nullSet (convexHull ℝ ({u,v,a,b} : Set Space))) :
    ¬Kepler.Geom.Coplanar {u,v,a,b} := by
  rintro ⟨x,y,z,h⟩
  apply hn
  exact p23_coplanar_affineSpan_null (p23_coplanar_triple x y z)
    (convexHull_min h (affineSpan ℝ ({x,y,z} : Set Space)).convex)

theorem side_null (u v a : Space) :
    ∀ᵐ y ∂(volume : Measure Space), y ∉ affGe {u,v} {a} := by
  rw [ae_iff]
  simp only [not_not,ofPred_mem_eq]
  exact p23_coplanar_affineSpan_null (p23_coplanar_triple u v a)
    (fun _ h => p23_mem_affineSpan_of_affGe h)

theorem lune_vol (h : ¬Kepler.Geom.Coplanar {u,v,a,b}) (hd : 0 ≤ dihV u v a b) :
    3/2 * volume.real (ball u 1 ∩ affGe {u,v} {a,b}) = dihV u v a b := by
  have hm : volume (ball u 1 ∩ affGe {u,v} {a,b}) = volume (ball u 1 ∩ affGt {u,v} {a,b}) := by
    apply measure_congr
    filter_upwards [side_null u v a,side_null u v b] with x ha hb
    refine ⟨fun hx => ⟨hx.1,?_⟩,fun hx => ⟨hx.1,p23_affGt_sub_affGe _ _ hx.2⟩⟩
    by_contra hn
    exact (p23_affGe_split hx.2 hn).elim ha hb
  rw [measureReal_def,hm,volume_ball_affGt_simple (by norm_num) h,
    ENNReal.toReal_ofReal (by positivity)]
  ring

end Oler.KeplerLink
