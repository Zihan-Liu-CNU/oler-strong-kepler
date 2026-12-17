module

public import Verified.InteriorCell

/-! Any point of a closed Voronoi face bounds its circumradius. For active triples the bound is strict at the foot. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text Kepler.Geom

theorem radius_le {V : Set Space} {k : ℕ} {l : List Space} (hp : Kepler.Packing V)
    (hb : barV V k l) {x : Space} (hx : x ∈ voronoiList V l) :
    hl l ≤ dist (hdV l) x := by
  let T := setOfList l
  let c := circumcenter T
  have hu : ∀ u ∈ T, dist x u = dist (hdV l) x := by
    intro u hu
    rw [dist_comm (hdV l)]
    exact Eq.symm (show dist x (hdV l) = dist x u from Set.mem_sInter.mp
      (AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS V l (BARV_SUBSET V k l hb)
        (mem_affineSpan ℝ hx)) (bis (hdV l) u) ⟨u,hu,rfl⟩)
  have hc : ∀ u ∈ T, dist c u = hl l := fun u hu =>
    (OAPVION2 _ (BARV_AFFINE_INDEPENDENT V l k hp hb) u hu).symm
  rw [HL_EQ_DIST0 V k _ hp hb,dist_comm (hdV l)]
  apply AFFINE_HULL_PROJECTION_DIST_LE T x (hdV l) c (x - c)
    (HD_IN_SET_OF_LIST l (by rw [hb.1];omega)) (by abel) (BARV_CIRCUMCENTER_EXISTS V l k hp hb)
  intro u h z h'
  have hx' := congrArg (fun t : ℝ => t^2) ((hu u h).trans (hu z h').symm)
  have hc' := congrArg (fun t : ℝ => t^2) ((hc u h).trans (hc z h').symm)
  simp only [dist_eq_norm,norm_sub_sq_real] at hx' hc'
  rw [← inner_eq_dot,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm x,
    real_inner_comm c u,real_inner_comm x z,real_inner_comm c z]
  linarith only [hx',hc']

variable {e : Edge} {X : Set Point} {p : Point}

theorem triple_short (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (hp : e.Regular X p) (hb : barV (site '' X) 2 [site e.left,site e.right,site p]) :
    Kepler.Text.hl [site e.left,site e.right,site p] < √2 :=
  (radius_le (pack hx) hb (triple_vor (e.regular_face hx hl hr hp) hp.touch)).trans_lt
    (axis_lt hp.inside)

end Oler.KeplerLink
