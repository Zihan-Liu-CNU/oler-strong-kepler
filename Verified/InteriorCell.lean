module

public import Verified.Forward

/-! The full flag and its unique last point exhibit every four-site record as a Marchal tetrahedron. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text Kepler.Geom

variable {e : Edge} {X : Set Point} {p q : Point} {z : Plane}

theorem quad_bar (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (hp : e.Regular X p) (hq : e.extra X q) (hn : p ≠ q)
    (hz : z ∈ e.face X) (ht : e.tight p z) (hu : e.tight q z) :
    barV (site '' X) 3 [site e.left,site e.right,site p,site q] := by
  have hw := e.foot_strict hx.1 hl hr hp hq hn
  have hne : z ≠ e.foot p := by
    rintro rfl
    exact hw.ne' ((e.tight_iff _ _).mp hu)
  have hb := triple_bar hx hl hr hp hz ht hne
  have hs : setOfList [site e.left,site e.right,site p,site q] ⊆ site '' X := by
    intro u h
    have ha := BARV_SUBSET _ _ _ hb
    by_cases he : u = site q
    · exact he.symm ▸ mem_image_of_mem site hq.1
    apply ha
    simp [setOfList] at h ⊢
    tauto
  have hv := quad_vor hz ht hu
  have hf := triple_vor (e.regular_face hx.1 hl hr hp) hp.touch
  have hd := face_drop hs (by intro u h; simp [setOfList] at h ⊢;tauto)
    (Set.nonempty_of_mem hv) hf (by simp [setOfList]) (strict_dist hw)
  rw [AFF_DIM_VORONOI_LIST _ _ _ hb] at hd
  apply extend_flag hb (v := site q)
  refine ⟨by simp,hs,?_⟩
  change affDim (voronoiList (site '' X) [site e.left,site e.right,site p,site q]) + (4:ℤ) = 4
  rw [affDim,ite_eq_right (Set.nonempty_of_mem hv).ne_empty] at hd ⊢
  omega

theorem axis_square (e : Edge) (z : Plane) :
    dist (site e.left) (site (0,z))^2 = 4*(e.a^2 + ‖z‖^2) := by
  rw [site_sq]
  simp [d2,left]

theorem axis_lt (h : ‖z‖ < e.m) : dist (site e.left) (site (0,z)) < √2 := by
  nlinarith only [axis_square e z,e.radii,norm_nonneg z,h,
    sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg (2:ℝ)]

theorem axis_eq (h : ‖z‖ = e.m) : dist (site e.left) (site (0,z)) = √2 := by
  apply (sq_eq_sq₀ dist_nonneg (sqrt_nonneg _)).mp
  rw [axis_square,h,e.radii,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem interior_cell (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (hp : e.extra X p) (hq : e.extra X q) (hn : p ≠ q)
    (hz : z ∈ e.face X) (hi : ‖z‖ < e.m) (ht : e.tight p z) (hu : e.tight q z) :
    region e ({p,q},z) ∈ mcellSet (site '' X) := by
  have hreg := e.regular_of_cut hx.1 hl hr hp
    (e.interior_active hx.1 hl hr hp.1 hp.2.1 hp.2.2 hi ht)
  have hb := quad_bar hx hl hr hreg hq hn hz ht hu
  obtain ⟨w,hw,_,hd⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT _ _ (pack hx.1) (sat hx) hb
  have hv := quad_vor hz ht hu
  rw [hw,Set.mem_singleton_iff] at hv
  rw [← hv] at hd
  have hh : Kepler.Text.hl [site e.left,site e.right,site p,site q] < √2 := hd.trans_lt (axis_lt hi)
  refine ⟨4,_,?_,hb⟩
  rw [← BumpP4.MCELL4,mcell4,ite_eq_left hh,hull_four e hp.2.1 hp.2.2 hq.2.1 hq.2.2 hn]

end Oler.KeplerLink
