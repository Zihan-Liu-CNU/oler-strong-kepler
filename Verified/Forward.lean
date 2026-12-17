module

public import Verified.FaceRank

/-! Tight labels give nondegenerate ordered Voronoi flags in the scaled packing. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text Kepler.Geom

variable {X : Set Point} {e : Edge} {p q : Point} {z : Plane}

theorem to_vor {l : List Space} (hz : z ∈ e.face X)
    (ht : ∀ u ∈ setOfList l, ∃ p, u = site p ∧ e.tight p z) :
    site (0,z) ∈ voronoiList (site '' X) l := by
  apply Set.mem_sInter.mpr
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨p,rfl,hp⟩ := ht u hu
  rintro _ ⟨q,hq,rfl⟩
  rw [dist_comm,dist_comm _ (site q),site_dist,site_dist]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hp.le.trans (hz.2 q hq))) (by norm_num)

theorem axis_vor (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X) :
    site (0,0) ∈ voronoiList (site '' X) [site e.left,site e.right] := by
  have hz : (0:Plane) ∈ e.face X := by
    refine ⟨by simpa using e.mpos.le,fun p hp => ?_⟩
    rw [← sub_nonneg,← slack_eq]
    by_cases h : p = e.left
    · rw [h,left_zero]
    by_cases h' : p = e.right
    · rw [h',right_zero]
    exact (e.center_strict hx hl hr ⟨hp,h,h'⟩).le
  apply to_vor hz
  simp only [setOfList,List.mem_cons,List.not_mem_nil,or_false,Set.mem_ofPred_eq]
  rintro _ (rfl|rfl)
  · exact ⟨_,rfl,(e.tight_iff _ _).mpr (e.left_zero _)⟩
  · exact ⟨_,rfl,(e.tight_iff _ _).mpr (e.right_zero _)⟩

theorem triple_vor (hz : z ∈ e.face X) (ht : e.tight p z) :
    site (0,z) ∈ voronoiList (site '' X) [site e.left,site e.right,site p] := by
  apply to_vor hz
  simp only [setOfList,List.mem_cons,List.not_mem_nil,or_false,Set.mem_ofPred_eq]
  rintro _ (rfl|rfl|rfl)
  · exact ⟨_,rfl,(e.tight_iff _ _).mpr (e.left_zero _)⟩
  · exact ⟨_,rfl,(e.tight_iff _ _).mpr (e.right_zero _)⟩
  · exact ⟨_,rfl,ht⟩

theorem quad_vor (hz : z ∈ e.face X) (ht : e.tight p z) (hu : e.tight q z) :
    site (0,z) ∈ voronoiList (site '' X) [site e.left,site e.right,site p,site q] := by
  apply to_vor hz
  simp only [setOfList,List.mem_cons,List.not_mem_nil,or_false,Set.mem_ofPred_eq]
  rintro _ (rfl|rfl|rfl|rfl)
  · exact ⟨_,rfl,(e.tight_iff _ _).mpr (e.left_zero _)⟩
  · exact ⟨_,rfl,(e.tight_iff _ _).mpr (e.right_zero _)⟩
  · exact ⟨_,rfl,ht⟩
  · exact ⟨_,rfl,hu⟩

theorem strict_dist (hs : 0 < e.slack p z) :
    dist (site (0,z)) (site e.left) ≠ dist (site (0,z)) (site p) := by
  rw [dist_comm,dist_comm _ (site p)]
  intro he
  have h := site_sq e.left (0,z)
  rw [he,site_sq] at h
  rw [slack_eq] at hs
  linarith only [hs,h,show d2 e.left (0,z) = e.a^2 + ‖z‖^2 by simp [left,d2]]

theorem axis_bar (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X) :
    barV (site '' X) 1 [site e.left,site e.right] := by
  refine grutoti_barV _ _ _ (sat hx) (pack hx.1) (mem_image_of_mem site hl)
    (mem_image_of_mem site hr) (fun h => e.distinct (site_inj h)) ?_
  rw [half_axis,show √2 = rho by rfl]
  nlinarith [e.radii,e.amin,e.mpos,rho_sq,rho_bounds.1]

theorem triple_bar (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (hp : e.Regular X p) (hz : z ∈ e.face X) (ht : e.tight p z) (hne : z ≠ e.foot p) :
    barV (site '' X) 2 [site e.left,site e.right,site p] := by
  have hb := axis_bar hx hl hr
  have hs : setOfList [site e.left,site e.right,site p] ⊆ site '' X := by
    intro u hu
    simp [setOfList] at hu
    rcases hu with rfl|rfl|rfl
    · exact mem_image_of_mem _ hl
    · exact mem_image_of_mem _ hr
    · exact mem_image_of_mem _ hp.extra.1
  have hv := triple_vor hz ht
  have hf := triple_vor (e.regular_face hx.1 hl hr hp) hp.touch
  have hrank := rank_one hv hf (fun hh => hne (congrArg Prod.snd (site_inj hh)))
  have hd := face_drop hs (by intro u hu; simp [setOfList] at hu ⊢;tauto)
    (Set.nonempty_of_mem hv) (axis_vor hx.1 hl hr) (by simp [setOfList])
    (strict_dist (e.center_strict hx.1 hl hr hp.extra))
  rw [AFF_DIM_VORONOI_LIST _ _ _ hb] at hd
  apply extend_flag hb (v := site p)
  refine ⟨by simp,hs,?_⟩
  change affDim (voronoiList _ [site e.left,site e.right,site p]) + (3:ℤ) = 4
  omega

end Oler.KeplerLink
