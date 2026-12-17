module

public import Verified.FaceRadius

/-! The unique spherical crossing along a Voronoi segment identifies the third-order Marchal point, including equality at the last endpoint. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text Kepler.Geom

theorem segment_only {a b c x y : Space} {r : ℝ} (ha : dist c a < r)
    (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b)
    (hd : dist c x = r) (he : dist c y = r) : x = y := by
  have ht : Wbtw ℝ a x y ∨ Wbtw ℝ a y x := by
    rw [segment_eq_image'] at hx hy
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    simpa only [vadd_eq_add,add_comm _ a] using
      wbtw_or_wbtw_smul_vadd_of_nonneg a (b-a) hu.1 hv.1
  by_contra hne
  rw [dist_comm] at hd he ha
  rcases ht with h|h
  · have hh : Sbtw ℝ a x y := ⟨h,fun h => ha.ne (h ▸ hd),hne⟩
    have hf := hh.dist_lt_max_dist c
    rw [hd,he,max_eq_right ha.le] at hf
    exact lt_irrefl _ hf
  · have hh : Sbtw ℝ a y x := ⟨h,fun h => ha.ne (h ▸ he),Ne.symm hne⟩
    have hf := hh.dist_lt_max_dist c
    rw [hd,he,max_eq_right ha.le] at hf
    exact lt_irrefl _ hf

theorem face_segment {V : Set Space} {l : List Space} (hp : Kepler.Packing V)
    (hs : saturated V) (hb : barV V 2 l) (hh : hl l < √2)
    {x : Space} (hx : x ∈ voronoiList V l) :
    ∃ L, barV V 3 L ∧ truncateSimplex 2 L = l ∧
      x ∈ segment ℝ (omegaListN V L 2) (omegaListN V L 3) := by
  have hc : omegaList V l ∈ voronoiList V l := by
    rw [XNHPWAB1 _ _ _ hp hb hh]
    exact CIRCUMCENTER_IN_VORONOI_SET _ _ hp (BARV_SUBSET _ _ _ hb)
      (BARV_AFFINE_INDEPENDENT _ _ _ hp hb) hh
  rw [VORONOI_LIST_EQ_UNION_CONVEX_HULL_FACETS _ _ _ _ hp hs hb (by norm_num) hc] at hx
  obtain ⟨_,⟨L,⟨hL,ht⟩,rfl⟩,hw⟩ := Set.mem_sUnion.mp hx
  refine ⟨L,hL,ht,?_⟩
  obtain ⟨a,b,c,d,rfl⟩ := BARV_3_EXPLICIT V L hL
  obtain ⟨u,hu,_,_⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT _ _ hp hs hL
  have h3 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN _ _ _ 3 3 hp hs hL le_rfl le_rfl
  rw [TRUNCATE_SIMPLEX_EXPLICIT_3,hu,Set.mem_singleton_iff] at h3
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 a b c d).2] at ht
  rw [hu,convexHull_pair] at hw
  rw [OMEGA_LIST_TRUNCATE_2,h3,ht]
  exact hw

theorem cross_point {V : Set Space} {l : List Space} (hp : Kepler.Packing V) (hs : saturated V)
    (hb : barV V 2 l) (hh : hl l < √2) {x : Space} (hx : x ∈ voronoiList V l)
    (hd : dist (hdV l) x = √2) :
    convexHull ℝ (setOfList l ∪ {x}) ∈ mcellSet V := by
  obtain ⟨L,hL,ht,hw⟩ := face_segment hp hs hb hh hx
  refine ⟨3,L,?_,hL⟩
  obtain ⟨a,b,c,d,rfl⟩ := BARV_3_EXPLICIT _ _ hL
  have h2 : hl (truncateSimplex 2 [a,b,c,d]) < √2 := ht.symm ▸ hh
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 a b c d).2] at ht
  subst l
  have ha : dist (hdV [a,b,c,d]) (omegaListN V [a,b,c,d] 2) < √2 := by
    rw [OMEGA_LIST_TRUNCATE_2,XNHPWAB1 _ _ _ hp hb hh]
    rw [HL_EQ_DIST0 _ _ _ hp hb,dist_comm] at hh
    exact hh
  obtain ⟨w,hu,_,hr⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT _ _ hp hs hL
  have h3 := OMEGA_LIST_N_IN_VORONOI_LIST_GEN _ _ _ 3 3 hp hs hL le_rfl le_rfl
  rw [TRUNCATE_SIMPLEX_EXPLICIT_3,hu,Set.mem_singleton_iff] at h3
  have he : √2 ≤ hl [a,b,c,d] := by
    have hm := (mem_segment_iff_wbtw.mp hw).dist_le_max_dist (hdV [a,b,c,d])
    rw [dist_comm x,dist_comm (omegaListN _ _ 2),dist_comm (omegaListN _ _ 3),h3] at hm
    change dist (hdV [a,b,c,d]) x = √2 at hd
    rw [hd,← hr,le_max_iff] at hm
    exact hm.resolve_left ha.not_ge
  obtain ⟨u,hsu,hd',rfl⟩ := MXI_EXPLICIT _ _ a b c d hs hp hL rfl h2 he
  rw [← BumpP4.MCELL3,mcell3,ite_eq_left (And.intro h2 he),
    (TRUNCATE_SIMPLEX_EXPLICIT_2 a b c d).2,segment_only ha hw hsu hd hd']

end Oler.KeplerLink
