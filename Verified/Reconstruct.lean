module

public import Verified.Slice

/-! Tetrahedra with a circumcenter strictly inside the disk and three-centre hulls on the circle give actual core records. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text Kepler.Geom

variable {e : Edge} {X : Set Point} {p q : Point}

theorem scaled_hull (S : Set Space) :
    twice '' convexHull ℝ S = convexHull ℝ (twice '' S) := by
  exact (convexHull_smul (2:ℝ) S).symm

theorem hull_four (e : Edge) {p q : Point} (hp : p ≠ e.left) (hp' : p ≠ e.right)
    (hq : q ≠ e.left) (hq' : q ≠ e.right) (hn : p ≠ q) (z : Plane) :
    region e ({p,q},z) = convexHull ℝ (setOfList [site e.left,site e.right,site p,site q]) := by
  have hlist : listOf ({p,q} : Set Point) = {p,q} := by
    apply Finset.coe_injective
    rw [listOf_coe ((Set.finite_singleton q).insert _)]
    simp
  have hs : e.vertices ({p,q},z) = {e.left,e.right,p,q} := by
    ext x
    simp [vertices,ends,hlist]
    tauto
  have hc : (e.vertices ({p,q},z)).card ≠ 3 := by
    rw [hs]
    simp [hp.symm,hp'.symm,hq.symm,hq'.symm,e.distinct,hn]
  simp only [region,shape]
  rw [ite_eq_right hc,hs,scaled_hull]
  congr 1
  ext x
  simp [setOfList,site]

theorem hull_three (e : Edge) {p : Point} (hp : p ≠ e.left) (hp' : p ≠ e.right) (z : Plane) :
    region e ({p},z) = convexHull ℝ (setOfList [site e.left,site e.right,site p] ∪ {site (0,z)}) := by
  have hlist : listOf ({p} : Set Point) = {p} := by
    apply Finset.coe_injective
    rw [listOf_coe (Set.finite_singleton p)]
    simp
  have hs : e.vertices ({p},z) = {e.left,e.right,p} := by simp [vertices,ends,hlist]
  have hc : (e.vertices ({p},z)).card = 3 := by
    rw [hs]
    simp [hp.symm,hp'.symm,e.distinct]
  simp only [region,shape]
  rw [ite_eq_left hc,hs,scaled_hull,Set.union_comm]
  congr 1
  ext x
  simp [setOfList,site]

theorem short_slice {l : List Space} {k : ℕ} (hx : Packing X)
    (hb : barV (site '' X) k l) (hd : hl l < √2)
    (hl : hdV l = site e.left) (hr : site e.right ∈ setOfList l) :
    ∃ z ∈ e.face X, ‖z‖ < e.m ∧ ∀ p, site p ∈ setOfList l → e.tight p z := by
  obtain ⟨w,hw,hd'⟩ := small_center (pack hx) hb hd
  rw [hl] at hd'
  have hm : site e.left ∈ setOfList l := hl ▸ HD_IN_SET_OF_LIST l (by rw [hb.1];omega)
  obtain ⟨z,hz,_,ht,he⟩ := slice (BARV_SUBSET _ _ _ hb) hm hr hw hd'.le
  exact ⟨z,hz,lt_of_le_of_ne hz.1 (mt he.mp hd'.ne),ht⟩

theorem data_four (hb : barV (site '' X) 3 [site e.left,site e.right,site p,site q]) :
    p ∈ X ∧ q ∈ X ∧ p ≠ e.left ∧ p ≠ e.right ∧ q ≠ e.left ∧ q ≠ e.right ∧ p ≠ q := by
  obtain ⟨_,ha,hb',hc,hd,he⟩ := p20k_barV_distinct hb
  have hm := BARV_SUBSET _ _ _ hb
  have hv : ∀ x, site x ∈ setOfList [site e.left,site e.right,site p,site q] → x ∈ X := by
    intro x hx
    exact (site_inj.mem_set_image).mp (hm hx)
  exact ⟨hv p (by simp [setOfList]),hv q (by simp [setOfList]),mt (congrArg site) ha.symm,
    mt (congrArg site) hc.symm,mt (congrArg site) hb'.symm,mt (congrArg site) hd.symm,
    mt (congrArg site) he⟩

end Oler.KeplerLink
