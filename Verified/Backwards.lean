module

public import Verified.Reconstruct

/-! Recover actual interior and boundary records for an incident cell in edge-first order. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text Kepler.Geom

variable {e : Edge} {X : Set Point} {p q : Point}

theorem recover_four (hx : Packing X)
    (hb : barV (site '' X) 3 [site e.left,site e.right,site p,site q])
    (h : hl [site e.left,site e.right,site p,site q] < √2) :
    mcell4 (site '' X) [site e.left,site e.right,site p,site q] ∈ region e '' e.core X := by
  obtain ⟨hp,hq,h₁,h₂,h₃,h₄,hn⟩ := data_four hb
  obtain ⟨z,hz,hi,ht⟩ := short_slice (e := e) hx hb h rfl (by simp [setOfList])
  refine ⟨({p,q},z),⟨hz,Or.inr ⟨hi,p,hp,q,hq,h₁,h₂,h₃,h₄,hn,rfl,
    ht p (by simp [setOfList]),ht q (by simp [setOfList])⟩⟩,?_⟩
  rw [mcell4,ite_eq_left h,hull_four e h₁ h₂ h₃ h₄ hn]

theorem recover_three (hx : Packing X)
    (hb : barV (site '' X) 3 [site e.left,site e.right,site p,site q])
    (h : hl (truncateSimplex 2 [site e.left,site e.right,site p,site q]) < √2 ∧
      √2 ≤ hl [site e.left,site e.right,site p,site q])
    (hm : mxi (site '' X) [site e.left,site e.right,site p,site q] ∈
      voronoiList (site '' X) (truncateSimplex 2 [site e.left,site e.right,site p,site q]))
    (hd : dist (site e.left) (mxi (site '' X) [site e.left,site e.right,site p,site q]) = √2) :
    mcell3 (site '' X) [site e.left,site e.right,site p,site q] ∈ region e '' e.core X := by
  obtain ⟨hp,_,h₁,h₂,_⟩ := data_four hb
  have hb' := TRUNCATE_SIMPLEX_BARV _ 2 3 _ hb (by norm_num)
  have h' := h.1
  have he := (TRUNCATE_SIMPLEX_EXPLICIT_2 (site e.left) (site e.right) (site p) (site q)).2
  rw [he] at hb' hm h'
  obtain ⟨y,hy,hi,ht⟩ := short_slice (e := e) hx hb' h' rfl (by simp [setOfList])
  obtain ⟨z,hz,hw,hu,hv⟩ := slice (e := e) (BARV_SUBSET _ _ _ hb')
    (by simp [setOfList]) (by simp [setOfList]) hm hd.le
  have hnorm := hv.mpr hd
  have hne : y ≠ z := by rintro rfl; exact hi.ne hnorm
  have htz := hu p (by simp [setOfList])
  have hlab : p ∈ e.labels X := ⟨hp,h₁,h₂,y,hy,z,hz,hne,ht p (by simp [setOfList]),htz⟩
  refine ⟨({p},z),⟨hz,Or.inl ⟨hnorm,p,hlab,rfl,htz⟩⟩,?_⟩
  rw [mcell3,ite_eq_left h,he,hw,hull_three e h₁ h₂]

theorem explicit_list {V : Set Space} {l : List Space} (hb : barV V 3 l)
    (hl : site e.left = l.getD 0 0) (hr : site e.right = l.getD 1 0) :
    ∃ p q, l = [site e.left, site e.right,site p,site q] := by
  obtain ⟨a,b,c,d,rfl⟩ := BARV_3_EXPLICIT V l hb
  obtain ⟨p,rfl⟩ := site_surj c
  obtain ⟨q,rfl⟩ := site_surj d
  exact ⟨p,q,by rw [hl,hr]; rfl⟩

end Oler.KeplerLink
