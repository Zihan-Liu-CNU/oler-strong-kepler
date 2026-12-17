module

public import Verified.Incidence
public import Kepler.Text.Packing.LeafCell.EdgeFirst4
public import Kepler.Text.Packing.LeafCell.EdgeFirst23

/-! From a Voronoi incidence in the doubled coordinates to a tight point in the edge bisector disk. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text Kepler.Geom
variable {X : Set Point} {e : Edge} {T : Set Space} {w : Space}

theorem site_sq (p q : Point) : dist (site p) (site q)^2 = 4*d2 p q := by
  rw [site_dist,mul_pow,sq_sqrt (by rw [← loc_sq]; positivity)]
  ring

theorem slice (hs : T ⊆ site '' X) (hl : site e.left ∈ T) (hr : site e.right ∈ T)
    (hw : w ∈ voronoiSet (site '' X) T) (hd : dist (site e.left) w ≤ √2) :
    ∃ z ∈ e.face X, w = site (0,z) ∧
      (∀ p, site p ∈ T → e.tight p z) ∧ (‖z‖ = e.m ↔ dist (site e.left) w = √2) := by
  obtain ⟨u,rfl⟩ := site_surj w
  have near : ∀ v ∈ T, ∀ y ∈ site '' X, dist v (site u) ≤ dist y (site u) := by
    intro v hv y hy
    have h : site u ∈ voronoiClosed (site '' X) v := Set.mem_sInter.mp hw _ ⟨v,hv,rfl⟩
    rw [dist_comm,dist_comm y]
    exact h y hy
  have ht : ∀ p, site p ∈ T → d2 p u = d2 e.left u := by
    intro p hp
    have hh := le_antisymm (near _ hp _ (hs hl)) (near _ hl _ (hs hp))
    linarith only [site_sq p u,site_sq e.left u,congrArg (fun t : ℝ => t^2) hh]
  have he := ht _ hr
  simp only [d2,left,right,zero_sub,norm_neg] at he
  have h0 : u.1 = 0 := (mul_eq_zero.mp (show e.a*u.1 = 0 by nlinarith only [he])).resolve_left
    (by linarith [e.amin])
  obtain ⟨a,z⟩ := u
  change a = 0 at h0
  subst a
  have hL : d2 e.left (0,z) = e.a^2 + ‖z‖^2 := by simp [d2,left]
  have hq := site_sq e.left (0,z)
  rw [hL] at hq
  have hrho : (√2)^2 = 2 := sq_sqrt (by norm_num)
  refine ⟨z,⟨?_,?_⟩,rfl,fun p hp => (ht p hp).trans hL,?_⟩
  · nlinarith only [e.radii,hq,hrho,e.mpos,norm_nonneg z,pow_le_pow_left₀ dist_nonneg hd 2]
  · intro p hp
    have hn := near _ hl _ (mem_image_of_mem site hp)
    linarith only [hq,site_sq p (0,z),pow_le_pow_left₀ dist_nonneg hn 2]
  · constructor
    · intro hz
      apply (sq_eq_sq₀ dist_nonneg (sqrt_nonneg _)).mp
      rw [hz] at hq
      linarith only [hq,e.radii,hrho]
    · intro hw'
      apply (sq_eq_sq₀ (norm_nonneg _) e.mpos.le).mp
      rw [hw'] at hq
      linarith only [hq,e.radii,hrho]

theorem small_center {l : List Space} {k : ℕ} {V : Set Space} (hp : Kepler.Packing V)
    (hb : barV V k l) (hd : Kepler.Text.hl l < √2) :
    ∃ w ∈ voronoiList V l, dist (hdV l) w < √2 := by
  refine ⟨_,CIRCUMCENTER_IN_VORONOI_SET _ _ hp (BARV_SUBSET _ _ _ hb)
    (BARV_AFFINE_INDEPENDENT _ _ _ hp hb) hd,?_⟩
  rwa [dist_comm,← HL_EQ_DIST0 V k l hp hb]

end Oler.KeplerLink
