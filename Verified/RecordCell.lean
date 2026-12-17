module

public import Verified.Crossing

/-! Every core record is a genuine nonzero Marchal cell. This statement does not require any nonlinear or archive certificate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text
variable {X : Set Point} {e : Edge} {p : Point} {z : Plane} {r : Record}

theorem boundary_cell (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (hz : z ∈ e.face X) (he : ‖z‖ = e.m) (hp : p ∈ e.labels X) (ht : e.tight p z) :
    region e ({p},z) ∈ mcellSet (site '' X) := by
  have hreg := e.regular_of_cut hx.1 hl hr ⟨hp.1,hp.2.1,hp.2.2.1⟩ (e.label_active hx.1 hl hr hp)
  have hn : z ≠ e.foot p := by
    intro h
    exact hreg.inside.ne (h ▸ he)
  have hb := triple_bar hx hl hr hreg hz ht hn
  have hs := triple_short hx.1 hl hr hreg hb
  rw [hull_three e hp.2.1 hp.2.2.1]
  exact cross_point (pack hx.1) (sat hx) hb hs (triple_vor hz ht) (axis_eq he)

theorem record_cell (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) : region e r ∈ mcellSet (site '' X) := by
  rcases h.2 with ⟨he,p,hp,hm,ht⟩|⟨hi,p,hp,q,hq,h₁,h₂,h₃,h₄,hn,hm,ht,hu⟩
  · have hh := boundary_cell hx hl hr h.1 he hp ht
    rwa [← hm] at hh
  · have hh := interior_cell hx hl hr ⟨hp,h₁,h₂⟩ ⟨hq,h₃,h₄⟩ hn h.1 hi ht hu
    rwa [← hm] at hh

/-- Compatibility of dihedral conventions is separated from the cell construction. -/
def AngleIdentity : Prop := ∀ (X : Set Point) (e : Edge), Saturated X → e.left ∈ X →
  e.right ∈ X → ∀ r ∈ e.core X, ∀ E ∈ e.pairs r, ∀ u v, imageSites E = {u,v} →
    dihX (site '' X) (region e r) (u,v) = dihedral (e.shape r) E

theorem match_record (ang : AngleIdentity) (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) : Match X e r :=
  ⟨record_cell hx hl hr h,ang X e hx hl hr r h⟩

end Oler.KeplerLink
