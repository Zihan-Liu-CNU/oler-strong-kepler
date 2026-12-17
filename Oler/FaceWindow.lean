module

public import Oler.FlatCut

/-! Generate a reflection window for every wall, with exact transported charge. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

namespace System
variable {K : Set Space} (D : System K) (m : Family) {i : Wall} {t C R : ℝ} {X : Finset Space}

theorem one_window (hr : K ⊆ closedBall 0 R) (ht : 1 ≤ t) (hx : Fits K t X)
    (hc : Covered (D.bad m.B R t) C) (hi : i ∈ D.walls) :
    ∃ w : Window, w.area = volume.real (D.base m.B t i) ∧ w.error ≤ C * Panel.cost m.B ∧
      (m.core D.body ht hx).xi (D.piece m.B t i) = w.charge := by
  have ht' : 0 < t := by linarith
  let f := i.frame t
  let K' := f ⁻¹' dilate K t
  have hk' : Body K' := local_body D.body ht _ _
  have he : dilate K' 1 = K' := by simp [dilate]
  have hy : UnitSet (X.image f.symm) := unit_image hx.1 _
  have hy' : (↑(X.image f.symm) : Set Space) ⊆ K' := by
    intro y h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    change f (f.symm z) ∈ dilate K t
    rw [f.apply_symm_apply]
    exact hx.2 hz
  obtain ⟨a,ha⟩ := split_pack hy (fun y h => D.half ht' hi (hy' h))
  have hX : a.X.image f = X := by
    rw [ha,Finset.image_image]
    simp [Function.comp_def]
  have hfit : Fits K' 1 a.X :=
    ⟨original_pack a,by change (a.X : Set Space) ⊆ dilate K' 1; rw [he,ha];exact hy'⟩
  let c := m.core hk' (le_refl 1) hfit
  let g : Panel m := {
    a := a, K := K', t := 1, c := c, eq := rfl, regular := m.regular _ _
    U := D.base m.B t i
    closed := D.closed _ _ _
    finite := D.prism_finite hr ht' m.large i
    bounded := D.base_finite hr ht' m.large i
    flat := D.flat c ht' m.large hi he rfl
    inside := by rw [he];exact D.inside ht' m.large }
  refine ⟨g.window,rfl,g.error ((hc.pre f).mono (D.border_in hr ht m.large hi)),?_⟩
  have hf : MeasurePreserving f volume volume := shift_volume _ _
  have h := m.transport (hk := D.body) (ht := ht) (hx := hx) (hk' := hk') (ht' := le_refl 1)
      (hy := hfit) f hf he hX
  have heq : f ⁻¹' D.piece m.B t i = prism (D.base m.B t i) m.B := by
    ext z
    change f.symm (f z) ∈ prism (D.base m.B t i) m.B ↔ _
    rw [f.symm_apply_apply]
  rw [h,VectorMeasure.map_apply _ hf.measurable (D.measurable _ _ _),heq]
  rfl

end System
end Oler.Facets
