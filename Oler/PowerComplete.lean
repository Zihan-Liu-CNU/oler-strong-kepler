module

public import Oler.PowerAxEnd
public import Oler.Facets

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Edge Axial

theorem pair_formula : PairFormula := by
  intro Y v w D
  let X := Y.image (align D.F)
  let e := D.F.e
  have he : act (align D.F) (two v w) = two (L e) (H e) := by
    simp [act,two,align_left,align_right,L,H,e]
  have h : Good e X := ⟨Circular.unit_image D.unit _,he ▸ D.pair.iso (align D.F)⟩
  have hv := D.pair.body_volume (align D.F) D.unit
  have hl := D.pair.omega_iso (align D.F) D.unit v
  have hr := D.pair.omega_iso (align D.F) D.unit w
  have ht := D.pair.theta_iso (align D.F) D.unit (by simp [two]) (by simp [two]) (frame_ne D.F)
  rw [he] at hv hl hr ht
  rw [align_left] at hl ht
  rw [align_right] at hr ht
  have ho : omega Y (two v w) v + omega Y (two v w) w = 4*N e X*(1-e.a/R) := by
    rw [← hl,← hr]
    exact omega_value h
  have hd : theta Y (two v w) v w = 2*N e X := ht.symm.trans (theta_value h)
  have hb : volume.real (body Y (two v w)) = 2*N e X*e.a*e.m^2/3 := hv.symm.trans (volume_K h)
  rw [score_two D.pair rfl (frame_ne D.F),hb,ho,hd,axis_length D.F,sector]
  dsimp [e]
  ring

/-- A mesh for every finite unit-separated packing, compatible with deletion
and all Euclidean isometries. -/
def geometricMeshes : Circular.GeometricMeshes := family pair_formula

/-- The two local bounds provide the certificate for each finite mesh. -/
theorem of_scores (hw : WeightedKissing) (hs : SaturatedScores Marchal.hminus) : Theorem11 := by
  let g := geometricMeshes
  exact Circular.Family.full_bound {
    B := g.B, large := g.large, n := g.n, m := g.m
    cert := fun Y hy =>
      ⟨hw, Marchal.hminus, Marchal.bounds.1.le, hs, g.cells Y hy, g.edges Y hy⟩
    regular := g.regular, locality := g.locality, natural := g.natural }

end Oler.Power
