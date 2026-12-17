module

public import Verified.Rescale
public import Kepler.Text.Packing.CountSpheres.Assembly
public import Kepler.Nli.Certs.Tier1Diet.IntervalTrans1D2DClose

/-! The analytic input to the spherical Voronoi bound is supplied here by kernel-checked interval inequalities. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Kepler.Text Kepler.Nli.Tier1Diet.IntervalTrans1D2DClose

theorem bank : packIneqDefAP22 := by
  refine ⟨⟨bank_6096597438b_proved,?_⟩,packIneqAWAZLDCD_proved,bank_1965189142a_proved,?_⟩
  · intro x _ _
    norm_num [lfun,h0]
  · intro x y a b c d hx _ _ _ _ _ _ _ _ _ _ _
    unfold lfunY1 lfun h0
    norm_num
    linarith only [hx]

end Oler.KeplerLink
