module

public import Verified.Bank
public import Kepler.Text.Reduction.ContraveningExistence
public import Kepler.Text.Reduction.Elllnyz
public import Kepler.Text.Reduction.NegationMirror

/-! Local annulus version of the final reduction from Kepler.Text.Capstone (Zhuo Zhang, MIT). Uses only the classification, LP and local nonlinear results. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Kepler Kepler.Text Kepler.Geom Kepler.Graphs Kepler.Text.Fan Kepler.Assembly

theorem obstruction (hn : ¬ WeightedKissing) : ∃ V, Contravening V := by
  apply fcdjdot bank
  have hh := mt Rays.weighted_of_shell hn
  unfold Rays.ShellBound at hh
  push Not at hh
  obtain ⟨A,hp,hs,ht⟩ := hh
  refine ⟨_,scaled_packing hp,scaled_shell hs,?_⟩
  exact lt_of_not_ge fun h => ht.not_ge ((local_eq A).mp ((localAnnulusInequalityScriptL _).mpr h))

theorem weighted_of_archive {a : List (fgraph ℕ)}
    (tc : StaticTameClassification a) (hg : AllGoodList a) (lp : LinearProgrammingResultsOn a)
    (hn : LpIneqs) (hm : lp_main_estimate) : WeightedKissing := by
  by_contra h
  obtain ⟨V,hv⟩ := obstruction h
  have hf := contraveningFan V hv
  obtain ⟨L,hL,H,hH,i,y,hy,iso⟩ := tc V hf hv hn hm
  obtain ⟨Y,hY,k|k⟩ := elllnyz L y hL (hg y hy) iso H hH
  · exact lp V hf ⟨hn,hm,y,hy,Y,hY,hypermapIsoTrans i k⟩ hv
  · let W := (fun x => -x) '' V
    have hw : Contravening W := contraveningNegative V hv
    have hf' := contraveningFan W hw
    have i' := hypermapOfFanNeg V hv hf hf'
    have k' := (isoOppositeEq _ _).mp i
    exact lp W hf' ⟨hn,hm,y,hy,Y,hY,hypermapIsoTrans (hypermapIsoTrans i' k') k⟩ hw

end Oler.KeplerLink
