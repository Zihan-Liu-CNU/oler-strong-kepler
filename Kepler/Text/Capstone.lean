/-
  Kepler.Text.Capstone — Top-level Text Pillar Entry (`KeplerText` target).
-/
module

public import Kepler.Text.Defs
public import Kepler.Text.Reduction.Elllnyz
public import Kepler.Text.Reduction.NegationMirror
public import Kepler.Text.Reduction.SurroundedECTC
public import Kepler.Text.Reduction.ContraveningExistence
public import Kepler.Text.Reduction.DensityDevolution
public import Kepler.Text.Local.JejtvgbDirect

@[expose] public section

/-!
# Text Pillar Capstone (`Kepler.Assembly.textCapstone`)

Top-level reduction of the Kepler conjecture (`TheKeplerConjecture`) to the
three computational/analytic interfaces — `StaticTameClassification`,
`GoodLinearProgrammingResults`, and `TheNonlinearInequalities` — mirroring
`kepler_conjecture_with_assumptions` (`the_main_statement.hl:170-251`) and
Section 1 of Hales et al., *A Formal Proof of the Kepler Conjecture* (2017).

## Proof Outline
1. **Density devolution** (`Reduction.DensityDevolution`): reduce
   `TheKeplerConjecture` to the saturated volume-density statement
   `keplerConjecture` (`kcImpTheKc`).
2. **Packing chapter reduction** (`Packing.PackConcl`): assuming
   `¬ keplerConjecture`, `pack_nonlinear_non_ox3q1h`, and `ox3q1hP25`, obtain a
   packing `W ⊆ ballAnnulus` violating `localAnnulusInequality`, hence
   `12 < scriptL W` (`Reduction.SurroundedECTC`).
3. **Contravening packing existence** (`Reduction.ContraveningExistence`):
   apply `fcdjdot` (using `PackIneqDefA`) to obtain a `Contravening` packing
   `V`, which forms a fan `FAN 0 V (ESTD V)` (`contraveningFan`).
4. **Tame classification & mirror disjunction** (`Reduction.Elllnyz`,
   `Reduction.NegationMirror`): classify `(V, ESTD V)` up to graph isomorphism
   against archive `a`, then dispatch both the direct orientation (`V`) and the
   mirror orientation (`(fun v => -v) '' V`) via `elllnyz`, `contraveningNegative`,
   `hypermapOfFanNeg`, and `GoodLinearProgrammingResults`.

Under Lean `v4.36.0` (`module` + 5-pillar layout), both `Kepler.Assembly.textCapstone`
and `Kepler.the_kepler_conjecture_e2e` satisfy True Standard Three:
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `native_decide`).
-/

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

/-- **Text Pillar Capstone** (HOL `kepler_conjecture_with_assumptions`,
`the_main_statement.hl:170-251`): reduces `TheKeplerConjecture` to
`StaticTameClassification`, `GoodLinearProgrammingResults`, and
`TheNonlinearInequalities`. -/
theorem textCapstone : TextCapstone := by
  intro a ⟨hTC, ⟨hAllGood, hLPR⟩, hNL⟩
  obtain ⟨hpnn, hox3, _hmnt, hlpineq, hpacka⟩ := hNL
  have hmain : lp_main_estimate := Kepler.Text.Local.JejtvgbDirect.lp_main_estimate_proved
  refine kcImpTheKc ?_
  by_contra hneg
  -- Packing chapter conclusion: ¬keplerConjecture yields W ⊆ ballAnnulus with scriptL W > 12.
  obtain ⟨W, hWp, hWsub, hWlai⟩ := PACKING_CHAPTER_MAIN_CONCLUSION_discharged hneg hpnn hox3
  have hW12 : 12 < scriptL W := by
    by_contra hle
    exact hWlai ((localAnnulusInequalityScriptL W).mpr (not_lt.1 hle))
  -- Normalize to a contravening packing V and form its ESTD fan.
  obtain ⟨V, hcV⟩ := fcdjdot hpacka ⟨W, hWp, hWsub, hW12⟩
  have hfanV : FAN 0 V (ESTD V) := contraveningFan V hcV
  -- Tame classification produces a GoodList graph L isomorphic to an entry y ∈ a.
  obtain ⟨L, hL, Hg, hHgIs, hIsoFanHg, y, hyA, hyL⟩ :=
    hTC V hfanV hcV hlpineq hmain
  -- ELLLNYZ splits graph isomorphism into direct vs. opposite hypermap isomorphism.
  obtain ⟨Hy, hHyIs, hbr1 | hbr2⟩ :=
    elllnyz L y hL (hAllGood y hyA) hyL Hg hHgIs
  · -- Direct orientation: refute Contravening V via linear programming on y.
    exact hLPR V hfanV ⟨hlpineq, hmain, ⟨y, hyA, ⟨Hy, hHyIs,
      hypermapIsoTrans hIsoFanHg hbr1⟩⟩⟩ hcV
  · -- Mirror orientation: negate V to conjugate hypermapOfFan to oppositeHypermap.
    have hnegV : Contravening ((fun v => -v) '' V) := contraveningNegative V hcV
    have hfanN : FAN 0 ((fun v => -v) '' V) (ESTD ((fun v => -v) '' V)) :=
      contraveningFan _ hnegV
    have hfn : HypermapIso
        (hypermapOfFan 0 ((fun v => -v) '' V) (ESTD ((fun v => -v) '' V)) hfanN)
        (oppositeHypermap (hypermapOfFan 0 V (ESTD V) hfanV)) :=
      hypermapOfFanNeg V hcV hfanV hfanN
    have hop : HypermapIso (oppositeHypermap (hypermapOfFan 0 V (ESTD V) hfanV))
        (oppositeHypermap Hg) := (isoOppositeEq _ _).mp hIsoFanHg
    exact hLPR _ hfanN ⟨hlpineq, hmain, ⟨y, hyA, ⟨Hy, hHyIs,
      hypermapIsoTrans (hypermapIsoTrans hfn hop) hbr2⟩⟩⟩ hnegV

end Kepler.Assembly
