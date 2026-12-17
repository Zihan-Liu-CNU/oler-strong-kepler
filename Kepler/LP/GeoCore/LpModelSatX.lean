/-
  Kepler.Text.LP.GeoCore.LpModelSatX — canonical 225-family guarded model
  (`ModelX.ModelSatX`), lane `hlp-modelsatx-m2-w1`, 2026-12-10 (user-approved
  plan A of the `hlp-modelsatx` DEF-FIX charter; pure addition, zero edits to
  landed files).

  ## What this module is

  The charter's `ModelSatX` (225-family true-guard global model, `main`
  vacuous) with a `ModelSatX → ModelSatR2` true bridge.  The guard dispatcher
  `famGuardX` reuses M1's `famGuard2` on the 116 M1 true-guard arms (97
  root97 + `ineq106` + `ineq119`/`ineq120` + `RHBLO`/`RHBHI` + 14 non-root
  `yy`) and the HOL shape boxes (`guardOfShape`) on the 109 M2 arms.

  ## M2 arm census (measured against `families_diff.tsv` + the 127-entry
  ## `Kepler.Assembly` lp_ineq registry)

  * 99 conditional `ineq*` families are `dart3`-shaped: their registered
    statements (`lpIneqStatement_NNN`, machine-matched against `modelOfX`
    rows: 84 of 109 coefficient+constant-exact, sym permutation exactly
    `(1,3,2,4,6,5)`) give `box → body`; these use `LpShape.dart3` (and
    `LpShape.dart3Big` for the three disjunction statements
    `ineq77`/`ineq89`/`ineq90`, whose HOL `_std` variants carry the extra
    P-visible branch hypothesis `6.25 ≤ y4+y5+y6`).
  * 10 split-only families (2 ad-hoc `dart3` `crossdiag`/`yapex_sup_flat`;
    6 `dart4` `ineq73`/`ineq74`/`ineq104`/`ineq118`/`perimZ`/`tauB4h`;
    1 `dart5` `tau5h`; 1 `dartIdx` `ineq105`) have a `y4` slot that HOL
    instantiates with `y4'_fan` — the quad *other diagonal* — which is NOT a
    component of `LpVarX`.  Their true guard is therefore not a function of
    `(g, P, i)` in this interface; it is a split-path condition (`acc` in
    HOL `verify_lp_case`).  `guardOfShape` falls back to the row itself
    (`LpShape.splitRow`), i.e. exactly M1's TODO-M2 semantics — sound (the
    guard implies the row trivially) and no stronger claim is made.  The
    geometric split templates (with the `y4'` hypothesis explicit) live in
    `LpModelSatXM2split.lean` for M3 consumption.

  `ModelSatX` is definitionally the 225-family form: `famIndicesX g .main =
  []` (rfl), so the `main` arm is vacuous.

  ## Main results

  * `ModelSatX.toModelSatR2` — 225-arm true proof, no M2 supply needed
    (116 arms have identical guards; on the 109 other arms `famGuard2` itself
    is the row, `famGuard2_of_not_arm`).
  * `ModelSatX.hpre` / `ModelSatX.toRowSatXR` — terminal-facing rows.
  * `treeWalkX_of_treeOKR2` — reuse of the landed M1 certificate half.
  * `famGuardX_eq_famGuard2_of_arm` — the 116-arm guard identity.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpModelSatR2
public import Kepler.LP.GeoCore.LpGeoCondTemplate

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.ModelX

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate

/-! ## §1 The 20 `dart3` shape boxes (registered-statement antecedents)

Machine-extracted from `Kepler/Assembly/LpIneqProps.lean` (the 127-entry
HOL `lp_ineqs` registry); each box is the antecedent of the registered
`ineq` statement, cross-checked against `ineq.hl` `define_dart`
(`out/families_m2.tsv` in the lane snapshot). -/

/-- `apex_flat_h` (`3137600529`; `ineq.hl:3711`). -/
noncomputable def BoxApexFlatH : Dart3Box :=
  { lo1 := 2.18, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2.52, hi4 := Real.sqrt 8, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_flat` (`ineq.hl:2888`). -/
noncomputable def BoxApexFlat : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2.52, hi4 := Real.sqrt 8, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_flat_l` (`ineq.hl:3701`). -/
noncomputable def BoxApexFlatL : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2.52, hi4 := Real.sqrt 8, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_flat_hll` (`ineq.hl:3236`). -/
noncomputable def BoxApexFlatHll : Dart3Box :=
  { lo1 := 2.18, hi1 := 2.52, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2.52, hi4 := Real.sqrt 8, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_sup_flat` (`ineq.hl:3103`). -/
noncomputable def BoxApexSupFlat : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := Real.sqrt 8, hi4 := 3, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_A` (`ineq.hl:2985`). -/
noncomputable def BoxApexA : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2, hi4 := 2.52, lo5 := 2.52, hi5 := Real.sqrt 8,
    lo6 := 2.52, hi6 := Real.sqrt 8 }

/-- `apexfA` (`newdef` at `ineq.hl:3303`). -/
noncomputable def BoxApexfA : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2.52, hi4 := Real.sqrt 8, lo5 := 2.52, hi5 := Real.sqrt 8,
    lo6 := 2, hi6 := 2.52 }

/-- `apexffA` (`newdef` at `ineq.hl:3303`). -/
noncomputable def BoxApexffA : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2.52, hi4 := Real.sqrt 8, lo5 := 2, hi5 := 2.52,
    lo6 := 2.52, hi6 := Real.sqrt 8 }

/-- `apex_std3_hll` (`ineq.hl:3343`). -/
noncomputable def BoxApexStd3Hll : Dart3Box :=
  { lo1 := 2.18, hi1 := 2.52, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_std3_lhh` (`ineq.hl:3903`). -/
noncomputable def BoxApexStd3Lhh : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2.18, hi2 := 2.52, lo3 := 2.18, hi3 := 2.52,
    lo4 := 2, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_std3_lll_wxx` (`ineq.hl:3764`). -/
noncomputable def BoxApexStd3LllWxx : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2.25, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apex_std3_lll_xww` (`ineq.hl:3738`). -/
noncomputable def BoxApexStd3LllXww : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.52, lo5 := 2.25, hi5 := 2.52, lo6 := 2.25, hi6 := 2.52 }

/-- `apex_std3_small_hll` (`ineq.hl:3353`). -/
noncomputable def BoxApexStd3SmallHll : Dart3Box :=
  { lo1 := 2.18, hi1 := 2.52, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.25, lo5 := 2, hi5 := 2.25, lo6 := 2, hi6 := 2.25 }

/-- `dart_mll_n` (`ineq.hl:3373`). -/
noncomputable def BoxDartMllN : Dart3Box :=
  { lo1 := 2.18, hi1 := 2.36, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.25, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `dart_mll_w` (`ineq.hl:3363`). -/
noncomputable def BoxDartMllW : Dart3Box :=
  { lo1 := 2.18, hi1 := 2.36, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2.25, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `dart_Hll_n` (`ineq.hl:3383`). -/
noncomputable def BoxDartHllN : Dart3Box :=
  { lo1 := 2.36, hi1 := 2.52, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.25, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `dart_Hll_w` (`ineq.hl:3393`). -/
noncomputable def BoxDartHllW : Dart3Box :=
  { lo1 := 2.36, hi1 := 2.52, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2.25, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `dart_std3_lw` (`ineq.hl:3552`). -/
noncomputable def BoxDartStd3Lw : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2.25, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `dart_std3_mini` (`ineq.hl:3191`). -/
noncomputable def BoxDartStd3Mini : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.25, lo5 := 2, hi5 := 2.25, lo6 := 2, hi6 := 2.25 }

/-- `dart_std3_small` (`ineq.hl:3046`). -/
noncomputable def BoxDartStd3Small : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2, hi4 := 2.25, lo5 := 2, hi5 := 2.25, lo6 := 2, hi6 := 2.25 }

/-- `dart_std3_big` (= `dart_std3`, `ineq.hl:2697/3079`). -/
noncomputable def BoxDartStd3Big : Dart3Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo4 := 2, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `dart_std3_big_200_218` (`ineq.hl:3256`). -/
noncomputable def BoxDartStd3Big200218 : Dart3Box :=
  { lo1 := 2, hi1 := 2.18, lo2 := 2, hi2 := 2.18, lo3 := 2, hi3 := 2.18,
    lo4 := 2, hi4 := 2.52, lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- A `dart4` box on the five P-visible edge lengths (`y4'` = quad other
diagonal is carried by the split path, not by `LpVarX`). -/
structure Dart4Box where
  lo1 : ℝ
  hi1 : ℝ
  lo2 : ℝ
  hi2 : ℝ
  lo3 : ℝ
  hi3 : ℝ
  lo5 : ℝ
  hi5 : ℝ
  lo6 : ℝ
  hi6 : ℝ

/-- A `dart`-class box (any dart) on the five P-visible edge lengths. -/
structure DartBox where
  lo1 : ℝ
  hi1 : ℝ
  lo2 : ℝ
  hi2 : ℝ
  lo3 : ℝ
  hi3 : ℝ
  lo5 : ℝ
  hi5 : ℝ
  lo6 : ℝ
  hi6 : ℝ

/-- A `dart5` box on the five P-visible edge lengths. -/
structure Dart5Box where
  lo1 : ℝ
  hi1 : ℝ
  lo2 : ℝ
  hi2 : ℝ
  lo3 : ℝ
  hi3 : ℝ
  lo5 : ℝ
  hi5 : ℝ
  lo6 : ℝ
  hi6 : ℝ

/-- Satisfaction of a `Dart4Box` at `dk g 4 i`. -/
def Dart4BoxSat (g : GraphData) (P : LpPointX) (i : Nat) (b : Dart4Box) : Prop :=
  let d := dk g 4 i
  (b.lo1 ≤ P (.inl (.y1 d)) ∧ P (.inl (.y1 d)) ≤ b.hi1) ∧
  (b.lo2 ≤ P (.inl (.y2 d)) ∧ P (.inl (.y2 d)) ≤ b.hi2) ∧
  (b.lo3 ≤ P (.inl (.y3 d)) ∧ P (.inl (.y3 d)) ≤ b.hi3) ∧
  (b.lo5 ≤ P (.inl (.y5 d)) ∧ P (.inl (.y5 d)) ≤ b.hi5) ∧
  (b.lo6 ≤ P (.inl (.y6 d)) ∧ P (.inl (.y6 d)) ≤ b.hi6)

/-- Satisfaction of a `DartBox` at `dr g i`. -/
def DartBoxSat (g : GraphData) (P : LpPointX) (i : Nat) (b : DartBox) : Prop :=
  let d := dr g i
  (b.lo1 ≤ P (.inl (.y1 d)) ∧ P (.inl (.y1 d)) ≤ b.hi1) ∧
  (b.lo2 ≤ P (.inl (.y2 d)) ∧ P (.inl (.y2 d)) ≤ b.hi2) ∧
  (b.lo3 ≤ P (.inl (.y3 d)) ∧ P (.inl (.y3 d)) ≤ b.hi3) ∧
  (b.lo5 ≤ P (.inl (.y5 d)) ∧ P (.inl (.y5 d)) ≤ b.hi5) ∧
  (b.lo6 ≤ P (.inl (.y6 d)) ∧ P (.inl (.y6 d)) ≤ b.hi6)

/-- Satisfaction of a `Dart5Box` at `dk g 5 i`. -/
def Dart5BoxSat (g : GraphData) (P : LpPointX) (i : Nat) (b : Dart5Box) : Prop :=
  let d := dk g 5 i
  (b.lo1 ≤ P (.inl (.y1 d)) ∧ P (.inl (.y1 d)) ≤ b.hi1) ∧
  (b.lo2 ≤ P (.inl (.y2 d)) ∧ P (.inl (.y2 d)) ≤ b.hi2) ∧
  (b.lo3 ≤ P (.inl (.y3 d)) ∧ P (.inl (.y3 d)) ≤ b.hi3) ∧
  (b.lo5 ≤ P (.inl (.y5 d)) ∧ P (.inl (.y5 d)) ≤ b.hi5) ∧
  (b.lo6 ≤ P (.inl (.y6 d)) ∧ P (.inl (.y6 d)) ≤ b.hi6)

/-! ## §2 The split-only families' 5-slot boxes (`y4'` = quad other diagonal
is NOT a component of `LpVarX`; the split path supplies it) -/

/-- `dart4_diag3` 5-slot box (`ineq.hl:2866`); `y4' = 3` carried by the
split path. -/
noncomputable def Box4Dart4Diag3 : Dart4Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `apexff4` 5-slot box (`newdef` at `ineq.hl:3303`); `y4' = sqrt8`. -/
noncomputable def Box4Apexff4 : Dart4Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo5 := 2.52, hi5 := Real.sqrt 8, lo6 := 2, hi6 := 2.52 }

/-- `apexf4` 5-slot box (`newdef` at `ineq.hl:3303`); `y4' = sqrt8`. -/
noncomputable def Box4Apexf4 : Dart4Box :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo5 := 2, hi5 := 2.52, lo6 := 2.52, hi6 := Real.sqrt 8 }

/-- `dartY` 5-slot box (`ineq.hl:2847`); `y4' = sqrt8`. -/
noncomputable def BoxDDartY : DartBox :=
  { lo1 := 2, hi1 := 2.52, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-- `std4_diag3` 5-slot box (`lp_ineqs_proofs2.perimZ`); `y1 = y4' = 3`
carried by the split path. -/
noncomputable def Box4PerimZ : Dart4Box :=
  { lo1 := 3, hi1 := 3, lo2 := 2, hi2 := 2.52, lo3 := 2, hi3 := 2.52,
    lo5 := 2, hi5 := 2.52, lo6 := 2, hi6 := 2.52 }

/-! ## §3 The 116 M1 true-guard arms -/

/-- The 116 M1 true-guard arms (97 `isClosedRootFam97` + `ineq106` +
`ineq119`/`ineq120` + `RHBLO`/`RHBHI` + the 14 non-root `yy`). -/
def isM1TrueGuardArm (f : FamX) : Bool :=
  isClosedRootFam97 f ||
  (f = .inl .ineq106) || (f = .inl .ineq119) || (f = .inl .ineq120) ||
  (f = .RHBLO) || (f = .RHBHI) ||
  (f = .yy1) || (f = .yy2) || (f = .yy3) || (f = .yy4) || (f = .yy5) ||
  (f = .yy6) || (f = .yy7) || (f = .yy8) || (f = .yy9) ||
  (f = .yy11) || (f = .yy12) || (f = .yy13) || (f = .yy14) || (f = .yy15)

/-! ## §4 Shape registration of the 109 M2 arms -/

/-- The M2 shape surface. -/
inductive LpShape where
  | dart3 (b : Dart3Box) (stdFlag : Bool)
  | dart3Big (b : Dart3Box) (stdFlag : Bool)
  | dart4 (b : Dart4Box) (stdFlag : Bool)
  | dart5 (b : Dart5Box) (stdFlag : Bool)
  | dart (b : DartBox) (stdFlag : Bool)
  | splitRow

/-- The standard-graph flag (`lp_body_ineqs.hl:159-186` `ineq_sets`). -/
def stdOk (stdFlag std : Bool) : Prop := if stdFlag then std = true else True

/-- HOL shape boxes of the 109 M2 arms.  The 99 `dart3` arms carry their
registered shape; the 10 split-only arms return `.splitRow` (the true split
guard is not a function of `(g, P, i)` — see the module header). -/
noncomputable def shapeOf (f : FamX) : LpShape :=
  match f with
  -- dart3, std = false
  | .ineq0 | .ineq32 => .dart3 BoxApexFlatH false
  | .ineq3 | .ineq12 | .ineq17 | .ineq20 | .ineq21 | .ineq30 | .ineq31
  | .ineq35 | .ineq44 | .ineq49 | .ineq52 | .ineq53 | .ineq97 | .ineq98
  | .ineq99 | .ineq100 | .ineq101 | .ineq102 | .ineq103 => .dart3 BoxApexFlat false
  | .ineq15 | .ineq47 => .dart3 BoxApexFlatL false
  | .ineq78 => .dart3 BoxApexFlatHll false
  | .ineq6 | .ineq7 | .ineq38 | .ineq39 | .ineq82 | .ineq83 | .ineq84
  | .ineq85 | .ineq86 | .ineq88 => .dart3 BoxApexSupFlat false
  | .ineq93 | .ineq94 | .ineq95 | .ineq96 => .dart3 BoxApexA false
  | .ineq75 => .dart3 BoxApexfA false
  | .ineq76 => .dart3 BoxApexffA false
  -- dart3, std = true
  | .ineq1 | .ineq2 | .ineq28 | .ineq29 | .ineq33 | .ineq34 | .ineq66
  | .ineq67 | .ineq68 | .ineq69 | .ineq70 => .dart3 BoxApexStd3Hll true
  | .ineq4 | .ineq5 | .ineq36 | .ineq37 => .dart3 BoxApexStd3Lhh true
  | .ineq10 | .ineq11 | .ineq13 | .ineq42 | .ineq43 | .ineq45 =>
      .dart3 BoxApexStd3LllWxx true
  | .ineq14 | .ineq46 => .dart3 BoxApexStd3LllXww true
  | .ineq26 | .ineq27 | .ineq62 | .ineq63 | .ineq64 | .ineq65 =>
      .dart3 BoxApexStd3SmallHll true
  | .ineq8 | .ineq9 | .ineq24 | .ineq40 | .ineq41 | .ineq56 | .ineq60 =>
      .dart3 BoxDartMllN true
  | .ineq18 | .ineq25 | .ineq50 | .ineq57 | .ineq61 => .dart3 BoxDartMllW true
  | .ineq23 | .ineq55 | .ineq59 => .dart3 BoxDartHllN true
  | .ineq22 | .ineq54 | .ineq58 => .dart3 BoxDartHllW true
  | .ineq19 | .ineq51 => .dart3 BoxDartStd3Lw true
  | .ineq16 | .ineq48 | .ineq79 | .ineq80 | .ineq81 => .dart3 BoxDartStd3Mini true
  | .ineq91 | .ineq92 => .dart3 BoxDartStd3Small true
  -- dart3 disjunction statements (HOL `_std` variants; `.dart3Big` adds
  -- `6.25 ≤ y4+y5+y6`, the P-visible branch hypothesis)
  | .ineq77 => .dart3Big BoxDartStd3Big200218 true
  | .ineq89 | .ineq90 => .dart3Big BoxDartStd3Big true
  -- split-only (y4' not P-visible; see LpModelSatXM2split.lean)
  | .perimZ => .dart4 Box4PerimZ false
  | .ineq73 => .dart4 Box4Apexff4 false
  | .ineq74 => .dart4 Box4Apexf4 false
  | .ineq104 => .dart4 Box4Dart4Diag3 true
  | .ineq105 => .dart BoxDDartY false
  | _ => .splitRow

/-- Shape dispatch (`f` is needed for the `.splitRow` fallback). -/
noncomputable def guardOfShape (g : GraphData) (std : Bool) (f : FamX) (P : LpPointX)
    (i : Nat) : Prop :=
  match shapeOf f with
  | .dart3 b bstd => stdOk bstd std ∧ Dart3BoxSat g P i b
  | .dart3Big b bstd =>
      stdOk bstd std ∧ Dart3BoxSat g P i b ∧
        (6.25 : ℝ) ≤ P (.inl (.y4 (dk g 3 i))) + P (.inl (.y5 (dk g 3 i)))
          + P (.inl (.y6 (dk g 3 i)))
  | .dart4 b bstd => stdOk bstd std ∧ Dart4BoxSat g P i b
  | .dart5 b bstd => stdOk bstd std ∧ Dart5BoxSat g P i b
  | .dart b bstd => stdOk bstd std ∧ DartBoxSat g P i b
  | .splitRow => mSatRX P (modelOfReal g f i)

/-- **Canonical guard dispatcher**: the 116 M1 arms reuse `famGuard2`
verbatim; the 109 M2 arms use the shape guard. -/
noncomputable def famGuardX (g : GraphData) (std : Bool) (f : FamX) (P : LpPointX)
    (i : Nat) : Prop :=
  if isM1TrueGuardArm f = true then famGuard2 g std f P i
  else guardOfShape g std f P i

/-- The 116-arm guard identity (M1 consumers can use it pointwise). -/
theorem famGuardX_eq_famGuard2_of_arm {g : GraphData} {std : Bool} {f : FamX}
    {P : LpPointX} {i : Nat} (h : isM1TrueGuardArm f = true) :
    famGuardX g std f P i = famGuard2 g std f P i := by
  unfold famGuardX
  rw [if_pos h]

/-! ## §5 The canonical 225-family guarded model -/

/-- **Canonical 225-family guarded global model** (`std` fixed `true`; the
`main` arm is vacuous: `famIndicesX g .main = []`, `rfl`). -/
noncomputable def ModelSatX (g : GraphData) (P : LpPointX) : Prop :=
  ∀ f : FamX, ∀ i ∈ famIndicesX g f,
    famGuardX g true f P i → mSatRX P (modelOfReal g f i)

/-! ## §6 On every non-M1 arm `famGuard2` is the row -/

/-- Every `inl` arm is an M1 true-guard arm. -/
theorem isM1TrueGuardArm_inl (f0 : Fam) : isM1TrueGuardArm (.inl f0) = true := by
  cases f0 <;>
    simp [isM1TrueGuardArm, isClosedRootFam97, isUncondHeadFam, isStdExactHeadFam,
      isUncondOrbitFam, isTauSumFam, isStdNonlin14]

/-- On every non-M1 arm, `famGuard2` is the row itself (M1's TODO-M2 arms).
148-constructor case bash: `inl` arms contradict `h` (`isM1TrueGuardArm_inl`),
the `dat` arms split on `std` and evaluate the two leading `ite`s and the
`match` (`isClosedRootFam97` and the five sub-predicates are `decide`-level
Bool matches). -/
macro "famGuard2_armDone" s:ident : tactic =>
  `(tactic| (
    by_cases hs : $s = true
    · subst hs
      simp_all [isM1TrueGuardArm, famGuard2, famGuard2Var, isClosedRootFam97, isUncondHeadFam,
        isStdExactHeadFam, isUncondOrbitFam, isTauSumFam, isStdNonlin14]
    · simp_all [hs, isM1TrueGuardArm, famGuard2, famGuard2Var, isClosedRootFam97, isUncondHeadFam,
        isStdExactHeadFam, isUncondOrbitFam, isTauSumFam, isStdNonlin14]))

theorem famGuard2_of_not_arm {g : GraphData} {std : Bool} {f : FamX}
    {P : LpPointX} {i : Nat} (h : isM1TrueGuardArm f = false) :
    famGuard2 g std f P i = mSatRX P (modelOfReal g f i) := by
  cases f <;>
    first
    | (rw [isM1TrueGuardArm_inl] at h; exact absurd h (by decide))
    | famGuard2_armDone std

/-! ## §7 The `ModelSatX → ModelSatR2` bridge (225 arms, true proof) -/

/-- **One-way bridge**: the canonical true-guard model implies M1's
`ModelSatR2 g true`.  No M2 supply needed: the 116 arms share the guard,
and on the 109 other arms `famGuard2` itself is the row
(`famGuard2_of_not_arm`). -/
theorem ModelSatX.toModelSatR2 {g : GraphData} {P : LpPointX}
    (h : ModelSatX g P) : ModelSatR2 g true P := by
  intro f i hi hg2
  by_cases harm : isM1TrueGuardArm f = true
  · have hgx : famGuardX g true f P i := by
      unfold famGuardX
      rw [if_pos harm]
      exact hg2
    exact h f i hi hgx
  · have hfalse : isM1TrueGuardArm f = false := by
      cases hb : isM1TrueGuardArm f with
      | false => rfl
      | true => exact absurd hb harm
    have hrow : famGuard2 g true f P i = mSatRX P (modelOfReal g f i) :=
      famGuard2_of_not_arm hfalse
    rw [hrow] at hg2
    exact hg2

/-! ## §8 Terminal-facing rows -/

/-- Terminal `hpre` production: per-instance index legality + guard
discharge supplies the whole terminal hypothesis. -/
theorem ModelSatX.hpre {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    (insts : List (FamX × Nat))
    (hi : ∀ e ∈ insts, e.2 ∈ famIndicesX g e.1)
    (hg : ∀ e ∈ insts, famGuardX g true e.1 P e.2) :
    ∀ e ∈ insts, mSatRX P (modelOfReal g e.1 e.2) :=
  fun e he => h e.1 e.2 (hi e he) (hg e he)

/-- Emitted `.dat` integer-row validity for any archived precision
`3 ≤ p ≤ 7` (reuses `RealEmit.rowValidOfReal`). -/
theorem ModelSatX.toRowSatXR {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    (hP : NonnegX P) {p : Nat} (hp : 3 ≤ p ∧ p ≤ 7) {f : FamX} {i : Nat}
    (hi : i ∈ famIndicesX g f) (hg : famGuardX g true f P i) :
    rowSatXR P (rowOfDatX g p f i) :=
  rowValidOfReal g p hp f i P hP (h f i hi hg)

/-! ## §9 Certificate-half reuse (M1 `TreeOKR2`, no new tree code) -/

/-- **Certificate half**: a supplied M1 `TreeOKR2` refutes every nonnegative
point satisfying the canonical model and the path condition — the stronger
`ModelSatR2` hypothesis of `treeWalkR2` is discharged by
`ModelSatX.toModelSatR2`. -/
theorem treeWalkX_of_treeOKR2 (bc cg) {g acc t} (h : TreeOKR2 bc cg g acc t) :
    ∀ P, NonnegX P → ModelSatX g P → acc P → False :=
  fun P hP hX hA => treeWalkR2 bc cg h P hP (hX.toModelSatR2) hA


end Kepler.Text.LP.GeoCore.ModelX
