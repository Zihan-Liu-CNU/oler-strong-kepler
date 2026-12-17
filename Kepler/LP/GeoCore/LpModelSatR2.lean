/-
  Kepler.Text.LP.GeoCore.LpModelSatR2 — TRUE-guard twin of `ModelSatR`
  (`famGuard2` / `ModelSatR2` / `TreeOKR2` / `TerminalRefutedR2`), lane
  `hlp-cert2-bridge-m1-w1`, 2026-12-09 (user-approved M0+M1 parallel launch;
  this is the M1 bridge fork, pure addition).

  ## Why a twin (design input: `hlp-strongmodel-scope-w1` §1.2 / §2.3)

  The landed `famGuard` (`LpModelSatR.lean:51-58`) falls back to
  `mSatRX P (modelOfReal g f i)` (the row statement itself) on every
  non-root family, so `ModelSatR` carries no information there and the
  WO-3 bridge target `LpArchiveCertifiedR` is refutable (HLP-X2R-NO-GO).
  The fix adopted by the scope lane (`MIXED-A+D`) is a NEW guarded model
  whose every family arm carries its TRUE semantic precondition, with
  branch-family guards discharged along the `TreeOKR2` split path
  (`bc` / `acc`) — exactly the shape of HOL `verify_lp_case`
  (`prove_flyspeck_lp.hl:865-980`) and of the conditional body lemmas
  registered in `lp_body_ineqs_data.hl`.

  ## The true-guard arms (aligned with the HOL registry; no invention)

  * root97 (`isClosedRootFam97`): `True` (54 uncond heads + 8 std exact +
    13 uncond orbit + 8 tau_sum + 14 std nonlin).
  * `.inl .ineq106` (HOL `3020140039`, `dartX`): combinatorial graph
    condition `3 < face length` (P-independent, decidable).
  * `.RHBLO` / `.RHBHI`: `P (yn (dr g i).1) ⋚ 109/50` (yn = 2.18 branch,
    HOL `verify_218` / `split218_lemma`).
  * `.inl .ineq119` / `.inl .ineq120` (HOL `3862621143 revised` /
    `4240815464 a`, shape `dart_std4`, `lp_body_ineqs_data.hl:91-92`):
    the y-box `y5, y6, y8, y9 ≤ 2.52` at the 4-dart `dk g 4 i` — the exact
    hypothesis of HOL `ineq119_tauVEF` / `ineq120_tauVEF`
    (`lp_ineqs_quads-compiled.hl:64-67 / :132-145`).
  * the 123 remaining self-referential families (14 `yy` minus `yy10`,
    5 ad-hoc, `ineq0`-`ineq70`, `ineq73`-`ineq74`, `ineq75`-`ineq86`,
    `ineq88`-`ineq105`, `ineq118`): row-self-reference, EXPLICITLY listed
    (no catch-all: exhaustiveness makes inventory drift a compile error),
    each marked `TODO-M2` — their per-family boxes/branch conditions are
    the M2 supply work, aligned with `lp_body_ineqs_data.hl` shape names.
  * `.main`: vacuous (`famIndicesX g .main = []`; the lnsum row is the
    root path condition `MainSatX`, not a model row).

  ## Guard variants (M0 datum)

  V1 = 4-bound box guard on the quad families (see `dartStd4Box`); V2 =
  `True` guard + all instances (`std` only).  Both compile; `famGuard2` is
  the ONE-LINE switch (`famGuard2Var false` / `true`).  M0 (lane
  `hlp-cert2-scope-m0-w1`) certified the 4-bound box form on D1
  (core INFEASIBLE, exact Farkas certificate) and ruled out the full
  9-component box form (FEASIBLE_MIP — certificate half false); the V1/V2
  guard-semantics selection itself remains pending M0's two-variant sweep
  — do not pre-select here.  `modelSatR2Var_false_of_true` shows the
  switch is monotone: V2 obligations pointwise imply V1.

  ## Main results

  * `ModelSatR2.hpre` / `ModelSatR2.toRowSatXR` — terminal-facing rows.
  * `mSatRX_y8hi_bound` / `mSatRX_y9hi_bound` /
    `dartStd4Box_hi89_of_modelSatR2` — the y8/y9 half of the `dart_std4`
    box is EXACTLY the root bound rows (`y8_hi`/`y9_hi`, rhs = 63/25 =
    2.52); first free supply block for the M2 geo half (multiplier shape
    matches M0's symbolic Farkas chains: root rows with coefficient 1).
  * `treeWalkR2 : TreeOKR2 bc cg g acc t → ∀ P, NonnegX P → ModelSatR2 g true P →
    acc P → False` (no `hguard` slot at terminals; branch-family guards are
    carried by the split path).
  * `modelSatR2Var_false_of_true` — V2 ⟹ V1.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpModelSatR

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.ModelR2

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR

/-! ## §1 The `dart_std4` y-box, 4-bound form (M0-selected) -/

/-- **The `dart_std4` y-box, 4-bound form** (`lp_body_ineqs_data.hl:91-92`;
glpk `head.mod:222-223` bounds `y8, y9 ≤ 2.52` on `dart_std4`): the exact
precondition of HOL `ineq119_tauVEF` / `ineq120_tauVEF`
(`lp_ineqs_quads-compiled.hl:64-67 / :132-145`) at the LP point `P` on the
4-dart `dk g 4 i`.

STRUCTURAL-DIFF vs the full 9-component `dart_std4` GLPK box (which also
bounds `y4 ≥ 2.52`, `y7`, ...): the guard keeps ONLY the four upper
bounds.  M0 measured on D1 (lane `hlp-cert2-scope-m0-w1`, Evidence §4)
that the full form lets the obligation set dodge `ineq119`/`ineq120`
(FEASIBLE_MIP — the certificate half would be FALSE), while the 4-bound
form is core INFEASIBLE with an exact `glpsol --exact` Farkas certificate.
The dropped `y4 ≥ 2.52` datum belongs to the GEO half (fan non-edge pairs
≥ 2.52, `diag4_lo`-class conforming geometry —
`LpGeoIneq106.y4pFan_ge_252_of_card_gt_3`), not to the certificate-side
guard. -/
def dartStd4Box (g : GraphData) (P : LpPointX) (i : Nat) : Prop :=
  let d := dk g 4 i
  P (LpVarX.inl (LpVar.y5 d)) ≤ (2.52 : ℝ) ∧
  P (LpVarX.inl (LpVar.y6 d)) ≤ (2.52 : ℝ) ∧
  P (LpVarX.y8 d) ≤ (2.52 : ℝ) ∧
  P (LpVarX.y9 d) ≤ (2.52 : ℝ)

/-! ## §2 The true-guard dispatcher (`famGuard2Var`, V1/V2 wrappers) -/

/-- **True-guard dispatcher** (parameterized twin of `famGuard`).  `var =
false` is V1 (box guard on the quad families); `var = true` is V2 (`True`
guard + all instances).  Every non-root97 arm carries its true semantic
precondition; the 123 not-yet-determined families are EXPLICITLY listed
below (no catch-all — inventory drift is a compile error), each `TODO-M2`. -/
def famGuard2Var (var : Bool) (g : GraphData) (std : Bool) (f : FamX)
    (P : LpPointX) (i : Nat) : Prop :=
  if std = true ∧ isClosedRootFam97 f = true then True
  else if var = true ∧ (f = .inl .ineq119 ∨ f = .inl .ineq120) then std = true
  else match f with
    | .inl .ineq106 =>
        -- HOL `3020140039` (`dartX`): P-independent graph condition.
        std = true ∧ 3 < (g.faces.getD (g.faceOf (dr g i)) []).length
    | .inl .ineq119 =>
        -- HOL `3862621143 revised` (`dart_std4`); V1 = 4-bound y-box
        -- (`dartStd4Box`; M0-selected over the full 9-component box,
        -- STRUCTURAL-DIFF see `dartStd4Box`), precondition shape of
        -- `ineq119_tauVEF` (`lp_ineqs_quads-compiled.hl:64-67`).
        -- TODO-M2 fan-point supply: quad v10 atoms + dart4 dictionary.
        std = true ∧ dartStd4Box g P i
    | .inl .ineq120 =>
        -- HOL `4240815464 a` (`dart_std4`); `ineq120_tauVEF`
        -- (`lp_ineqs_quads-compiled.hl:132-145`); 4-bound box as above.
        -- TODO-M2 as above.
        std = true ∧ dartStd4Box g P i
    | .RHBLO => P (LpVarX.inl (LpVar.yn (dr g i).1)) ≤ (109 / 50 : ℝ)
    | .RHBHI => (109 / 50 : ℝ) ≤ P (LpVarX.inl (LpVar.yn (dr g i).1))
    | .main =>
        -- Vacuous: `famIndicesX g .main = []` (lnsum = root path cond).
        mSatRX P (modelOfReal g f i)
    -- The 123 remaining self-referential families (scope census: 125
    -- self-ref families minus `ineq119`/`ineq120` now guarded).  Each
    -- TODO-M2: per-family `dart_std3`/`apex_*`/... box or split-branch
    -- condition, aligned with `lp_body_ineqs_data.hl` shape names.
    | .yy1 | .yy2 | .yy3 | .yy4 | .yy5 | .yy6 | .yy7 | .yy8 | .yy9
    | .yy11 | .yy12 | .yy13 | .yy14 | .yy15
    | .crossdiag | .perimZ | .tau5h | .tauB4h | .yapex_sup_flat
    | .ineq0 | .ineq1 | .ineq2 | .ineq3 | .ineq4 | .ineq5 | .ineq6 | .ineq7
    | .ineq8 | .ineq9 | .ineq10 | .ineq11 | .ineq12 | .ineq13 | .ineq14
    | .ineq15 | .ineq16 | .ineq17 | .ineq18 | .ineq19 | .ineq20 | .ineq21
    | .ineq22 | .ineq23 | .ineq24 | .ineq25 | .ineq26 | .ineq27 | .ineq28
    | .ineq29 | .ineq30 | .ineq31 | .ineq32 | .ineq33 | .ineq34 | .ineq35
    | .ineq36 | .ineq37 | .ineq38 | .ineq39 | .ineq40 | .ineq41 | .ineq42
    | .ineq43 | .ineq44 | .ineq45 | .ineq46 | .ineq47 | .ineq48 | .ineq49
    | .ineq50 | .ineq51 | .ineq52 | .ineq53 | .ineq54 | .ineq55 | .ineq56
    | .ineq57 | .ineq58 | .ineq59 | .ineq60 | .ineq61 | .ineq62 | .ineq63
    | .ineq64 | .ineq65 | .ineq66 | .ineq67 | .ineq68 | .ineq69 | .ineq70
    | .ineq73 | .ineq74
    | .ineq75 | .ineq76 | .ineq77 | .ineq78 | .ineq79 | .ineq80 | .ineq81
    | .ineq82 | .ineq83 | .ineq84 | .ineq85 | .ineq86
    | .ineq88 | .ineq89 | .ineq90 | .ineq91 | .ineq92 | .ineq93 | .ineq94
    | .ineq95 | .ineq96 | .ineq97 | .ineq98 | .ineq99 | .ineq100 | .ineq101
    | .ineq102 | .ineq103
    | .ineq104 | .ineq105 | .ineq118 =>
        -- TODO-M2 (row self-reference; supply = M2 per-family pilots).
        mSatRX P (modelOfReal g f i)
    -- Root97 bare-namespace families: this arm is their `std = false`
    -- shadow (at `std = true` the leading `if` catches them first).
    | .rho_def_neg | .sol_lo | .sol_hi
    | .azim2_lo | .azim2_hi | .azim3_lo | .azim3_hi
    | .azim2c | .azim2c_neg | .azim3c | .azim3c_neg
    | .rhazim2c | .rhazim3c
    | .y8_def_neg | .y9_def_neg | .y8_hi | .y9_hi | .yy10
    | .tau6 | .ineq116 | .ineq117 =>
        mSatRX P (modelOfReal g f i)
    -- Remaining `inl` families (76): all root97 (`famIdxInl` minus the
    -- three guards); same `std = false` shadow semantics.
    | .inl _ => mSatRX P (modelOfReal g f i)

/-- V1: box guard on the quad families (HOL-faithful). -/
def famGuard2V1 (g : GraphData) (std : Bool) (f : FamX) (P : LpPointX)
    (i : Nat) : Prop := famGuard2Var false g std f P i

/-- V2: `True` guard + all instances on the quad families (`std` only). -/
def famGuard2V2 (g : GraphData) (std : Bool) (f : FamX) (P : LpPointX)
    (i : Nat) : Prop := famGuard2Var true g std f P i

/-- **Variant switch point (M0 datum pending)**: flip `false` to `true`
here to run the whole R2 layer on V2.  ONE line. -/
def famGuard2 (g : GraphData) (std : Bool) (f : FamX) (P : LpPointX)
    (i : Nat) : Prop := famGuard2Var false g std f P i

/-! ## §3 Guard shape facts -/

/-- Root97 guards are `True` at `std = true` (any variant). -/
theorem famGuard2Var_root_true (var : Bool) (g : GraphData) (P : LpPointX)
    (i : Nat) (f : FamX) (hf : isClosedRootFam97 f = true) :
    famGuard2Var var g true f P i := by
  have hc : ((true : Bool) = true ∧ isClosedRootFam97 f = true) := ⟨rfl, hf⟩
  unfold famGuard2Var
  rw [if_pos hc]
  trivial

/-- V2 quad guard at `std = true` is unconditional (`ineq119`). -/
theorem famGuard2Var_ineq119_true (g : GraphData) (P : LpPointX) (i : Nat) :
    famGuard2Var true g true (FamX.inl Fam.ineq119) P i := by
  have hc97 : ¬((true : Bool) = true ∧
      isClosedRootFam97 (FamX.inl Fam.ineq119) = true) := by decide
  have hcq : ((true : Bool) = true ∧
      ((FamX.inl Fam.ineq119 : FamX) = FamX.inl Fam.ineq119 ∨
        (FamX.inl Fam.ineq119 : FamX) = FamX.inl Fam.ineq120)) :=
    ⟨rfl, Or.inl rfl⟩
  unfold famGuard2Var
  rw [if_neg hc97, if_pos hcq]

/-- V2 quad guard at `std = true` is unconditional (`ineq120`). -/
theorem famGuard2Var_ineq120_true (g : GraphData) (P : LpPointX) (i : Nat) :
    famGuard2Var true g true (FamX.inl Fam.ineq120) P i := by
  have hc97 : ¬((true : Bool) = true ∧
      isClosedRootFam97 (FamX.inl Fam.ineq120) = true) := by decide
  have hcq : ((true : Bool) = true ∧
      ((FamX.inl Fam.ineq120 : FamX) = FamX.inl Fam.ineq119 ∨
        (FamX.inl Fam.ineq120 : FamX) = FamX.inl Fam.ineq120)) :=
    ⟨rfl, Or.inr rfl⟩
  unfold famGuard2Var
  rw [if_neg hc97, if_pos hcq]

/-- V1 quad guard = the `dart_std4` box (`ineq119`). -/
theorem famGuard2Var_ineq119_box {g : GraphData} {P : LpPointX} {i : Nat}
    (hb : dartStd4Box g P i) :
    famGuard2Var false g true (FamX.inl Fam.ineq119) P i := by
  have hc97 : ¬((true : Bool) = true ∧
      isClosedRootFam97 (FamX.inl Fam.ineq119) = true) := by decide
  have hcq : ¬((false : Bool) = true ∧
      ((FamX.inl Fam.ineq119 : FamX) = FamX.inl Fam.ineq119 ∨
        (FamX.inl Fam.ineq119 : FamX) = FamX.inl Fam.ineq120)) := by simp
  unfold famGuard2Var
  rw [if_neg hc97, if_neg hcq]
  show (true : Bool) = true ∧ dartStd4Box g P i
  exact ⟨rfl, hb⟩

/-- V1 quad guard = the `dart_std4` box (`ineq120`). -/
theorem famGuard2Var_ineq120_box {g : GraphData} {P : LpPointX} {i : Nat}
    (hb : dartStd4Box g P i) :
    famGuard2Var false g true (FamX.inl Fam.ineq120) P i := by
  have hc97 : ¬((true : Bool) = true ∧
      isClosedRootFam97 (FamX.inl Fam.ineq120) = true) := by decide
  have hcq : ¬((false : Bool) = true ∧
      ((FamX.inl Fam.ineq120 : FamX) = FamX.inl Fam.ineq119 ∨
        (FamX.inl Fam.ineq120 : FamX) = FamX.inl Fam.ineq120)) := by simp
  unfold famGuard2Var
  rw [if_neg hc97, if_neg hcq]
  show (true : Bool) = true ∧ dartStd4Box g P i
  exact ⟨rfl, hb⟩

/-- `ModelSatR2` over an explicit variant (V1 = `false`, V2 = `true`). -/
def ModelSatR2Var (var : Bool) (g : GraphData) (std : Bool) (P : LpPointX) : Prop :=
  ∀ f : FamX, ∀ i ∈ famIndicesX g f,
    famGuard2Var var g std f P i → mSatRX P (modelOfReal g f i)

/-- **Variant monotonicity (cert half)**: V2 obligations pointwise imply V1
— flipping the switch from V1 to V2 only ever strengthens the model, so the
M0 selection never weakens an already-supplied tree. -/
theorem modelSatR2Var_false_of_true {g : GraphData} {P : LpPointX}
    (h : ModelSatR2Var true g true P) : ModelSatR2Var false g true P := by
  intro f i hi hg
  by_cases hfq : f = FamX.inl Fam.ineq119 ∨ f = FamX.inl Fam.ineq120
  · rcases hfq with hf | hf
    · subst hf
      exact h _ i hi (famGuard2Var_ineq119_true g P i)
    · subst hf
      exact h _ i hi (famGuard2Var_ineq120_true g P i)
  · refine h f i hi ?_
    by_cases h97 : isClosedRootFam97 f = true
    · exact famGuard2Var_root_true true g P i f h97
    · have hc97 : ¬((true : Bool) = true ∧ isClosedRootFam97 f = true) := by
        simp [h97]
      have hqT : ¬((true : Bool) = true ∧
          (f = FamX.inl Fam.ineq119 ∨ f = FamX.inl Fam.ineq120)) := by
        simp [hfq]
      have hqF : ¬((false : Bool) = true ∧
          (f = FamX.inl Fam.ineq119 ∨ f = FamX.inl Fam.ineq120)) := by
        simp
      have hg' : famGuard2Var false g true f P i := hg
      unfold famGuard2Var at hg' ⊢
      rw [if_neg hc97, if_neg hqF] at hg'
      rw [if_neg hc97, if_neg hqT]
      exact hg'

/-! ## §4 The guarded model (`ModelSatR2`) and its terminal bridge -/

/-- **True-guard real-constant global model invariant (`ModelSatR2`)**:
every family instance whose TRUE semantic precondition (`famGuard2`) holds
satisfies its exact real-constant model row.  Follows the `famGuard2`
switch (V1 by default; one line to flip). -/
def ModelSatR2 (g : GraphData) (std : Bool) (P : LpPointX) : Prop :=
  ∀ f : FamX, ∀ i ∈ famIndicesX g f,
    famGuard2 g std f P i → mSatRX P (modelOfReal g f i)

/-- Terminal-facing row production (mirror of `ModelSatR.hpre`): given
per-instance index legality and guard discharge, `ModelSatR2` supplies the
whole `hpre` — no per-family `hguard` slot remains at terminals. -/
theorem ModelSatR2.hpre {g : GraphData} {std : Bool} {P : LpPointX}
    (hM : ModelSatR2 g std P) (insts : List (FamX × Nat))
    (hi : ∀ e ∈ insts, e.2 ∈ famIndicesX g e.1)
    (hg : ∀ e ∈ insts, famGuard2 g std e.1 P e.2) :
    ∀ e ∈ insts, mSatRX P (modelOfReal g e.1 e.2) :=
  fun e he => hM e.1 e.2 (hi e he) (hg e he)

/-- Project `ModelSatR2` to an emitted `.dat` integer row for any archived
precision `3 ≤ p ≤ 7` (mirror of `ModelSatR.toRowSatXR`). -/
theorem ModelSatR2.toRowSatXR {g : GraphData} {std : Bool} {P : LpPointX}
    (hM : ModelSatR2 g std P) (hP : NonnegX P) {p : Nat} (hp : 3 ≤ p ∧ p ≤ 7)
    {f : FamX} {i : Nat} (hi : i ∈ famIndicesX g f) (hg : famGuard2 g std f P i) :
    rowSatXR P (rowOfDatX g p f i) :=
  rowValidOfReal g p hp f i P hP (hM f i hi hg)

/-! ## §5 The `y8_hi` / `y9_hi` root rows imply the box's y8/y9 half -/

/-- The root bound row `y8_hi` is exactly `P (y8 (dr g j)) ≤ 63/25` and
`63/25 = 2.52` (`LpSemFamX.lean:393`; root97 via `isStdExactHeadFam`). -/
theorem mSatRX_y8hi_bound (g : GraphData) (P : LpPointX) (j : Nat)
    (h : mSatRX P (modelOfReal g .y8_hi j)) :
    P (LpVarX.y8 (dr g j)) ≤ (2.52 : ℝ) := by
  have h' : mSatRX P (modelOfReal g .y8_hi j)
      ↔ P (LpVarX.y8 (dr g j)) ≤ ((63 / 25 : ℚ) : ℝ) := by
    constructor
    · intro h0
      simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, lsumR,
        List.map_cons, List.map_nil, Rat.cast_one, one_mul, add_zero] using h0
    · intro h0
      simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, lsumR,
        List.map_cons, List.map_nil, Rat.cast_one, one_mul, add_zero] using h0
  have h25 : ((63 / 25 : ℚ) : ℝ) ≤ (2.52 : ℝ) := by norm_num
  exact ((h'.mp h).trans h25)

/-- The root bound row `y9_hi` is exactly `P (y9 (dr g j)) ≤ 63/25` and
`63/25 = 2.52` (`LpSemFamX.lean:395`; root97 via `isStdExactHeadFam`). -/
theorem mSatRX_y9hi_bound (g : GraphData) (P : LpPointX) (j : Nat)
    (h : mSatRX P (modelOfReal g .y9_hi j)) :
    P (LpVarX.y9 (dr g j)) ≤ (2.52 : ℝ) := by
  have h' : mSatRX P (modelOfReal g .y9_hi j)
      ↔ P (LpVarX.y9 (dr g j)) ≤ ((63 / 25 : ℚ) : ℝ) := by
    constructor
    · intro h0
      simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, lsumR,
        List.map_cons, List.map_nil, Rat.cast_one, one_mul, add_zero] using h0
    · intro h0
      simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, lsumR,
        List.map_cons, List.map_nil, Rat.cast_one, one_mul, add_zero] using h0
  have h25 : ((63 / 25 : ℚ) : ℝ) ≤ (2.52 : ℝ) := by norm_num
  exact ((h'.mp h).trans h25)

/-- **First free supply block (M2 geo half input)**: the y8/y9 half of the
`dart_std4` box is implied by `ModelSatR2`'s own root bound rows
(`y8_hi`/`y9_hi`, rhs `63/25 = 2.52` exactly), given the dart-index
witnesses.  The y5/y6 half is NOT a root row (root rhs = 3); it is the
M0/M2 variant-selection datum. -/
theorem dartStd4Box_hi89_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) (i : Nat)
    (h8 : ∃ j ∈ dartIdx g, dr g j = dk g 4 i)
    (h9 : ∃ j ∈ dartIdx g, dr g j = dk g 4 i) :
    P (LpVarX.y8 (dk g 4 i)) ≤ (2.52 : ℝ) ∧
      P (LpVarX.y9 (dk g 4 i)) ≤ (2.52 : ℝ) := by
  obtain ⟨j8, hj8, hjd8⟩ := h8
  obtain ⟨j9, hj9, hjd9⟩ := h9
  have hg8 : famGuard2 g true .y8_hi P j8 := famGuard2Var_root_true false g P j8 .y8_hi
    (by decide)
  have hg9 : famGuard2 g true .y9_hi P j9 := famGuard2Var_root_true false g P j9 .y9_hi
    (by decide)
  refine ⟨?_, ?_⟩
  · rw [← hjd8]
    exact mSatRX_y8hi_bound g P j8 (hM .y8_hi j8 hj8 hg8)
  · rw [← hjd9]
    exact mSatRX_y9hi_bound g P j9 (hM .y9_hi j9 hj9 hg9)

/-! ## §6 R2 tree walk (`TreeOKR2` / `treeWalkR2` / `TerminalRefutedR2`) -/

/-- **R2 tree certificate predicate**: exact mirror of `TreeOKR` with the
true-guard `ModelSatR2 g true P`.  Terminals have NO `hguard` slot: every
row comes from `ModelSatR2.hpre`; root97 guards are `True`, the `ineq106`
guard is a decidable graph fact, the quad guards are `dartStd4Box` (V1) or
unconditional (V2), and branch-family guards (RHB / `yy*` / conditional
families, `TODO-M2`) are discharged along the split path `bc` / `acc` —
the shape of HOL `verify_lp_case`
(`prove_flyspeck_lp.hl:865-980`). -/
inductive TreeOKR2 (bc : LpSplitNode → Nat → LpPointX → Prop)
    (cg : LpSplitNode → Nat → GraphData → GraphData) :
    GraphData → (LpPointX → Prop) → LpCaseTree → Prop where
  | terminal {g acc term} :
      (∀ P, NonnegX P → ModelSatR2 g true P → acc P → False) →
      TreeOKR2 bc cg g acc (.terminal term)
  | split {g acc n cs} :
      (∀ P, NonnegX P → ModelSatR2 g true P → acc P →
        ∃ i, ∃ _h : i < cs.length,
          bc n i P ∧ ModelSatR2 (cg n i g) true P) →
      (∀ (i : Nat) (h : i < cs.length),
        TreeOKR2 bc cg (cg n i g)
          (fun P => acc P ∧ bc n i P ∧ ModelSatR2 (cg n i g) true P)
          (cs.get ⟨i, h⟩)) →
      TreeOKR2 bc cg g acc (.split n cs)

/-- **R2 tree walk theorem (core; true proof by tree induction)** — the
certificate half of the R2 bridge: a supplied `TreeOKR2` refutes every
nonnegative point satisfying the guarded model and the path condition. -/
theorem treeWalkR2 (bc cg) {g acc t} (h : TreeOKR2 bc cg g acc t) :
    ∀ P, NonnegX P → ModelSatR2 g true P → acc P → False := by
  induction h with
  | terminal hleaf => exact hleaf
  | split hcover _ ih =>
      intro P hP hM hA
      obtain ⟨i, hi, hb, hMc⟩ := hcover P hP hM hA
      exact ih i hi P hP hMc ⟨hA, hb, hMc⟩

/-- Single-terminal refutation interface for the R2 packed certificates
(M2/M3 consumers assemble it from `TermBound.sound_real` +
`ModelSatR2.hpre` + decide-level `ineq106` + path-discharged guards). -/
def TerminalRefutedR2 (g : GraphData) (acc : LpPointX → Prop) : Prop :=
  ∀ P, NonnegX P → ModelSatR2 g true P → acc P → False

theorem TreeOKR2.terminalRefutedR2 {bc cg g acc term}
    (h : TerminalRefutedR2 g acc) : TreeOKR2 bc cg g acc (.terminal term) :=
  TreeOKR2.terminal h

/-- Per-graph LP certificate semantics (R2). -/
def LpGraphCertifiedR2 (g : GraphData) : Prop :=
  ∀ P : LpPointX, NonnegX P → ModelSatR2 g true P → MainSatX g P → False

theorem lpGraphCertifiedR2_of_treeOKR2 (bc cg) (g t)
    (h : TreeOKR2 bc cg g (fun P => MainSatX g P) t) : LpGraphCertifiedR2 g :=
  fun P hP hM hMn => treeWalkR2 bc cg h P hP hM hMn

/-- **Certificate obligation pinned** (mirror of `hcert_implies_refutation`):
any archive certificate in the R2 sense forces an unconditional refutation
at each archive graph. -/
theorem hcert2_implies_refutation {L : fgraph ℕ}
    (h : ∀ L ∈ Kepler.Assembly.tameArchiveLists,
      ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)
        (cg : LpSplitNode → Nat → GraphData → GraphData),
        TreeOKR2 bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t)
    (hL : L ∈ Kepler.Assembly.tameArchiveLists) :
    ∀ P, NonnegX P → ModelSatR2 ⟨L⟩ true P → MainSatX ⟨L⟩ P → False := by
  obtain ⟨t, bc, cg, ht⟩ := h L hL
  exact fun P hP hM hMn => treeWalkR2 bc cg ht P hP hM hMn


end Kepler.Text.LP.GeoCore.ModelR2
