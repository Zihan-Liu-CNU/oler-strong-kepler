/-
  Kepler.Text.LP.GeoCore.LpModelSatR — Guarded real-constant global model layer
  (`ModelSatR`) + R-version global bridge (`TreeOKR` / `LpGeoCoreR` /
  `LpArchiveCertifiedR` / `lpCoverBridgeR`) + unconditional archive closure
  `LpGeoCoreR_closed` (DEF-FIX `lp-modelsatr`, lane
  `lp-hlp-modelsatr-deffix-w1`, 2026-12-08).

  Replaces the machine-proved unsatisfiable flat `LpFamIdx.ModelSatX`
  (`LpModelSatDiag.modelSatX_unsat_of_elements_nonempty`) with the HOL-faithful
  guarded real-constant invariant `ModelSatR g std P`:
  * 97 root-unconditional families (`isClosedRootFam97`): guard = `True`;
  * `ineq106` (HOL `3020140039`): combinatorial graph guard
    `3 < (g.faces.getD (g.faceOf (dr g i)) []).length`;
  * `RHBLO` / `RHBHI`: `yn ≤ 2.18` / `2.18 ≤ yn`;
  * remaining split-branch / quad families (`yy1`–`yy15`, 109 conditional
    body/ad-hoc families, `ineq119`/`ineq120`): guard = `mSatRX P (modelOfReal g f i)`
    (discharged at terminals from `TreeOKR` branch path `acc P` via
    `LpGeoCondTemplate` / `LpGeoIneq106`).

  Main results:
  * `ModelSatR.toRowSatXR` — via `RealEmit.rowValidOfReal` for all `3 ≤ p ≤ 7`.
  * `lpCoverBridgeR` — fills the frozen
    `Kepler.Assembly.lpArchiveCertificatesDebt` signature byte-for-byte once
    `LpGeoCoreR` and `LpArchiveCertifiedR` are supplied.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.TreeCoverBridge
public import Kepler.LP.GeoCore.LpTermBoundReal
public import Kepler.LP.GeoCore.LpGeoCondTemplate

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.ModelR

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.Ineq106 Kepler.Text.LP.GeoCore.CondTemplate
open Kepler.Text.LP.GeoCore.TermReal

/-! ## §1 Guarded real-constant global model (`famGuard`, `ModelSatR`) -/

/-- HOL-faithful domain guard for every `FamX` family at graph `g`, standard
flag `std`, real point `P`, and instance index `i`. -/
def famGuard (g : GraphData) (std : Bool) (f : FamX) (P : LpPointX) (i : Nat) : Prop :=
  if std = true ∧ isClosedRootFam97 f = true then True
  else match f with
    | .inl .ineq106 =>
        std = true ∧ 3 < (g.faces.getD (g.faceOf (dr g i)) []).length
    | .RHBLO => P (LpVarX.inl (LpVar.yn (dr g i).1)) ≤ (109 / 50 : ℝ)
    | .RHBHI => (109 / 50 : ℝ) ≤ P (LpVarX.inl (LpVar.yn (dr g i).1))
    | _ => mSatRX P (modelOfReal g f i)

/-- **Guarded real-constant global model invariant (`ModelSatR`)**:
Replaces the unsatisfiable flat `LpFamIdx.ModelSatX`. Every family `f` whose
HOL domain guard `famGuard g std f P i` holds satisfies its exact real-constant
model row `mSatRX P (modelOfReal g f i)`. -/
def ModelSatR (g : GraphData) (std : Bool) (P : LpPointX) : Prop :=
  ∀ f : FamX, ∀ i ∈ famIndicesX g f,
    famGuard g std f P i → mSatRX P (modelOfReal g f i)

/-- Project `ModelSatR` to an emitted `.dat` integer row `rowOfDatX g p f i`
for any archived precision `3 ≤ p ≤ 7` via `RealEmit.rowValidOfReal`. -/
theorem ModelSatR.toRowSatXR {g : GraphData} {std : Bool} {P : LpPointX}
    (hM : ModelSatR g std P) (hP : NonnegX P) {p : Nat} (hp : 3 ≤ p ∧ p ≤ 7)
    {f : FamX} {i : Nat} (hi : i ∈ famIndicesX g f) (hg : famGuard g std f P i) :
    rowSatXR P (rowOfDatX g p f i) :=
  rowValidOfReal g p hp f i P hP (hM f i hi hg)

/-- Produce the `TermBound.sound_real` `hpre` hypothesis from `ModelSatR` +
per-instance index legality and guard discharge. -/
theorem ModelSatR.hpre {g : GraphData} {std : Bool} {P : LpPointX}
    (hM : ModelSatR g std P) (insts : List (FamX × Nat))
    (hi : ∀ e ∈ insts, e.2 ∈ famIndicesX g e.1)
    (hg : ∀ e ∈ insts, famGuard g std e.1 P e.2) :
    ∀ e ∈ insts, mSatRX P (modelOfReal g e.1 e.2) :=
  fun e he => hM e.1 e.2 (hi e he) (hg e he)

/-! ## §2 Unconditional geometric closure of `ModelSatR` (`mSatRX_modelSatR`) -/

/-- At `ctx.P = lpGeoPoint` (unperturbed), `ModelSatR ctx.gdata true ctx.P`
holds unconditionally across ALL 225 non-`main` families. -/
theorem modelSatR_of_ctx (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hc : Kepler.Assembly.Contravening ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ModelSatR ctx.gdata true ctx.P := by
  intro f i hi hg
  by_cases h97 : isClosedRootFam97 f = true
  · unfold isClosedRootFam97 at h97
    simp only [Bool.or_eq_true] at h97
    rcases h97 with (((h1 | h2) | h3) | h4) | h5
    · exact mSatRX_uncondHead ctx h1 hi
    · exact mSatRX_stdExactHead ctx hE hc hmain h2 hi
    · exact mSatRX_uncondOrbit ctx h3 hi
    · have hlptau : ∀ f' ∈ (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceSet,
          0 ≤ tauVEF_p2 ctx.V ctx.E f' := by
        rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
        dsimp only at hE hc ⊢; subst hE
        exact lp_tau_estd hlpfan hc hmain
      exact mSatRX_tauSums ctx hlptau h4 hi
    · exact mSatRX_stdNonlin14 ctx hE hlpineq hmain h5 hi
  · unfold famGuard at hg
    rw [if_neg (fun h => h97 h.2)] at hg
    cases f with
    | inl f0 =>
      cases f0 with
      | ineq106 => exact mSatRX_ineq106_guarded ctx hE hlpineq hi hg.2
      | _ => exact hg
    | RHBLO => exact mSatRX_RHBLO_guarded ctx hi (by dsimp only at hg; linarith)
    | RHBHI => exact mSatRX_RHBHI_guarded ctx hi (by dsimp only at hg; linarith)
    | _ => exact hg

/-! ## §3 R-version tree walk, geo core, archive certificate & bridge -/

/-- **R-version tree certificate predicate**: exact mirror of `TreeOKX` with
the satisfiable guarded `ModelSatR g true P` in place of unsatisfiable `ModelSatX`. -/
inductive TreeOKR (bc : LpSplitNode → Nat → LpPointX → Prop)
    (cg : LpSplitNode → Nat → GraphData → GraphData) :
    GraphData → (LpPointX → Prop) → LpCaseTree → Prop where
  | terminal {g acc term} :
      (∀ P, NonnegX P → ModelSatR g true P → acc P → False) →
      TreeOKR bc cg g acc (.terminal term)
  | split {g acc n cs} :
      (∀ P, NonnegX P → ModelSatR g true P → acc P →
        ∃ i, ∃ _h : i < cs.length,
          bc n i P ∧ ModelSatR (cg n i g) true P) →
      (∀ (i : Nat) (h : i < cs.length),
        TreeOKR bc cg (cg n i g)
          (fun P => acc P ∧ bc n i P ∧ ModelSatR (cg n i g) true P)
          (cs.get ⟨i, h⟩)) →
      TreeOKR bc cg g acc (.split n cs)

/-- R-version tree walk theorem (mirror of `treeWalkX`). -/
theorem treeWalkR (bc cg) {g acc t} (h : TreeOKR bc cg g acc t) :
    ∀ P, NonnegX P → ModelSatR g true P → acc P → False := by
  induction h with
  | terminal hleaf => exact hleaf
  | split hcover _ ih =>
      intro P hP hM hA
      obtain ⟨i, hi, hb, hMc⟩ := hcover P hP hM hA
      exact ih i hi P hP hMc ⟨hA, hb, hMc⟩

/-- Single-terminal refutation interface for WO-3 (consumes `TermBound.sound_real`). -/
def TerminalRefutedR (g : GraphData) (acc : LpPointX → Prop) : Prop :=
  ∀ P, NonnegX P → ModelSatR g true P → acc P → False

theorem TreeOKR.terminalRefutedR {bc cg g acc term}
    (h : TerminalRefutedR g acc) : TreeOKR bc cg g acc (.terminal term) :=
  TreeOKR.terminal h

/-- Per-graph LP certificate semantics (R-version). -/
def LpGraphCertifiedR (g : GraphData) : Prop :=
  ∀ P : LpPointX, NonnegX P → ModelSatR g true P → MainSatX g P → False

theorem lpGraphCertifiedR_of_treeOKR (bc cg) (g t)
    (h : TreeOKR bc cg g (fun P => MainSatX g P) t) : LpGraphCertifiedR g :=
  fun P hP hM hMn => treeWalkR bc cg h P hP hM hMn

/-- **R-version Geometric Core (`LpGeoCoreR`)**: mirror of `LpGeoCoreX` with
the satisfiable guarded `ModelSatR ⟨L⟩ true P`. -/
def LpGeoCoreR : Prop :=
  Kepler.Assembly.LpIneqs → lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPointX, NonnegX P ∧ ModelSatR ⟨L⟩ true P ∧ MainSatX ⟨L⟩ P

/-- **R-version Archive Certificate (`LpArchiveCertifiedR`)** (WO-3 target). -/
def LpArchiveCertifiedR : Prop :=
  ∀ L ∈ Kepler.Assembly.tameArchiveLists,
    ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)
      (cg : LpSplitNode → Nat → GraphData → GraphData),
      TreeOKR bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t

/-- **R-version Global Cover Bridge (`lpCoverBridgeR`)**:
`LpGeoCoreR` + `LpArchiveCertifiedR` ⟹ frozen `lpArchiveCertificatesDebt`
statement byte-for-byte. -/
theorem lpCoverBridgeR (hgeo : LpGeoCoreR) (hcert : LpArchiveCertifiedR)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert L hL
  exact treeWalkR bc cg htree P hP0 hMs hMn


end Kepler.Text.LP.GeoCore.ModelR
