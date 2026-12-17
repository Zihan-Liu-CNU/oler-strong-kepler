/-
  Kepler.Text.LP.GeoCore.LpGeoCoreR2 — R2 global bridge layer (pure defs +
  bridge theorems over the true-guard `ModelSatR2`), lane
  `hlp-cert2-bridge-m1-w1`, 2026-12-09 (M1 bridge fork, pure addition;
  user-approved M0+M1 parallel launch).

  Mirrors the landed R layer (`LpModelSatR.lean:157-221`, `ModelR`) with the
  true-guard `ModelSatR2` in place of the weak `ModelSatR`:

  * `LpGeoCoreR2` — geometric core PROP (HOL `Contravening ⇒ lp_cond` twin:
    `contravening_lp_cond`, `lp_ineqs_proofs-compiled.hl:394-403`, with the
    LP witness point).  **NOT claimed closed**: the fan-point row supply for
    the quad families (`ineq119`/`ineq120`, v10 atoms + dart4 dictionary)
    and the 123 conditional families is M2/M3 work — UNRESOLVED here by
    design, no `sorry` placeholder.
  * `LpArchiveCertifiedR2` — per-archive tree-certificate PROP (HOL
    `verify_lp_certificate` supply, `prove_flyspeck_lp.hl:1040-1064`).
  * `lpCoverBridgeR2` / `lpArchiveCertificates_of_coverR2` — the two bridge
    theorems; at M4 the closed geo core term substitutes for the explicit
    `hgeo` hypothesis in ONE line (byte-shape identical to the M4 wiring
    `lpArchiveCertificates_of_coverR2 LpGeoCoreR2_closed`, which does not
    exist yet).
  * `hcert2_implies_refutation` — the pinned obligation of any R2 archive
    certificate (certificate-half semantics; single-terminal graphs have no
    branch to discharge branch-family guards from, which is exactly the
    datum M0 is measuring).

  NOT wired into `Kepler.Assembly.lean` (that is M4).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpModelSatR2

@[expose] public section

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.GeoCore.GeoCoreR2

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR
open Kepler.Text.LP.GeoCore.ModelR2

/-! ## §1 Geometric core (HOL `Contravening ⇒ lp_cond` twin) -/

/-- **R2 Geometric Core**: the geometry half of the R2 bridge — mirror of
`LpGeoCoreR` (`LpModelSatR.lean:167-173`) with the true-guard `ModelSatR2`.
**UNRESOLVED (M2/M3 supply)**: no closed term `LpGeoCoreR2_closed` is
claimed in this wave.  The fan-point supply needs
(a) the quad block `ineq119`/`ineq120`: v10 atoms (10 open + 1 gate, fleet
pattern authorized) + dart4 geometric dictionary + `delta_y`; the y8/y9
half of the `dart_std4` box is already free
(`ModelR2.dartStd4Box_hi89_of_modelSatR2`), and the **`y4 ≥ 2.52` datum
(the component M0 removed from the certificate-side guard) is supplied on
this half by the fan non-edge-pair bound ≥ 2.52 — `diag4_lo`-class
conforming geometry, already landed as
`LpGeoIneq106.y4pFan_ge_252_of_card_gt_3`** — M2 wires it into the quad
bridges, and
(b) the 123 conditional families (per-family boxes, M2 pilots).  Final
guard variant (V1 box / V2 True) waits for M0's two-variant sweep. -/
def LpGeoCoreR2 : Prop :=
  Kepler.Assembly.LpIneqs → lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPointX, NonnegX P ∧ ModelSatR2 ⟨L⟩ true P ∧ MainSatX ⟨L⟩ P

/-! ## §2 Archive certificate (HOL `verify_lp_certificate` supply) -/

/-- **R2 Archive Certificate** (WO-3' target): every tame archive graph has
an R2 certificate tree over the root path condition `MainSatX` — mirror of
`LpArchiveCertifiedR` (`LpModelSatR.lean:192-196`). -/
def LpArchiveCertifiedR2 : Prop :=
  ∀ L ∈ Kepler.Assembly.tameArchiveLists,
    ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)
      (cg : LpSplitNode → Nat → GraphData → GraphData),
      TreeOKR2 bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t

/-! ## §3 Global cover bridge -/

/-- **R2 Global Cover Bridge**: `LpGeoCoreR2` + `LpArchiveCertifiedR2` ⟹
the frozen `Kepler.Assembly.lpArchiveCertificatesDebt` statement
byte-for-byte (mirror of `lpCoverBridgeR`, `LpModelSatR.lean:201-210`). -/
theorem lpCoverBridgeR2 (hgeo : LpGeoCoreR2) (hcert : LpArchiveCertifiedR2)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert L hL
  exact treeWalkR2 bc cg htree P hP0 hMs hMn

/-- **Direct M4 wiring shape**: once M2/M3 supply a closed geo core term
`LpGeoCoreR2_closed : LpGeoCoreR2` (not proved in this wave — UNRESOLVED)
and WO-3' supplies `hcert : LpArchiveCertifiedR2`,
`lpArchiveCertificates_of_coverR2 LpGeoCoreR2_closed hcert hlpineq hmain`
closes `Kepler.Assembly.lpArchiveCertificatesDebt` in 1 line.  Here the geo
core stays an explicit hypothesis so every claim in this module is proved. -/
theorem lpArchiveCertificates_of_coverR2 (hgeo : LpGeoCoreR2)
    (hcert : LpArchiveCertifiedR2)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeR2 hgeo hcert hlpineq hmain

/-! ## §4 Certificate-half obligation pin -/

/-- The obligation `LpArchiveCertifiedR2` imposes at each archive graph:
no nonnegative point satisfies the true-guard model together with the main
row (mirror of `hcert2_implies_refutation`; single-terminal graphs have no
`acc` branch, so every guard of a recorded instance must come from
`ModelSatR2` itself — the M0 variant-census datum). -/
theorem hcert2_refutation_of_archives (hcert : LpArchiveCertifiedR2)
    {L : fgraph ℕ} (hL : L ∈ Kepler.Assembly.tameArchiveLists) :
    ∀ P, NonnegX P → ModelSatR2 ⟨L⟩ true P → MainSatX ⟨L⟩ P → False := by
  obtain ⟨t, bc, cg, ht⟩ := hcert L hL
  exact fun P hP hM hMn => treeWalkR2 bc cg ht P hP hM hMn


end Kepler.Text.LP.GeoCore.GeoCoreR2
