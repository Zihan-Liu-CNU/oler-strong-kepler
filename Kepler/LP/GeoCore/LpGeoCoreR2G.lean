/-
  Kepler.Text.LP.GeoCore.LpGeoCoreR2G — the M2.5 -> M4 wiring bridge with
  `hlpineq`/`hmain` parameterization (lane `hlp-m25-r2g-bridge-w1`,
  2026-12-10; PURE ADDITION, zero edits to landed files).

  ## Why a new bridge (design input: `hlp-m25-assembly-s0-w1` REPORT §6.2/§6.3 D3)

  The landed R2 bridge (`LpGeoCoreR2.lean`) is the M3 shape: its archive
  certificate `LpArchiveCertifiedR2` is a bare `∀ L ∈ tameArchiveLists, …`
  and the geo core `LpGeoCoreR2` already binds `hlpineq`/`hmain` *outside*
  the per-graph conclusion.  M2.5's per-graph tree assembly (462 face-only
  graphs, 4,181 bound + 41 infeasible terminals) consumes the L-family row
  supply (`mSatRX_ineqNN_guarded`, `FamSupply3`, `LpModelSatXDebt`, …) whose
  statements take `hlpineq`/`hmain`; the archive certificate therefore has
  to be *stated* with those two hypotheses in scope so the fleet supplier
  can discharge them per graph.  `LpArchiveCertifiedR2G` is exactly that
  statement: same tree obligation as `LpArchiveCertifiedR2` (per-graph
  `TreeOKR2` over the root path condition `MainSatX`), parameterized by
  `hlpineq`/`hmain`.

  ## Honest note on the parameterization

  `LpArchiveCertifiedR2G hlpineq hmain` is *definitionally* the same
  proposition as `LpArchiveCertifiedR2` (the two hypotheses are consumed by
  the proofs handed to the bridge, not by the tree predicate).  Hence both
  directions are free: `LpArchiveCertifiedR2G_of_R2` and
  `LpArchiveCertifiedR2G.toR2`.  No new trust is created; M3's certificate
  feeds the G bridge unchanged.

  ## The two geo-core paths

  * `LpGeoCoreR2` (landed, M1/M3): conclusion `∃ P, NonnegX P ∧
    ModelSatR2 ⟨L⟩ true P ∧ MainSatX ⟨L⟩ P`.  Bridge `lpCoverBridgeR2G`.
  * `LpGeoCoreX` (this module, M2.5 target shape): conclusion `∃ P,
    NonnegX P ∧ ModelSatX ⟨L⟩ P ∧ MainSatX ⟨L⟩ P` with the canonical
    225-family guarded model `Kepler.Text.LP.GeoCore.ModelX.ModelSatX`
    (the model whose `toModelSatR2` / `treeWalkX_of_treeOKR2` are landed in
    `LpModelSatX.lean`).  Bridge `lpCoverBridgeXG`, walking the *same*
    `TreeOKR2` certificate through `ModelSatX.toModelSatR2` (certificate
    half unchanged: `treeWalkX_of_treeOKR2`).

  **Name disambiguation**: `Kepler.Text.LP.G5.LpGeoCoreX` (`LpBridgeFix.lean`,
  WO-4 tree) is a *different* object — its model is the UNGUARDED
  `Kepler.Text.LP.G5.ModelSatX` (`semOfXR` rows without guards) and its
  certificate predicate is `TreeOKX`.  The `LpGeoCoreX` defined here uses
  the guarded `ModelX.ModelSatX` and the landed `TreeOKR2`; the two are not
  interchangeable (guarded ⇏ unguarded).

  ## Main results

  * `LpArchiveCertifiedR2G` — G-parameterized archive certificate.
  * `lpArchiveCertifiedR2G_of_R2` / `LpArchiveCertifiedR2G.toR2` — the G
    form and the R2 form are one proposition (defeq, no axiom).
  * `LpGeoCoreX` + `LpGeoCoreX.toR2` — M2.5 geo-core shape, and its
    projection to the R2 geo core via `ModelSatX.toModelSatR2`.
  * `lpCoverBridgeR2G` / `lpCoverBridgeXG` — the two cover bridges, both
    with the frozen `Kepler.Assembly.lpArchiveCertificatesDebt` conclusion
    shape (byte-shape identical; see REPORT).
  * `lpCoverBridgeR2G_at` — per-argument variant (no uniformity required).
  * `lpArchiveCertificates_of_coverR2G` / `_of_coverXG` /
    `_of_coverR2G_of_R2` — direct M4 wiring shapes (one line each).
  * `LpArchiveCertifiedR2G.refutation` / `.xRefutation` — per-graph pinned
    obligations a fleet certificate must satisfy (mirror of
    `hcert2_refutation_of_archives`).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; every proof is a
  term over landed theorems.  Axiom probes at the bottom.

  ## M4 wiring (for the assembly lane; NOT done here)

  With `hgeo : LpGeoCoreX` (M2.5 geo half) and
  `hcert : ∀ hlpineq hmain, LpArchiveCertifiedR2G hlpineq hmain`
  (`Kepler.Assembly.lpArchiveCertificatesDebt`'s two hypotheses become the
  bridge's own), one line gives the frozen statement:
  `lpArchiveCertificates_of_coverXG hgeo hcert hlpineq hmain`.
-/
module

public import Kepler.LP.GeoCore.LpGeoCoreR2
public import Kepler.LP.GeoCore.LpModelSatX

@[expose] public section

set_option maxHeartbeats 1000000
-- `hlpineq`/`hmain` in `LpArchiveCertifiedR2G` are consumed by the *proofs*
-- handed to the bridge, not by the tree predicate; keep the silent form.
set_option linter.unusedVariables false

namespace Kepler.Text.LP.GeoCore.GeoCoreR2G

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5 (MainSatX NonnegX LpPointX GraphData)
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.ModelR2 Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.GeoCoreR2

/-! ## §1 The G-parameterized archive certificate

Same per-graph tree obligation as `LpArchiveCertifiedR2`
(`LpGeoCoreR2.lean:76`) — every tame archive graph carries a `TreeOKR2`
certificate over the root path condition `MainSatX` — but stated with the
two frozen LP hypotheses in scope so M2.5's per-graph proofs (whose L-family
row supply, `mSatRX_ineqNN_guarded` and friends, consumes them) can be
handed to the bridge without a bespoke wrapper. -/
def LpArchiveCertifiedR2G (hlpineq : Kepler.Assembly.LpIneqs)
    (hmain : lp_main_estimate) : Prop :=
  ∀ L ∈ Kepler.Assembly.tameArchiveLists,
    ∃ (t : LpCaseTree) (bc : LpSplitNode → Nat → LpPointX → Prop)
      (cg : LpSplitNode → Nat → GraphData → GraphData),
      TreeOKR2 bc cg ⟨L⟩ (fun P => MainSatX ⟨L⟩ P) t

/-! ## §2 The G form and the R2 form are one proposition (defeq, no axiom) -/

/-- **M3 (and any R2 certificate) feeds the G bridge unchanged**: the plain
archive certificate implies the G-parameterized one for every choice of
`hlpineq`/`hmain` (the proposition does not mention them; `fun _ _ => h`). -/
theorem lpArchiveCertifiedR2G_of_R2 (h : LpArchiveCertifiedR2) :
    ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain :=
  fun _ _ => h

/-- **The G form is still an R2 certificate**: forget the two hypotheses
(definitional identity, `h` itself typechecks). -/
theorem LpArchiveCertifiedR2G.toR2 {hlpineq : Kepler.Assembly.LpIneqs}
    {hmain : lp_main_estimate} (h : LpArchiveCertifiedR2G hlpineq hmain) :
    LpArchiveCertifiedR2 :=
  h

/-! ## §3 The M2.5 geo core (canonical 225-family guarded model)

Mirror of `LpGeoCoreR2` (`LpGeoCoreR2.lean:63`) with the model conjunct
switched from `ModelSatR2` to the canonical guarded `ModelX.ModelSatX`
(the target of the M2.5 row supply).  The two frozen LP hypotheses stay
bound outside the per-graph conclusion, matching `LpGeoCoreR2` and the
frozen `Kepler.Assembly.lpArchiveCertificatesDebt` binder order. -/
def LpGeoCoreX : Prop :=
  Kepler.Assembly.LpIneqs → lp_main_estimate →
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      Kepler.Assembly.Contravening V →
      ∃ P : LpPointX, NonnegX P ∧ ModelSatX ⟨L⟩ P ∧ MainSatX ⟨L⟩ P

/-- **The X geo core is stronger**: `ModelSatX` implies `ModelSatR2 g true`
(`ModelSatX.toModelSatR2`), so an M2.5 geo core yields the R2 geo core
pointwise.  This is the exact route by which the G bridge walks a `TreeOKR2`
certificate from a `ModelSatX` witness. -/
theorem LpGeoCoreX.toR2 (h : LpGeoCoreX) : LpGeoCoreR2 :=
  fun hlpineq hmain V hfan L hL hiso hC => by
    obtain ⟨P, hP0, hMX, hMn⟩ := h hlpineq hmain V hfan L hL hiso hC
    exact ⟨P, hP0, ModelSatX.toModelSatR2 hMX, hMn⟩

/-! ## §4 The cover bridges (frozen-debt statement shape) -/

/-- **G cover bridge (R2 geo core)**: `LpGeoCoreR2` + a uniform G
certificate supply imply the frozen
`Kepler.Assembly.lpArchiveCertificatesDebt` conclusion, byte-shape
identical (mirror of `lpCoverBridgeR2`, `LpGeoCoreR2.lean:87`, with the
certificate supply and the geo core both instantiated at the bridge's own
`hlpineq`/`hmain`). -/
theorem lpCoverBridgeR2G (hgeo : LpGeoCoreR2)
    (hcert : ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMs, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert hlpineq hmain L hL
  exact treeWalkR2 bc cg htree P hP0 hMs hMn

/-- **G cover bridge (X geo core)**: the M2.5 path — `LpGeoCoreX` (canonical
guarded model) + the G certificate supply.  The tree certificate is the
landed `TreeOKR2`; the walk goes through `ModelSatX.toModelSatR2`
(`treeWalkX_of_treeOKR2`). -/
theorem lpCoverBridgeXG (hgeo : LpGeoCoreX)
    (hcert : ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso hC
  obtain ⟨P, hP0, hMX, hMn⟩ := hgeo hlpineq hmain V hfan L hL hiso hC
  obtain ⟨t, bc, cg, htree⟩ := hcert hlpineq hmain L hL
  exact treeWalkX_of_treeOKR2 bc cg htree P hP0 hMX hMn

/-- **Per-argument variant** (no uniformity over `hlpineq`/`hmain`
required): the caller supplies the certificate already instantiated at the
bridge's own hypotheses.  Weaker hypothesis than `lpCoverBridgeR2G`;
`lpCoverBridgeR2G` is recovered by `fun _ _ => hcert`. -/
theorem lpCoverBridgeR2G_at (hgeo : LpGeoCoreR2)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate)
    (hcert : LpArchiveCertifiedR2G hlpineq hmain) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeR2G hgeo (fun _ _ => hcert) hlpineq hmain

/-! ## §5 Direct M4 wiring shapes (one line each) -/

/-- M4 line (X path / M2.5): substitute for the explicit `hgeo` hypothesis
of `Kepler.Assembly.lpArchiveCertificatesDebt`. -/
theorem lpArchiveCertificates_of_coverXG (hgeo : LpGeoCoreX)
    (hcert : ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeXG hgeo hcert hlpineq hmain

/-- M4 line (R2 path): the R2-geo-core counterpart. -/
theorem lpArchiveCertificates_of_coverR2G (hgeo : LpGeoCoreR2)
    (hcert : ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeR2G hgeo hcert hlpineq hmain

/-- M4 line (M3-compatible): a *plain* R2 archive certificate (the landed
M3 output shape, `LpArchiveCertifiedR2`) feeds the G bridge through
`lpArchiveCertifiedR2G_of_R2` — no rework of M3's certificate supply. -/
theorem lpArchiveCertificates_of_coverR2G_of_R2 (hgeo : LpGeoCoreR2)
    (hcert : LpArchiveCertifiedR2)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeR2G hgeo (lpArchiveCertifiedR2G_of_R2 hcert) hlpineq hmain

/-- M4 line (X path via projection): an X geo core alone yields the R2 geo
core, so the R2 bridge also consumes it.  Kept as a named composition so the
assembly lane has both routes with one call each. -/
theorem lpArchiveCertificates_of_coverXG_toR2 (hgeo : LpGeoCoreX)
    (hcert : ∀ (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate),
      LpArchiveCertifiedR2G hlpineq hmain)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (Kepler.Assembly.ESTD V)) (L : fgraph ℕ),
      L ∈ Kepler.Assembly.tameArchiveLists →
      Kepler.Assembly.FanHypermapIsoList V hfan L →
      ¬Kepler.Assembly.Contravening V :=
  lpCoverBridgeR2G hgeo.toR2 hcert hlpineq hmain

/-! ## §6 Per-graph pinned obligations (fleet-facing) -/

/-- The obligation `LpArchiveCertifiedR2G` imposes at each archive graph in
the R2 reading (mirror of `hcert2_refutation_of_archives`,
`LpGeoCoreR2.lean:118`; certificate-half semantics, no branch to discharge
guards from at the root). -/
theorem LpArchiveCertifiedR2G.refutation {hlpineq : Kepler.Assembly.LpIneqs}
    {hmain : lp_main_estimate} (hcert : LpArchiveCertifiedR2G hlpineq hmain)
    {L : fgraph ℕ} (hL : L ∈ Kepler.Assembly.tameArchiveLists) :
    ∀ P, NonnegX P → ModelSatR2 ⟨L⟩ true P → MainSatX ⟨L⟩ P → False := by
  obtain ⟨t, bc, cg, ht⟩ := hcert L hL
  exact fun P hP hM hMn => treeWalkR2 bc cg ht P hP hM hMn

/-- The same obligation in the canonical-model reading: any M2.5 certificate
also refutes every nonnegative point of the *guarded* 225-family model that
satisfies the main row.  This is the shape the fleet's per-graph assembly
must land (via `treeWalkX_of_treeOKR2`). -/
theorem LpArchiveCertifiedR2G.xRefutation {hlpineq : Kepler.Assembly.LpIneqs}
    {hmain : lp_main_estimate} (hcert : LpArchiveCertifiedR2G hlpineq hmain)
    {L : fgraph ℕ} (hL : L ∈ Kepler.Assembly.tameArchiveLists) :
    ∀ P, NonnegX P → ModelSatX ⟨L⟩ P → MainSatX ⟨L⟩ P → False := by
  obtain ⟨t, bc, cg, ht⟩ := hcert L hL
  exact fun P hP hMX hMn => treeWalkX_of_treeOKR2 bc cg ht P hP hMX hMn


end Kepler.Text.LP.GeoCore.GeoCoreR2G
