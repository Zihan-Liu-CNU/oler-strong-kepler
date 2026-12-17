/-
  Kepler.Text.LP.GeoCore.LpModelSatXDebt — closure of the six M2 debt families
  (lane `hlp-modelsatx-m2-w1`, 2026-12-10; pure addition).

  ## Per-family verdicts (this module)

  | family | verdict |
  |---|---|
  | `ineq118` | **TRUE-SUPPLY** (explicit split-face premise): consumes
    `LpGeoQuadSupply.mSatRX_ineq118_supply` (y4′ ≥ 3 at `d` and `f d`, the HOL
    `ineq_tau4_diag3` guard) and `M25.FamExtract.mSatRX_ineq118_of_faceList`
    (4-face list extraction).  P-only guard impossible (`LpVarX` has no y4′). |
  | `tau5h` | **TRUE-SUPPLY** (explicit premise): consumes
    `M25.FamSupply3.mSatRX_tau5h_of_diags` (local non-edge ≥ √8) and
    `M25.FamExtract.mSatRX_tau5h_of_faceList` (5-face list extraction). |
  | `tauB4h` | **NEEDS-MAIN-ESTIMATE**: the numeric core is
    `hmain.2.2.2.2.1` (`JEJTVGB_quad_pro_concl`, HOL `appendix.hl:166`), but
    the public wrapper `ineq_tau4_pro_tauVEF` (`lp_main_estimate-compiled.hl:1184`)
    is not in `TameLp.Part02`.  `Tau4ProCore → row` template proved here; the
    exact missing wrapper signature is pinned as `Tau4ProVEFTarget`. |
  | `perimZ` | **BLOCKED-LP-LEMMA**: HOL `perimZ_std`
    (`lp_ineqs_proofs2-compiled.hl:477`) needs `Lp_details.LEMMA_5691615370`
    (`lp_details.hl:1096`), whose Lean transcription is *sorry'd*
    (`LocalAuto11.lean:9/109`, `DISCHARGES` pending) — importing it would
    inject `sorryAx`.  `PerimZStdCore → row` template proved here. |
  | `crossdiag` | **BLOCKED-LIST-LEVEL**: HOL `crossdiag_list`
    (`lp_ineqs_proofs2-compiled.hl:1301`) is an `ALL … (list_of_darts3 L)`
    statement; the list↔fan dart dictionary (`f_list_ext`/`e_list` composition
    vs `nextDart ∘ oppDart`) is not ported.  `CrossdiagListCore → row`
    template proved here (core = the list statement's conclusion instantiated
    at the row's atoms). |
  | `yapex_sup_flat` | **BLOCKED-LIST-LEVEL**: HOL `yapex_sup_flat_list`
    (`lp_ineqs_proofs2-compiled.hl:572`) is list-level; the list↔fan
    dictionary (`d2 = inverse (f (e (f d)))` vs
    `prevDart (oppDart (nextDart d))`) is not ported.  `YapexSupFlatListCore →
    row` template proved here. |

  The four templates are CONDITIONAL interfaces: the premise is exactly the
  missing statement (HOL conclusion shape), so no fake supply is written.
  Every theorem here: standard three axioms, zero `sorryAx`.

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpModelSatX
public import Kepler.LP.GeoCore.LpGeoQuadSupply
public import Kepler.LP.M25.FamExtract
public import Kepler.LP.M25.FamFgWire

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.ModelX.Debt

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.M25.FamExtract Kepler.Text.LP.M25.FamFg
open Kepler.Text.LP.M25.FamFgWire
open Kepler.Text.LP.M25.FamSupply3 Kepler.Text.LP.M25.FamBridge
open Kepler.Text.LP.GeoCore.Quad

/-! ## §0 The `hmain` numeric-core projections (documentation pins) -/

/-- `ineq118` numeric core = 6th conjunct of `lp_main_estimate`
(`JEJTVGB_quad_diag_concl`, HOL `appendix.hl:180`). -/
theorem ineq118CoreField (hmain : lp_main_estimate) : JEJTVGB_quad_diag_concl :=
  hmain.2.2.2.2.2

/-- `tau5h` numeric core = 3rd conjunct (`JEJTVGB_pent_diag_concl`,
`appendix.hl:142`). -/
theorem tau5hCoreField (hmain : lp_main_estimate) : JEJTVGB_pent_diag_concl :=
  hmain.2.2.1

/-- `tauB4h` numeric core = 5th conjunct (`JEJTVGB_quad_pro_concl`,
`appendix.hl:166`). -/
theorem tauB4hCoreField (hmain : lp_main_estimate) : JEJTVGB_quad_pro_concl :=
  hmain.2.2.2.2.1

/-! ## §1 `ineq118` — TRUE-SUPPLY (explicit split-face / y4′ premises) -/

/-- **`ineq118` supply, y4′ form** (consumes `LpGeoQuadSupply`, whose premises
`hy4 : 3 ≤ y4' d` and `hy4f : 3 ≤ y4' (f d)` are exactly the HOL
`ineq_tau4_diag3` guard). -/
theorem mSatRX_ineq118_of_y4p (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hmain : lp_main_estimate) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .ineq118)
    (hy4 : (3 : ℝ) ≤ y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
    (hy4f : (3 : ℝ) ≤ y4pFan ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata .ineq118 i) :=
  Kepler.Text.LP.GeoCore.Quad.mSatRX_ineq118_supply ctx hE hmain hi hy4 hy4f

/-- **`ineq118` supply, split-face-list form** (the M3 wiring premise: the
split node's 4-vertex list + the two diagonal equalities `= 3`). -/
theorem mSatRX_ineq118_of_faceList (ctx : LpGeoCtx) (n : LpSplitNode)
    (hE : ctx.E = ESTD ctx.V) (hmain : lp_main_estimate) {i a b c e : Nat}
    {l : List Nat} (hi : i ∈ famIndicesX ctx.gdata .ineq118)
    (hl : l ∈ ctx.L) (hlen : l = [a, b, c, e]) (hdart : dk ctx.gdata 4 i = (a, b))
    (hfind : Kepler.Assembly.findFaceDarts ctx.L (a, b) = Kepler.Assembly.listPairs l)
    (hsf : ∀ k, sfVert ctx n k = ctx.h (l.getD k 0))
    (hnext : GraphData.nextDart ctx.gdata (a, b) = (b, c))
    (hprev : GraphData.prevDart ctx.gdata (a, b) = (e, a))
    (hprev2 : GraphData.prevDart ctx.gdata (b, c) = (a, b))
    (hg1 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))) = 3)
    (hg2 : y4pFan ctx.V ctx.E (ctx.g (a, b)) = 3) :
    mSatRX ctx.P (modelOfReal ctx.gdata .ineq118 i) :=
  Kepler.Text.LP.M25.FamExtract.mSatRX_ineq118_of_faceList ctx n hE hmain hi
    hl hlen hdart hfind hsf hnext hprev hprev2 hg1 hg2

/-! ## §2 `tau5h` — TRUE-SUPPLY (explicit non-edge / face-list premises) -/

/-- **`tau5h` supply, local non-edge form** (consumes `M25.FamSupply3`; the
premise is HOL `ineq_tau5_diags`'s five `√8 ≤ y4'` bounds in local-fan form). -/
theorem mSatRX_tau5h_of_hnonedge (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hmain : lp_main_estimate) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .tau5h)
    (hnonedge : ∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 ctx.V
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 5 i))) →
      w ∈ vPrime_p2 ctx.V
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 5 i))) →
      {v, w} ∉ ePrime_p2 ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 5 i))) →
      Real.sqrt 8 ≤ dist v w) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tau5h i) :=
  Kepler.Text.LP.M25.FamSupply3.mSatRX_tau5h_of_diags ctx hE hmain hi hnonedge

/-- **`tau5h` supply, split-face-list form** (the M3 wiring premise: the split
node's 5-vertex list + the five diagonal equalities `= √8`). -/
theorem mSatRX_tau5h_of_faceList (ctx : LpGeoCtx) (n : LpSplitNode)
    (hE : ctx.E = ESTD ctx.V) (hmain : lp_main_estimate) {i a b c e f : Nat}
    {l : List Nat} (hi : i ∈ famIndicesX ctx.gdata .tau5h)
    (hl : l ∈ ctx.L) (hlen : l = [a, b, c, e, f])
    (hdart : dk ctx.gdata 5 i = (a, b))
    (hfind : Kepler.Assembly.findFaceDarts ctx.L (a, b) = Kepler.Assembly.listPairs l)
    (hsf : ∀ k, sfVert ctx n k = ctx.h (l.getD k 0))
    (hnext1 : GraphData.nextDart ctx.gdata (a, b) = (b, c))
    (hnext2 : GraphData.nextDart ctx.gdata (b, c) = (c, e))
    (hnext3 : GraphData.nextDart ctx.gdata (c, e) = (e, f))
    (hnext4 : GraphData.nextDart ctx.gdata (e, f) = (f, a))
    (hprev1 : GraphData.prevDart ctx.gdata (a, b) = (f, a))
    (hprev2 : GraphData.prevDart ctx.gdata (b, c) = (a, b))
    (hprev3 : GraphData.prevDart ctx.gdata (c, e) = (b, c))
    (hprev4 : GraphData.prevDart ctx.gdata (e, f) = (c, e))
    (hprev5 : GraphData.prevDart ctx.gdata (f, a) = (e, f))
    (hg1 : y4pFan ctx.V ctx.E (ctx.g (a, b)) = Real.sqrt 8)
    (hg2 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))) = Real.sqrt 8)
    (hg3 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b)))) = Real.sqrt 8)
    (hg4 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))))) = Real.sqrt 8)
    (hg5 : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))))))
      = Real.sqrt 8) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tau5h i) :=
  Kepler.Text.LP.M25.FamExtract.mSatRX_tau5h_of_faceList ctx n hE hmain hi
    hl hlen hdart hfind hsf hnext1 hnext2 hnext3 hnext4
    hprev1 hprev2 hprev3 hprev4 hprev5 hg1 hg2 hg3 hg4 hg5

/-- **`ineq118` supply, `TreeOKR2F.fg` shape** (the final M3-facing interface
of the M25 D8 chain, consuming `FamFgWire`). -/
theorem mSatRX_ineq118_of_fgQuad (ctx : LpGeoCtx) (n : LpSplitNode)
    (hE : ctx.E = ESTD ctx.V) (hmain : lp_main_estimate)
    {i a b c e : Nat} (hi : i ∈ famIndicesX ctx.gdata .ineq118)
    (h : fgQuadData ctx n a b c e) (hdart : dk ctx.gdata 4 i = (a, b)) :
    mSatRX ctx.P (modelOfReal ctx.gdata .ineq118 i) :=
  Kepler.Text.LP.M25.FamFgWire.mSatRX_ineq118_of_fgQuad ctx n hE hmain hi h hdart

/-- **`tau5h` supply, `TreeOKR2F.fg` shape** (M25 D8 final interface). -/
theorem mSatRX_tau5h_of_fgPent (ctx : LpGeoCtx) (n : LpSplitNode)
    (hE : ctx.E = ESTD ctx.V) (hmain : lp_main_estimate)
    {i a b c e f : Nat} (hi : i ∈ famIndicesX ctx.gdata .tau5h)
    (h : fgPentData ctx n a b c e f) (hdart : dk ctx.gdata 5 i = (a, b)) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tau5h i) :=
  Kepler.Text.LP.M25.FamFgWire.mSatRX_tau5h_of_fgPent ctx n hE hmain hi h hdart

/-! ## §3 `tauB4h` — NEEDS-MAIN-ESTIMATE (template + target signature) -/

/-- The numeric conclusion needed for `tauB4h`: HOL `ineq_tau4_pro`'s
`0.477 ≤ tauVEF` at the quad dart (`lp_main_estimate-compiled.hl:1184`). -/
def Tau4ProCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (0.477 : ℝ) ≤ tauVEF_p2 ctx.V ctx.E
    ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i)))

/-- **`tauB4h` template**: the numeric core (HOL `ineq_tau4_pro`'s conclusion)
plus nonnegativity implies the model row.  This is the exact interface the
missing Part02 wrapper must fill. -/
theorem mSatRX_tauB4h_of_core (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .tauB4h)
    (hcore : Tau4ProCore ctx i)
    (hnn : 0 ≤ tauVEF_p2 ctx.V ctx.E
      ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tauB4h i) := by
  have hdL := ctx.dk_mem_darts hi
  unfold Tau4ProCore at hcore
  unpack_row
  unfold lptauList
  rw [ctx.lpFanFace_faceOf_eq hdL]
  unfold lptauFan
  rw [abs_of_nonneg hnn]
  norm_num
  linarith

/-- **The exact missing wrapper signature** (HOL `ineq_tau4_pro_tauVEF`,
`lp_main_estimate-compiled.hl:1184`; aux at `:1134`): the quad-pro numeric
core `JEJTVGB_quad_pro_concl` (`hmain.2.2.2.2.1`) instantiated at a 4-dart,
with the exceptional edge witness (`quad_pro_concl`'s `∃ v0 w0`, the `y6`
edge in `[2.52, √8]`) and the diagonal non-edge bound `√8 ≤ dist`.
To be proved by porting `yk10_tau4_diag3_aux`'s pattern (Part02:4753) with
`quad_pro_concl` + `quad_diags_imp`; not in the tree at HEAD. -/
def Tau4ProVEFTarget : Prop :=
  ∀ (V : Set V3) (hlpfan : LpFan V (ESTD V)) (d : V3 × V3),
    d ∈ dartsK 4 (hypermapOfFanTl V (ESTD V) hlpfan.1) →
    (∃ v0 w0 : V3,
      (∀ v w : V3, {v, w} ∈ ePrime_p2 (ESTD V)
          ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
        {v, w} ≠ ({v0, w0} : Set V3) → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) ∧
      {v0, w0} ∈ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) ∧
      2 * h0 ≤ dist v0 w0 ∧ dist v0 w0 ≤ Real.sqrt 8) →
    (∀ v w : V3, v ≠ w →
      v ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      w ∈ vPrime_p2 V ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      {v, w} ∉ ePrime_p2 (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) →
      Real.sqrt 8 ≤ dist v w) →
    (0.477 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d)

/-! ## §4 `perimZ` — BLOCKED-LP-LEMMA (template + core pin)

Core = HOL `perimZ_std` (`lp_ineqs_proofs2-compiled.hl:477`) conclusion at the
fan darts; its HOL proof consumes `Lp_details.LEMMA_5691615370`
(`lp_details.hl:1096`, id `"5691615370"` = registry statement 095), whose Lean
transcription `Kepler.Text.LEMMA_5691615370` is sorry'd (`LocalAuto11.lean:9,
109` DISCHARGES pending).  Using it would inject `sorryAx`, so it is NOT
imported here. -/

/-- HOL `perimZ_std` conclusion at `ctx` (the quad perimeter at the previous
and next fan darts): `8.472 ≤ y5 f⁻¹ + y6 f⁻¹ + y5 f + y6 f`. -/
def PerimZStdCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (8.472 : ℝ) ≤ y5Fan ctx.V ctx.E
      (Function.invFun (fFanPairExt 0 ctx.V ctx.E) (ctx.g (dk ctx.gdata 4 i)))
    + y6Fan (Function.invFun (fFanPairExt 0 ctx.V ctx.E) (ctx.g (dk ctx.gdata 4 i)))
    + y5Fan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
    + y6Fan (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))

/-- **`perimZ` template**: the `perimZ_std` conclusion implies the row
(the graph darts `prevDart`/`nextDart` map to the fan `f⁻¹`/`f`). -/
theorem mSatRX_perimZ_of_core (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .perimZ)
    (hcore : PerimZStdCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .perimZ i) := by
  have hdL := ctx.dk_mem_darts hi
  unfold PerimZStdCore at hcore
  unpack_row
  rw [ctx.g_prevDart hdL, ctx.g_nextDart hdL]
  norm_num
  linarith

/-! ## §5 `crossdiag` — BLOCKED-LIST-LEVEL (template + core pin)

Core = the conclusion of HOL `crossdiag_list`
(`lp_ineqs_proofs2-compiled.hl:1301`) instantiated at the row's atoms
(`azim d + azim (nextDart (oppDart d)) - 1.903 - 0.4(y1 d - 2) +
0.49688(y2 d' + y3 d + y5 d + y6 d' - 8) - (y4 (prevDart d) - √8) ≥ 0`).
The list↔fan dictionary (`f_list_ext ∘ e_list ∘ f_list_ext` vs
`nextDart ∘ oppDart`, and `inverse f` vs `prevDart`) is not ported. -/

/-- HOL `crossdiag_list` conclusion at the row's atoms. -/
def CrossdiagListCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (1.903 : ℝ) ≤
    azimDart ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
    + azimDart ctx.V ctx.E
        (ctx.g (ctx.gdata.nextDart (GraphData.oppDart (dk ctx.gdata 3 i))))
    - 0.4 * (y1Fan (ctx.g (dk ctx.gdata 3 i)) - 2)
    + 0.49688 * (y2Fan (ctx.g (ctx.gdata.nextDart (GraphData.oppDart (dk ctx.gdata 3 i))))
        + y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
        + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
        + y6Fan (ctx.g (ctx.gdata.nextDart (GraphData.oppDart (dk ctx.gdata 3 i)))) - 8)
    - (y4Fan ctx.V ctx.E (ctx.g (ctx.gdata.prevDart (dk ctx.gdata 3 i))) - sqrt8)

/-- **`crossdiag` template**: the list statement's conclusion implies the row. -/
theorem mSatRX_crossdiag_of_core (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hcore : CrossdiagListCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .crossdiag i) := by
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  unfold CrossdiagListCore at hcore
  rw [hs8] at hcore
  unpack_row
  norm_num
  linarith

/-! ## §6 `yapex_sup_flat` — BLOCKED-LIST-LEVEL (template + core pin)

Core = conclusion of HOL `yapex_sup_flat_list` (`lp_ineqs_proofs2-compiled.hl:572`)
at the row's atoms (`2.75(y4 d - √8) ≤ y5 d + y6 d + y5 d₂ + y6 d₂ - 7.99`
with `d₂ = inverse (f (e (f d)))` at graph level
`prevDart (oppDart (nextDart d))`).  The list-level statement and the
`e_list`/`f_list_ext` dictionary are not ported. -/

/-- HOL `yapex_sup_flat_list` conclusion at the row's atoms. -/
def YapexSupFlatListCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (2.75 : ℝ) * (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) - sqrt8) ≤
    y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) + y6Fan (ctx.g (dk ctx.gdata 3 i))
    + y5Fan ctx.V ctx.E
        (ctx.g (ctx.gdata.prevDart
          (GraphData.oppDart (ctx.gdata.nextDart (dk ctx.gdata 3 i)))))
    + y6Fan
        (ctx.g (ctx.gdata.prevDart
          (GraphData.oppDart (ctx.gdata.nextDart (dk ctx.gdata 3 i))))) - 7.99

/-- **`yapex_sup_flat` template**: the list statement's conclusion implies the
row. -/
theorem mSatRX_yapex_sup_flat_of_core (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (hcore : YapexSupFlatListCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .yapex_sup_flat i) := by
  have hs8 : sqrt8 = Real.sqrt 8 := rfl
  unfold YapexSupFlatListCore at hcore
  rw [hs8] at hcore
  unpack_row
  norm_num
  linarith


end Kepler.Text.LP.GeoCore.ModelX.Debt
