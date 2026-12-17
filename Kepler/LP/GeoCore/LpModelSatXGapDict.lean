/-
  Kepler.Text.LP.GeoCore.LpModelSatXGapDict — graph↔fan dictionary for the
  two remaining list-level families (`crossdiag`, `yapex_sup_flat`), lane
  `hlp-modelsatx-m2-gap4`, 2026-12-10 (pure addition).

  ## What this module buys

  Both HOL list statements (`lp_ineqs_proofs2-compiled.hl:1301` and `:572`)
  phrase their `d2` through the *list* maps `f_list_ext`/`e_list`; the row
  atoms use the graph maps `nextDart`/`oppDart`/`prevDart` transported by
  `g`.  This module proves the exact transport:

  * `crossdiag_d2`:  `g (nextDart (oppDart d))`
      `= fFanPairExt (eFanPairExt (fFanPairExt d))`  (fan: `f (e (g d))`);
  * `yapex_d2`:      `g (prevDart (oppDart (nextDart d)))`
      `= invFun f (eFanPairExt (fFanPairExt d))`     (fan: `f⁻¹ (e (f (g d)))`);
  * `g_prevDart`/`g_nextDart` are the landed `LpGeoCtx` transports (imported,
    re-used verbatim; `e_list`↔`eFanPairExt` is `(a,b) ↦ (b,a)` on darts).

  With these, the two Debt list-cores (`CrossdiagListCore`,
  `YapexSupFlatListCore`, landed `aabc9111a`) are exactly the corresponding
  *fan-level* cores (`CrossdiagFanCore`, `YapexFanCore`) below, so the row
  supplies reduce to the fan statements (`crossdiag_fan`,
  `yapex_sup_flat_fan`).

  ## Residual gaps (NOT closed here; see REPORT-GAP4)

  * `yapex`: the fan statement needs `Lp_details.LEMMA_8673686234`, whose HOL
    proof uses the IVT chain `IVT_delta_y_full ← IVT_delta_x_full ←
    IVT_delta_x ← IVT_edge2_flatD_x1` (`lp_details.hl:713/554/403/300`).
    No Lean port of that chain exists (only `delta_y_root_exists_p11`,
    `FORALL/EXISTS_BIJ_SQUARE_p11`, `database` of derivatives in
    `LocalAuto19`); it is a separate ≥600-line port.
  * `crossdiag`: the fan statement needs the fan delete-edge kit
    (`fan_delete_edge`, `azim_dart_sum_delete`, `sigma_fan_delete1`,
    `ys_fan_eq` across `E` vs `E DELETE {w,w'}`, `dih_y_le_azim_dart`) —
    zero Lean hits at HEAD.

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpModelSatXDebt
public import Kepler.Text.Local.TameLp.ConvexLocalAssembly

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.ModelX.GapDict

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Assembly
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.ModelX.Debt

/-! ## §1 `e_list` / `oppDart` transport through `g` -/

/-- `e_list`/`oppDart` transport: `g (oppDart d) = (g d).2, (g d).1`
(pointwise form of the list edge-reversal map). -/
theorem g_oppDart (ctx : LpGeoCtx) (d : Nat × Nat) :
    ctx.g (GraphData.oppDart d) = ((ctx.g d).2, (ctx.g d).1) := by
  unfold GraphData.oppDart
  rw [ctx.hgdec, ctx.hgdec]

/-- `oppDart` preserves the good-list dart set (`GoodList` swap field). -/
theorem oppDart_mem (ctx : LpGeoCtx) {d : Nat × Nat}
    (hd : d ∈ listOfDarts ctx.L) :
    GraphData.oppDart d ∈ listOfDarts ctx.L :=
  ctx.hL.2.2 d hd

/-- `nextDart` preserves the good-list dart set. -/
theorem nextDart_mem (ctx : LpGeoCtx) {d : Nat × Nat}
    (hd : d ∈ listOfDarts ctx.L) :
    ctx.gdata.nextDart d ∈ listOfDarts ctx.L := by
  have h : ctx.gdata.nextDart d = fList ctx.L d :=
    graphData_nextDart_eq_fList hd
  rw [h]
  exact fList_mem_darts ctx.hL.1 hd

/-! ## §2 The two `d2` dictionaries -/

/-- **`crossdiag` dictionary**: `g (nextDart (oppDart d)) = f (e (g d))`
(HOL `crossdiag_fan`'s `d2 = f_fan_pair_ext (e_fan_pair_ext d)`,
`lp_ineqs_proofs2-compiled.hl:1209`; list side `f_list_ext ∘ e_list`). -/
theorem crossdiag_d2 (ctx : LpGeoCtx) {d : Nat × Nat}
    (hd : d ∈ listOfDarts ctx.L) :
    ctx.g (ctx.gdata.nextDart (GraphData.oppDart d))
      = fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g d)) := by
  rw [ctx.g_nextDart (oppDart_mem ctx hd), g_oppDart]
  have hgd1 : ctx.g d ∈ dart1OfFan ctx.V ctx.E := ctx.g_mem_dart1 hd
  have hE : eFanPairExt ctx.V ctx.E (ctx.g d) = ((ctx.g d).2, (ctx.g d).1) := by
    unfold eFanPairExt eFanPair
    rw [if_pos hgd1]
  rw [hE]

/-- **`yapex_sup_flat` dictionary**:
`g (prevDart (oppDart (nextDart d)))
= f⁻¹ (e (f (g d)))` (HOL `yapex_sup_flat_fan`'s
`d2 = inverse (f_fan_pair_ext) (e_fan_pair_ext (f_fan_pair_ext d))`,
`lp_ineqs_proofs2-compiled.hl:507`; list side
`inverse ∘ f_list_ext ∘ e_list ∘ f_list_ext`). -/
theorem yapex_d2 (ctx : LpGeoCtx) {d : Nat × Nat}
    (hd : d ∈ listOfDarts ctx.L) :
    ctx.g (ctx.gdata.prevDart (GraphData.oppDart (ctx.gdata.nextDart d)))
      = Function.invFun (fFanPairExt 0 ctx.V ctx.E)
          (eFanPairExt ctx.V ctx.E
            (fFanPairExt 0 ctx.V ctx.E (ctx.g d))) := by
  have hnm : ctx.gdata.nextDart d ∈ listOfDarts ctx.L := nextDart_mem ctx hd
  have hom : GraphData.oppDart (ctx.gdata.nextDart d) ∈ listOfDarts ctx.L :=
    oppDart_mem ctx hnm
  rw [ctx.g_prevDart hom, g_oppDart, ctx.g_nextDart hd]
  have hfd1 : fFanPairExt 0 ctx.V ctx.E (ctx.g d) ∈ dart1OfFan ctx.V ctx.E :=
    yk_fd_in ctx.hfan (ctx.g_mem_dart1 hd)
  have hE : eFanPairExt ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g d))
      = ((fFanPairExt 0 ctx.V ctx.E (ctx.g d)).2,
          (fFanPairExt 0 ctx.V ctx.E (ctx.g d)).1) := by
    unfold eFanPairExt eFanPair
    rw [if_pos hfd1]
  rw [hE]

/-! ## §3 The fan-level cores (the true remaining statements) -/

/-- **`crossdiag` fan core** — the conclusion of HOL `crossdiag_fan`
(`lp_ineqs_proofs2-compiled.hl:1209`) at the geometric fan darts
`d = g (dk 3 i)`, `d2 = f (e d)`, `d' = f⁻¹ d`. -/
def CrossdiagFanCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (1.903 : ℝ) ≤
    azimDart ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
    + azimDart ctx.V ctx.E
        (fFanPairExt 0 ctx.V ctx.E
          (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))
    - 0.4 * (y1Fan (ctx.g (dk ctx.gdata 3 i)) - 2)
    + 0.49688 *
        (y2Fan (fFanPairExt 0 ctx.V ctx.E
            (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))
          + y3Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
          + y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
          + y6Fan (fFanPairExt 0 ctx.V ctx.E
              (eFanPairExt ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))) - 8)
    - (y4Fan ctx.V ctx.E
        (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
          (ctx.g (dk ctx.gdata 3 i))) - sqrt8)

/-- **`yapex_sup_flat` fan core** — the conclusion of HOL
`yapex_sup_flat_fan` (`lp_ineqs_proofs2-compiled.hl:507`) at the geometric
fan darts `d = g (dk 3 i)`, `d2 = f⁻¹ (e (f d))`. -/
def YapexFanCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  (2.75 : ℝ) * (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) - sqrt8) ≤
    y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
    + y6Fan (ctx.g (dk ctx.gdata 3 i))
    + y5Fan ctx.V ctx.E
        (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
          (eFanPairExt ctx.V ctx.E
            (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))))
    + y6Fan
        (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
          (eFanPairExt ctx.V ctx.E
            (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))) - 7.99

/-! ## §4 The list cores follow from the fan cores (dictionary application) -/

/-- `crossdiag`: the Debt list-core at the row atoms follows from the fan
core.  This is the exact reduction the missing `crossdiag_fan` kit must
discharge. -/
theorem crossdiagListCore_of_fanCore (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hcore : CrossdiagFanCore ctx i) :
    CrossdiagListCore ctx i := by
  have hd := ctx.dk_mem_darts hi
  unfold CrossdiagFanCore at hcore
  unfold CrossdiagListCore
  rw [crossdiag_d2 ctx hd, ctx.g_prevDart hd]
  exact hcore

/-- `yapex_sup_flat`: the Debt list-core at the row atoms follows from the
fan core.  This is the exact reduction the missing `yapex_sup_flat_fan`
proof must discharge. -/
theorem yapexListCore_of_fanCore (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (hcore : YapexFanCore ctx i) :
    YapexSupFlatListCore ctx i := by
  have hd := ctx.dk_mem_darts hi
  unfold YapexFanCore at hcore
  unfold YapexSupFlatListCore
  rw [← yapex_d2 ctx hd] at hcore
  exact hcore

/-! ## §5 Row supplies on the fan cores -/

/-- **`crossdiag` row supply** on the fan core (consumes the landed Debt row
template; the only missing input is HOL `crossdiag_fan`). -/
theorem mSatRX_crossdiag_of_fanCore (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .crossdiag)
    (hcore : CrossdiagFanCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .crossdiag i) :=
  mSatRX_crossdiag_of_core ctx hi (crossdiagListCore_of_fanCore ctx hi hcore)

/-- **`yapex_sup_flat` row supply** on the fan core (consumes the landed Debt
row template; the only missing input is HOL `yapex_sup_flat_fan`, whose
real-analysis core is the IVT chain cited in the module header). -/
theorem mSatRX_yapex_of_fanCore (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (hcore : YapexFanCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .yapex_sup_flat i) :=
  mSatRX_yapex_sup_flat_of_core ctx hi (yapexListCore_of_fanCore ctx hi hcore)


end Kepler.Text.LP.GeoCore.ModelX.GapDict
