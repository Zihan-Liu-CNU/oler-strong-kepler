/-
  Kepler.Text.LP.GeoCore.LpModelSatXYapexSupply — stage S3 of the
  `yapex_sup_flat` upstream chain (lane `hlp-modelsatx-yapex-ivt-w1`,
  2026-12-10; pure addition).

  ## What this module buys

  `LpModelSatXGapDict` reduced the `yapex_sup_flat` row to `YapexFanCore`
  (the HOL `yapex_sup_flat_fan` conclusion at the geometric fan darts):

  * `yapexListCore_of_fanCore` (list core) and
  * `mSatRX_yapex_of_fanCore` (row supply).

  `LEMMA_8673686234_p11` + `yapex_8673686234_plain_p11`
  (`LpModelSatXYapexLemma`) supply the numeric core in plain-inequality
  form.  This module is the **wiring**: it turns the plain numeric
  inequality of the six fan `y`-values into the `YapexFanCore` that the
  GapDict row template consumes.

  ## Residual gap (NOT closed here; see the lane REPORT)

  The plain inequality itself still needs, at the fan darts,

  * the twelve box guards `√8 ≤ y1 ≤ 3`, `2 ≤ y2,y3,y5,y6 ≤ 2.52`,
    `√8 ≤ y4 ≤ 4 h0` at
    `(y1, y2, y3, y4, y5, y6) =
     (y4_fan d, y5_fan d2, y6_fan d, ye_fan (FST d, FST d2), y5_fan d, y6_fan d2)`;
  * `delta_y` nonnegativity at those values (`Collect_geom.DELTA_POS_4POINTS`;
    the Lean-side counterpart is `LocalAuto21.g482w3_deltaY_pos`, stated for
    four non-coplanar points);
  * the short-diagonal ordering `y4_fan d ≤ ye_fan (FST d, FST d2)`
    (HOL's `y4_fan d ≤ ye_fan (FST d, FST d2)` guard);
  * the four database bank statements `6170936724`, `8673686234 a/b/c`
    (the `h1`–`h4` hypotheses of `LEMMA_8673686234_p11`).

  Those are the fan-geometry supply (lane follow-up); this module pins the
  exact interface so that supply is a pure instantiation.

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpModelSatXYapexLemma
public import Kepler.LP.GeoCore.LpModelSatXGapDict

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.ModelX.YapexIvt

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
open Kepler.Text.LP.GeoCore.ModelX.GapDict

/-- The second `yapex` dart: `d2 = f⁻¹ (e (f d))` at `d = g (dk 3 i)` (the
same term `YapexFanCore` uses). -/
noncomputable def yapexD2 (ctx : LpGeoCtx) (i : Nat) : V3 × V3 :=
  Function.invFun (fFanPairExt 0 ctx.V ctx.E)
    (eFanPairExt ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))))

/-- **Row probe**: the `yapex_sup_flat` row follows from the plain numeric
inequality of the six fan `y`-values (no `ineq`, no IVT, no lemma
hypotheses at this point). -/
theorem mSatRX_yapex_of_plain (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (h : (2.75 : ℝ) *
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) - sqrt8) ≤
      y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
      + y6Fan (ctx.g (dk ctx.gdata 3 i))
      + y5Fan ctx.V ctx.E (yapexD2 ctx i)
      + y6Fan (yapexD2 ctx i) - 7.99) :
    mSatRX ctx.P (modelOfReal ctx.gdata .yapex_sup_flat i) :=
  mSatRX_yapex_of_fanCore ctx hi h

/-- **List-core probe** (same content at the `YapexSupFlatListCore` level). -/
theorem yapexListCore_of_plain (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (h : (2.75 : ℝ) *
        (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) - sqrt8) ≤
      y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
      + y6Fan (ctx.g (dk ctx.gdata 3 i))
      + y5Fan ctx.V ctx.E (yapexD2 ctx i)
      + y6Fan (yapexD2 ctx i) - 7.99) :
    YapexSupFlatListCore ctx i :=
  yapexListCore_of_fanCore ctx hi h

end Kepler.Text.LP.GeoCore.ModelX.YapexIvt

