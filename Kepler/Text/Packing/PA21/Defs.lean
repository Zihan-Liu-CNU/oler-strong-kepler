/-
Cohesive submodule `Kepler.Text.Packing.PA21.Defs` (split from `PackingAuto21`).
-/
module

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import Kepler.Text.Packing.MarchalCells.DihedralSymmetry
public import Kepler.Text.Packing.Tskajxy.Cell3Gamma
public import Kepler.Text.Trig.SphereKit
public import Kepler.Nli.Kernels.TextBridges.IneqClosureDefs
public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Matrix

/-! ## Sphere.hl toolkit (atn2-merge, docs/atn2-merge-plan.md §5.3)

The verbatim hub-lane kit copy (`atn2`/`deltaXf`/`deltaX4f`/`dihXf`/`dihY`/
`solY`/`volXf`/`volY`/`vol3r`/`vol3f`/`gamma3f` and the duplicate
`HJKDESR1a_1cell`) is gone: the canonical numeric kit is
`Kepler.Text.SphereKit` — which declares it in this same `Kepler.Text`
namespace, so the plain names keep resolving — and the vol/gamma family plus
`HJKDESR1a_1cell` come from the hub PackingAuto20, imported above. -/

/-- HOL `gamma2_x_div_azim_v2` (TSKAJXY3.hl:2065-2068, the file's single
`new_definition`; placed here because `GRKIBMP_concl` below mentions it). -/
noncomputable def gamma2_x_div_azim_v2 (m x : ℝ) : ℝ :=
  (8 - x) * Real.sqrt x / 24 -
    (2 * (2 * mm1 / Real.pi) * (1 - Real.sqrt x / Real.sqrt 8) -
      (8 * mm2 / Real.pi) * m * lfun (Real.sqrt x / 2))

/-! ## Upstream definitional payload (bodies absent from local sources) -/

-- HOL `bis` (sphere.hl:360): already public in Kepler.Text.PackingAuto5.lean:65.

/-- HOL `eta_y` (sphere.hl:131-135): `eta_x` at squared lengths, i.e.
`sqrt(x1*x2*x3/ups_x …)`（忠实体 = `IneqClosureDefs.etaY`，单一来源）. -/
noncomputable def eta_y (y4 y5 y6 : ℝ) : ℝ := etaY y4 y5 y6

/-- HOL `h0cut` (Merge_ineq.hl).  Reconstruction: the unique `if`-body
with `lmfun x = h0cut (2 * x) * lfun x` (the upstream `lmfun_h0cut` used
inside GAMMAX_GAMMA2_X): for `x <= 2 * h0` the factor is `1`, else `0`. -/
noncomputable def h0cut (x : ℝ) : ℝ := if x ≤ 2 * h0 then 1 else 0

/-! ## Merge_ineq bank: the 19 TSKAJXY consumption slices (MERGE-INEQ
wave 0, docs/merge-ineq-channel.md §2.2)

HOL `pack_nonlinear_non_ox3q1h` (merge_ineq.hl:118-122) is the
conjunction of the 81-entry `packing_ineq_data` filter over the Ineq
database (`IdLists.lean:43-126 packNonlinearNonOx3q1hIds`).  Per charter
§2.0 route A' the bank is re-bodied here as: the 19 entries consumed by
TSKAJXY (`tsk_required_ineq`, TSKAJXY3.hl:2240-2249 = `cell3_hyp`
(merge_ineq.hl:3490-3495) @ `tsk_hyp` (:1370-1377) @ GRKIBMP (:3795)),
materialized verbatim in arrow form (HOL `Sphere.ineq` boxes unfolded;
charter §6.2), plus one honest 62-entry rest leaf.  Entry naming:
`bank_` + the idv string whitespace-squeezed; each docstring carries the
HOL idv and its ineq.hl registration line.  Conjunction order = the
consumer groups, not the HOL prepend order — registered reconciliation
(charter §4.3 item 8). -/

/-- HOL `eulerA_x` (sphere.hl:830-833): verbatim the let-bound `a` of
`sol_euler_x_div_sqrtdelta` (IneqClosureDefs.solEulerXDivSqrtdelta,
with `sqrt(x1*x2*x3)` split into the three-factor product of eulerA_x). -/
noncomputable def eulerAX (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  Real.sqrt x1 * Real.sqrt x2 * Real.sqrt x3 +
    Real.sqrt x1 * (x2 + x3 - x4) / 2 +
    Real.sqrt x2 * (x1 + x3 - x5) / 2 +
    Real.sqrt x3 * (x1 + x2 - x6) / 2

/-- HOL `gamma2_x1_div_a_v2` (nonlin_def.hl:346-347):
`promote1_to_6 (gamma2_x_div_azim_v2 m)`, the six-variable lift. -/
noncomputable def gamma2x1DivAV2 (m : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun x1 _x2 _x3 _x4 _x5 _x6 => gamma2_x_div_azim_v2 m x1

/-- HOL ineq entry `QZECFIC wt0` (ineq.hl:1372).  Box
[1,1]³×[2.01,2hmin]×[2,2hmin]². -/
def bank_QZECFICwt0 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 1 ≤ y1 → y1 ≤ 1 → 1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 →
    2.01 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    0 < yOfX (gamma3fXDivSqrtdelta 1 1 1) y1 y2 y3 y4 y5 y6

/-- HOL ineq entry `QZECFIC wt0 corner` (ineq.hl:1389).  Box
[1,1]³×[2,2.01]³. -/
def bank_QZECFICwt0corner : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 1 ≤ y1 → y1 ≤ 1 → 1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 →
    2 ≤ y4 → y4 ≤ 2.01 → 2 ≤ y5 → y5 ≤ 2.01 → 2 ≤ y6 → y6 ≤ 2.01 →
    0 ≤ yOfX (gamma3fXDivSqrtdelta 1 1 1) y1 y2 y3 y4 y5 y6

/-- HOL ineq entry `QZECFIC wt0 sqrt8` (ineq.hl:1406).  Box
[1,1]³×[2hplus,√8]×[2,2hmin]×[2,2hmin]. -/
def bank_QZECFICwt0sqrt8 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 1 ≤ y1 → y1 ≤ 1 → 1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 →
    2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    0 < yOfX (gamma3fXDivSqrtdelta 0 1 1) y1 y2 y3 y4 y5 y6 ∨
      eta_y y4 y5 y6 ^ 2 > 2

/-- HOL ineq entry `QZECFIC wt1` (ineq.hl:1425).  Box
[√2,√2]³×[2hmin,2hplus]×[2,2hmin]×[2,2hmin]. -/
def bank_QZECFICwt1 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, Real.sqrt 2 ≤ y1 → y1 ≤ Real.sqrt 2 →
    Real.sqrt 2 ≤ y2 → y2 ≤ Real.sqrt 2 → Real.sqrt 2 ≤ y3 → y3 ≤ Real.sqrt 2 →
    2 * hminus ≤ y4 → y4 ≤ 2 * hplus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    yOfX (gamma3fXDivSqrtdelta (h0cut y4) 1 1) y1 y2 y3 y4 y5 y6 >
        0.008 * yOfX dih4XDivSqrtdeltaPosbranch y1 y2 y3 y4 y5 y6 ∨
      eta_y y4 y5 y6 ^ 2 > 2

/-- HOL ineq entry `QZECFIC wt2 A` (ineq.hl:1443).  Box
[√2,√2]³×[2hmin,√8]×[2hmin,√8]×[2,2hmin]. -/
def bank_QZECFICwt2A : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, Real.sqrt 2 ≤ y1 → y1 ≤ Real.sqrt 2 →
    Real.sqrt 2 ≤ y2 → y2 ≤ Real.sqrt 2 → Real.sqrt 2 ≤ y3 → y3 ≤ Real.sqrt 2 →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 * hminus ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1) y1 y2 y3 y4 y5 y6 / 2 >
        0.008 * yOfX dih4XDivSqrtdeltaPosbranch y1 y2 y3 y4 y5 y6 ∨
      eta_y y4 y5 y6 ^ 2 > 2

/-- HOL ineq entry `CIHTIUM` (ineq.hl:1462).  Box [1,1]³×[2hmin,√8]³. -/
def bank_CIHTIUM : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 1 ≤ y1 → y1 ≤ 1 → 1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 * hminus ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 * hminus ≤ y6 → y6 ≤ Real.sqrt 8 →
    eta_y y4 y5 y6 ^ 2 > 2

/-- HOL ineq entry `CJFZZDW` (ineq.hl:1479).  Box
[1,1]³×[2hplus,√8]×[2hplus,√8]×[2,√8]. -/
def bank_CJFZZDW : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 1 ≤ y1 → y1 ≤ 1 → 1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 →
    2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 * hplus ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    eta_y y4 y5 y6 ^ 2 > 2

/-- HOL ineq entry `TSKAJXY-GXSABWC DIV` (ineq.hl:359).  x-space entry
(variables are squared lengths).  Box
[2.8²,8]×[4,2.01²]×[4,2.01²]×[2.8²,8]×[4,2.01²]×[4,2.01²]. -/
def bank_TSKAJXYGXSA : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ, (2.8 : ℝ) ^ 2 ≤ x1 → x1 ≤ 8 →
    4 ≤ x2 → x2 ≤ 2.01 ^ 2 → 4 ≤ x3 → x3 ≤ 2.01 ^ 2 →
    (2.8 : ℝ) ^ 2 ≤ x4 → x4 ≤ 8 → 4 ≤ x5 → x5 ≤ 2.01 ^ 2 →
    4 ≤ x6 → x6 ≤ 2.01 ^ 2 →
    1 / 12 - (2 * mm1 / Real.pi) *
        (solEulerXDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler345XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler156XDivSqrtdelta x1 x2 x3 x4 x5 x6 +
          solEuler246XDivSqrtdelta x1 x2 x3 x4 x5 x6) +
      (8 * mm2 / Real.pi) *
        (ldih2XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih3XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih5XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 +
          ldih6XDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6) ≥ 0 ∨
      deltaX x1 x2 x3 x4 x5 x6 < 0
-- SF-51 (2026-10-24): inner-parenthesis sign restored to HOL ineq.hl:359
-- `1/12 - ((2 mm1/π)·Σsol - (8 mm2/π)·Σldih)`; the earlier transcription dropped the
-- parenthesis (`1/12 - X - Y`), a strictly stronger leaf the HOL certificate does not
-- prove and inconsistent with the `+` sign in `gamma4fgcy_div_sqrtdelta` (merge_ineq.hl:1160).

/-- HOL ineq entry `TSKAJXY-delta_x4` (ineq.hl:341).  x-space entry.  Box
[4,2.01²]×[4,2.01²]×[2.8²,8]×[4,2.01²]×[4,2.01²]×[2.8²,8]. -/
def bank_TSKAJXYdx4 : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ, 4 ≤ x1 → x1 ≤ 2.01 ^ 2 → 4 ≤ x2 → x2 ≤ 2.01 ^ 2 →
    (2.8 : ℝ) ^ 2 ≤ x3 → x3 ≤ 8 → 4 ≤ x4 → x4 ≤ 2.01 ^ 2 →
    4 ≤ x5 → x5 ≤ 2.01 ^ 2 → (2.8 : ℝ) ^ 2 ≤ x6 → x6 ≤ 8 →
    0 < deltaX4 x1 x2 x3 x4 x5 x6

/-- HOL ineq entry `TSKAJXY-eulerA` (ineq.hl:324).  x-space entry.  Box
[2.8²,8]×[4,2.01²]×[4,2.01²]×[2.8²,8]×[4,2.01²]×[4,2.01²]. -/
def bank_TSKAJXYeulerA : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ, (2.8 : ℝ) ^ 2 ≤ x1 → x1 ≤ 8 →
    4 ≤ x2 → x2 ≤ 2.01 ^ 2 → 4 ≤ x3 → x3 ≤ 2.01 ^ 2 →
    (2.8 : ℝ) ^ 2 ≤ x4 → x4 ≤ 8 → 4 ≤ x5 → x5 ≤ 2.01 ^ 2 →
    4 ≤ x6 → x6 ≤ 2.01 ^ 2 →
    0 < eulerAX x1 x2 x3 x4 x5 x6

/-- HOL ineq entry `TSKAJXY-XLLIPLS` (ineq.hl:304).  Box
[2hplus,√8]×[2,2.01]×[2,2.01]×[2hplus,2.8]×[2,2.01]×[2,2.01]. -/
def bank_TSKAJXYXLLIPLS : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    2 ≤ y2 → y2 ≤ 2.01 → 2 ≤ y3 → y3 ≤ 2.01 →
    2 * hplus ≤ y4 → y4 ≤ 2.8 → 2 ≤ y5 → y5 ≤ 2.01 → 2 ≤ y6 → y6 ≤ 2.01 →
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun

/-- HOL ineq entry `TSKAJXY-WKGUESB sym` (ineq.hl:281).  Box
[2hplus,√8]×[2.01,2hmin]×[2,2hmin]×[2hplus,√8]×[2,2hmin]×[2,2hmin]. -/
def bank_TSKAJXYWKGUESBsym : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    2.01 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun ∨
      y2 < y3 ∨ y2 < y5 ∨ y2 < y6 ∨ y1 < y4

/-- HOL ineq entry `TSKAJXY-IYOUOBF sharp v2` (ineq.hl:242).  Box
[2hplus,√8]×[2,2.001]×[2,2.001]×[2,2hmin]×[2,2.001]×[2,2.001]. -/
def bank_TSKAJXYIYOUOBFsharpv2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    2 ≤ y2 → y2 ≤ 2.001 → 2 ≤ y3 → y3 ≤ 2.001 → 2 ≤ y4 → y4 ≤ 2 * hminus →
    2 ≤ y5 → y5 ≤ 2.001 → 2 ≤ y6 → y6 ≤ 2.001 →
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun

/-- HOL ineq entry `TSKAJXY-IYOUOBF sym` (ineq.hl:223).  Box
[2hplus,√8]×[2.001,2hmin]×[2,2hmin]×[2,2hmin]×[2,2hmin]×[2,2hmin]. -/
def bank_TSKAJXYIYOUOBFsym : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    2.001 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun ∨ y2 < y3 ∨ y2 < y5 ∨ y2 < y6

/-- HOL ineq entry `TSKAJXY-RIBCYXU sym` (ineq.hl:183).  Box
[2.001,2hmin]×[2,2hmin]⁵. -/
def bank_TSKAJXYRIBCYXUsym : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2.001 ≤ y1 → y1 ≤ 2 * hminus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun ∨
      y1 < y2 ∨ y1 < y3 ∨ y1 < y4 ∨ y1 < y5 ∨ y1 < y6 ∨
      y2 < y3 ∨ y2 < y5 ∨ y2 < y6

/-- HOL ineq entry `TSKAJXY-RIBCYXU sharp` (ineq.hl:165).  Box
[2,2.001]⁶. -/
def bank_TSKAJXYRIBCYXUsharp : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 ≤ y1 → y1 ≤ 2.001 → 2 ≤ y2 → y2 ≤ 2.001 →
    2 ≤ y3 → y3 ≤ 2.001 → 2 ≤ y4 → y4 ≤ 2.001 → 2 ≤ y5 → y5 ≤ 2.001 →
    2 ≤ y6 → y6 ≤ 2.001 →
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun

/-- HOL ineq entry `TSKAJXY-TADIAMB` (ineq.hl:127).  Box
[2hplus,√8]×[2hplus,√8]×[2,√8]⁴. -/
def bank_TSKAJXYTADIAMB : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    2 * hplus ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    2 < yOfX rad2X y1 y2 y3 y4 y5 y6

/-- HOL ineq entry `GRKIBMP A V2` (ineq.hl:1520).  Box
[2,2hplus]×[1,1]⁵. -/
def bank_GRKIBMPAV2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 ≤ y1 → y1 ≤ 2 * hplus → 1 ≤ y2 → y2 ≤ 1 →
    1 ≤ y3 → y3 ≤ 1 → 1 ≤ y4 → y4 ≤ 1 → 1 ≤ y5 → y5 ≤ 1 → 1 ≤ y6 → y6 ≤ 1 →
    0.008 < yOfX (gamma2x1DivAV2 (h0cut y1)) y1 y2 y3 y4 y5 y6

-- RESOLVED (GRKIBMP A V2 hand-proof lane, 2026-10-12): the entry is proved
-- analytically below as `bank_GRKIBMPAV2_proof` — no certificate data needed.
-- Route (scout §2.2): h0cut split at 2*h0; m=1 arm linear-lfun with the
-- sharpened seed `arccos(1/3) ≤ 1231/1000` (two-sided `mm1` enclosure); m=0
-- arm reuses the B V2 factored kernel (`p21_av2_grk_factor`).  Assembly:
-- `nliGrkBank := ⟨bank_GRKIBMPAV2_proof, bank_GRKIBMPBV2_proof⟩` closes the
-- grk slice (the old "needs ε-margin/weak encoding" note is obsolete).

/-- HOL ineq entry `GRKIBMP B V2` (ineq.hl:1537).  Box
[2hplus,√8]×[1,1]⁵. -/
def bank_GRKIBMPBV2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 →
    1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 → 1 ≤ y4 → y4 ≤ 1 →
    1 ≤ y5 → y5 ≤ 1 → 1 ≤ y6 → y6 ≤ 1 →
    0 ≤ yOfX (gamma2x1DivAV2 0) y1 y2 y3 y4 y5 y6

/-- HOL `cell3_hyp` (merge_ineq.hl:3490-3495). -/
def cell3_bank : Prop :=
  bank_QZECFICwt0 ∧ bank_QZECFICwt0corner ∧ bank_QZECFICwt0sqrt8 ∧
    bank_QZECFICwt1 ∧ bank_QZECFICwt2A ∧ bank_CIHTIUM ∧ bank_CJFZZDW

/-- HOL `tsk_hyp` (merge_ineq.hl:1370-1377, string order). -/
def tsk_bank : Prop :=
  bank_TSKAJXYGXSA ∧ bank_TSKAJXYIYOUOBFsharpv2 ∧ bank_TSKAJXYIYOUOBFsym ∧
    bank_TSKAJXYRIBCYXUsharp ∧ bank_TSKAJXYRIBCYXUsym ∧ bank_TSKAJXYTADIAMB ∧
    bank_TSKAJXYWKGUESBsym ∧ bank_TSKAJXYXLLIPLS ∧ bank_TSKAJXYdx4 ∧
    bank_TSKAJXYeulerA

/-- HOL bank entries `GRKIBMP A V2` ∧ `GRKIBMP B V2`
(`add_hyp` order, merge_ineq.hl:3795). -/
def grk_bank : Prop := bank_GRKIBMPAV2 ∧ bank_GRKIBMPBV2

/-! ## Remaining 62 Entries of the 81-Entry `packNonlinearNonOx3q1hIds` Registry

Explicit box-inequality definitions (40 literal entries from `ineq.hl` plus
22 generated entries: 16 `ZTGIJCF4` and 6 `QITNPEA1`) in arrow form matching
the 19-entry consumer slice of `pack_nonlinear_non_ox3q1h`. -/

/-- HOL ineq entry `6096597438 b` (ineq.hl:1661).  Box [3,64]×[1,1]⁵. -/
def bank_6096597438b : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ, 3 ≤ x1 → x1 ≤ 64 → 1 ≤ x2 → x2 ≤ 1 → 1 ≤ x3 → x3 ≤ 1 →
    1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    2 * Real.pi - 2 * asn797k x1 x2 x3 x4 x5 x6 >
      0.591 - 0.0331 * x1 + 0.506 * lfun 1 + 1

/-- HOL ineq entry `6096597438 a` (ineq.hl:1650).  Box [1,1]（单变量 `h`）. -/
def bank_6096597438a : Prop :=
  ∀ h : ℝ, 1 ≤ h → h ≤ 1 → 0.591 - 0.0331 * 64 + 0.506 * lfun 1 + 1 < 0

/-- HOL ineq entry `1965189142 a` (ineq.hl:1598).  Box
[1.0,1.26]×[3,34]×[1,1]⁴. -/
def bank_1965189142a : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ, 1 ≤ x1 → x1 ≤ 1.26 → 3 ≤ x2 → x2 ≤ 34 →
    1 ≤ x3 → x3 ≤ 1 → 1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    2 * Real.pi - 2 * asnFnhk x1 x2 x3 x4 x5 x6 >
      0.591 - 0.0331 * x2 + 0.506 * lfunY1 x1 x2 x3 x4 x5 x6

/-- HOL ineq entry `1965189142 34` (ineq.hl:1587).  Box [1.0,1.26]×[1,1]⁵.
G4 证书在库（`Kepler.Interval.Cases.C1965189142x34`），粘合待量产接线波. -/
def bank_1965189142x34 : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ, 1 ≤ x1 → x1 ≤ 1.26 → 1 ≤ x2 → x2 ≤ 1 →
    1 ≤ x3 → x3 ≤ 1 → 1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    0.591 - 0.0331 * 34 + 0.506 * lfunY1 x1 x2 x3 x4 x5 x6 < 0

/-- HOL ineq entry `JSPEVYT` (ineq.hl:1495).  Box
[1,1]³×[2hmin,√8]²×[2,√8]. -/
def bank_JSPEVYT : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 1 ≤ y1 → y1 ≤ 1 → 1 ≤ y2 → y2 ≤ 1 → 1 ≤ y3 → y3 ≤ 1 →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 * hminus ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    eta_y y4 y5 y6 ^ 2 > 1.34 ^ 2

/-- HOL ineq entry `QITNPEA 4003532128 a` (ineq.hl:1290).  Box
[2hmin,2hplus]×[2,√8]×[√2,√2]³×[2,√8]. -/
def bank_QITNPEA4003532128a : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → Real.sqrt 2 ≤ y3 → y3 ≤ Real.sqrt 2 →
    Real.sqrt 2 ≤ y4 → y4 ≤ Real.sqrt 2 → Real.sqrt 2 ≤ y5 → y5 ≤ Real.sqrt 2 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    delta4Y y1 y2 y3 y4 y5 y6 > 25 ∨
      deltaY y1 y2 y3 y4 y5 y6 > 0.14 ∨ deltaY y1 y2 y3 y4 y5 y6 < 0

/-- HOL ineq entry `IXPOTPA` (ineq.hl:1265).  Box
[2hmin,2hplus]×[2,2hmin]²×[√8,4hmin]×[2,2hmin]². -/
def bank_IXPOTPA : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    Real.sqrt 8 ≤ y4 → y4 ≤ 4 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    deltaY y1 y2 y3 y4 y5 y6 < 0 ∨ delta4Y y1 y2 y3 y4 y5 y6 > 0 ∨
      4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 <
        3.07 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 ∨
      4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 >
        6.45 * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 ∨
      eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 ∨ eta_y y1 y3 y5 ^ 2 > 1.34 ^ 2 ∨
      yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6 > 3 * 0.0057

/-- HOL ineq entry `TXQTPVC` (ineq.hl:1241).  Box
[2hmin,2hplus]×[2,2hmin]²×[2,√8]×[2,2hmin]². -/
def bank_TXQTPVC : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6 > 3 * 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 < 2 ∨ dihY y1 y2 y3 y4 y5 y6 > 2.089 ∨
      dihY y1 y2 y3 y4 y5 y6 < 1.946 ∨
      eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 ∨ eta_y y1 y3 y5 ^ 2 > 1.34 ^ 2

/-- HOL ineq entry `QITNPEA 3725403817` (ineq.hl:1221).  Box
[2hmin,2hplus]×[2,2hmin]³×[2,2.1]×[2,2hmin]².
G4 证书内核闭合（964,984 叶，2026-09-18，公理标准三），粘合待量产接线波. -/
def bank_QITNPEA3725403817 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2.1 → 2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
    dihY y1 y2 y3 y4 y5 y6 < 1.56

/-- HOL ineq entry `QITNPEAv2 4003532128` (ineq.hl:1193).  Box
[2hmin,2hplus]×[2,2hmin]³×[2,√8]×[2,2hmin]². -/
def bank_QITNPEAv24003532128 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 ∨ eta_y y1 y3 y5 ^ 2 > 1.34 ^ 2 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 < 2 ∨ y2 < y3 ∨ y2 < y5 ∨ y2 < y6 ∨
      yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6 -
          0.00457511 - 0.00609451 * dihY y1 y2 y3 y4 y5 y6 > 0

/-- HOL ineq entry `PEMKWKU` (ineq.hl:1169).  Box
[2hmin,2hplus]×[2,√8]×[2,2hmin]×[2,√8]×[2,2hmin]×[2,√8]. -/
def bank_PEMKWU : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    yOfX (gamma23Keep135X (h0cut y1)) y1 y2 y3 y4 y5 y6 >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 < 2 ∨ dihY y1 y2 y3 y4 y5 y6 > 1.074 ∨
      eta_y y1 y2 y6 ^ 2 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2 ∨
      eta_y y1 y3 y5 ^ 2 > 1.34 ^ 2

/-- HOL ineq entry `TEWNSCJ` (ineq.hl:1146).  Box
[2hmin,2hplus]×[2,2hmin]³×[2,√8]×[2,2hmin]². -/
def bank_TEWNSCJ : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6 >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 < 2 ∨
      eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 ∨ eta_y y1 y3 y5 ^ 2 > 1.34 ^ 2

/-- HOL ineq entry `QITNPEA  5400790175 b` (ineq.hl:1121).  Box
[2hmin,2hplus]×[2,2hmin]³×[2hmin,√8]×[2,2hmin]². -/
def bank_QITNPEA5400790175b : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb +
        gamma3f y1 y2 y6 (Real.sqrt 2) lmfun > 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2

/-- HOL ineq entry `QITNPEA  5400790175 a` (ineq.hl:1103).  Box 同上. -/
def bank_QITNPEA5400790175a : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb > 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2

/-- HOL ineq entry `QITNPEA 3848804089` (ineq.hl:1059).  Box
[2hmin,2hplus]×[2,2hmin]⁵（y4 限 [2,2hmin]）. -/
def bank_QITNPEA3848804089 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.161517 +
      0.119482 * dihY y1 y2 y3 y4 y5 y6 > 0

/-- HOL ineq entry `QITNPEA 5814748276` (ineq.hl:1041).  Box 同上. -/
def bank_QITNPEA5814748276 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.00127562 +
      0.00522841 * dihY y1 y2 y3 y4 y5 y6 > 0

/-- HOL ineq entry `QITNPEA 6206775865` (ineq.hl:1023).  Box 同上. -/
def bank_QITNPEA6206775865 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.0142852 -
      0.00609451 * dihY y1 y2 y3 y4 y5 y6 > 0

/-- HOL ineq entry `QITNPEA 5653753305` (ineq.hl:1004).  Box
[2hmin,2hplus]×[2,2hmin]⁵. -/
def bank_QITNPEA5653753305 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + 0.0659 -
      0.042 * dihY y1 y2 y3 y4 y5 y6 > 0

/-- HOL ineq entry `BIXPCGW 9455898160` (ineq.hl:985).  Box
[2hmin,2hplus]×[2,2hmin]⁵.  HOL 字面 `-- #0.00569`（双重负号 = 0.00569）. -/
def bank_BIXPCGW9455898160 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > -0.00569

/-- HOL ineq entry `FWGKMBZ` (ineq.hl:967).  Box
[2hmin,2hplus]×[2,√8]⁵. -/
def bank_FWGKMBZ : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    yOfX deltaX y1 y2 y3 y4 y5 y6 > 0

/-- HOL ineq entry `FHBVYXZ b` (ineq.hl:942).  Box
[2hmin,2hplus]×[2,2hmin]⁵. -/
def bank_FHBVYXZb : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
        gamma3f y1 y2 y6 (Real.sqrt 2) lmfun > 0 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2

/-- HOL ineq entry `FHBVYXZ a` (ineq.hl:914).  Box 同上. -/
def bank_FHBVYXZa : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2

/-- HOL ineq entry `FHBVYXZv2 a` (ineq.hl:888).  Box 同上. -/
def bank_FHBVYXZv2a : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ eta_y y1 y3 y5 ^ 2 < 1.34 ^ 2

/-- HOL ineq entry `QITNPEA 2134082733` (ineq.hl:864).  Box
[2hmin,2hplus]×[2,2hmin]³×[2hmin,√8]×[2,2hmin]². -/
def bank_QITNPEA2134082733 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb - 0.213849 +
        0.119482 * dihY y1 y2 y3 y4 y5 y6 > 0 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-! ### `QITNPEA1` Generated Family (6 Entries; `ineq.hl:827-862`)

Parameterized over `i3 ∈ {1, 2}`, `i4 ∈ {0, 1, 2}` with box endpoints from
`[2, 2*hmin, 2*hplus, √8]` and weight `w = 1 + subcritical_count`. -/

/-- QITNPEA1 模板下界：i=0 ↦ 2，i=1 ↦ 2*hmin，i=2 ↦ 2*hplus. -/
noncomputable def bank_QITNPEA1lo : ℕ → ℝ :=
  fun i => if i = 0 then 2 else if i = 1 then 2 * hminus else 2 * hplus

/-- QITNPEA1 模板上界：i=0 ↦ 2*hmin，i=1 ↦ 2*hplus，i=2 ↦ √8. -/
noncomputable def bank_QITNPEA1hi : ℕ → ℝ :=
  fun i => if i = 0 then 2 * hminus else if i = 1 then 2 * hplus else Real.sqrt 8

/-- 子临界指示（i=1 ↦ 1，其余 ↦ 0；两生成族共用）. -/
def bankGenMid : ℕ → ℝ := fun i => if i = 1 then 1 else 0

/-- QITNPEA1 参数化模板（ineq.hl:829-838 引文逐句）. -/
def bank_QITNPEA1tmpl (i3 i4 : ℕ) : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    2 * hminus ≤ y1 → y1 ≤ 2 * hplus → 2 ≤ y2 → y2 ≤ 2 * hminus →
    bank_QITNPEA1lo i3 ≤ y3 → y3 ≤ bank_QITNPEA1hi i3 →
    bank_QITNPEA1lo i4 ≤ y4 → y4 ≤ bank_QITNPEA1hi i4 →
    2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun /
        (1 + bankGenMid i3 + bankGenMid i4) > 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL idv `QITNPEA1 2 2 9063653052 A` (ineq.hl:845-862 循环). -/
def bank_QITNPEA1_2_2 : Prop := bank_QITNPEA1tmpl 2 2
/-- HOL idv `QITNPEA1 2 1 9063653052 A`. -/
def bank_QITNPEA1_2_1 : Prop := bank_QITNPEA1tmpl 2 1
/-- HOL idv `QITNPEA1 2 0 9063653052 A`. -/
def bank_QITNPEA1_2_0 : Prop := bank_QITNPEA1tmpl 2 0
/-- HOL idv `QITNPEA1 1 2 9063653052 A`. -/
def bank_QITNPEA1_1_2 : Prop := bank_QITNPEA1tmpl 1 2
/-- HOL idv `QITNPEA1 1 1 9063653052 A`. -/
def bank_QITNPEA1_1_1 : Prop := bank_QITNPEA1tmpl 1 1
/-- HOL idv `QITNPEA1 1 0 9063653052 A`. -/
def bank_QITNPEA1_1_0 : Prop := bank_QITNPEA1tmpl 1 0

/-- 模板实例化抽查：i3=2 ↦ (2*hplus, √8)；实例 (2,1) 的 w 项 = 1+0+1 = 2. -/
example : bank_QITNPEA1lo 2 = 2 * hplus ∧ bank_QITNPEA1hi 2 = Real.sqrt 8 ∧
    1 + bankGenMid 2 + bankGenMid 1 = 2 := by
  norm_num [bank_QITNPEA1lo, bank_QITNPEA1hi, bankGenMid]

/-- HOL ineq entry `QITNPEA 9939613598` (ineq.hl:798).  Box
[2hmin,2hplus]×[2,2hmin]³×[2hplus,√8]×[2,2hmin]². -/
def bank_QITNPEA9939613598 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.00457511 -
        0.00609451 * dihY y1 y2 y3 y4 y5 y6 > 0 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL ineq entry `BIXPCGW 7274157868 a` (ineq.hl:776).  Box
[2hmin,2hplus]×[2,2hmin]³×[2hplus,√8]×[2,2hmin]². -/
def bank_BIXPCGW7274157868a : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0.0057 ∨
      dihY y1 y2 y3 y4 y5 y6 < 2.3

/-- HOL ineq entry `BIXPCGW b` (ineq.hl:758).  Box
[2hmin,2hplus]×[2,√8]²×[2,2hplus]×[2,√8]². -/
def bank_BIXPCGWb : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ 2 * hplus → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    delta4Y y1 y2 y3 y4 y5 y6 > 0 ∨
      deltaY y1 y2 y3 y4 y5 y6 > 60 ∨ deltaY y1 y2 y3 y4 y5 y6 < 0

/-- HOL ineq entry `BIXPCGW 1738910218 a2` (ineq.hl:739).  Box 同 `BIXPCGW b`. -/
def bank_BIXPCGW1738910218a2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ 2 * hplus → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    dihY y1 y2 y3 y4 y5 y6 < 2.3

/-- HOL ineq entry `BIXPCGW 7080972881 a2` (ineq.hl:721).  Box
[2hmin,2hplus]×[2hmin,√8]×[2,√8]⁴. -/
def bank_BIXPCGW7080972881a2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 * hminus ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    dihY y1 y2 y3 y4 y5 y6 < 2.3

/-- HOL ineq entry `BIXPCGW 6652007036 a2` (ineq.hl:701).  Box
[2hmin,2hplus]×[2,√8]⁵. -/
def bank_BIXPCGW6652007036a2 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    dihY y1 y2 y3 y4 y5 y6 < 2.8

/-- HOL ineq entry `GLFVCVK4 2477216213 y4subcrit` (ineq.hl:675).  Box
[2hmin,2hplus]×[2hmin,√8]×[2,2hmin]⁴. -/
def bank_GLFVCVK4y4subcrit : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 * hminus ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 > 0.0057 ∨
      eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL ineq entry `GLFVCVK4 2477216213 y4supercrit` (ineq.hl:649).  Box
[2hmin,2hplus]×[2,2h0]×[2,2hmin]×[2hplus,√8]×[2,2hmin]². -/
def bank_GLFVCVK4y4supercrit : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * h0 → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 > 0.0057 ∨
      eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL ineq entry `GLFVCVK4 2477216213 y4crit` (ineq.hl:623).  Box
[2hmin,2hplus]×[2hmin,2hplus]×[2,2hmin]×[2hmin,2hplus]×[2,2hmin]². -/
def bank_GLFVCVK4y4crit : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 * hminus ≤ y2 → y2 ≤ 2 * hplus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hminus ≤ y4 → y4 ≤ 2 * hplus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 3 > 0.0057 ∨
      eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL ineq entry `GLFVCVK4a 8328676778` (ineq.hl:586).  Box
[2hmin,2hplus]×[2,2hmin]²×[2hmin,2hplus]×[2,2hmin]². -/
def bank_GLFVCVK4a8328676778 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
    2 * hminus ≤ y4 → y4 ≤ 2 * hplus → 2 ≤ y5 → y5 ≤ 2 * hminus →
    2 ≤ y6 → y6 ≤ 2 * hminus →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpForceY y1 y2 y3 y4 y5 y6 >
      0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL ineq entry `GLFVCVK4 2477216213` (ineq.hl:559).  Box
[2hmin,2hplus]×[2,√8]⁵. -/
def bank_GLFVCVK4 : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨
      norm2hh y1 y2 y3 y4 y5 y6 < (hplus - hminus) ^ 2 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL ineq entry `MKFKQWU halfwt` (ineq.hl:523).  Box
[2hmin,2hplus]×[2hplus,√8]×[2,√8]×[2hmin,√8]×[2,√8]². -/
def bank_MKFKQWUhalfwt : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 * hplus ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 * hminus ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL ineq entry `MKFKQWU` (ineq.hl:502).  Box
[2hmin,2hplus]×[2hmin,√8]²×[2,√8]×[2hmin,√8]². -/
def bank_MKFKQWU : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 * hminus ≤ y2 → y2 ≤ Real.sqrt 8 → 2 * hminus ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 * hminus ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 * hminus ≤ y6 → y6 ≤ Real.sqrt 8 →
    yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-! ### `ZTGIJCF4` Generated Family (16 Entries; `ineq.hl:456-499`)

Parameterized over `i3, i4, i5, i6 ∈ {0, 1}` with box endpoints from
`[2, 2*hmin, √8]`, weight `w = 1 + subcritical_count`, and bump indicator
`m = 1` iff `w = 2 ∧ i4 = 1`. -/

/-- ZTGIJCF4 模板下界：i=0 ↦ 2，i=1 ↦ 2*hmin. -/
noncomputable def bank_ZTGIJCF4lo : ℕ → ℝ := fun i => if i = 0 then 2 else 2 * hminus

/-- ZTGIJCF4 模板上界：i=0 ↦ 2*hmin，i=1 ↦ √8. -/
noncomputable def bank_ZTGIJCF4hi : ℕ → ℝ := fun i => if i = 0 then 2 * hminus else Real.sqrt 8

/-- ZTGIJCF4 参数化模板（template_F4 引文逐句；w/m 按 `mk_ineq_F4` 展开）. -/
def bank_ZTGIJCF4tmpl (i3 i4 i5 i6 : ℕ) : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ,
    2 * hminus ≤ y1 → y1 ≤ 2 * hplus → 2 ≤ y2 → y2 ≤ 2 * hminus →
    bank_ZTGIJCF4lo i3 ≤ y3 → y3 ≤ bank_ZTGIJCF4hi i3 →
    bank_ZTGIJCF4lo i4 ≤ y4 → y4 ≤ bank_ZTGIJCF4hi i4 →
    bank_ZTGIJCF4lo i5 ≤ y5 → y5 ≤ bank_ZTGIJCF4hi i5 →
    bank_ZTGIJCF4lo i6 ≤ y6 → y6 ≤ bank_ZTGIJCF4hi i6 →
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun /
        (1 + bankGenMid i3 + bankGenMid i4 + bankGenMid i5 + bankGenMid i6) +
      (if 1 + bankGenMid i3 + bankGenMid i4 + bankGenMid i5 + bankGenMid i6 = 2 ∧
          i4 = 1 then 1 else 0 : ℝ) * betaBumpLb >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨
    yOfX rad2X y1 y2 y3 y4 y5 y6 > 2

/-- HOL idv `ZTGIJCF4 1 1 1 1 1821661595` (ineq.hl:486-499 循环). -/
def bank_ZTGIJCF4_1_1_1_1 : Prop := bank_ZTGIJCF4tmpl 1 1 1 1
/-- HOL idv `ZTGIJCF4 1 1 1 0 1821661595`. -/
def bank_ZTGIJCF4_1_1_1_0 : Prop := bank_ZTGIJCF4tmpl 1 1 1 0
/-- HOL idv `ZTGIJCF4 1 1 0 1 1821661595`. -/
def bank_ZTGIJCF4_1_1_0_1 : Prop := bank_ZTGIJCF4tmpl 1 1 0 1
/-- HOL idv `ZTGIJCF4 1 1 0 0 1821661595`. -/
def bank_ZTGIJCF4_1_1_0_0 : Prop := bank_ZTGIJCF4tmpl 1 1 0 0
/-- HOL idv `ZTGIJCF4 1 0 1 1 1821661595`. -/
def bank_ZTGIJCF4_1_0_1_1 : Prop := bank_ZTGIJCF4tmpl 1 0 1 1
/-- HOL idv `ZTGIJCF4 1 0 1 0 1821661595`. -/
def bank_ZTGIJCF4_1_0_1_0 : Prop := bank_ZTGIJCF4tmpl 1 0 1 0
/-- HOL idv `ZTGIJCF4 1 0 0 1 1821661595`. -/
def bank_ZTGIJCF4_1_0_0_1 : Prop := bank_ZTGIJCF4tmpl 1 0 0 1
/-- HOL idv `ZTGIJCF4 1 0 0 0 1821661595`. -/
def bank_ZTGIJCF4_1_0_0_0 : Prop := bank_ZTGIJCF4tmpl 1 0 0 0
/-- HOL idv `ZTGIJCF4 0 1 1 1 1821661595`. -/
def bank_ZTGIJCF4_0_1_1_1 : Prop := bank_ZTGIJCF4tmpl 0 1 1 1
/-- HOL idv `ZTGIJCF4 0 1 1 0 1821661595`. -/
def bank_ZTGIJCF4_0_1_1_0 : Prop := bank_ZTGIJCF4tmpl 0 1 1 0
/-- HOL idv `ZTGIJCF4 0 1 0 1 1821661595`. -/
def bank_ZTGIJCF4_0_1_0_1 : Prop := bank_ZTGIJCF4tmpl 0 1 0 1
/-- HOL idv `ZTGIJCF4 0 1 0 0 1821661595`. -/
def bank_ZTGIJCF4_0_1_0_0 : Prop := bank_ZTGIJCF4tmpl 0 1 0 0
/-- HOL idv `ZTGIJCF4 0 0 1 1 1821661595`. -/
def bank_ZTGIJCF4_0_0_1_1 : Prop := bank_ZTGIJCF4tmpl 0 0 1 1
/-- HOL idv `ZTGIJCF4 0 0 1 0 1821661595`. -/
def bank_ZTGIJCF4_0_0_1_0 : Prop := bank_ZTGIJCF4tmpl 0 0 1 0
/-- HOL idv `ZTGIJCF4 0 0 0 1 1821661595`. -/
def bank_ZTGIJCF4_0_0_0_1 : Prop := bank_ZTGIJCF4tmpl 0 0 0 1
/-- HOL idv `ZTGIJCF4 0 0 0 0 1821661595`. -/
def bank_ZTGIJCF4_0_0_0_0 : Prop := bank_ZTGIJCF4tmpl 0 0 0 0

/-- 模板实例化抽查：边界 x/X 归约；(0,1,0,0) 恰 y4 critical ↦ w=2, m=1；
(1,1,1,1) 全 critical ↦ w=5, m=0. -/
example : bank_ZTGIJCF4lo 0 = 2 ∧ bank_ZTGIJCF4hi 0 = 2 * hminus ∧
    bank_ZTGIJCF4lo 1 = 2 * hminus ∧ bank_ZTGIJCF4hi 1 = Real.sqrt 8 ∧
    1 + bankGenMid 0 + bankGenMid 0 + bankGenMid 0 + bankGenMid 0 = 1 ∧
    (if 1 + bankGenMid 0 + bankGenMid 1 + bankGenMid 0 + bankGenMid 0 = 2 ∧
        (1 : ℕ) = 1 then 1 else 0 : ℝ) = 1 ∧
    (if 1 + bankGenMid 1 + bankGenMid 1 + bankGenMid 1 + bankGenMid 1 = 2 ∧
        (1 : ℕ) = 1 then 1 else 0 : ℝ) = 0 := by
  norm_num [bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, bankGenMid]

/-- 生成族实例为纯模板应用（语句级忠实性机器锚：16+6 实例逐一 `rfl`
化简到显式盒式）. -/
example : bank_ZTGIJCF4_0_1_0_0 = bank_ZTGIJCF4tmpl 0 1 0 0 := rfl
example : bank_QITNPEA1_2_0 = bank_QITNPEA1tmpl 2 0 := rfl

/-- HOL ineq entry `ZTGIJCF0` (ineq.hl:446).  Box [1,1]（单变量 `dummy`）：
5-叶以上聚簇常数核算 `5a + b·2π > 0`. -/
def bank_ZTGIJCF0 : Prop :=
  ∀ _dummy : ℝ, 1 ≤ _dummy → _dummy ≤ 1 →
    5 * aSpine5 + bSpine5 * 2 * Real.pi > 0

/-- HOL ineq entry `GCKBQEA` (ineq.hl:1352).  Box [2hmin,2hplus]×[2,√8]⁵. -/
def bank_GCKBQEA : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    dihY y1 y2 y3 y4 y5 y6 > 0.606

/-- HOL ineq entry `RQWUDDU` (ineq.hl:1332).  Box 同上. -/
def bank_RQWUDDU : Prop :=
  ∀ y1 y2 y3 y4 y5 y6 : ℝ, 2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    dihY y1 y2 y3 y4 y5 y6 > 0.76 ∨ eta_y y1 y2 y6 ^ 2 > 2 ∨
      eta_y y1 y3 y5 ^ 2 > 2

/-- HOL bank remainder `pack_nonlinear_rest`（merge_ineq.hl:118-134 过滤的
81 条中除 19 条消费切片外的 62 条）：显式盒式逐条合取，顺序 =
IdLists.lean `packNonlinearNonOx3q1hIds` 注册序.  证明债逐条落在各
`bank_*` 陈述上（deferred-compute；在库两案的粘合注记见各 docstring）。 -/
def pack_nonlinear_rest : Prop :=
  bank_6096597438b ∧ bank_6096597438a ∧ bank_1965189142a ∧ bank_1965189142x34 ∧
    bank_JSPEVYT ∧ bank_QITNPEA4003532128a ∧ bank_IXPOTPA ∧ bank_TXQTPVC ∧
    bank_QITNPEA3725403817 ∧ bank_QITNPEAv24003532128 ∧ bank_PEMKWU ∧
    bank_TEWNSCJ ∧ bank_QITNPEA5400790175b ∧ bank_QITNPEA5400790175a ∧
    bank_QITNPEA3848804089 ∧ bank_QITNPEA5814748276 ∧ bank_QITNPEA6206775865 ∧
    bank_QITNPEA5653753305 ∧ bank_BIXPCGW9455898160 ∧ bank_FWGKMBZ ∧
    bank_FHBVYXZb ∧ bank_FHBVYXZa ∧ bank_FHBVYXZv2a ∧ bank_QITNPEA2134082733 ∧
    bank_QITNPEA1_2_2 ∧ bank_QITNPEA1_2_1 ∧ bank_QITNPEA1_2_0 ∧
    bank_QITNPEA1_1_2 ∧ bank_QITNPEA1_1_1 ∧ bank_QITNPEA1_1_0 ∧
    bank_QITNPEA9939613598 ∧ bank_BIXPCGW7274157868a ∧ bank_BIXPCGWb ∧
    bank_BIXPCGW1738910218a2 ∧ bank_BIXPCGW7080972881a2 ∧
    bank_BIXPCGW6652007036a2 ∧ bank_GLFVCVK4y4subcrit ∧
    bank_GLFVCVK4y4supercrit ∧ bank_GLFVCVK4y4crit ∧
    bank_GLFVCVK4a8328676778 ∧ bank_GLFVCVK4 ∧ bank_MKFKQWUhalfwt ∧
    bank_MKFKQWU ∧ bank_ZTGIJCF4_1_1_1_1 ∧ bank_ZTGIJCF4_1_1_1_0 ∧
    bank_ZTGIJCF4_1_1_0_1 ∧ bank_ZTGIJCF4_1_1_0_0 ∧ bank_ZTGIJCF4_1_0_1_1 ∧
    bank_ZTGIJCF4_1_0_1_0 ∧ bank_ZTGIJCF4_1_0_0_1 ∧ bank_ZTGIJCF4_1_0_0_0 ∧
    bank_ZTGIJCF4_0_1_1_1 ∧ bank_ZTGIJCF4_0_1_1_0 ∧ bank_ZTGIJCF4_0_1_0_1 ∧
    bank_ZTGIJCF4_0_1_0_0 ∧ bank_ZTGIJCF4_0_0_1_1 ∧ bank_ZTGIJCF4_0_0_1_0 ∧
    bank_ZTGIJCF4_0_0_0_1 ∧ bank_ZTGIJCF4_0_0_0_0 ∧ bank_ZTGIJCF0 ∧
    bank_GCKBQEA ∧ bank_RQWUDDU

/-- HOL `pack_nonlinear_non_ox3q1h` (merge_ineq.hl:118-122).  Structured
form (MERGE-INEQ wave 0, route A'): the 19 TSKAJXY consumption slices
(§1.2 table) + the 62-entry rest leaf.  Against the 81-entry HOL bank
this differs by conjunction reordering + rest folding — registered
reconciliation (charter §4.3 item 8). -/
def pack_nonlinear_non_ox3q1h : Prop :=
  cell3_bank ∧ tsk_bank ∧ grk_bank ∧ pack_nonlinear_rest

/-- HOL `tsk_hyp` (body was `sorry`; now the tsk slice bank). -/
def tsk_hyp : Prop := tsk_bank

/-- Named projection of the cell3 slice group (no bare `.1` chains;
charter §6.5). -/
theorem proj_cell3_bank (h : pack_nonlinear_non_ox3q1h) : cell3_bank := h.1

/-- Named projection of the tsk slice group. -/
theorem proj_tsk_bank (h : pack_nonlinear_non_ox3q1h) : tsk_bank := h.2.1

/-- Named projection of the GRKIBMP slice group. -/
theorem proj_grk_bank (h : pack_nonlinear_non_ox3q1h) : grk_bank := h.2.2.1

/-- HOL `frustum u v h a` (vol1.hl; 4th argument inert, kept for arity):
the slab `0 <= (x-u).dot(v-u) <= h * norm(v-u)`.  Reconstructed from use
sites (FRUSTT_RCONE_GE, MCELL2_VOL_SPLIT_EXPLICIT). -/
def frustum (u v : V3) (h _a : ℝ) : Set V3 :=
  {x : V3 | 0 ≤ (x - u) ⬝ᵥ (v - u) ∧ (x - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖}

/-- HOL `frustt u v h a` (vol1.hl): `frustum u v h a ∩ rcone_gt u v a`.
Reconstructed from use sites. -/
def frustt (u v : V3) (h a : ℝ) : Set V3 :=
  frustum u v h a ∩ rconeGt u v a

/-! ## TSKAJXY2.hl: the 0/3/4-cell special case -/

/-- HOL `cell3_from_ineq` (TSKAJXY2.hl:61-70). -/
def cell3_from_ineq : Prop :=
  ∀ y4 y5 y6 : ℝ, 2 ≤ y4 → 2 ≤ y5 → 2 ≤ y6 →
    y4 ≤ 2 * Real.sqrt 2 → y5 ≤ 2 * Real.sqrt 2 → y6 ≤ 2 * Real.sqrt 2 →
    eta_y y4 y5 y6 < Real.sqrt 2 → 0 ≤ gamma3f y4 y5 y6 (Real.sqrt 2) lmfun

/-- HOL `GRKIBMP_concl` (TSKAJXY2.hl:73-75). -/
def GRKIBMP_concl : Prop :=
  ∀ y : ℝ, 2 ≤ y → y ≤ Real.sqrt 8 → 0 ≤ gamma2_x_div_azim_v2 (h0cut y) (y * y)

/-- HOL `tsk_hyp_new` (TSKAJXY2.hl:77-78). -/
def tsk_hyp_new : Prop := GRKIBMP_concl ∧ cell3_from_ineq ∧ tsk_hyp

/- HOL `cell3_from_ineq_thm` — its declaration block was moved verbatim
(pure block move; statement and docstring byte-identical) to the end of the
wave-2a kit below, after `mi_REAL_WLOG_SIMPLEX_3d`, so the wave-2b proof can
consume the `mi_*` kit (Lean has no forward references; the HOL source makes
the same move: the theorem sits at merge_ineq.hl:3507, after its kit at
:2873-3425).  See `cell3_from_ineq_thm` below. -/

end Kepler.Text
