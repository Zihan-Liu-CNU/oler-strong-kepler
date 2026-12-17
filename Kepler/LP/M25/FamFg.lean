/-
  Kepler.Text.LP.M25.FamFg — `TreeOKR2F.fg` face-data predicate + reduction
  (lane `hlp-m25-faceonly-w1`, PLAN B option (b), DEBT D8 wiring layer).

  `fg` must supply the local face data used by `FamBridge`:
  * `hverts` / `hedges` : the local fan face's vertex/edge sets, read off the
    split node's `splitFace` vertex list mapped through the graph-fan iso
    `ctx.h`;
  * `hd*` : the local non-edge (diagonal) distances are the fan `y4'` values;
  * `hM*` : those values are `>= 3` / `>= sqrt8` (the equality-form guard
    `y4pFan d = 3` / `= sqrt8` instantiates them).

  This module defines the two predicates (`quadFaceData` / `pentFaceData`) and
  proves the reduction to the model rows via `FamBridge`.  The EXTRACTION of
  the predicates from `splitFace` + `face_image_eq` / `list_face_eq_findFaceDarts`
  is the remaining wiring (see the module docstring and DEBT-3FAM D8).

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.M25.FamBridge

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.M25.FamFg

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.M25.FamBridge

/-- `splitFace` vertex `i` mapped to the fan point (`0` when out of range). -/
def sfVert (ctx : LpGeoCtx) (n : LpSplitNode) (i : Nat) : V3 :=
  ctx.h ((n.splitFace.getD i 0).toNat)

/-- Quad face data at a 4-dart: `vPrime`/`ePrime` = the split face's vertex /
edge lists, the two diagonals are the fan `y4'` values, and both are `≥ 3`. -/
def quadFaceData (ctx : LpGeoCtx) (n : LpSplitNode) (i : Nat) : Prop :=
  let f := (hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i))
  let v0 := sfVert ctx n 0
  let v1 := sfVert ctx n 1
  let v2 := sfVert ctx n 2
  let v3 := sfVert ctx n 3
  (∀ v : V3, v ∈ vPrime_p2 ctx.V f ↔ v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3) ∧
  (∀ v w : V3, ({v, w} : Set V3) ∈ ePrime_p2 ctx.E f ↔
    (({v, w} = ({v0, v1} : Set V3)) ∨ ({v, w} = ({v1, v2} : Set V3)) ∨
     ({v, w} = ({v2, v3} : Set V3)) ∨ ({v, w} = ({v3, v0} : Set V3)))) ∧
  dist v0 v2 = y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))) ∧
  dist v1 v3 = y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ∧
  (3 : ℝ) ≤ y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))) ∧
  (3 : ℝ) ≤ y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i))

/-- Pent face data at a 5-dart: `vPrime`/`ePrime` = the split face's vertex /
edge lists, the five diagonals are the fan `y4'` iterates, each `≥ sqrt8`. -/
def pentFaceData (ctx : LpGeoCtx) (n : LpSplitNode) (i : Nat) : Prop :=
  let d0 := ctx.g (dk ctx.gdata 5 i)
  let d1 := fFanPairExt 0 ctx.V ctx.E d0
  let d2 := fFanPairExt 0 ctx.V ctx.E d1
  let d3 := fFanPairExt 0 ctx.V ctx.E d2
  let d4 := fFanPairExt 0 ctx.V ctx.E d3
  let f := (hypermapOfFanTl ctx.V ctx.E ctx.hfan).face d0
  let v0 := sfVert ctx n 0
  let v1 := sfVert ctx n 1
  let v2 := sfVert ctx n 2
  let v3 := sfVert ctx n 3
  let v4 := sfVert ctx n 4
  (∀ v : V3, v ∈ vPrime_p2 ctx.V f ↔
    v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 ∨ v = v4) ∧
  (∀ v w : V3, ({v, w} : Set V3) ∈ ePrime_p2 ctx.E f ↔
    (({v, w} = ({v0, v1} : Set V3)) ∨ ({v, w} = ({v1, v2} : Set V3)) ∨
     ({v, w} = ({v2, v3} : Set V3)) ∨ ({v, w} = ({v3, v4} : Set V3)) ∨
     ({v, w} = ({v4, v0} : Set V3)))) ∧
  dist v0 v2 = y4pFan ctx.V ctx.E d1 ∧
  dist v1 v3 = y4pFan ctx.V ctx.E d2 ∧
  dist v2 v4 = y4pFan ctx.V ctx.E d3 ∧
  dist v3 v0 = y4pFan ctx.V ctx.E d4 ∧
  dist v4 v1 = y4pFan ctx.V ctx.E d0 ∧
  Real.sqrt 8 ≤ y4pFan ctx.V ctx.E d1 ∧
  Real.sqrt 8 ≤ y4pFan ctx.V ctx.E d2 ∧
  Real.sqrt 8 ≤ y4pFan ctx.V ctx.E d3 ∧
  Real.sqrt 8 ≤ y4pFan ctx.V ctx.E d4 ∧
  Real.sqrt 8 ≤ y4pFan ctx.V ctx.E d0

/-- `quadFaceData` ⟹ the `ineq118` model row (via `FamBridge`). -/
theorem mSatRX_ineq118_of_quadFaceData (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hmain : lp_main_estimate) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .ineq118) (n : LpSplitNode)
    (h : quadFaceData ctx n i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .ineq118 i) := by
  obtain ⟨hverts, hedges, hd1, hd2, hM1, hM2⟩ := h
  exact mSatRX_ineq118_of_faceData ctx hE hmain hi hverts hedges hd1 hd2 hM1 hM2

/-- `pentFaceData` ⟹ the `tau5h` model row (the three printed `sqrt8` bounds;
the remaining two pent diagonals are supplied by the caller's `h`). -/
theorem mSatRX_tau5h_of_pentFaceData (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hmain : lp_main_estimate) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .tau5h) (n : LpSplitNode)
    (h : pentFaceData ctx n i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tau5h i) := by
  obtain ⟨hverts, hedges, hd1, hd2, hd3, hd4, hd5, hM1, hM2, hM3, hM4, hM5⟩ := h
  exact mSatRX_tau5h_of_faceData ctx hE hmain hi hverts hedges hd1 hd2 hd3 hd4 hd5
    hM1 hM2 hM3 hM4 hM5


end Kepler.Text.LP.M25.FamFg
