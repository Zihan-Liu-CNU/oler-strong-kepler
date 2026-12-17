/-
  Kepler.Text.LP.M25.FamFgWire — `TreeOKR2F.fg` face-data wiring
  (lane `hlp-m25-faceonly-w1`, D8 final piece, 2026-12-10).

  The `fg` slot of `TreeOKR2F` (`LpSplitNode → Nat → LpGeoCtx → Prop`) carries
  the split node's face data: the `splitFace` vertex list, the graph face list
  correspondence, the cyclic dart order (`nextDart`/`prevDart`) and the fan
  `y4'` guard values.  This module packages those as two data predicates
  (`fgQuadData` / `fgPentData`) and proves they supply `quadFaceData` /
  `pentFaceData` (hence the model rows) once the terminal dart is matched.

  The terminal-dart match (`dk gdata 4 i = (a,b)`) is an explicit premise
  (the split-tree wiring knows it); `nextDart`/`prevDart` cyclic order is
  split-tree data (not re-proved here).

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.M25.FamExtract

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.M25.FamFgWire

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listPairs listOfDarts findFaceDarts)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.M25.FamFg Kepler.Text.LP.M25.FamExtract

/-- Face data for a quad split node: `splitFace = [a,b,c,e]` is a graph face,
its dart cycle and the two fan `y4'` guard values. -/
def fgQuadData (ctx : LpGeoCtx) (n : LpSplitNode) (a b c e : ℕ) : Prop :=
  n.splitFace = ([a, b, c, e].map (fun x => (x : Int))) ∧
  ([a, b, c, e] : List ℕ) ∈ ctx.L ∧
  findFaceDarts ctx.L (a, b) = listPairs [a, b, c, e] ∧
  (∀ k, sfVert ctx n k = ctx.h ([a, b, c, e].getD k 0)) ∧
  GraphData.nextDart ctx.gdata (a, b) = (b, c) ∧
  GraphData.prevDart ctx.gdata (a, b) = (e, a) ∧
  GraphData.prevDart ctx.gdata (b, c) = (a, b) ∧
  y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))) = 3 ∧
  y4pFan ctx.V ctx.E (ctx.g (a, b)) = 3

/-- Face data for a pent split node: `splitFace = [a,b,c,e,f]` is a graph
face, its dart cycle and the five fan `y4'` guard values. -/
def fgPentData (ctx : LpGeoCtx) (n : LpSplitNode) (a b c e f : ℕ) : Prop :=
  n.splitFace = ([a, b, c, e, f].map (fun x => (x : Int))) ∧
  ([a, b, c, e, f] : List ℕ) ∈ ctx.L ∧
  findFaceDarts ctx.L (a, b) = listPairs [a, b, c, e, f] ∧
  (∀ k, sfVert ctx n k = ctx.h ([a, b, c, e, f].getD k 0)) ∧
  GraphData.nextDart ctx.gdata (a, b) = (b, c) ∧
  GraphData.nextDart ctx.gdata (b, c) = (c, e) ∧
  GraphData.nextDart ctx.gdata (c, e) = (e, f) ∧
  GraphData.nextDart ctx.gdata (e, f) = (f, a) ∧
  GraphData.prevDart ctx.gdata (a, b) = (f, a) ∧
  GraphData.prevDart ctx.gdata (b, c) = (a, b) ∧
  GraphData.prevDart ctx.gdata (c, e) = (b, c) ∧
  GraphData.prevDart ctx.gdata (e, f) = (c, e) ∧
  GraphData.prevDart ctx.gdata (f, a) = (e, f) ∧
  y4pFan ctx.V ctx.E (ctx.g (a, b)) = Real.sqrt 8 ∧
  y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))) = Real.sqrt 8 ∧
  y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b)))) = Real.sqrt 8 ∧
  y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b))))) = Real.sqrt 8 ∧
  y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b)))))) = Real.sqrt 8

/-- **Quad wiring**: `fgQuadData` + the terminal dart match imply
`quadFaceData`. -/
theorem quadFaceData_of_fgQuadData (ctx : LpGeoCtx) (n : LpSplitNode)
    {i a b c e : ℕ} (h : fgQuadData ctx n a b c e)
    (hdart : dk ctx.gdata 4 i = (a, b)) :
    quadFaceData ctx n i := by
  obtain ⟨hsfL, hl, hfind, hsf, hnext, hprev, hprev2, hg1, hg2⟩ := h
  refine quadFaceData_of_list ctx n hl ?_ hdart ?_ hsf hnext hprev hprev2 hg1 hg2
  · rfl
  · rw [hfind]

/-- **Pent wiring**: `fgPentData` + the terminal dart match imply
`pentFaceData`. -/
theorem pentFaceData_of_fgPentData (ctx : LpGeoCtx) (n : LpSplitNode)
    {i a b c e f : ℕ} (h : fgPentData ctx n a b c e f)
    (hdart : dk ctx.gdata 5 i = (a, b)) :
    pentFaceData ctx n i := by
  obtain ⟨hsfL, hl, hfind, hsf, hn1, hn2, hn3, hn4, hp1, hp2, hp3, hp4, hp5,
    hg1, hg2, hg3, hg4, hg5⟩ := h
  refine pentFaceData_of_list ctx n hl ?_ hdart ?_ hsf hn1 hn2 hn3 hn4 hp1 hp2 hp3 hp4 hp5
    hg1 hg2 hg3 hg4 hg5
  · rfl
  · rw [hfind]

/-- `TreeOKR2F.fg` shape for the quad root case (`kid = 4`). -/
def fgQuad (n : LpSplitNode) (kid : Nat) (ctx : LpGeoCtx) : Prop :=
  kid = 4 ∧ ∃ a b c e : ℕ, fgQuadData ctx n a b c e

/-- `TreeOKR2F.fg` shape for the pent root case (`kid = 0`). -/
def fgPent (n : LpSplitNode) (kid : Nat) (ctx : LpGeoCtx) : Prop :=
  kid = 0 ∧ ∃ a b c e f : ℕ, fgPentData ctx n a b c e f

/-- Composed quad model-row supply from the `fg` data. -/
theorem mSatRX_ineq118_of_fgQuad (ctx : LpGeoCtx) (n : LpSplitNode)
    (hE : ctx.E = ESTD ctx.V) (hmain : lp_main_estimate)
    {i a b c e : ℕ} (hi : i ∈ famIndicesX ctx.gdata .ineq118)
    (h : fgQuadData ctx n a b c e) (hdart : dk ctx.gdata 4 i = (a, b)) :
    mSatRX ctx.P (modelOfReal ctx.gdata .ineq118 i) :=
  mSatRX_ineq118_of_quadFaceData ctx hE hmain hi n
    (quadFaceData_of_fgQuadData ctx n h hdart)

/-- Composed pent model-row supply from the `fg` data. -/
theorem mSatRX_tau5h_of_fgPent (ctx : LpGeoCtx) (n : LpSplitNode)
    (hE : ctx.E = ESTD ctx.V) (hmain : lp_main_estimate)
    {i a b c e f : ℕ} (hi : i ∈ famIndicesX ctx.gdata .tau5h)
    (h : fgPentData ctx n a b c e f) (hdart : dk ctx.gdata 5 i = (a, b)) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tau5h i) :=
  mSatRX_tau5h_of_pentFaceData ctx hE hmain hi n
    (pentFaceData_of_fgPentData ctx n h hdart)


end Kepler.Text.LP.M25.FamFgWire
