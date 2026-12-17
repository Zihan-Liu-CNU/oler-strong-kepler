/-
  Kepler.Text.LP.M25.FamExtractCore — face-step / diagonal identification on the
  graph-fan iso (lane `hlp-m25-faceonly-w1`, option (b) upstream core,
  2026-12-10).

  `LpGraphIsoBridge` already exposes the two needed transport laws:
  * `ctx.g_nextDart hd : ctx.g (nextDart d) = fFanPairExt 0 V E (ctx.g d)`;
  * `ctx.g_prevDart hd : ctx.g (prevDart d) = invFun (fFanPairExt 0 V E) (ctx.g d)`.
  This module turns them into the two face-data lemmas `FamFg` needs:

  * `fFanPairExt_face_step` — on a face dart, `f_fan_pair_ext` is the graph's
    next-dart step (`listPairs` order);
  * `y4pFan_face_diag` — `y4'` is the distance from `d.2` to the previous face
    dart's first vertex (the quad/pent diagonal).

  Pure addition; no existing declaration is touched.

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpGraphIsoBridge

@[expose] public section

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.M25.FamExtractCore

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts)
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.Point

/-- **Face step (fan form)**: on a graph dart, `f_fan_pair_ext` of the fan dart
is the gr image of the graph's next dart. -/
theorem fFanPairExt_eq_g_nextDart (ctx : LpGeoCtx) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts ctx.L) :
    fFanPairExt 0 ctx.V ctx.E (ctx.g d) = ctx.g (GraphData.nextDart ctx.gdata d) :=
  (ctx.g_nextDart hd).symm

/-- **Face step (list form)**: for consecutive face darts `(a,b) → (b,c)`,
`f_fan_pair_ext` maps the fan dart `(h a, h b)` to `(h b, h c)`. -/
theorem fFanPairExt_face_step (ctx : LpGeoCtx) {a b c : ℕ}
    (hab : (a, b) ∈ listOfDarts ctx.L)
    (hnext : GraphData.nextDart ctx.gdata (a, b) = (b, c)) :
    fFanPairExt 0 ctx.V ctx.E (ctx.g (a, b)) = ctx.g (b, c) := by
  rw [fFanPairExt_eq_g_nextDart ctx hab, hnext]

/-- **Diagonal identification (fan form)**: `y4'` at a fan dart is the
distance from the dart's second vertex to the previous face dart's first
vertex. -/
theorem y4pFan_eq_dist_prevDart (ctx : LpGeoCtx) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts ctx.L) :
    y4pFan ctx.V ctx.E (ctx.g d)
      = dist (ctx.g d).2 (ctx.g (GraphData.prevDart ctx.gdata d)).1 := by
  unfold y4pFan
  rw [← ctx.g_prevDart hd]

/-- **Diagonal identification (list form)**: for a face dart `(a,b)` whose
previous face dart is `(z,a)`, `y4'` is the diagonal `dist (h b) (h z)`. -/
theorem y4pFan_face_diag (ctx : LpGeoCtx) {a b z : ℕ}
    (hab : (a, b) ∈ listOfDarts ctx.L)
    (hprev : GraphData.prevDart ctx.gdata (a, b) = (z, a)) :
    y4pFan ctx.V ctx.E (ctx.g (a, b)) = dist (ctx.h b) (ctx.h z) := by
  rw [y4pFan_eq_dist_prevDart ctx hab, hprev]
  simp only [ctx.hgdec]


end Kepler.Text.LP.M25.FamExtractCore
