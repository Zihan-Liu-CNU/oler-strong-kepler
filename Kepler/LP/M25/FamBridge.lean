/-
  Kepler.Text.LP.M25.FamBridge — `fg → hnonedge` combinatorial bridge
  (lane `hlp-m25-faceonly-w1`, PLAN B option (b), 2026-12-10).

  The landed TameLp wrappers (`ineq_tau4_diag3_tauVEF` / `ineq_tau5_diags_tauVEF`)
  take the local-fan non-edge bound `hnonedge`.  This module proves that
  `hnonedge` follows from the SPLIT FACE DATA alone:

  * `hverts`  : the local vertex set `vPrime_p2 V f` is exactly `{v0,…,vk}`;
  * `hedges`  : the local edge set `ePrime_p2 E f` is exactly the face cycle;
  * `hd1…`    : the non-edge (diagonal) distances equal the fan `y4'` values;
  * `hM…`     : those values are `≥ 3` (quad diag3) / `≥ sqrt8` (pent diags).

  The case bash enumerates the (k+1)^2 vertex pairs; edge pairs contradict
  `{v,w} ∉ ePrime`, the diagonals are discharged by `hd`/`hM`.  The `fg`
  supplier (TreeOKR2F) provides `hverts`/`hedges`/`hd` from the split node's
  `splitFace` vertex list (wiring layer, DEBT D1/D2).

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpGeoIneq106
public import Kepler.LP.M25.FamSupply3

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.M25.FamBridge

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.M25.FamSupply3
open Kepler.Text.LP.GeoCore.RealEmit

/-- **Quad bridge**: `vPrime = {v0,v1,v2,v3}`, `ePrime` = the 4-cycle, and the
two diagonals `{v0,v2}` / `{v1,v3}` have distances `M1` / `M2 ≥ 3` ⟹ the
local non-edge bound `3 ≤ dist`. -/
theorem hnonedge4_of_faceData {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    {v0 v1 v2 v3 : V3} {M1 M2 : ℝ}
    (hverts : ∀ v : V3, v ∈ vPrime_p2 V f ↔ v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3)
    (hedges : ∀ v w : V3, ({v, w} : Set V3) ∈ ePrime_p2 E f ↔
      (({v, w} = ({v0, v1} : Set V3)) ∨ ({v, w} = ({v1, v2} : Set V3)) ∨
       ({v, w} = ({v2, v3} : Set V3)) ∨ ({v, w} = ({v3, v0} : Set V3))))
    (hd1 : dist v0 v2 = M1) (hd2 : dist v1 v3 = M2)
    (hM1 : (3 : ℝ) ≤ M1) (hM2 : (3 : ℝ) ≤ M2) :
    ∀ v w : V3, v ≠ w → v ∈ vPrime_p2 V f → w ∈ vPrime_p2 V f →
      ({v, w} : Set V3) ∉ ePrime_p2 E f → (3 : ℝ) ≤ dist v w := by
  intro v w hvw hv hw hne
  rcases (hverts v).mp hv with rfl | rfl | rfl | rfl <;>
    rcases (hverts w).mp hw with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hvw
    | (exfalso; exact hne ((hedges _ _).mpr (by
        first
        | exact Or.inl rfl
        | exact Or.inl (Set.pair_comm v w)
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inl (Set.pair_comm v w))
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inl (Set.pair_comm v w)))
        | exact Or.inr (Or.inr (Or.inr rfl))
        | exact Or.inr (Or.inr (Or.inr (Set.pair_comm v w))))))
    | linarith [hd1, hd2, hM1, hM2, dist_comm v w]

/-- **Pent bridge**: `vPrime = {v0,…,v4}`, `ePrime` = the 5-cycle, and the five
diagonals have distances `M1…M5 ≥ sqrt8` ⟹ the local non-edge bound. -/
theorem hnonedge5_of_faceData {V : Set V3} {E : Set (Set V3)} {f : Set (V3 × V3)}
    {v0 v1 v2 v3 v4 : V3} {M1 M2 M3 M4 M5 : ℝ}
    (hverts : ∀ v : V3, v ∈ vPrime_p2 V f ↔
      v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 ∨ v = v4)
    (hedges : ∀ v w : V3, ({v, w} : Set V3) ∈ ePrime_p2 E f ↔
      (({v, w} = ({v0, v1} : Set V3)) ∨ ({v, w} = ({v1, v2} : Set V3)) ∨
       ({v, w} = ({v2, v3} : Set V3)) ∨ ({v, w} = ({v3, v4} : Set V3)) ∨
       ({v, w} = ({v4, v0} : Set V3))))
    (hd1 : dist v0 v2 = M1) (hd2 : dist v1 v3 = M2) (hd3 : dist v2 v4 = M3)
    (hd4 : dist v3 v0 = M4) (hd5 : dist v4 v1 = M5)
    (hM1 : Real.sqrt 8 ≤ M1) (hM2 : Real.sqrt 8 ≤ M2) (hM3 : Real.sqrt 8 ≤ M3)
    (hM4 : Real.sqrt 8 ≤ M4) (hM5 : Real.sqrt 8 ≤ M5) :
    ∀ v w : V3, v ≠ w → v ∈ vPrime_p2 V f → w ∈ vPrime_p2 V f →
      ({v, w} : Set V3) ∉ ePrime_p2 E f → Real.sqrt 8 ≤ dist v w := by
  intro v w hvw hv hw hne
  rcases (hverts v).mp hv with rfl | rfl | rfl | rfl | rfl <;>
    rcases (hverts w).mp hw with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hvw
    | (exfalso; exact hne ((hedges _ _).mpr (by
        first
        | exact Or.inl rfl
        | exact Or.inl (Set.pair_comm v w)
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inl (Set.pair_comm v w))
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inl (Set.pair_comm v w)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (Set.pair_comm v w))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Set.pair_comm v w)))))))
    | linarith [hd1, hd2, hd3, hd4, hd5, hM1, hM2, hM3, hM4, hM5, dist_comm v w]

/-- **Composed quad supply**: face data + the two diagonal distances being
`≥ 3` imply the `ineq118` model row (via `mSatRX_ineq118_of_diag3`). -/
theorem mSatRX_ineq118_of_faceData (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hmain : lp_main_estimate) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .ineq118)
    {v0 v1 v2 v3 : V3} {M1 M2 : ℝ}
    (hverts : ∀ v : V3, v ∈ vPrime_p2 ctx.V
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i))) ↔
      v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3)
    (hedges : ∀ v w : V3, ({v, w} : Set V3) ∈ ePrime_p2 ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i))) ↔
      (({v, w} = ({v0, v1} : Set V3)) ∨ ({v, w} = ({v1, v2} : Set V3)) ∨
       ({v, w} = ({v2, v3} : Set V3)) ∨ ({v, w} = ({v3, v0} : Set V3))))
    (hd1 : dist v0 v2 = M1) (hd2 : dist v1 v3 = M2)
    (hM1 : (3 : ℝ) ≤ M1) (hM2 : (3 : ℝ) ≤ M2) :
    mSatRX ctx.P (modelOfReal ctx.gdata .ineq118 i) :=
  mSatRX_ineq118_of_diag3 ctx hE hmain hi
    (hnonedge4_of_faceData hverts hedges hd1 hd2 hM1 hM2)

/-- **Composed pent supply**: face data + the five diagonal distances being
`≥ sqrt8` imply the `tau5h` model row (via `mSatRX_tau5h_of_diags`). -/
theorem mSatRX_tau5h_of_faceData (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hmain : lp_main_estimate) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .tau5h)
    {v0 v1 v2 v3 v4 : V3} {M1 M2 M3 M4 M5 : ℝ}
    (hverts : ∀ v : V3, v ∈ vPrime_p2 ctx.V
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 5 i))) ↔
      v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 ∨ v = v4)
    (hedges : ∀ v w : V3, ({v, w} : Set V3) ∈ ePrime_p2 ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 5 i))) ↔
      (({v, w} = ({v0, v1} : Set V3)) ∨ ({v, w} = ({v1, v2} : Set V3)) ∨
       ({v, w} = ({v2, v3} : Set V3)) ∨ ({v, w} = ({v3, v4} : Set V3)) ∨
       ({v, w} = ({v4, v0} : Set V3))))
    (hd1 : dist v0 v2 = M1) (hd2 : dist v1 v3 = M2) (hd3 : dist v2 v4 = M3)
    (hd4 : dist v3 v0 = M4) (hd5 : dist v4 v1 = M5)
    (hM1 : Real.sqrt 8 ≤ M1) (hM2 : Real.sqrt 8 ≤ M2) (hM3 : Real.sqrt 8 ≤ M3)
    (hM4 : Real.sqrt 8 ≤ M4) (hM5 : Real.sqrt 8 ≤ M5) :
    mSatRX ctx.P (modelOfReal ctx.gdata .tau5h i) :=
  mSatRX_tau5h_of_diags ctx hE hmain hi
    (hnonedge5_of_faceData hverts hedges hd1 hd2 hd3 hd4 hd5 hM1 hM2 hM3 hM4 hM5)


end Kepler.Text.LP.M25.FamBridge
