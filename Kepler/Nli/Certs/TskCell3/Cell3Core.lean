/-
Kepler.Nli.TskCell3.Cell3Core — Zero-Mathlib 3D `OP_MATAN` DAG Builder for
`wt0corner`, `wt0sqrt8`, and `wt2A` (`m4, m5 ∈ {false, true}`, `sub016 : Bool`).

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Tier1Diet.W64b5b.MatanCore`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.MatanCore

@[expose] public section

namespace Kepler.Nli.TskCell3

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 boxValidB mk2 mkc mk7)
open Kepler.Nli.Engines.LpCompact (wpOfBox)
open Kepler.Nli.Tier1Diet.W64b5b (mkMatanCert pEvalRootMatan MatanTree checkMatanTree)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-- Parametric 3D `OP_MATAN` DAG for
`gamma3fXDivSqrtdelta (if m4 then 1 else 0) (if m5 then 1 else 0) 1 (2,2,2,y4^2,y5^2,y6^2)
 - (if sub016 then 0.016 else 0) * dih4XDivSqrtdeltaPosbranch (2,2,2,y4^2,y5^2,y6^2)`.
Uses ONLY `+`, `-`, `*`, `inv`, `lit7` (`4*mm1/pi`, `gchi1`, `√2`), and `OP_MATAN` (`op = 12`). -/
def mkWt2ADivSqrtDeltaNodes (m4 m5 sub016 : Bool) : List (NNode 6) :=
  let head : List (NNode 6) := [
    mk2 1 3 0,            -- 0: y4
    mk2 1 4 0,            -- 1: y5
    mk2 1 5 0,            -- 2: y6
    mkc ⟨2, 0⟩,           -- 3: 2
    mkc ⟨4, 0⟩,           -- 4: 4
    mkc ⟨1, 1⟩,           -- 5: 1/2
    mkc ⟨63, 24⟩,         -- 6: 63/25 = 2.52
    mk7 6,                -- 7: sqrt(2)
    mk2 4 7 5,            -- 8: sqrt(2)/2
    mk2 4 0 0,            -- 9: x4
    mk2 4 1 1,            -- 10: x5
    mk2 4 2 2,            -- 11: x6
    mk2 4 9 9,            -- 12: x4^2
    mk2 4 10 10,          -- 13: x5^2
    mk2 2 12 13,          -- 14
    mk2 4 11 11,          -- 15: x6^2
    mk2 2 14 15,          -- 16: sq_sum
    mk2 4 9 10,           -- 17: x4*x5
    mk2 4 9 11,           -- 18: x4*x6
    mk2 2 17 18,          -- 19
    mk2 4 10 11,          -- 20: x5*x6
    mk2 2 19 20,          -- 21: pair_sum
    mk2 4 17 11,          -- 22: triple = x4*x5*x6
    mk2 4 4 21,           -- 23: 4*pair_sum
    mk2 4 3 16,           -- 24: 2*sq_sum
    mk2 3 23 24,          -- 25
    mk2 3 25 22,          -- 26: d = deltaX(2,2,2,x4,x5,x6)
    mkc ⟨1, 3⟩            -- 27: 1/4
  ]
  let mkSol (ya yb xa xb xc base : Nat) : List (NNode 6) := [
    mk2 4 ya yb,              -- b+0: ya*yb
    mk2 2 ya yb,              -- b+1: ya+yb
    mk2 4 (base+1) 5,         -- b+2: (ya+yb)/2
    mk2 2 7 (base+2),         -- b+3: s2 + (ya+yb)/2
    mk2 4 base (base+3),      -- b+4: ya*yb*(s2 + (ya+yb)/2)
    mk2 2 xa xb,              -- b+5: xa+xb
    mk2 3 (base+5) xc,        -- b+6: xa+xb-xc
    mk2 4 8 (base+6),         -- b+7: (s2/2)*(xa+xb-xc)
    mk2 2 (base+4) (base+7),  -- b+8: A
    mk2 5 (base+8) 0,         -- b+9: invA
    mk2 4 (base+9) (base+9),  -- b+10: invA^2
    mk2 4 27 (base+10),       -- b+11: (1/4)*invA^2
    mk2 4 26 (base+11),       -- b+12: t = d/(4*A^2)
    mk2 12 (base+12) 0,       -- b+13: matan(t)
    mk2 4 (base+13) (base+9)  -- b+14: matan(t)/A
  ]
  let mkDih (ya xa xb xc base : Nat) : List (NNode 6) := [
    mk2 2 xb xc,              -- b+0: xb+xc
    mk2 3 base xa,            -- b+1: xb+xc-xa
    mk2 4 ya (base+1),        -- b+2: f = ya*(xb+xc-xa)
    mk2 5 (base+2) 0,         -- b+3: invF
    mk2 4 4 26,               -- b+4: 4*d
    mk2 4 (base+3) (base+3),  -- b+5: invF^2
    mk2 4 (base+4) (base+5),  -- b+6: t = 4*d/f^2
    mk2 12 (base+6) 0,        -- b+7: matan(t)
    mk2 4 3 (base+3),         -- b+8: 2/f
    mk2 4 (base+8) (base+7)   -- b+9: (2/f)*matan(t)
  ]
  let bS1 := mkSol 1 0 10 9 11 28     -- 28..42 (s1 at 42)
  let bS2 := mkSol 2 1 11 10 9 43     -- 43..57 (s2 at 57)
  let bS3 := mkSol 0 2 9 11 10 58     -- 58..72 (s3 at 72)
  let bD4 := if m4 || sub016 then mkDih 0 9 10 11 73 else List.replicate 10 (mkc ⟨0, 0⟩)  -- 73..82 (d4 at 82)
  let bD5 := if m5 then mkDih 1 10 11 9 83 else List.replicate 10 (mkc ⟨0, 0⟩)            -- 83..92 (d5 at 92)
  let bD6 := mkDih 2 11 9 10 93                                                           -- 93..102 (d6 at 102)
  let tailBase : List (NNode 6) := [
    mk7 3,                    -- 103: 4*mm1/pi
    mk7 5,                    -- 104: gchi1
    mk2 4 103 5,              -- 105: 2*mm1/pi
    mkc ⟨1, 11⟩,              -- 106: 1/12
    mk2 2 42 57,              -- 107: s1+s2
    mk2 2 107 72,             -- 108: s1+s2+s3
    mk2 4 105 108,            -- 109: (2*mm1/pi)*(s1+s2+s3)
    mk2 3 106 109,            -- 110: acc0 = 1/12 - (2*mm1/pi)*(s1+s2+s3)
    mk2 3 6 2,                -- 111: 2.52 - y6
    mk2 4 111 102             -- 112: w6 = (2.52 - y6)*d6
  ]
  let (bM5, w5Idx, cur0) : List (NNode 6) × Nat × Nat :=
    if m5 then
      ([mk2 3 6 1,            -- 113: 2.52 - y5
        mk2 4 113 92,         -- 114: w5 = (2.52 - y5)*d5
        mk2 2 112 114],       -- 115: w6 + w5
       115, 116)
    else ([], 112, 113)
  let (bM4, wSumIdx, cur1) : List (NNode 6) × Nat × Nat :=
    if m4 then
      ([mk2 3 6 0,            -- cur0+0: 2.52 - y4
        mk2 4 cur0 82,        -- cur0+1: w4 = (2.52 - y4)*d4
        mk2 2 w5Idx (cur0+1)],-- cur0+2: wSum
       cur0 + 2, cur0 + 3)
    else ([], w5Idx, cur0)
  let bAddW : List (NNode 6) := [
    mk2 4 104 wSumIdx,        -- cur1+0: gchi1 * wSum
    mk2 2 110 cur1            -- cur1+1: acc1
  ]
  let acc1 := cur1 + 1
  let cur2 := cur1 + 2
  let b016 : List (NNode 6) :=
    if sub016 then
      [mkc ⟨2, 124⟩,          -- cur2+0: 2/125 = 0.016
       mk2 4 cur2 82,         -- cur2+1: 0.016 * d4
       mk2 3 acc1 (cur2+1)]   -- cur2+2: acc2
    else []
  head ++ bS1 ++ bS2 ++ bS3 ++ bD4 ++ bD5 ++ bD6 ++ tailBase ++ bM5 ++ bM4 ++ bAddW ++ b016

/-- Single-leaf simultaneous positivity check for ∂F/∂y4, ∂F/∂y5, ∂F/∂y6 ≥ 0 on a 3D box. -/
noncomputable def checkMatanAll3Mono (nodes : List (NNode 6)) (cur : CBox6) : Bool :=
  if boxValidB cur.lo cur.hi then
    let wp := wpOfBox cur
    match pEvalRootMatan wp (mkMatanCert cur nodes) with
    | some root =>
        decide (0 ≤ (pPB wp root 3).lo.n) &&
        decide (0 ≤ (pPB wp root 4).lo.n) &&
        decide (0 ≤ (pPB wp root 5).lo.n)
    | none => false
  else false

/-- Box `[1, 1]^3 × [2, 2.01]^3` for `nliCell3QZECFICwt0corner`. -/
noncomputable def box_wt0corner : CBox6 :=
  ⟨vec6 ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩,
   vec6 ⟨1, 0⟩ ⟨1, 0⟩ ⟨1, 0⟩ ⟨201, 99⟩ ⟨201, 99⟩ ⟨201, 99⟩⟩

/-- Single-leaf pure-kernel certificate: `∂/∂y4, ∂/∂y5, ∂/∂y6 ≥ 0` on `[2, 2.01]^3`. -/
theorem wt0corner_mono_ok :
    checkMatanAll3Mono (mkWt2ADivSqrtDeltaNodes true true false) box_wt0corner = true := by
  decide +kernel

end Kepler.Nli.TskCell3
