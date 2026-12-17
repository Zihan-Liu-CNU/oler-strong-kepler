/-
Kepler.Nli.Engines.OxCompact.Y4MonoCore — Zero-Mathlib Core for `y4`/`y1`/`y2` Derivative Checkers.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.OxCompact.Core` (passes
`forbid_heavy_imports=True`). All derivative shard files (`d4`, `d1`, `d2`) import ONLY
this module, keeping shard startup at ~0.2 s / <400 MiB RSS.

Contents:
1. `OxDerivMode`: `{d4Alg, d4Full, d1, d2}`:
   - `d4Alg`:  pure-rational `sqrt(Delta) * ∂(γ4/2 + B·dihY)/∂y4` (0 sqrt, 0 atan)
   - `d4Full`: `sqrt(Delta) * ∂F/∂y4` incl. `+KB*(y4/2 - h0)*sqrt(Delta)` (1 sqrt, 0 atan)
   - `d1`:     `sqrt(Delta) * ∂F/∂y1` for `y1 >= 2*h0` (1 sqrt, 0 atan)
   - `d2`:     `sqrt(Delta) * ∂F/∂y2` for `y2 <= 2*h0` using exact `shift_lo` on `dih_2` (1 sqrt, 1 atan)
2. Parametric DAG builders (`mkOxDerivNodes`) reusing `OxCompact.Core.oxLit7P` and `SymK2.pCheckFuseSymK2S`.
3. Batch derivative leaf checker `checkDerivBatch` and non-V4 plain cover tree checker `checkPlainTree`.
4. Root-box side-condition helper `checkDerivRootB` (extends `checkOxRootB` with `dX4 > 0` check for `d2`).

Soundness, `HasDerivAt` bridge, MVT pinning, B/`cA`/`cBb` dominance, and 7-orbit wing-slab V4
reduction live in `Kepler.Nli.Engines.OxCompact.Y4Mono`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.OxCompact.Core

@[expose] public section

namespace Kepler.Nli.Engines.OxCompact

open OxI

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. Derivative modes & shared prelude (`0..102`) -/

inductive OxDerivMode where
  | d4Alg   -- pure rational `sqrt(Delta) * ∂(F - bump)/∂y4` (0 sqrt, 0 atan)
  | d4Full  -- `sqrt(Delta) * ∂F/∂y4` with bump' term (1 sqrt, 0 atan)
  | d1      -- `sqrt(Delta) * ∂F/∂y1` for `lmMask 0 = false` (1 sqrt, 0 atan)
  | d2      -- `sqrt(Delta) * ∂F/∂y2` for `lmMask 1 = true` via `shift_lo` (1 sqrt, 1 atan)
  deriving DecidableEq

/-- 49-node derivative prelude (`0..48`):
`y0..y5`, `x0..x5`, `0..4`, Euler `Delta` (`37`), optional `sqrt(Delta)` (`38`),
`S = sum x_i` (`42`), tag-7 constants `pi/2` (`43`), `pi/4` (`44`), `4*mm1/pi` (`45`),
`gchi0` (`46`), `gchi1` (`47`), and `2*sqrt(Delta)` (`48`). -/
def derivPreludeNodes (needSqrt : Bool) (s0 s1 s2 s3 : QR) : List (NNode 6) := [
  -- 0..5: y0..y5
  mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
  -- 6..11: x0..x5
  mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5,
  -- 12..16: 0, 1, 2, 3, 4
  mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
  -- 17..37: Euler Delta(x0..x5)
  mk2 2 7 8,       -- 17
  mk2 3 17 9,      -- 18
  mk2 4 18 18,     -- 19
  mk2 4 6 19,      -- 20
  mk2 2 6 8,       -- 21
  mk2 3 21 10,     -- 22
  mk2 4 22 22,     -- 23
  mk2 4 7 23,      -- 24
  mk2 2 6 7,       -- 25
  mk2 3 25 11,     -- 26
  mk2 4 26 26,     -- 27
  mk2 4 8 27,      -- 28
  mk2 4 6 16,      -- 29
  mk2 4 7 8,       -- 30
  mk2 4 29 30,     -- 31
  mk2 3 31 20,     -- 32
  mk2 3 32 24,     -- 33
  mk2 3 33 28,     -- 34
  mk2 4 18 22,     -- 35
  mk2 4 35 26,     -- 36
  mk2 2 34 36,     -- 37: Delta
  -- 38: sqrt(Delta) if needed, else dummy 0
  if needSqrt then mks 37 s0 s1 s2 s3 else mkc ⟨0, 0⟩,
  -- 39..42: S = x0+x1+x2+x3+x4+x5
  mk2 2 9 10,      -- 39
  mk2 2 39 11,     -- 40
  mk2 2 25 8,      -- 41
  mk2 2 41 40,     -- 42: S
  -- 43..47: tag-7 constants
  mk7 0,           -- 43: pi/2
  mk7 1,           -- 44: pi/4
  mk7 3,           -- 45: 4*mm1/pi
  mk7 4,           -- 46: gchi0
  mk7 5,           -- 47: gchi1
  -- 48: 2*sqrt(Delta) (const right)
  mk2 4 38 14
]

/-- 9-node factored `deltaX4` block for permutation `(i1,i2,i3,i4,i5,i6)`, output at `base+8`. -/
def dxOneNodes (i1 i2 i3 i4 i5 i6 base : Nat) : List (NNode 6) :=
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  [ mk2 3 x5 x3,             -- base+0: x5 - x3
    mk2 3 x2 x6,             -- base+1: x2 - x6
    mk2 4 base (base+1),     -- base+2: (x5-x3)*(x2-x6)
    mk2 4 x4 15,             -- base+3: 3*x4
    mk2 4 x1 14,             -- base+4: 2*x1
    mk2 3 42 (base+4),       -- base+5: S - 2*x1
    mk2 3 (base+5) (base+3), -- base+6: S - 2*x1 - 3*x4
    mk2 4 x1 (base+6),       -- base+7: x1*(S - 2*x1 - 3*x4)
    mk2 2 (base+2) (base+7)  -- base+8: deltaX4
  ]

/-- 54-node block (`49..102`) computing all 6 partials `∂deltaX/∂x_m` (`m = 0..5`):
`dX_0` at 57, `dX_1` at 66, `dX_2` at 75, `dX_3` at 84, `dX_4` at 93, `dX_5` at 102. -/
def dxAllNodes : List (NNode 6) :=
  dxOneNodes 3 2 4 0 5 1 49 ++
  dxOneNodes 4 0 5 1 3 2 58 ++
  dxOneNodes 5 0 4 2 3 1 67 ++
  dxOneNodes 0 1 2 3 4 5 76 ++
  dxOneNodes 1 2 0 4 5 3 85 ++
  dxOneNodes 2 0 1 5 3 4 94

/-- 10-node Heron factorization of `upsX (y_a^2) (y_b^2) (y_c^2)`, output at `base+9`. -/
def heronUpsNodes (a b c base : Nat) : List (NNode 6) := [
  mk2 2 a b,               -- base+0: ya + yb
  mk2 2 base c,            -- base+1: ya + yb + yc
  mk2 3 base c,            -- base+2: ya + yb - yc
  mk2 2 a c,               -- base+3: ya + yc
  mk2 3 (base+3) b,        -- base+4: ya + yc - yb
  mk2 2 b c,               -- base+5: yb + yc
  mk2 3 (base+5) a,        -- base+6: yb + yc - ya
  mk2 4 (base+1) (base+2), -- base+7
  mk2 4 (base+4) (base+6), -- base+8
  mk2 4 (base+7) (base+8)  -- base+9: upsX(xa, xb, xc)
]

/-- Single dihedral weight block (`-gcoef * w_k + [B if k=0]`), output at `base + len - 1`. -/
def derivCoefBlock (isLin isZeroAxis : Bool) (k negGIdx bIdx base : Nat) : List (NNode 6) :=
  let blk : List (NNode 6) :=
    if !isLin then
      [mk2 4 45 negGIdx]
    else
      [mk2 4 k 47, mk2 2 46 base, mk2 4 (base + 1) negGIdx]
  let wIdx := base + blk.length - 1
  if isZeroAxis then blk ++ [mk2 2 wIdx bIdx] else blk

/-- Euclidean Schläfli algebraic core for `sqrt(Delta) * ∂(γ4*g + B*dihY)/∂y_j`:
Uses `∑_{k=0}^5 c_k * (2 * y_j * d_k) = 2 * ∑_{k ≠ j} (c_k * y_j - c_j * y_k) * d_k`,
eliminating the `slot = 0` term (`1 / (y_j * Ua * Ub)`) completely!
Only TWO `upsX` denominators (`invUa`, `invUb`) remain (57 nodes total; output at `base + 56`). -/
def derivAlgBody (cfg : OxDebtCfg) (j opp dxJ : Nat)
    (a1 a2 da1 da2 b1 b2 db1 db2 : Nat)
    (cOpp cA1 cA2 cB1 cB2 cJ base : Nat) : List (NNode 6) :=
  let ua := heronUpsNodes j a1 a2 base          -- base..base+9, idxUa = base+9
  let idxUa := base + 9
  let bUb := base + 10
  let ub := heronUpsNodes j b1 b2 bUb           -- bUb..bUb+9, idxUb = bUb+9
  let idxUb := bUb + 9
  let r := bUb + 10
  let cVol : QR := if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩
  let tail : List (NNode 6) := [
    mk2 5 idxUa 0,               -- r+0: invUa
    mk2 5 idxUb 0,               -- r+1: invUb
    mk2 4 cOpp j,                -- r+2: cOpp * y_j
    mk2 4 cJ opp,                -- r+3: cJ * y_opp
    mk2 3 (r+2) (r+3),           -- r+4: cOpp*y_j - cJ*y_opp
    mk2 4 (r+4) opp,             -- r+5: opp_term
    mk2 4 cA1 j,                 -- r+6
    mk2 4 cJ a1,                 -- r+7
    mk2 3 (r+6) (r+7),           -- r+8
    mk2 4 (r+8) a1,              -- r+9
    mk2 4 (r+9) da1,             -- r+10
    mk2 4 cA2 j,                 -- r+11
    mk2 4 cJ a2,                 -- r+12
    mk2 3 (r+11) (r+12),         -- r+13
    mk2 4 (r+13) a2,             -- r+14
    mk2 4 (r+14) da2,            -- r+15
    mk2 2 (r+10) (r+15),         -- r+16: numA
    mk2 4 (r+16) r,              -- r+17: termA
    mk2 3 (r+5) (r+17),          -- r+18: dsum1
    mk2 4 cB1 j,                 -- r+19
    mk2 4 cJ b1,                 -- r+20
    mk2 3 (r+19) (r+20),         -- r+21
    mk2 4 (r+21) b1,             -- r+22
    mk2 4 (r+22) db1,            -- r+23
    mk2 4 cB2 j,                 -- r+24
    mk2 4 cJ b2,                 -- r+25
    mk2 3 (r+24) (r+25),         -- r+26
    mk2 4 (r+26) b2,             -- r+27
    mk2 4 (r+27) db2,            -- r+28
    mk2 2 (r+23) (r+28),         -- r+29: numB
    mk2 4 (r+29) (r+1),          -- r+30: termB
    mk2 3 (r+18) (r+30),         -- r+31: dsum
    mk2 4 (r+31) 14,             -- r+32: 2 * dsum
    mkc cVol,                    -- r+33: gcoef / 12
    mk2 4 j dxJ,                 -- r+34: y_j * dX_j
    mk2 4 (r+34) (r+33),         -- r+35: y_j * dX_j * (gcoef / 12)
    mk2 2 (r+35) (r+32)          -- r+36: alg_j!
  ]
  ua ++ ub ++ tail

/-- Parametric derivative DAG builder for all 4 modes (`d4Alg`, `d4Full`, `d1`, `d2`). -/
def mkOxDerivNodes (mode : OxDerivMode) (cfg : OxDebtCfg) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let needSqrt : Bool := mode != .d4Alg
  let pre := derivPreludeNodes needSqrt s0 s1 s2 s3 ++ dxAllNodes -- 0..102 (103 nodes)
  let cNegG : QR := if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩
  let head : List (NNode 6) := [mkc cNegG, mkc cfg.cB]           -- 103: negG, 104: B
  let b0 := 105
  let k0 := derivCoefBlock (cfg.lmMask 0) true  0 103 104 b0; let c0 := b0 + k0.length - 1
  let b1 := b0 + k0.length
  let k1 := derivCoefBlock (cfg.lmMask 1) false 1 103 104 b1; let c1 := b1 + k1.length - 1
  let b2 := b1 + k1.length
  let k2 := derivCoefBlock (cfg.lmMask 2) false 2 103 104 b2; let c2 := b2 + k2.length - 1
  let b3 := b2 + k2.length
  let k3 := derivCoefBlock (cfg.lmMask 3) false 3 103 104 b3; let c3 := b3 + k3.length - 1
  let b4 := b3 + k3.length
  let k4 := derivCoefBlock (cfg.lmMask 4) false 4 103 104 b4; let c4 := b4 + k4.length - 1
  let b5 := b4 + k4.length
  let k5 := derivCoefBlock (cfg.lmMask 5) false 5 103 104 b5; let c5 := b5 + k5.length - 1
  let bAlg := b5 + k5.length
  let prefixNodes := pre ++ head ++ k0 ++ k1 ++ k2 ++ k3 ++ k4 ++ k5
  match mode with
  | .d4Alg =>
      -- j=3, opp=0, dxJ=84 (dX_3)
      -- Face A: {3, 1, 2}, k=1 uses dX_5 (102), k=2 uses dX_4 (93)
      -- Face B: {3, 4, 5}, k=4 uses dX_2 (75),  k=5 uses dX_1 (66)
      let alg := derivAlgBody cfg 3 0 84 1 2 102 93 4 5 75 66 c0 c1 c2 c4 c5 c3 bAlg
      prefixNodes ++ alg
  | .d4Full =>
      let alg := derivAlgBody cfg 3 0 84 1 2 102 93 4 5 75 66 c0 c1 c2 c4 c5 c3 bAlg
      let idxAlg := bAlg + alg.length - 1
      let t := bAlg + alg.length
      let tail : List (NNode 6) :=
        if !cfg.hasBump then []
        else [
          mkc ⟨1, 1⟩,                -- t+0: 1/2
          mkc ⟨63, 49⟩,              -- t+1: h0 = 63/50
          mkc ⟨125000, 106928⟩,      -- t+2: KB = 125000/106929
          mk2 4 3 t,                 -- t+3: y3 * (1/2)
          mk2 3 (t+3) (t+1),         -- t+4: y3/2 - h0
          mk2 4 (t+4) (t+2),         -- t+5: KB * (y3/2 - h0)
          mk2 4 (t+5) 38,            -- t+6: bump' * sqrt(Delta)
          mk2 2 idxAlg (t+6)         -- t+7: alg4 + bump'*sqrt(Delta)
        ]
      prefixNodes ++ alg ++ tail
  | .d1 =>
      -- j=0, opp=3, dxJ=57 (dX_0)
      -- Face A: {0, 1, 5}, k=1 uses dX_2 (75), k=5 uses dX_4 (93)
      -- Face B: {0, 2, 4}, k=2 uses dX_1 (66), k=4 uses dX_5 (102)
      let alg := derivAlgBody cfg 0 3 57 1 5 75 93 2 4 66 102 c3 c1 c5 c2 c4 c0 bAlg
      let idxAlg := bAlg + alg.length - 1
      let t := bAlg + alg.length
      let tail : List (NNode 6) :=
        if !cfg.hasBump then [
          mkc cfg.cA,                -- t+0: cA
          mk2 4 t 38,                -- t+1: cA * sqrt(Delta)
          mk2 2 idxAlg (t+1)         -- t+2
        ] else [
          mkc cfg.cA,                -- t+0: cA
          mkc ⟨1, 1⟩,                -- t+1: 1/2
          mkc ⟨63, 49⟩,              -- t+2: h0
          mkc ⟨125000, 106928⟩,      -- t+3: KB
          mk2 4 0 (t+1),             -- t+4: y0/2
          mk2 3 (t+4) (t+2),         -- t+5: y0/2 - h0
          mk2 4 (t+5) (t+3),         -- t+6: KB*(y0/2 - h0)
          mk2 3 t (t+6),             -- t+7: cA - KB*(y0/2 - h0)
          mk2 4 (t+7) 38,            -- t+8: na * sqrt(Delta)
          mk2 2 idxAlg (t+8)         -- t+9
        ]
      prefixNodes ++ alg ++ tail
  | .d2 =>
      -- j=1, opp=4, dxJ=66 (dX_1)
      -- Face A: {1, 0, 5}, k=0 uses dX_2 (75), k=5 uses dX_3 (84)
      -- Face B: {1, 2, 3}, k=2 uses dX_0 (57), k=3 uses dX_5 (102)
      let alg := derivAlgBody cfg 1 4 66 0 5 75 84 2 3 57 102 c4 c0 c5 c2 c3 c1 bAlg
      let idxAlg := bAlg + alg.length - 1
      let t := bAlg + alg.length
      let cG : QR := if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩
      let tail : List (NNode 6) := [
        mkc cG,                      -- t+0: gcoef
        mk2 4 47 t,                  -- t+1: alpha = gchi1 * gcoef
        mk2 4 1 48,                  -- t+2: den = y1 * (2*sqrt(Delta))
        mk2 3 (t+2) 93,              -- t+3: den - dX_4
        mk2 2 (t+2) 93,              -- t+4: den + dX_4
        mk2 5 (t+4) 0,               -- t+5: inv(den + dX_4)
        mk2 4 (t+3) (t+5),           -- t+6: v = (den - dX_4)/(den + dX_4)
        mk2 11 (t+6) 0,              -- t+7: atan(v)
        mk2 2 44 (t+7),              -- t+8: dih_2 = pi/4 + atan(v)
        mk2 4 (t+8) (t+1),           -- t+9: dih_2 * alpha
        mkc cfg.cBb,                 -- t+10: cBb
        mk2 3 (t+10) (t+9),          -- t+11: cBb - alpha * dih_2
        mk2 4 (t+11) 38,             -- t+12: na * sqrt(Delta)
        mk2 2 idxAlg (t+12)          -- t+13: alg2 + na * sqrt(Delta)
      ]
      prefixNodes ++ alg ++ tail

/-! ## 2. Batch derivative leaf checker & plain (non-V4) cover tree checker -/

def mkOxDerivCert (mode : OxDerivMode) (cfg : OxDebtCfg) (lf : CompactLeaf) : NLICert 6 :=
  ⟨lf.lo, lf.hi, fun i => qrMid (lf.lo i) (lf.hi i), fun i => qrRad (lf.lo i) (lf.hi i),
   mkOxDerivNodes mode cfg lf.s0 lf.s1 lf.s2 lf.s3⟩

noncomputable def checkDerivLeaf (mode : OxDerivMode) (cfg : OxDebtCfg) (root : CBox6)
    (lf : CompactLeaf) : Bool :=
  boxSubB ⟨lf.lo, lf.hi⟩ root &&
  boxValidB lf.lo lf.hi &&
  SymK2.pCheckFuseSymK2S oxLit7P (wpOfLeaf lf) (mkOxDerivCert mode cfg lf)

noncomputable def checkDerivBatch (mode : OxDerivMode) (cfg : OxDebtCfg) (root : CBox6)
    (leaves : List CompactLeaf) : Bool :=
  leaves.all (checkDerivLeaf mode cfg root)

/-- Non-V4 plain tree checker (rejects `.mirror` nodes; used for `d2` where `y2` is distinguished). -/
def checkPlainTree (certBoxes : Array CBox6) : CBox6 → CompactTree → Bool
  | cur, .cert idx =>
      match certBoxes[idx]? with
      | some cb => boxSubB cur cb
      | none => false
  | _, .mirror _ _ => false
  | cur, .node d c l r =>
      checkPlainTree certBoxes (boxSplitLeft cur d c) l &&
      checkPlainTree certBoxes (boxSplitRight cur d c) r

/-! ## 3. Box pin / wing-slab helpers -/

/-- Pin axis `d` of `b` to its lower endpoint `b.lo d`. -/
def pinLoBox (b : CBox6) (d : Fin 6) : CBox6 :=
  ⟨b.lo, fun i => if i = d then b.lo d else b.hi i⟩

/-- Restrict wing axis `1` (`y2`) of `b` to `[2, cut]` for `d2` monotonicity slab. -/
def wingSlabD2Box (b : CBox6) (cut : QR) : CBox6 :=
  ⟨b.lo, fun i => if i = 1 then cut else b.hi i⟩

/-- Construct one of the 7 V4 wing-slab orbit boxes from a 5D/4D box `b` and cut `cut`:
`m1, m2, m4, m5 : Bool` selects `false => pinned to 2`, `true => [cut, hi]`. -/
def wingOrbitBox (b : CBox6) (cut : QR) (m1 m2 m4 m5 : Bool) : CBox6 :=
  let lo' : Fin 6 → QR := fun i =>
    match i with
    | ⟨1, _⟩ => if m1 then cut else ⟨2, 0⟩
    | ⟨2, _⟩ => if m2 then cut else ⟨2, 0⟩
    | ⟨4, _⟩ => if m4 then cut else ⟨2, 0⟩
    | ⟨5, _⟩ => if m5 then cut else ⟨2, 0⟩
    | _ => b.lo i
  let hi' : Fin 6 → QR := fun i =>
    match i with
    | ⟨1, _⟩ => if m1 then b.hi 1 else ⟨2, 0⟩
    | ⟨2, _⟩ => if m2 then b.hi 2 else ⟨2, 0⟩
    | ⟨4, _⟩ => if m4 then b.hi 4 else ⟨2, 0⟩
    | ⟨5, _⟩ => if m5 then b.hi 5 else ⟨2, 0⟩
    | _ => b.hi i
  ⟨lo', hi'⟩

/-- Extra root-box check for `d2` (`shift_lo` on `dih_2` requires `0 < deltaX4(perm_1) = dX_4`,
and `(cB, cBb)` dominance uses `0 < dX_2 = deltaX4(perm_2)`). -/
def checkD2RootExtraB (root : CBox6) : Bool :=
  dZero.lt (dX4LowerQR root 1) && dZero.lt (dX4LowerQR root 2)

end Kepler.Nli.Engines.OxCompact
