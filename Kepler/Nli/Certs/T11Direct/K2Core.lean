/-
Kepler.Nli.T11Direct.K2Core — Unified `Flat56` Zero-Mathlib Core for `T11Direct`.

Strictly ZERO-Mathlib (`Init` + `LpCompact.FlatCore` only; 0 `Mathlib`, 0 `Kepler.Text.*`).
Upgrades `T11Direct` from legacy `2^-96` `CPJet` (`PackedFuseSymK2`) onto the unified `2^-56`
`Kepler.Nli.Engines.LpCompact.FlatCore` (`FlatJet6` with active-coordinate skip on coords `d..5`,
hoisted `fSqr`/`fInv`, pure-`Int` `fSqrtBracket56`, and `pSlackOk56`).

Preserves the exact `CQR`, `CNode`, `SqHint`, `SymMode`, `CTree`, `checkTree`, `DihMode`,
`Aff3`, `Taum3DParams`, and modular DAG builders across all `T11Direct/Cert*` shards with
ZERO shard re-emission.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; pure `Init` only.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCore

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace Kepler.Nli.T11Direct.K2Core

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 boxValidB mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact (mkFlatBox56 pEvalRootFlat56 pSlackOk56)

/-! ## 1. Exact offset-denominator rationals `CQR` and conversion to `OxI.QR` -/

/-- Exact rational `n / (d + 1)`. -/
structure CQR where
  n : Int
  d : Nat
  deriving DecidableEq, Repr

def cZero : CQR := ⟨0, 0⟩
def cOne : CQR := ⟨1, 0⟩
def cTwo : CQR := ⟨2, 0⟩
def cCap : CQR := ⟨13, 19⟩

namespace CQR

def add (a b : CQR) : CQR :=
  ⟨a.n * ((b.d : Int) + 1) + b.n * ((a.d : Int) + 1), (a.d + 1) * (b.d + 1) - 1⟩

def sub (a b : CQR) : CQR :=
  ⟨a.n * ((b.d : Int) + 1) - b.n * ((a.d : Int) + 1), (a.d + 1) * (b.d + 1) - 1⟩

def neg (a : CQR) : CQR := ⟨-a.n, a.d⟩

def mul (a b : CQR) : CQR := ⟨a.n * b.n, (a.d + 1) * (b.d + 1) - 1⟩

def inv (a : CQR) : CQR :=
  if a.n = 0 then ⟨0, 0⟩
  else if a.n < 0 then ⟨-((a.d : Int) + 1), a.n.natAbs - 1⟩
  else ⟨(a.d : Int) + 1, a.n.natAbs - 1⟩

def le (a b : CQR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) ≤ b.n * ((a.d : Int) + 1))

def lt (a b : CQR) : Bool :=
  decide (a.n * ((b.d : Int) + 1) < b.n * ((a.d : Int) + 1))

def max (a b : CQR) : CQR := if a.le b then b else a
def min (a b : CQR) : CQR := if a.le b then a else b

def pos (x : CQR) : Bool := decide (0 < x.n)
def negb (x : CQR) : Bool := decide (x.n < 0)

end CQR

@[inline] def cqrToOxQR (q : CQR) : OxI.QR := ⟨q.n, q.d⟩

/-! ## 2. Dimension-independent DAG nodes and translation to `OxI.NNode 6` (`Flat56`) -/

/-- Compact DAG node (tags `0,1,2,3,4,5,6,7,11`). -/
structure CNode where
  op : Nat
  a : Nat
  b : Nat
  p0 : CQR := cZero
  p1 : CQR := cZero
  p2 : CQR := cZero
  p3 : CQR := cZero
  deriving DecidableEq, Repr

/-- Convenience smart constructors for DAG nodes. -/
def nCst (q : CQR) : CNode := ⟨0, 0, 0, q, cZero, cZero, cZero⟩
def nVar (k : Nat) : CNode := ⟨1, k, 0, cZero, cZero, cZero, cZero⟩
def nAdd (a b : Nat) : CNode := ⟨2, a, b, cZero, cZero, cZero, cZero⟩
def nSub (a b : Nat) : CNode := ⟨3, a, b, cZero, cZero, cZero, cZero⟩
def nMul (a b : Nat) : CNode := ⟨4, a, b, cZero, cZero, cZero, cZero⟩
def nInv (a : Nat) : CNode := ⟨5, a, 0, cZero, cZero, cZero, cZero⟩
def nSqrt (a : Nat) (s0 s1 s2 s3 : CQR) : CNode := ⟨6, a, 0, s0, s1, s2, s3⟩
def nLit (k : Nat) : CNode := ⟨7, k, 0, cZero, cZero, cZero, cZero⟩
def nAtan (a : Nat) : CNode := ⟨11, a, 0, cZero, cZero, cZero, cZero⟩

def nthOptC {β : Type} : List β → Nat → Option β
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => nthOptC xs k

def idxGetC {β : Type} (prev : List β) (i : Nat) : Option β :=
  nthOptC prev (prev.length - 1 - i)

def finToVec6 {d : Nat} (f : Fin d → CQR) : Fin 6 → OxI.QR :=
  vec6
    (if h : 0 < d then cqrToOxQR (f ⟨0, h⟩) else OxI.dZero)
    (if h : 1 < d then cqrToOxQR (f ⟨1, h⟩) else OxI.dZero)
    (if h : 2 < d then cqrToOxQR (f ⟨2, h⟩) else OxI.dZero)
    (if h : 3 < d then cqrToOxQR (f ⟨3, h⟩) else OxI.dZero)
    (if h : 4 < d then cqrToOxQR (f ⟨4, h⟩) else OxI.dZero)
    (if h : 5 < d then cqrToOxQR (f ⟨5, h⟩) else OxI.dZero)

def finToBox6 {d : Nat} (lo hi : Fin d → CQR) : CBox6 :=
  ⟨finToVec6 lo, finToVec6 hi⟩

/-- 1-to-1 translation of a `CNode` into an `OxI.NNode 6` after the 2-node prefix `[mk7 2, mk7 3]`
(`node 0 = π`, `node 1 = sol0`, so `nLit 3 = (1 + const1)*π = π + sol0` maps to `mk2 2 0 1`!).
Rejects out-of-bounds variable indices (`nd.a ≥ d`) via `mk7 99`. -/
def cNodeToOx6D (d : Nat) (nd : CNode) : OxI.NNode 6 :=
  match nd.op with
  | 0 => mkc (cqrToOxQR nd.p0)
  | 1 => if nd.a < d then mk2 1 nd.a 0 else mk7 99
  | 2 => mk2 2 (nd.a + 2) (nd.b + 2)
  | 3 => mk2 3 (nd.a + 2) (nd.b + 2)
  | 4 => mk2 4 (nd.a + 2) (nd.b + 2)
  | 5 => mk2 5 (nd.a + 2) 0
  | 6 => mks (nd.a + 2) (cqrToOxQR nd.p0) (cqrToOxQR nd.p1) (cqrToOxQR nd.p2) (cqrToOxQR nd.p3)
  | 7 =>
      match nd.a with
      | 0 => mk7 0
      | 1 => mk7 3
      | 2 => mk7 5
      | 3 => mk2 2 0 1
      | 4 => mk7 1
      | _ => mk7 99
  | 11 => mk2 11 (nd.a + 2) 0
  | _ => mk7 99

def cNodesToOx6 (d : Nat) (nodes : List CNode) : List (OxI.NNode 6) :=
  [mk7 2, mk7 3] ++ nodes.map (cNodeToOx6D d)

def cCheckFlat56 {d : Nat} (lo hi : Fin d → CQR) (nodes : List CNode) : Bool :=
  let b := finToBox6 lo hi
  decide (d ≤ 6) &&
  boxValidB b.lo b.hi &&
  let fb := mkFlatBox56 b
  match pEvalRootFlat56 fb (cNodesToOx6 d nodes) with
  | some r => pSlackOk56 fb r
  | none => false

/-! ## 3. Generic `d`-dimensional top-down guillotine cover tree -/

/-- Optional sqrt interval enclosure hint `(v1lo, v1hi, v2lo, v2hi)`. -/
structure SqHint where
  s0 : CQR := cZero
  s1 : CQR := cZero
  s2 : CQR := cZero
  s3 : CQR := cZero
  deriving DecidableEq, Repr

/-- Symmetry mode permitted for a cover tree (checked on coordinates 0,1,2). -/
inductive SymMode where
  | none
  | ord12     -- x 0 ≤ x 1
  | ord23     -- x 1 ≤ x 2
  | ord123    -- x 0 ≤ x 1 ∧ x 1 ≤ x 2
  deriving DecidableEq, Repr

def symAllowed (sm : SymMode) (i j : Nat) : Bool :=
  match sm with
  | .none => false
  | .ord12 => (i == 0) && (j == 1)
  | .ord23 => (i == 1) && (j == 2)
  | .ord123 => ((i == 0) && (j == 1)) || ((i == 1) && (j == 2))

/-- Top-down guillotine cover tree in `d` dimensions (stores NO redundant boxes). -/
inductive CTree (d : Nat) where
  | leaf (tag : Nat) (cq wq : List CQR) (sq : SqHint)
  | sym (i j : Fin d)
  | split (axis : Fin d) (mid : CQR) (l r : CTree d)
  deriving DecidableEq, Repr

def listToVec {d : Nat} (l : List CQR) : Fin d → CQR :=
  fun i => match nthOptC l i.val with | some q => q | none => cZero

def updFin {d : Nat} (f : Fin d → CQR) (axis : Fin d) (v : CQR) : Fin d → CQR :=
  fun i => if i = axis then v else f i

def checkTree {d : Nat} (mkDag : Nat → SqHint → List CNode) (sm : SymMode)
    (lo hi : Fin d → CQR) : CTree d → Bool
  | .sym i j => symAllowed sm i.val j.val && (hi j).lt (lo i)
  | .leaf tag _ _ sq =>
      cCheckFlat56 lo hi (mkDag tag sq)
  | .split axis mid l r =>
      checkTree mkDag sm lo (updFin hi axis mid) l &&
      checkTree mkDag sm (updFin lo axis mid) hi r

/-! ## 7. Modular relative-offset DAG builders (shared across all 18 debts) -/

/-- Dihedral `atan` reduction mode. -/
inductive DihMode where
  | plain
  | mobiusPos   -- `π/2 + π/4 + atan((-d4 - denom) / (-d4 + denom))`
  | mobiusNeg   -- `π/2 - π/4 + atan((-d4 + denom) / (denom + d4))`
  deriving DecidableEq, Repr

/-- Push `c0 + c1*x0 + c2*x1 + c3*x2` given variable indices `v0, v1, v2` (11 nodes; head at `off + 10`). -/
def pushAff3 (off v0 v1 v2 : Nat) (c0 c1 c2 c3 : CQR) : List CNode :=
  [ nCst c0,                     -- off + 0
    nCst c1,                     -- off + 1
    nMul (off + 1) v0,           -- off + 2: c1*x0
    nAdd (off + 0) (off + 2),    -- off + 3: c0 + c1*x0
    nCst c2,                     -- off + 4
    nMul (off + 4) v1,           -- off + 5: c2*x1
    nAdd (off + 3) (off + 5),    -- off + 6
    nCst c3,                     -- off + 7
    nMul (off + 7) v2,           -- off + 8: c3*x2
    nAdd (off + 6) (off + 8) ]   -- off + 9 (10 nodes total; head at off + 9)

/-- Push `delta_x(x1,x2,x3,x4,x5,x6)` (35 nodes; head at `off + 34`). -/
def pushDelta (off x1 x2 x3 x4 x5 x6 : Nat) : List CNode :=
  [ nMul x1 x4,                  -- off + 0: x1*x4
    nAdd x2 x3,                  -- off + 1: x2+x3
    nSub (off + 1) x1,           -- off + 2: x2+x3-x1
    nAdd (off + 2) x5,           -- off + 3
    nAdd (off + 3) x6,           -- off + 4
    nSub (off + 4) x4,           -- off + 5: x2+x3-x1+x5+x6-x4
    nMul (off + 0) (off + 5),    -- off + 6: T1
    nMul x2 x5,                  -- off + 7: x2*x5
    nAdd x1 x3,                  -- off + 8
    nSub (off + 8) x2,           -- off + 9
    nAdd (off + 9) x4,           -- off + 10
    nAdd (off + 10) x6,          -- off + 11
    nSub (off + 11) x5,          -- off + 12
    nMul (off + 7) (off + 12),   -- off + 13: T2
    nAdd (off + 6) (off + 13),   -- off + 14: T1+T2
    nMul x3 x6,                  -- off + 15: x3*x6
    nAdd x1 x2,                  -- off + 16
    nSub (off + 16) x3,          -- off + 17
    nAdd (off + 17) x4,          -- off + 18
    nAdd (off + 18) x5,          -- off + 19
    nSub (off + 19) x6,          -- off + 20
    nMul (off + 15) (off + 20),  -- off + 21: T3
    nAdd (off + 14) (off + 21),  -- off + 22: T1+T2+T3
    nMul x2 x3,                  -- off + 23
    nMul (off + 23) x4,          -- off + 24: x2*x3*x4
    nSub (off + 22) (off + 24),  -- off + 25
    nMul x1 x3,                  -- off + 26
    nMul (off + 26) x5,          -- off + 27: x1*x3*x5
    nSub (off + 25) (off + 27),  -- off + 28
    nMul x1 x2,                  -- off + 29
    nMul (off + 29) x6,          -- off + 30: x1*x2*x6
    nSub (off + 28) (off + 30),  -- off + 31
    nMul x4 x5,                  -- off + 32
    nMul (off + 32) x6,          -- off + 33: x4*x5*x6
    nSub (off + 31) (off + 33) ] -- off + 34: delta (35 nodes)

/-- Push `delta_x4(a1,a2,a3,a4,a5,a6)` (17 nodes; head at `off + 16`). -/
def pushD4 (off a1 a2 a3 a4 a5 a6 : Nat) : List CNode :=
  [ nAdd a2 a3,                  -- off + 0
    nSub (off + 0) a1,           -- off + 1
    nAdd (off + 1) a5,           -- off + 2
    nAdd (off + 2) a6,           -- off + 3
    nCst cTwo,                   -- off + 4
    nMul (off + 4) a4,           -- off + 5: 2*a4
    nSub (off + 3) (off + 5),    -- off + 6
    nMul a1 (off + 6),           -- off + 7
    nMul a2 a5,                  -- off + 8
    nAdd (off + 7) (off + 8),    -- off + 9
    nMul a3 a6,                  -- off + 10
    nAdd (off + 9) (off + 10),   -- off + 11
    nMul a2 a3,                  -- off + 12
    nSub (off + 11) (off + 12),  -- off + 13
    nMul a5 a6,                  -- off + 14
    nSub (off + 13) (off + 14) ] -- off + 15: d4 (16 nodes)

/-- Push `rho(y) = 1 + litCLy * (y - 2)` (6 nodes; head at `off + 5`). -/
def pushRho (off y : Nat) : List CNode :=
  [ nCst cTwo,                   -- off + 0: 2
    nSub y (off + 0),            -- off + 1: y - 2
    nLit 2,                      -- off + 2: litCLy
    nMul (off + 2) (off + 1),    -- off + 3: litCLy*(y-2)
    nCst cOne,                   -- off + 4: 1
    nAdd (off + 4) (off + 3) ]   -- off + 5: rho(y) (6 nodes)

/-- Push `dih(d4, y, sD)` using plain or Möbius `π/4` shift (12 nodes in all modes; head at `off + 11`). -/
def pushDih (off d4 y sD : Nat) (mode : DihMode) : List CNode :=
  match mode with
  | .plain =>
    [ nCst cTwo,                 -- off + 0: 2
      nMul y sD,                 -- off + 1: y*sD
      nMul (off + 0) (off + 1),  -- off + 2: denom = 2*y*sD
      nCst cZero,                -- off + 3: 0
      nSub (off + 3) d4,         -- off + 4: -d4
      nInv (off + 2),            -- off + 5: 1/denom
      nMul (off + 4) (off + 5),  -- off + 6: -d4/denom
      nAtan (off + 6),           -- off + 7: atan(-d4/denom)
      nLit 0,                    -- off + 8: pi/2
      nAdd (off + 8) (off + 7) ] -- off + 9: dih (10 nodes)
  | .mobiusPos =>
    [ nCst cTwo,                 -- off + 0: 2
      nMul y sD,                 -- off + 1: y*sD
      nMul (off + 0) (off + 1),  -- off + 2: denom
      nCst cZero,                -- off + 3: 0
      nSub (off + 3) d4,         -- off + 4: neg_d4 = -d4
      nSub (off + 4) (off + 2),  -- off + 5: -d4 - denom
      nAdd (off + 4) (off + 2),  -- off + 6: -d4 + denom
      nInv (off + 6),            -- off + 7: 1/(-d4 + denom)
      nMul (off + 5) (off + 7),  -- off + 8: (-d4 - denom)/(-d4 + denom)
      nAtan (off + 8),           -- off + 9: atan(...)
      nLit 0,                    -- off + 10: pi/2
      nLit 4,                    -- off + 11: pi/4
      nAdd (off + 10) (off + 11),-- off + 12: 3pi/4
      nAdd (off + 12) (off + 9) ]-- off + 13: dih (14 nodes)
  | .mobiusNeg =>
    [ nCst cTwo,                 -- off + 0: 2
      nMul y sD,                 -- off + 1: y*sD
      nMul (off + 0) (off + 1),  -- off + 2: denom
      nCst cZero,                -- off + 3: 0
      nSub (off + 3) d4,         -- off + 4: neg_d4 = -d4
      nAdd (off + 4) (off + 2),  -- off + 5: -d4 + denom
      nAdd (off + 2) d4,         -- off + 6: denom + d4
      nInv (off + 6),            -- off + 7: 1/(denom + d4)
      nMul (off + 5) (off + 7),  -- off + 8: (-d4 + denom)/(denom + d4)
      nAtan (off + 8),           -- off + 9: atan(...)
      nLit 0,                    -- off + 10: pi/2
      nLit 4,                    -- off + 11: pi/4
      nSub (off + 10) (off + 11),-- off + 12: pi/4
      nAdd (off + 12) (off + 9) ]-- off + 13: dih (14 nodes)

def pushDihLen : DihMode → Nat
  | .plain => 10
  | .mobiusPos => 14
  | .mobiusNeg => 14

/-- Push `taum(y1..y6)` given already-pushed indices `y1..y3`, `x1..x6`, and `sD = sqrt(delta)`. -/
def pushTaumFromSD (off y1 y2 y3 x1 x2 x3 x4 x5 x6 sD : Nat)
    (m1 m2 m3 : DihMode) : List CNode :=
  let d4_1_nodes := pushD4 off x1 x2 x3 x4 x5 x6
  let iD4_1 := off + 15
  let o1 := off + 16
  let d4_2_nodes := pushD4 o1 x2 x3 x1 x5 x6 x4
  let iD4_2 := o1 + 15
  let o2 := o1 + 16
  let d4_3_nodes := pushD4 o2 x3 x1 x2 x6 x4 x5
  let iD4_3 := o2 + 15
  let o3 := o2 + 16
  let r1_nodes := pushRho o3 y1
  let iR1 := o3 + 5
  let o4 := o3 + 6
  let r2_nodes := pushRho o4 y2
  let iR2 := o4 + 5
  let o5 := o4 + 6
  let r3_nodes := pushRho o5 y3
  let iR3 := o5 + 5
  let o6 := o5 + 6
  let h1_nodes := pushDih o6 iD4_1 y1 sD m1
  let iH1 := o6 + pushDihLen m1 - 1
  let o7 := o6 + pushDihLen m1
  let h2_nodes := pushDih o7 iD4_2 y2 sD m2
  let iH2 := o7 + pushDihLen m2 - 1
  let o8 := o7 + pushDihLen m2
  let h3_nodes := pushDih o8 iD4_3 y3 sD m3
  let iH3 := o8 + pushDihLen m3 - 1
  let o9 := o8 + pushDihLen m3
  let tail :=
    [ nMul iR1 iH1,          -- o9 + 0
      nMul iR2 iH2,          -- o9 + 1
      nAdd (o9 + 0) (o9 + 1),-- o9 + 2
      nMul iR3 iH3,          -- o9 + 3
      nAdd (o9 + 2) (o9 + 3),-- o9 + 4
      nLit 3,                -- o9 + 5: (1 + const1)*pi
      nSub (o9 + 4) (o9 + 5) ]-- o9 + 6: taum
  d4_1_nodes ++ d4_2_nodes ++ d4_3_nodes ++ r1_nodes ++ r2_nodes ++ r3_nodes ++
    h1_nodes ++ h2_nodes ++ h3_nodes ++ tail

def pushTaumLen (m1 m2 m3 : DihMode) : Nat :=
  16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 + 7

/-! ### Family 1: Parameterized 3D `Taum` + affine linear form (covers 14 of 18 debts) -/

structure Aff3 where
  c0 : CQR
  c1 : CQR
  c2 : CQR
  c3 : CQR
  deriving DecidableEq, Repr

def Aff3.const (q : CQR) : Aff3 := ⟨q, cZero, cZero, cZero⟩

structure Taum3DParams where
  y4 : Aff3
  y5 : Aff3
  y6 : Aff3
  lin : Aff3       -- proves `taum + lin(y1,y2,y3) > 0`
  m1 : DihMode := .plain
  m2 : DihMode := .plain
  m3 : DihMode := .plain
  deriving DecidableEq, Repr

def mkTaum3DDag (p : Taum3DParams) (sq : SqHint) : List CNode :=
  let pre :=
    [ nVar 0, nVar 1, nVar 2 ] ++                              -- 0,1,2: y1,y2,y3
    pushAff3 3  0 1 2 p.y4.c0 p.y4.c1 p.y4.c2 p.y4.c3 ++       -- 12: y4
    pushAff3 13 0 1 2 p.y5.c0 p.y5.c1 p.y5.c2 p.y5.c3 ++       -- 22: y5
    pushAff3 23 0 1 2 p.y6.c0 p.y6.c1 p.y6.c2 p.y6.c3 ++       -- 32: y6
    [ nMul 0 0, nMul 1 1, nMul 2 2,                            -- 33,34,35: x1,x2,x3
      nMul 12 12, nMul 22 22, nMul 32 32 ] ++                  -- 36,37,38: x4,x5,x6
    pushDelta 39 33 34 35 36 37 38 ++                          -- 73: delta
    [ nSqrt 73 sq.s0 sq.s1 sq.s2 sq.s3 ]                       -- 74: sD
  let tm := pushTaumFromSD 75 0 1 2 33 34 35 36 37 38 74 p.m1 p.m2 p.m3
  let iTm := 75 + pushTaumLen p.m1 p.m2 p.m3 - 1
  let oL := 75 + pushTaumLen p.m1 p.m2 p.m3
  let lin := pushAff3 oL 0 1 2 p.lin.c0 p.lin.c1 p.lin.c2 p.lin.c3
  let iLin := oL + 9
  pre ++ tm ++ lin ++ [ nAdd iTm iLin ]

/-! ### Family 2a: 4D `5405130650` (`y4` free, `y5=2.52, y6=2`, `taum + c4*y4 - th > 0`) -/

def mk5405Dag4D (y5c y6c c4 th : CQR) (m1 m2 m3 : DihMode) (sq : SqHint) : List CNode :=
  let pre :=
    [ nVar 0, nVar 1, nVar 2, nVar 3,                          -- 0..3: y1..y4
      nCst y5c, nCst y6c,                                      -- 4,5: y5,y6
      nMul 0 0, nMul 1 1, nMul 2 2,                            -- 6,7,8: x1,x2,x3
      nMul 3 3, nMul 4 4, nMul 5 5 ] ++                        -- 9,10,11: x4,x5,x6
    pushDelta 12 6 7 8 9 10 11 ++                              -- 46: delta
    [ nSqrt 46 sq.s0 sq.s1 sq.s2 sq.s3 ]                       -- 47: sD
  let tm := pushTaumFromSD 48 0 1 2 6 7 8 9 10 11 47 m1 m2 m3
  let iTm := 48 + pushTaumLen m1 m2 m3 - 1
  let oE := 48 + pushTaumLen m1 m2 m3
  pre ++ tm ++ [ nCst c4, nMul oE 3, nAdd iTm (oE + 1), nCst th, nSub (oE + 2) (oE + 3) ]

/-! ### Family 2b: 4D Sheared `2314572187` (`y4 = 3.01 + t * (U4 - 3.01)`, disjuncts: `80 - delta > 0` | `taum - taud > 0`) -/

def push2314Prefix4D : List CNode :=
  -- 0..3: y1, y2, y3, t
  -- U4 = 3.34 - 0.62*(y1-2) + 0.54*(y2+y3-4) = 2.42 - 0.62*y1 + 0.54*y2 + 0.54*y3
  -- U4 - 3.01 = -0.59 - 0.62*y1 + 0.54*y2 + 0.54*y3
  [ nVar 0, nVar 1, nVar 2, nVar 3 ] ++                                -- 0..3
  pushAff3 4 0 1 2 ⟨-59, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩ ++            -- 13: U4 - 3.01
  [ nMul 3 13,                                                         -- 14: t*(U4-3.01)
    nCst ⟨301, 99⟩,                                                    -- 15: 3.01
    nAdd 15 14,                                                        -- 16: y4
    nMul 0 0, nMul 1 1, nMul 2 2, nMul 16 16,                          -- 17..20: x1..x4
    nCst ⟨4, 0⟩ ] ++                                                   -- 21: x5=x6=4
  pushDelta 22 17 18 19 20 21 21                                       -- 56: delta (57 nodes total)

def mk2314Dag4D (tag : Nat) (sq : SqHint) : List CNode :=
  match tag with
  | 0 => push2314Prefix4D ++ [ nCst ⟨80, 0⟩, nSub 57 56 ]             -- 80 - delta > 0
  | _ =>
    let pre := push2314Prefix4D ++ [ nSqrt 56 sq.s0 sq.s1 sq.s2 sq.s3 ] -- 57: sD
    let tm := pushTaumFromSD 58 0 1 2 17 18 19 20 21 21 57 .mobiusPos .mobiusNeg .mobiusNeg
    let iTm := 58 + pushTaumLen .mobiusPos .mobiusNeg .mobiusNeg - 1   -- 58 + 115 - 1 = 172
    let o := 58 + pushTaumLen .mobiusPos .mobiusNeg .mobiusNeg         -- 173
    -- ft = sol0 * (25/13) * (y1 - 2.52)
    -- mu = 0.012 + 0.07*(2.52 - y1) + 0.01*(5.04 - y2 - y3)
    --    = 0.2388 - 0.07*y1 - 0.01*y2 - 0.01*y3
    let tail :=
      [ nLit 1,                        -- o + 0: sol0
        nCst ⟨25, 12⟩,                 -- o + 1: 25/13
        nMul (o + 0) (o + 1),          -- o + 2: sol0*(25/13)
        nCst ⟨252, 99⟩,                -- o + 3: 2.52
        nSub 0 (o + 3),                -- o + 4: y1 - 2.52
        nMul (o + 2) (o + 4) ] ++      -- o + 5: ft
      pushAff3 (o + 6) 0 1 2 ⟨2388, 9999⟩ ⟨-7, 99⟩ ⟨-1, 99⟩ ⟨-1, 99⟩ ++ -- o + 15: mu
      [ nMul 57 (o + 15),              -- o + 16: sD * mu
        nAdd (o + 5) (o + 16),         -- o + 17: taud = ft + sD*mu
        nSub iTm (o + 17) ]            -- o + 18: taum - taud
    pre ++ tm ++ tail

/-! ### Family 3: Batch A2a `Pade1` (0-`atan`, 0-`sqrt`) + Pure-Poly `d(Pade1)/dx4 > 0` -/

/-- Push `Pade1(y1,y2,y3,y4) - rhs(y1,y2,y3)` given `y1..y3`, `x1..x4`, `c4=4`, `delta` (0-atan, 0-sqrt!). -/
def pushPade1MinusRhs (off y1 y2 y3 x1 x2 x3 x4 c4 iDelta : Nat) (rhs : Aff3) : List CNode :=
  let d4_1_n := pushD4 off x1 x2 x3 x4 c4 c4
  let iD4_1 := off + 15
  let o1 := off + 16
  let d4_2_n := pushD4 o1 x2 x3 x1 c4 c4 x4
  let iD4_2 := o1 + 15
  let o2 := o1 + 16
  let d4_3_n := pushD4 o2 x3 x1 x2 c4 x4 c4
  let iD4_3 := o2 + 15
  let o3 := o2 + 16
  let r1_n := pushRho o3 y1
  let iR1 := o3 + 5
  let o4 := o3 + 6
  let r2_n := pushRho o4 y2
  let iR2 := o4 + 5
  let o5 := o4 + 6
  let r3_n := pushRho o5 y3
  let iR3 := o5 + 5
  let o := o5 + 6
  -- t1 = rho1 * (2*y1) * (s1*(15*d4_1^2 + 16*x1*delta)) / (s1*d4_1*(15*d4_1^2 + 36*x1*delta))
  -- t2 = rho2 * (s2*6*y2*d4_2) / (s2*(3*d4_2^2 + 4*x2*delta))
  -- t3 = rho3 * (s2*6*y3*d4_3) / (s2*(3*d4_3^2 + 4*x3*delta))
  -- Scaling denominators by s1 = 2^-16 and s2 = 2^-12 keeps 1/D well-conditioned at 2^-56!
  let body :=
    [ nCst cTwo,                       -- o + 0: 2
      nMul (o + 0) y1,                 -- o + 1: 2*y1
      nMul iR1 (o + 1),                -- o + 2: rho1*2*y1
      nMul iD4_1 iD4_1,                -- o + 3: d4_1^2
      nCst ⟨15, 0⟩,                    -- o + 4: 15
      nMul (o + 4) (o + 3),            -- o + 5: 15*d4_1^2
      nMul x1 iDelta,                  -- o + 6: x1*delta
      nCst ⟨16, 0⟩,                    -- o + 7: 16
      nMul (o + 7) (o + 6),            -- o + 8: 16*x1*delta
      nAdd (o + 5) (o + 8),            -- o + 9: 15*d4_1^2 + 16*x1*delta
      nCst ⟨36, 0⟩,                    -- o + 10: 36
      nMul (o + 10) (o + 6),           -- o + 11: 36*x1*delta
      nAdd (o + 5) (o + 11),           -- o + 12: Q1 = 15*d4_1^2 + 36*x1*delta
      nMul iD4_1 (o + 12),             -- o + 13: d4_1*Q1
      nCst ⟨1, 65535⟩,                 -- o + 14: s1 = 1/65536
      nMul (o + 14) (o + 13),          -- o + 15: s1*d4_1*Q1
      nInv (o + 15),                   -- o + 16: 1/(s1*d4_1*Q1)
      nMul (o + 14) (o + 9),           -- o + 17: s1*N1
      nMul (o + 17) (o + 16),          -- o + 18: N1/(d4_1*Q1)
      nMul (o + 2) (o + 18),           -- o + 19: t1
      nCst ⟨6, 0⟩,                     -- o + 20: 6
      nMul y2 iD4_2,                   -- o + 21: y2*d4_2
      nMul (o + 20) (o + 21),          -- o + 22: 6*y2*d4_2
      nMul iR2 (o + 22),               -- o + 23: rho2*6*y2*d4_2
      nCst ⟨3, 0⟩,                     -- o + 24: 3
      nMul iD4_2 iD4_2,                -- o + 25: d4_2^2
      nMul (o + 24) (o + 25),          -- o + 26: 3*d4_2^2
      nMul x2 iDelta,                  -- o + 27: x2*delta
      nMul c4 (o + 27),                -- o + 28: 4*x2*delta
      nAdd (o + 26) (o + 28),          -- o + 29: D2
      nCst ⟨1, 4095⟩,                  -- o + 30: s2 = 1/4096
      nMul (o + 30) (o + 29),          -- o + 31: s2*D2
      nInv (o + 31),                   -- o + 32: 1/(s2*D2)
      nMul (o + 30) (o + 23),          -- o + 33: s2*N2
      nMul (o + 33) (o + 32),          -- o + 34: t2
      nMul y3 iD4_3,                   -- o + 35: y3*d4_3
      nMul (o + 20) (o + 35),          -- o + 36: 6*y3*d4_3
      nMul iR3 (o + 36),               -- o + 37: rho3*6*y3*d4_3
      nMul iD4_3 iD4_3,                -- o + 38: d4_3^2
      nMul (o + 24) (o + 38),          -- o + 39: 3*d4_3^2
      nMul x3 iDelta,                  -- o + 40: x3*delta
      nMul c4 (o + 40),                -- o + 41: 4*x3*delta
      nAdd (o + 39) (o + 41),          -- o + 42: D3
      nMul (o + 30) (o + 42),          -- o + 43: s2*D3
      nInv (o + 43),                   -- o + 44: 1/(s2*D3)
      nMul (o + 30) (o + 37),          -- o + 45: s2*N3
      nMul (o + 45) (o + 44),          -- o + 46: t3
      nAdd (o + 19) (o + 34),          -- o + 47: t1 + t2
      nAdd (o + 47) (o + 46) ] ++      -- o + 48: t1 + t2 + t3
    pushAff3 (o + 49) y1 y2 y3 rhs.c0 rhs.c1 rhs.c2 rhs.c3 ++ -- o + 58: rhs
    [ nSub (o + 48) (o + 58) ]         -- o + 59: Pade1 - rhs
  d4_1_n ++ d4_2_n ++ d4_3_n ++ r1_n ++ r2_n ++ r3_n ++ body

/-- 3D Pade1 DAG with optional disjunctive delta pruner (`tag=0`: main, `tag=1`: `-delta>0`, `tag=2`: `delta-80>0`). -/
def mkPade1Dag3D (y4a rhs : Aff3) (tag : Nat) (_sq : SqHint) : List CNode :=
  let pre :=
    [ nVar 0, nVar 1, nVar 2 ] ++                                       -- 0,1,2: y1,y2,y3
    pushAff3 3 0 1 2 y4a.c0 y4a.c1 y4a.c2 y4a.c3 ++                     -- 12: y4
    [ nMul 0 0, nMul 1 1, nMul 2 2, nMul 12 12, nCst ⟨4, 0⟩ ] ++        -- 13..17: x1..x4, c4
    pushDelta 18 13 14 15 16 17 17                                      -- 52: delta (53 nodes)
  match tag with
  | 0 => pre ++ pushPade1MinusRhs 53 0 1 2 13 14 15 16 17 52 rhs
  | 1 => pre ++ [ nCst cZero, nSub 53 52 ]                              -- -delta > 0
  | _ => pre ++ [ nCst ⟨80, 0⟩, nSub 52 53 ]                            -- delta - 80 > 0

/-- 4D Sheared prefix for `7796879304` `d(Pade1)/dx4 > 0` (`y4 = L4(y1,y2,y3) + s`). -/
def push7796ShearPrefix4D : List CNode :=
  -- L4 = 3.16 - 0.62*(y1-2) + 0.54*(y2+y3-4) = 2.24 - 0.62*y1 + 0.54*y2 + 0.54*y3
  [ nVar 0, nVar 1, nVar 2, nVar 3 ] ++                                 -- 0..3: y1,y2,y3,s
  pushAff3 4 0 1 2 ⟨224, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩ ++             -- 13: L4
  [ nAdd 13 3,                                                          -- 14: y4 = L4 + s
    nMul 0 0, nMul 1 1, nMul 2 2, nMul 14 14, nCst ⟨4, 0⟩ ] ++          -- 15..19: x1..x4, c4
  pushDelta 20 15 16 17 18 19 19                                        -- 54: delta (55 nodes)

/-- 4D Pure-Poly `dt1 - 0.002*(y1-2) > 0.002` (tag 0=main, 1=`3.01-y4>0`, 2=`-delta>0`, 3=`delta-80>0`). -/
def mk7796Poly1Dag4D (tag : Nat) (_sq : SqHint) : List CNode :=
  let pre := push7796ShearPrefix4D
  match tag with
  | 1 => pre ++ [ nCst ⟨301, 99⟩, nSub 55 14 ]                          -- 3.01 - y4 > 0
  | 2 => pre ++ [ nCst cZero, nSub 55 54 ]                              -- -delta > 0
  | 3 => pre ++ [ nCst ⟨80, 0⟩, nSub 54 55 ]                            -- delta - 80 > 0
  | _ =>
    let d4_1_n := pushD4 55 15 16 17 18 19 19                           -- 70: d4_1
    let r1_n := pushRho 71 0                                            -- 76: rho1
    -- 77+:
    let body :=
      [ nMul 70 70,                   -- 77: d4_1^2
        nMul 15 54,                   -- 78: x1*delta
        nCst ⟨15, 0⟩,                 -- 79: 15
        nMul 79 77,                   -- 80: 15*d4_1^2
        nCst ⟨36, 0⟩,                 -- 81: 36
        nMul 81 78,                   -- 82: 36*x1*delta
        nAdd 80 82,                   -- 83: Q1
        nMul 77 77,                   -- 84: d4_1^4
        nCst ⟨75, 0⟩,                 -- 85: 75
        nMul 85 84,                   -- 86: 75*d4_1^4
        nMul 78 77,                   -- 87: x1*delta*d4_1^2
        nCst ⟨180, 0⟩,                -- 88: 180
        nMul 88 87,                   -- 89: 180*x1*delta*d4_1^2
        nAdd 86 89,                   -- 90
        nMul 78 78,                   -- 91: (x1*delta)^2
        nCst ⟨576, 0⟩,                -- 92: 576
        nMul 92 91,                   -- 93: 576*(x1*delta)^2
        nAdd 90 93,                   -- 94: num1
        nMul 0 15,                    -- 95: y1*x1
        nMul 19 95,                   -- 96: 4*y1*x1
        nMul 76 96,                   -- 97: rho1*4*y1*x1
        nMul 97 94,                   -- 98: LHS = rho1*4*y1*x1*num1
        nMul 83 83,                   -- 99: Q1^2
        nMul 77 99,                   -- 100: d4_1^2*Q1^2
        nCst cTwo,                    -- 101: 2
        nSub 0 101,                   -- 102: y1 - 2
        nCst ⟨2, 999⟩,                -- 103: 0.002
        nMul 103 102,                 -- 104: 0.002*(y1-2)
        nAdd 103 104,                 -- 105: 0.002 + 0.002*(y1-2)
        nMul 105 100,                 -- 106: RHS
        nSub 98 106 ]                 -- 107: LHS - RHS
    pre ++ d4_1_n ++ r1_n ++ body

/-- 4D Pure-Poly `dt2 + 0.001*(y1-2) + 0.0005*(y2-y3) + 0.001 > 0` (tag 0=main, 1..3=pruners). -/
def mk7796Poly2Dag4D (tag : Nat) (_sq : SqHint) : List CNode :=
  let pre := push7796ShearPrefix4D
  match tag with
  | 1 => pre ++ [ nCst ⟨301, 99⟩, nSub 55 14 ]
  | 2 => pre ++ [ nCst cZero, nSub 55 54 ]
  | 3 => pre ++ [ nCst ⟨80, 0⟩, nSub 54 55 ]
  | _ =>
    let d4_1_n := pushD4 55 15 16 17 18 19 19                           -- 70: d4_1
    let d4_2_n := pushD4 71 16 17 15 19 19 18                           -- 86: d4_2
    let r2_n := pushRho 87 1                                            -- 92: rho2
    -- 93+:
    let body :=
      [ nAdd 15 16,                   -- 93: x1+x2
        nSub 93 19,                   -- 94: c2v = x1+x2-4
        nMul 86 86,                   -- 95: d4_2^2
        nCst ⟨3, 0⟩,                  -- 96: 3
        nMul 96 95,                   -- 97: 3*d4_2^2
        nMul 16 54,                   -- 98: x2*delta
        nMul 19 98,                   -- 99: 4*x2*delta
        nAdd 97 99,                   -- 100: D2 = 3*d4_2^2 + 4*x2*delta
        nSub 99 97,                   -- 101: 4*x2*delta - 3*d4_2^2
        nMul 94 101,                  -- 102: c2v*(4*x2*delta - 3*d4_2^2)
        nMul 86 70,                   -- 103: d4_2*d4_1
        nMul 16 103,                  -- 104: x2*d4_2*d4_1
        nMul 19 104,                  -- 105: 4*x2*d4_2*d4_1
        nSub 102 105,                 -- 106: inner
        nCst ⟨6, 0⟩,                  -- 107: 6
        nMul 107 1,                   -- 108: 6*y2
        nMul 92 108,                  -- 109: rho2*6*y2
        nMul 109 106,                 -- 110: num_dt2
        nMul 100 100,                 -- 111: D2^2
        nCst cTwo,                    -- 112: 2
        nSub 0 112,                   -- 113: y1 - 2
        nCst ⟨1, 999⟩,                -- 114: 0.001
        nMul 114 113,                 -- 115: 0.001*(y1-2)
        nAdd 114 115,                 -- 116: 0.001 + 0.001*(y1-2)
        nSub 1 2,                     -- 117: y2 - y3
        nCst ⟨5, 9999⟩,               -- 118: 0.0005
        nMul 118 117,                 -- 119: 0.0005*(y2-y3)
        nAdd 116 119,                 -- 120: shift
        nMul 120 111,                 -- 121: shift*D2^2
        nAdd 110 121 ]                -- 122: num_dt2 + shift*D2^2
    pre ++ d4_1_n ++ d4_2_n ++ r2_n ++ body

end Kepler.Nli.T11Direct.K2Core
