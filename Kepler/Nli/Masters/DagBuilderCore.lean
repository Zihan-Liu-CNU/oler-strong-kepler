/-
Kepler.Nli.Masters.DagBuilderCore — Zero-Mathlib Straight-Line DAG Builder for `FlatCore`.
Imports ONLY `Kepler.Nli.Engines.LpCompact.FlatCore` (pure `Init`, zero Mathlib).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCore

@[expose] public section

namespace Kepler.Nli.Masters

open OxI
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact (lpPreludeNodes)

def qrZero : QR := ⟨0, 0⟩

set_option autoImplicit false

/-- Straight-line DAG builder state matching `lp_dags_p96.LpDag` node-for-node.
Stores nodes in reverse (`rev`) for O(1) push plus a `sqrts : List QR` cursor
consuming 4 `QR` brackets `(p0, p1, p2, p3)` per `sqrt` node (`op = 6`). -/
structure DagB where
  rev : List (NNode 6)
  len : Nat
  sqrts : List QR

/-- Standard 24-node LP prelude (`0..5` coords, `6..11` squares, `12..16` `0..4`, `17..23` `lit7 0..6`). -/
def DagB.init (sqrts : List QR) : DagB :=
  ⟨lpPreludeNodes.reverse, lpPreludeNodes.length, sqrts⟩

/-- Initialize `DagB` from an existing forward node list (e.g. `mkEulerTaumNodes`) and remaining `sqrts`. -/
def DagB.initFrom (nodes : List (NNode 6)) (sqrts : List QR) : DagB :=
  ⟨nodes.reverse, nodes.length, sqrts⟩

/-- Finalize `DagB` to a forward `List (NNode 6)` for `FlatCore`. -/
def DagB.build (d : DagB) : List (NNode 6) :=
  d.rev.reverse

/-- Push a single node onto `DagB`, returning `(newState, newIndex)`. -/
def DagB.push (d : DagB) (nd : NNode 6) : DagB × Nat :=
  (⟨nd :: d.rev, d.len + 1, d.sqrts⟩, d.len)

def DagB.rat (d : DagB) (q : QR) : DagB × Nat := d.push (mkc q)
def DagB.add (d : DagB) (a b : Nat) : DagB × Nat := d.push (mk2 2 a b)
def DagB.sub (d : DagB) (a b : Nat) : DagB × Nat := d.push (mk2 3 a b)
def DagB.mul (d : DagB) (a b : Nat) : DagB × Nat := d.push (mk2 4 a b)
def DagB.inv (d : DagB) (a : Nat) : DagB × Nat := d.push (mk2 5 a 0)
def DagB.atan (d : DagB) (a : Nat) : DagB × Nat := d.push (mk2 11 a 0)
def DagB.neg (d : DagB) (a : Nat) : DagB × Nat := d.sub 12 a

/-- Push a `sqrt` node (`op = 6`), consuming the next 4 `QR` brackets from `d.sqrts`. -/
def DagB.sqrt (d : DagB) (a : Nat) : DagB × Nat :=
  match d.sqrts with
  | p0 :: p1 :: p2 :: p3 :: rest =>
      (⟨mks a p0 p1 p2 p3 :: d.rev, d.len + 1, rest⟩, d.len)
  | _ =>
      (⟨mks a qrZero qrZero qrZero qrZero :: d.rev, d.len + 1, []⟩, d.len)

/-- Standard prelude indices matching `lpPreludeNodes` (24 nodes). -/
def idxC0 : Nat := 12
def idxC1 : Nat := 13
def idxC2 : Nat := 14
def idxC3 : Nat := 15
def idxC4 : Nat := 16
def idxPi2 : Nat := 17
def idxPi4 : Nat := 18
def idxPi : Nat := 19
def idxSol0 : Nat := 20
def idxConst1 : Nat := 21
def idxRhoSlope : Nat := 22
def idxSqrt8 : Nat := 23

/-- `rho(y_i) = 1 + (y_i - 2) * rho_slope`. -/
def DagB.rho (d : DagB) (yi : Nat) : DagB × Nat :=
  let (d, t0) := d.sub yi idxC2
  let (d, t1) := d.mul t0 idxRhoSlope
  d.add idxC1 t1

/-- Monadic-style combinator: `DagM α := DagB → DagB × α`. -/
abbrev DagM (α : Type) := DagB → DagB × α

instance : Monad DagM where
  pure a := fun d => (d, a)
  bind ma f := fun d => let (d', a) := ma d; f a d'

def dRat (q : QR) : DagM Nat := fun d => d.rat q
def dAdd (a b : Nat) : DagM Nat := fun d => d.add a b
def dSub (a b : Nat) : DagM Nat := fun d => d.sub a b
def dMul (a b : Nat) : DagM Nat := fun d => d.mul a b
def dInv (a : Nat) : DagM Nat := fun d => d.inv a
def dSqrt (a : Nat) : DagM Nat := fun d => d.sqrt a
def dAtan (a : Nat) : DagM Nat := fun d => d.atan a
def dNeg (a : Nat) : DagM Nat := fun d => d.neg a
def dRho (yi : Nat) : DagM Nat := fun d => d.rho yi

/-- Run a `DagM Nat` starting from the 24-node `lpPreludeNodes` and return forward `List (NNode 6)`. -/
def runDag (m : DagM Nat) (sqrts : List QR) : List (NNode 6) :=
  (m (DagB.init sqrts)).1.build

/-- Run a `DagM Nat` extending an existing forward node list (e.g. `mkEulerTaumNodes`). -/
def runDagFrom (base : List (NNode 6)) (m : Nat → DagM Nat) (remSqrts : List QR) : List (NNode 6) :=
  match base with
  | [] => []
  | _ => (m (base.length - 1) (DagB.initFrom base remSqrts)).1.build

/-- Pure decidable well-formedness check for any `FlatCore` DAG (`op ∈ {0..7, 11}`, all indices `< curLen`). -/
def dagNodeWF (curLen : Nat) (nd : NNode 6) : Bool :=
  match nd.op with
  | 0 => true
  | 1 => decide (nd.a < 6)
  | 2 => decide (nd.a < curLen) && decide (nd.b < curLen)
  | 3 => decide (nd.a < curLen) && decide (nd.b < curLen)
  | 4 => decide (nd.a < curLen) && decide (nd.b < curLen)
  | 5 => decide (nd.a < curLen)
  | 6 => decide (nd.a < curLen)
  | 7 => decide (nd.a < 7)
  | 11 => decide (nd.a < curLen)
  | _ => false

def dagWFGo (curLen : Nat) : List (NNode 6) → Bool
  | [] => true
  | nd :: rest => dagNodeWF curLen nd && dagWFGo (curLen + 1) rest

def dagWellFormed (nodes : List (NNode 6)) : Bool :=
  dagWFGo 0 nodes

end Kepler.Nli.Masters
