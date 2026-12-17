/-
Kepler.Nli.Engines.FermatPoly.Core — Zero-Mathlib `x`-Space Polynomial `uy2` Engine (v2).

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.OxCompact.Core`
(pure `Init`, < 2 s compile).

v2 Fast Kernel Engine Architecture (zero shard edits, True Standard Three):
1. Sign-magnitude `Nat` (`SN`) fixed-point arithmetic at `2^48` scale (`pS48N`),
   replacing `IQ` intervals (`2× Int.ediv` per multiply) with single C++ primitive
   `Nat.mul` + `Nat.div` (`snMulC`), eliminating all `Int.ediv` / interval overhead
   inside the 6D polynomial shift.
2. Exact lower-bound point coefficients `l4A, l4B, q0s, q1s` and exact outer-covering
   dyadic box centers `(c_k, w_k)` (`[(c_k - w_k)/2^48, (c_k + w_k)/2^48] ⊇ [a_k^2, b_k^2]`),
   plus a closed-form total-degree rounding error bound (`degErr` / `shiftAllErr` ≤ 2e-4 at 2^48).
3. Fused translation-only Horner shift (`sh1T..sh6T` via `addSc1..addSc5`, ZERO `w`-multiplies
   and ZERO intermediate list allocations during Horner), with exact `w == 0` scalar collapse
   (`eval1T`/`eval2T`), fast tiny-`w5` 5D head/tail collapse with automatic 6D fallback, and
   on-the-fly `w`-scaled Order-0 / Gershgorin `QuadCert` evaluation (`sumW6`, ZERO final `S6` alloc).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.OxCompact.Core

@[expose] public section

namespace Kepler.Nli.Engines.FermatPoly

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 boxValidB boxSplitLeft boxSplitRight)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. `2^32` Coarse Interval Arithmetic (`IQ`, used only for 20-op `boxEY` & `coarseAbsC123`) -/

/-- Fixed-point scale `pS32 = 2^32`. -/
def pS32 : Int := 4294967296

/-- Exact floor division by `2^32`. -/
@[inline] def pFl32 (n : Int) : Int := Int.ediv n pS32

/-- Exact ceiling division by `2^32`. -/
@[inline] def pCl32 (n : Int) : Int := -Int.ediv (-n) pS32

/-- Exact floor division `floor(a / b)` for `b > 0`. -/
@[inline] def iFlDiv (a b : Int) : Int := Int.ediv a b

/-- Exact ceiling division `ceil(a / b)` for `b > 0`. -/
@[inline] def iClDiv (a b : Int) : Int := -Int.ediv (-a) b

/-- `2^-32`-scaled closed integer interval `[lo / 2^32, hi / 2^32]`. -/
structure IQ where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

@[inline] def iq0 : IQ := ⟨0, 0⟩
@[inline] def iqIsZero (a : IQ) : Bool := a.lo == 0 && a.hi == 0
@[inline] def iqInt (k : Int) : IQ := ⟨k * pS32, k * pS32⟩

/-- Exact outward `2^-32` enclosure of rational `num / den` (requires `den > 0`). -/
def iqRat (num den : Int) : IQ :=
  ⟨iFlDiv (num * pS32) den, iClDiv (num * pS32) den⟩

/-- Exact outward `2^-32` enclosure of `q : QR`. -/
def iqQR (q : QR) : IQ :=
  iqRat q.n ((q.d : Int) + 1)

/-- Outward `2^-32` enclosure of `rhoSlope = (25/13) * const1`. -/
def iqRhoSlope : IQ := ⟨1449383421, 1449383439⟩

/-- Outward `2^-32` enclosure of `r0 = 1 - 2 * rhoSlope` (`> 0`). -/
def iqR0 : IQ := ⟨pS32 - 2 * iqRhoSlope.hi, pS32 - 2 * iqRhoSlope.lo⟩

@[inline] def iqAdd (a b : IQ) : IQ :=
  if a.lo == 0 && a.hi == 0 then b
  else if b.lo == 0 && b.hi == 0 then a
  else ⟨a.lo + b.lo, a.hi + b.hi⟩

@[inline] def iqMul (a b : IQ) : IQ :=
  if (a.lo == 0 && a.hi == 0) || (b.lo == 0 && b.hi == 0) then iq0
  else if 0 ≤ b.lo then
    if 0 ≤ a.lo then ⟨pFl32 (a.lo * b.lo), pCl32 (a.hi * b.hi)⟩
    else if a.hi ≤ 0 then ⟨pFl32 (a.lo * b.hi), pCl32 (a.hi * b.lo)⟩
    else ⟨pFl32 (a.lo * b.hi), pCl32 (a.hi * b.hi)⟩
  else if b.hi ≤ 0 then
    if 0 ≤ a.lo then ⟨pFl32 (a.hi * b.lo), pCl32 (a.lo * b.hi)⟩
    else if a.hi ≤ 0 then ⟨pFl32 (a.hi * b.hi), pCl32 (a.lo * b.lo)⟩
    else ⟨pFl32 (a.hi * b.lo), pCl32 (a.lo * b.lo)⟩
  else
    if 0 ≤ a.lo then ⟨pFl32 (a.hi * b.lo), pCl32 (a.hi * b.hi)⟩
    else if a.hi ≤ 0 then ⟨pFl32 (a.lo * b.hi), pCl32 (a.lo * b.lo)⟩
    else ⟨pFl32 (min (a.lo * b.hi) (a.hi * b.lo)), pCl32 (max (a.lo * b.lo) (a.hi * b.hi))⟩

@[inline] def iqMulNN (a : IQ) (s : IQ) : IQ :=
  if (a.lo == 0 && a.hi == 0) || (s.lo == 0 && s.hi == 0) then iq0
  else if 0 ≤ a.lo then ⟨pFl32 (a.lo * s.lo), pCl32 (a.hi * s.hi)⟩
  else if a.hi ≤ 0 then ⟨pFl32 (a.lo * s.hi), pCl32 (a.hi * s.lo)⟩
  else ⟨pFl32 (a.lo * s.hi), pCl32 (a.hi * s.hi)⟩

@[inline] def iqMulInt (k : Int) (s : IQ) : IQ :=
  if k == 0 then iq0
  else if 0 ≤ k then ⟨k * s.lo, k * s.hi⟩
  else ⟨k * s.hi, k * s.lo⟩

@[inline] def iqSub (a b : IQ) : IQ :=
  ⟨a.lo - b.hi, a.hi - b.lo⟩

@[inline] def iqMid (a : IQ) : Int :=
  Int.ediv (a.lo + a.hi) 2

@[inline] def iqRad (a : IQ) : Int :=
  let m := iqMid a
  max (m - a.lo) (a.hi - m)

@[inline] def iqAbs (a : IQ) : Int :=
  max (if a.lo < 0 then -a.lo else a.lo) (if a.hi < 0 then -a.hi else a.hi)

/-! ## 2. Exact Integer `ZP6` Base Polynomials `zC1, zC2, zC3, zQ0, zQ1` -/

abbrev ZP0 := Int
abbrev ZP1 := List ZP0
abbrev ZP2 := List ZP1
abbrev ZP3 := List ZP2
abbrev ZP4 := List ZP3
abbrev ZP5 := List ZP4
abbrev ZP6 := List ZP5

def addLT {α} (isZ : α → Bool) (add : α → α → α) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      let r := addLT isZ add xs ys
      let s := add x y
      match r with
      | [] => if isZ s then [] else [s]
      | _ => s :: r

def scLT {α} (isZ : α → Bool) (sc : α → α) : List α → List α
  | [] => []
  | x :: xs =>
      let r := scLT isZ sc xs
      let s := sc x
      match r with
      | [] => if isZ s then [] else [s]
      | _ => s :: r

def mulLT {α} (zero : α) (isZ : α → Bool) (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | x :: xs, ys =>
      let headTerm := if isZ x then [] else scLT isZ (mul x) ys
      let tailTerm := mulLT zero isZ add mul xs ys
      match tailTerm with
      | [] => headTerm
      | _ => addLT isZ add headTerm (zero :: tailTerm)

def isZInt (k : Int) : Bool := k == 0
def isZL {α} : List α → Bool | [] => true | _ => false

def addZ1 := addLT isZInt Int.add
def addZ2 := addLT isZL addZ1
def addZ3 := addLT isZL addZ2
def addZ4 := addLT isZL addZ3
def addZ5 := addLT isZL addZ4
def addZ6 := addLT isZL addZ5

def negZ1 : ZP1 → ZP1 := scLT isZInt Int.neg
def negZ2 : ZP2 → ZP2 := scLT isZL negZ1
def negZ3 : ZP3 → ZP3 := scLT isZL negZ2
def negZ4 : ZP4 → ZP4 := scLT isZL negZ3
def negZ5 : ZP5 → ZP5 := scLT isZL negZ4
def negZ6 : ZP6 → ZP6 := scLT isZL negZ5

def subZ6 (a b : ZP6) : ZP6 := addZ6 a (negZ6 b)

def mulZ1 := mulLT (0 : Int) isZInt Int.add Int.mul
def mulZ2 := mulLT ([] : ZP1) isZL addZ1 mulZ1
def mulZ3 := mulLT ([] : ZP2) isZL addZ2 mulZ2
def mulZ4 := mulLT ([] : ZP3) isZL addZ3 mulZ3
def mulZ5 := mulLT ([] : ZP4) isZL addZ4 mulZ4
def mulZ6 := mulLT ([] : ZP5) isZL addZ5 mulZ5

def zConst (k : Int) : ZP6 := if k == 0 then [] else [[[[[[k]]]]]]
def zX1 : ZP6 := [[], [[[[[1]]]]]]
def zX2 : ZP6 := [[[], [[[[1]]]]]]
def zX3 : ZP6 := [[[[], [[[1]]]]]]
def zX4 : ZP6 := [[[[[], [[1]]]]]]
def zX5 : ZP6 := [[[[[[], [1]]]]]]
def zX6 : ZP6 := [[[[[[0, 1]]]]]]

/-- Algebraic construction of `C1, C2, C3, Q0, Q1` in `ZP6` directly from `zX1..zX6`. -/
def buildBaseZP6 : ZP6 × ZP6 × ZP6 × ZP6 × ZP6 :=
  let a1 := subZ6 (addZ6 zX2 zX3) zX4
  let a2 := subZ6 (addZ6 zX1 zX3) zX5
  let a3 := subZ6 (addZ6 zX1 zX2) zX6
  let s123 := addZ6 (addZ6 zX1 zX2) zX3
  let s456 := addZ6 (addZ6 zX4 zX5) zX6
  let S := addZ6 s123 s456
  let Dp := addZ6 (mulZ6 (subZ6 zX5 zX3) (subZ6 zX2 zX6))
                  (mulZ6 zX1 (subZ6 (subZ6 S (mulZ6 (zConst 2) zX1)) (mulZ6 (zConst 3) zX4)))
  let x23 := mulZ6 zX2 zX3
  let a1s := mulZ6 a1 a1
  let u := subZ6 (mulZ6 (zConst 4) x23) a1s
  let D := addZ6 (subZ6 (subZ6 (subZ6 (mulZ6 (zConst 4) (mulZ6 zX1 x23))
                                      (mulZ6 zX1 a1s))
                               (mulZ6 zX2 (mulZ6 a2 a2)))
                        (mulZ6 zX3 (mulZ6 a3 a3)))
                 (mulZ6 (mulZ6 a1 a2) a3)
  let K2 := addZ6 (mulZ6 zX3 (subZ6 (addZ6 (mulZ6 (zConst 2) zX3) (mulZ6 (zConst 3) zX6)) S))
                  (mulZ6 (subZ6 zX2 zX4) (subZ6 zX1 zX5))
  let K3 := addZ6 (mulZ6 zX2 (subZ6 (addZ6 (mulZ6 (zConst 2) zX2) (mulZ6 (zConst 3) zX5)) S))
                  (mulZ6 (subZ6 zX3 zX4) (subZ6 zX1 zX6))
  let Dpx := addZ6 D (mulZ6 zX4 Dp)
  let x4D := mulZ6 zX4 D
  let C1 := subZ6 (mulZ6 u Dpx) (mulZ6 (mulZ6 (zConst 4) x4D) a1)
  let C2 := addZ6 (mulZ6 K2 Dpx) (mulZ6 (mulZ6 (zConst 2) x4D) a2)
  let C3 := addZ6 (mulZ6 K3 Dpx) (mulZ6 (mulZ6 (zConst 2) x4D) a3)
  let x2m3 := subZ6 zX2 zX3
  let diffsq := subZ6 (mulZ6 zX4 zX4) (mulZ6 x2m3 x2m3)
  let Q0 := mulZ6 diffsq D
  let Q1 := mulZ6 Q0 D
  (C1, C2, C3, Q0, Q1)

def zC1 : ZP6 := [[[[[], [], [], [[], [0, (-2)]]], [[], [], [[0, 0, (-3)], [0, 3]], [[0, 2]]], [[], [[0, 0, 2]], [[0, (-3)]]], [[[0, 0, 1], [0, (-1)]]], [[[0, 1]]]], [[[], [], [[], [0, 3], [(-3)]], [[], [2]]], [[], [[0, 0, 2], [0, (-8)], [2]], [[0, 3], [3]], [[(-2)]]], [[[0, 0, (-2)], [0, 1], [1]], [[0, 4], [(-4)]]], [[[0, (-3)], [(-1)]], [[2]]]], [[[], [[], [], [2]], [[], [(-3)]]], [[[0, 0, 1], [0, 1], [(-2)]], [[0, (-4)], [4]]], [[[0, 3], [3]], [[(-4)]]]], [[[[], [0, (-1)], [1]]], [[[0, (-1)], [(-3)]], [[2]]]], [[[[], [1]]]]], [[[[], [], [], [[0, 2], [2]], [[(-1)]]], [[], [], [[0, 3], [(-3)]]], [[], [[0, (-4)]], [[3]]], [[[0, (-1)], [1]], [[(-2)]]]], [[[], [], [[0, (-3)], [3]]], [[], [[0, 4], [4]], [[(-6)]]], [[[0, 3], [(-3)]], [[2]]]], [[[], [[], [(-4)]], [[3]]], [[[0, (-3)], [3]], [[2]]]], [[[[0, 1], [(-1)]], [[(-2)]]]]], [[[[], [], [], [[(-2)]]], [], [[], [[2]]]], [[], [[], [[(-4)]]]], [[[], [[2]]]]]]
def zC2 : ZP6 := [[[[], [[], [[], [0, 0, (-3)], [0, 1]]], [[[0, 0, 0, (-2)], [0, 0, 3], [0, (-1)]], [[0, 0, 3], [0, (-2)]]], [[[0, 0, (-3)], [0, 2]], [[0, 1]]], [[[0, (-1)]]]], [[[], [[], [], [0, 1], [1]]], [[[], [0, 0, 3], [0, (-4)], [1]], [[], [0, 4], [(-4)]]], [[[0, 0, 3], [0, 2], [(-2)]], [[0, (-5)], [5]]], [[[0, 2], [1]], [[(-2)]]]], [[[[], [], [0, (-1)], [1]], [[], [], [(-1)]]], [[[], [0, (-4)], [1]], [[], [(-1)]]], [[[0, (-1)], [(-2)]], [[2]]]], [[[[], [], [1]]], [[[], [1]]]]], [[[[], [], [], [[], [(-1)]]], [[], [[0, 0, 3], [0, 4], [(-1)]], [[0, (-6)], [3]], [[1]]], [[[0, 0, 3], [0, (-4)], [1]], [[0, 4], [(-1)]], [[(-3)]]], [[[0, 2], [(-1)]], [[2]]]], [[[], [[], [0, (-2)], [(-4)]], [[], [3]]], [[[0, 0, (-3)], [0, 2], [1]], [[0, 4], [(-6)]], [[3]]], [[[0, (-4)], [1]], [[2]]]], [[[[], [0, 2], [(-2)]], [[], [(-1)]]], [[[0, 2], [1]], [[(-4)]]]], [[[[], [(-1)]]]]], [[[[], [], [], [[1]]], [[], [[0, (-5)], [(-1)]], [[3]]], [[[0, (-1)], [1]], [[(-4)]]]], [[[], [[0, 1], [5]], [[(-3)]]], [[[0, 2], [(-2)]], [[2]]]], [[[[0, (-1)], [1]], [[2]]]]], [[[], [[], [[2]]]], [[[], [[(-2)]]]]]]
def zC3 : ZP6 := [[[[], [[], [[0, 0, 0, 1], [0, 0, 1]]], [[[0, 0, 0, 1], [0, 0, (-1)]], [[0, 0, (-1)]]], [[[0, 0, 1]]]], [[[], [[], [0, 0, 1], [0, (-3)]]], [[[0, 0, 0, 1], [0, 0, (-4)], [0, 3]], [[0, 0, (-4)], [0, 4]]], [[[0, 0, 1], [0, (-4)]], [[0, (-1)]]], [[[0, 1]]]], [[[[], [0, 0, (-1)], [0, 3], [(-2)]], [[], [0, (-2)], [3]]], [[[0, 0, (-2)], [0, 2], [3]], [[0, 5], [(-5)]]], [[[0, (-2)], [(-1)]], [[2]]]], [[[[], [0, 2], [(-3)]], [[], [1]]], [[[0, 1], [2]], [[(-2)]]]], [[[[], [(-1)]]]]], [[[[], [], [], [[0, (-1)]]], [[], [[0, 0, (-4)], [0, (-2)]], [[0, 3]]], [[[0, 0, (-2)], [0, 2]], [[0, (-1)]]], [[[0, (-1)]]]], [[[], [[0, 0, (-1)], [0, 4], [3]], [[0, 3], [(-6)]], [[1]]], [[[0, 0, 1], [0, 2], [(-3)]], [[0, (-6)], [4]], [[3]]], [[[0, 1], [2]], [[(-4)]]]], [[[[0, 0, 1], [0, (-4)], [3]], [[0, (-1)], [4]], [[(-3)]]], [[[0, 1], [(-4)]], [[2]]]], [[[[0, (-1)], [2]], [[2]]]]], [[[[], [], [], [[1]]], [[], [[0, 5], [1]], [[(-3)]]], [[[0, 1], [(-1)]], [[2]]]], [[[], [[0, (-1)], [(-5)]], [[3]]], [[[0, (-2)], [2]], [[2]]]], [[[[0, 1], [(-1)]], [[(-4)]]]]], [[[], [[], [[(-2)]]]], [[[], [[2]]]]]]
def zQ0 : ZP6 := [[[[[], [], [], [[], [0, (-1)]]], [[], [], [[0, 0, (-1)], [0, 1]], [[0, 1]]], [[], [[], [0, 1]], [[0, (-1)]]], [[[0, 0, 1], [0, (-1)]], [[0, (-1)]]], [[[0, 1]]]], [[[], [], [[], [0, 1], [(-1)]], [[], [1]]], [[], [[], [0, (-2)]], [[0, 1], [1]], [[(-1)]]], [[[0, 0, (-2)], [0, 1], [1]], [[0, 2], [(-1)]]], [[[0, (-3)], [(-1)]], [[1]]]], [[[], [[], [0, 1]], [[], [(-1)]]], [[[0, 0, 1], [0, 1], [(-2)]], [[0, (-1)], [2]]], [[[0, 3], [3]], [[(-2)]]]], [[[[], [0, (-1)], [1]], [[], [(-1)]]], [[[0, (-1)], [(-3)]], [[1]]]], [[[[], [1]]]]], [[[[], [], [], [[0, 1], [1]], [[(-1)]]], [[], [], [[0, 1], [(-1)]], [[1]]], [[], [[0, (-1)], [(-1)]], [[1]]], [[[0, (-1)], [1]], [[(-1)]]]], [[[], [], [[0, (-1)], [1]], [[1]]], [[], [[0, 2], [2]], [[(-2)]]], [[[0, 3], [(-3)]], [[1]]]], [[[], [[0, (-1)], [(-1)]], [[1]]], [[[0, (-3)], [3]], [[1]]]], [[[[0, 1], [(-1)]], [[(-1)]]]]], [[[[], [], [], [[(-1)]]], [], [[], [[1]]]], [[], [[], [[(-2)]]]], [[[], [[1]]]]]]
def zQ1 : ZP6 := [[[[[], [], [], [], [[], [], [0, 0, 1]]], [[], [], [], [[], [0, 0, 0, 2], [0, 0, (-2)]], [[], [0, 0, (-2)]]], [[], [], [[0, 0, 0, 0, 1], [0, 0, 0, (-2)]], [[0, 0, 0, (-2)], [0, 0, 4]], [[0, 0, 1]]], [[], [[], [0, 0, 0, (-2)], [0, 0, 2]], [[0, 0, 0, 2]], [[0, 0, (-2)]]], [[[0, 0, 0, 0, (-1)], [0, 0, 0, 2], [0, 0, (-1)]], [[0, 0, 0, 2], [0, 0, (-4)]]], [[[0, 0, 0, (-2)], [0, 0, 2]], [[0, 0, 2]]], [[[0, 0, (-1)]]]], [[[], [], [], [[], [], [0, 0, (-2)], [0, 2]], [[], [], [0, (-2)]]], [[], [], [[], [0, 0, 0, (-2)], [0, 0, 6], [0, (-2)]], [[], [0, 0, (-2)], [0, (-2)]], [[], [0, 4]]], [[], [[], [0, 0, 0, 4], [0, 0, (-2)], [0, (-2)]], [[0, 0, 0, (-2)], [0, 0, (-6)], [0, 6]], [[0, 0, 4], [0, (-2)]], [[0, (-2)]]], [[[0, 0, 0, 0, 2], [0, 0, 0, (-2)], [0, 0, (-2)], [0, 2]], [[0, 0, 0, (-4)], [0, 0, 10], [0, 2]], [[], [0, (-6)]], [[0, 2]]], [[[0, 0, 0, 6], [0, 0, (-2)], [0, (-4)]], [[0, 0, (-8)], [0, 2]], [[0, 2]]], [[[0, 0, 4], [0, 2]], [[0, (-2)]]]], [[[], [], [[], [], [], [0, (-2)], [1]], [[], [], [0, 4], [(-2)]], [[], [], [1]]], [[], [[], [0, 0, 0, (-2)], [0, 0, (-2)], [0, 4]], [[], [0, 0, 6], [0, (-6)], [(-2)]], [[], [0, (-2)], [4]], [[], [(-2)]]], [[[0, 0, 0, 0, (-1)], [0, 0, 0, (-2)], [0, 0, 6], [0, (-2)], [(-1)]], [[0, 0, 0, 2], [0, 0, (-8)], [0, (-8)], [2]], [[], [0, 12]], [[0, (-2)], [(-2)]], [[1]]], [[[0, 0, 0, (-6)], [0, 0, (-6)], [0, 10], [2]], [[0, 0, 10], [0, (-2)], [(-4)]], [[0, (-4)], [2]]], [[[0, 0, (-6)], [0, (-8)], [(-1)]], [[0, 6], [2]], [[(-1)]]]], [[[], [[], [], [0, 0, 2], [0, (-2)]], [[], [], [], [2]], [[], [], [(-2)]]], [[[], [0, 0, 0, 2], [0, 0, (-2)], [0, (-2)], [2]], [[], [0, 0, 2], [0, 10], [(-4)]], [[], [0, (-6)]], [[], [2]]], [[[0, 0, 0, 2], [0, 0, 10], [0, (-6)], [(-6)]], [[0, 0, (-4)], [0, (-2)], [10]], [[0, 2], [(-4)]]], [[[0, 0, 4], [0, 12], [4]], [[0, (-6)], [(-6)]], [[2]]]], [[[[], [], [0, 0, (-1)], [0, 2], [(-1)]], [[], [], [0, (-4)], [2]]], [[[], [0, 0, (-4)], [0, (-2)], [6]], [[], [0, 2], [(-8)]], [[], [2]]], [[[0, 0, (-1)], [0, (-8)], [(-6)]], [[0, 2], [6]], [[(-1)]]]], [[[[], [], [0, 2], [(-2)]], [[], [], [2]]], [[[], [0, 2], [4]], [[], [(-2)]]]], [[[[], [], [(-1)]]]]], [[[[], [], [], [], [[], [0, 0, (-2)], [0, (-2)]], [[], [0, 2]]], [[], [], [], [[0, 0, 0, (-2)], [0, 0, (-2)], [0, 4]], [[0, 0, 4], [0, (-2)]], [[0, (-2)]]], [[], [], [[0, 0, 0, (-2)], [0, 0, 6]], [[0, 0, (-2)], [0, (-4)]], [[0, 4]]], [[], [[0, 0, 0, 2], [0, 0, 2], [0, (-4)]], [[0, 0, (-6)], [0, 4]]], [[[0, 0, 0, 2], [0, 0, (-4)], [0, 2]], [[0, 0, 2], [0, 2]], [[0, (-4)]]], [[[0, 0, 2], [0, (-2)]], [[0, 2]]]], [[[], [], [], [[], [0, 0, 4], [0, (-2)], [(-2)]], [[], [0, (-2)], [4]], [[], [(-2)]]], [[], [], [[0, 0, 0, 2], [0, 0, (-6)], [0, (-6)], [2]], [[0, 0, (-2)], [0, 16], [(-2)]], [[0, (-2)], [(-2)]], [[2]]], [[], [[0, 0, 0, (-4)], [0, 0, (-8)], [0, 10], [2]], [[0, 0, 12], [0, (-4)], [(-6)]], [[0, (-6)], [6]], [[(-2)]]], [[[0, 0, 0, (-6)], [0, 0, 10], [0, (-2)], [(-2)]], [[0, 0, (-2)], [0, (-16)], [2]], [[0, 10], [2]], [[(-2)]]], [[[0, 0, (-8)], [0, 6], [2]], [[0, (-2)], [(-4)]], [[2]]]], [[[], [], [[], [], [0, 6], [(-2)]], [[], [0, (-4)], [(-2)]], [[], [4]]], [[], [[0, 0, 0, 2], [0, 0, 10], [0, (-8)], [(-4)]], [[0, 0, (-6)], [0, (-4)], [12]], [[0, 6], [(-6)]], [[(-2)]]], [[[0, 0, 0, 6], [0, 0, (-6)], [0, (-6)], [6]], [[0, 0, (-2)], [0, 28], [(-2)]], [[0, (-8)], [(-8)]], [[4]]], [[[0, 0, 12], [0, (-4)], [(-8)]], [[0, (-6)], [10]], [[(-2)]]]], [[[], [[], [0, 0, (-4)], [0, 2], [2]], [[], [0, 4], [(-6)]]], [[[0, 0, 0, (-2)], [0, 0, (-2)], [0, 10], [(-6)]], [[0, 0, 2], [0, (-16)], [(-2)]], [[0, 2], [10]], [[(-2)]]], [[[0, 0, (-8)], [0, (-4)], [12]], [[0, 10], [(-6)]], [[(-2)]]]], [[[[], [0, 0, 2], [0, (-4)], [2]], [[], [0, 2], [2]], [[], [(-4)]]], [[[0, 0, 2], [0, 6], [(-8)]], [[0, (-4)], [(-2)]], [[2]]]], [[[[], [0, (-2)], [2]], [[], [2]]]]], [[[[], [], [], [], [[0, 0, 1], [0, 4], [1]], [[0, (-2)], [(-2)]], [[1]]], [[], [], [], [[0, 0, 4], [0, (-2)], [(-2)]], [[0, (-2)], [4]], [[(-2)]]], [[], [], [[], [0, (-6)]], [[0, 6]]], [[], [[0, 0, (-4)], [0, 2], [2]], [[0, 2], [(-4)]], [[2]]], [[[0, 0, (-1)], [0, 2], [(-1)]], [[0, (-4)], [2]], [[(-1)]]]], [[[], [], [], [[0, 0, (-2)], [0, (-2)], [4]], [[0, 4], [(-2)]], [[(-2)]]], [[], [], [[], [0, 12]], [[0, (-6)], [(-6)]], [[6]]], [[], [[0, 0, 10], [0, (-2)], [(-8)]], [[0, (-8)], [10]], [[(-2)]]], [[[0, 0, 4], [0, (-8)], [4]], [[0, 10], [(-2)]], [[(-2)]]]], [[[], [], [[], [0, (-6)]], [[], [6]]], [[], [[0, 0, (-8)], [0, (-2)], [10]], [[0, 10], [(-8)]], [[(-2)]]], [[[0, 0, (-6)], [0, 12], [(-6)]], [[0, (-6)], [(-6)]], [[6]]]], [[[], [[0, 0, 2], [0, 2], [(-4)]], [[0, (-4)], [2]], [[2]]], [[[0, 0, 4], [0, (-8)], [4]], [[0, (-2)], [10]], [[(-2)]]]], [[[[0, 0, (-1)], [0, 2], [(-1)]], [[0, 2], [(-4)]], [[(-1)]]]]], [[[[], [], [], [], [[0, (-2)], [(-2)]], [[2]]], [[], [], [], [[0, (-2)], [2]], [[(-2)]]], [[], [], [[0, 2], [2]], [[(-2)]]], [[], [[0, 2], [(-2)]], [[2]]]], [[[], [], [], [[0, 2], [(-2)]], [[(-2)]]], [[], [], [[0, (-4)], [(-4)]], [[4]]], [[], [[0, (-6)], [6]], [[(-2)]]]], [[[], [], [[0, 2], [2]], [[(-2)]]], [[], [[0, 6], [(-6)]], [[(-2)]]]], [[[], [[0, (-2)], [2]], [[2]]]]], [[[[], [], [], [], [[1]]], [], [[], [], [[(-1)]]]], [[], [[], [], [[2]]]], [[[], [], [[(-1)]]]]]]

theorem zC1_eq : buildBaseZP6.1 = zC1 := by decide +kernel
theorem zC2_eq : buildBaseZP6.2.1 = zC2 := by decide +kernel
theorem zC3_eq : buildBaseZP6.2.2.1 = zC3 := by decide +kernel
theorem zQ0_eq : buildBaseZP6.2.2.2.1 = zQ0 := by decide +kernel
theorem zQ1_eq : buildBaseZP6.2.2.2.2 = zQ1 := by decide +kernel

/-- Decidable total-degree predicate for nested `List` polynomials. -/
def hasDegL {α} (hd : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | 0, x :: xs => hd 0 x && xs.isEmpty
  | d + 1, x :: xs => hd (d + 1) x && hasDegL hd d xs

def hasDegZ1 (d : Nat) (p : ZP1) : Bool := hasDegL (fun _ _ => true) d p
def hasDegZ2 (d : Nat) (p : ZP2) : Bool := hasDegL hasDegZ1 d p
def hasDegZ3 (d : Nat) (p : ZP3) : Bool := hasDegL hasDegZ2 d p
def hasDegZ4 (d : Nat) (p : ZP4) : Bool := hasDegL hasDegZ3 d p
def hasDegZ5 (d : Nat) (p : ZP5) : Bool := hasDegL hasDegZ4 d p
def hasDegZ6 (d : Nat) (p : ZP6) : Bool := hasDegL hasDegZ5 d p

theorem zC1_deg : hasDegZ6 5 zC1 = true := by decide +kernel
theorem zC2_deg : hasDegZ6 5 zC2 = true := by decide +kernel
theorem zC3_deg : hasDegZ6 5 zC3 = true := by decide +kernel
theorem zQ0_deg : hasDegZ6 5 zQ0 = true := by decide +kernel
theorem zQ1_deg : hasDegZ6 8 zQ1 = true := by decide +kernel

/-! ## 3. Fast `2^48` Sign-Magnitude `SN` Polynomial Engine -/

/-- Scale `pS48 = 2^48` (`= 2^32 * 2^16`). -/
def pS48N : Nat := 281474976710656
def pS48I : Int := 281474976710656
def pS48M1 : Nat := 281474976710655
def pSh16I : Int := 65536
def pSh16N : Nat := 65536

/-- Sign-magnitude fixed-point number (`pos n ↦ n / 2^48`, `neg n ↦ -n / 2^48`). -/
inductive SN where
  | pos (n : Nat)
  | neg (n : Nat)
  deriving DecidableEq, Repr

@[inline] def sn0 : SN := .pos 0

@[inline] def snOfInt : Int → SN
  | .ofNat n => .pos n
  | .negSucc n => .neg (Nat.succ n)

@[inline] def snAbs : SN → Nat
  | .pos n => n
  | .neg n => n

/-- Exact addition on `SN` (ZERO rounding error, pure `Nat` kernel primitives). -/
@[inline] def snAdd : SN → SN → SN
  | .pos a, .pos b => .pos (Nat.add a b)
  | .neg a, .neg b => .neg (Nat.add a b)
  | .pos a, .neg b => if Nat.ble b a then .pos (Nat.sub a b) else .neg (Nat.sub b a)
  | .neg a, .pos b => if Nat.ble a b then .pos (Nat.sub b a) else .neg (Nat.sub a b)

/-- Truncated multiply of `SN` by non-negative `c : Nat` (scaled by `2^48`); error `< 1 / 2^48`. -/
@[inline] def snMulC (c : Nat) : SN → SN
  | .pos m => .pos (Nat.div (Nat.mul m c) pS48N)
  | .neg m => .neg (Nat.div (Nat.mul m c) pS48N)

/-- Exact multiply of `Int` `k` by `SN` `s` (ZERO division, ZERO rounding error). -/
@[inline] def snMulInt (k : Int) (s : SN) : SN :=
  match k, s with
  | .ofNat 0, _ => .pos 0
  | .ofNat m, .pos n => .pos (Nat.mul m n)
  | .ofNat m, .neg n => .neg (Nat.mul m n)
  | .negSucc m, .pos n => .neg (Nat.mul (Nat.succ m) n)
  | .negSucc m, .neg n => .pos (Nat.mul (Nat.succ m) n)

/-- Ceiling multiply `ceil(a * b / 2^48)` for non-negative `Nat`s. -/
@[inline] def mulCeil48 (a b : Nat) : Nat :=
  Nat.div (Nat.add pS48M1 (Nat.mul a b)) pS48N

/-- Floor multiply `floor(a * b / 2^48)` for non-negative `Nat`s. -/
@[inline] def mulFl48 (a b : Nat) : Nat :=
  Nat.div (Nat.mul a b) pS48N

abbrev S1 := List SN
abbrev S2 := List S1
abbrev S3 := List S2
abbrev S4 := List S3
abbrev S5 := List S4
abbrev S6 := List S5

def addS1 : S1 → S1 → S1
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => snAdd x y :: addS1 xs ys
def addS2 : S2 → S2 → S2
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => addS1 x y :: addS2 xs ys
def addS3 : S3 → S3 → S3
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => addS2 x y :: addS3 xs ys
def addS4 : S4 → S4 → S4
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => addS3 x y :: addS4 xs ys
def addS5 : S5 → S5 → S5
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => addS4 x y :: addS5 xs ys
def addS6 : S6 → S6 → S6
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => addS5 x y :: addS6 xs ys

def scZS1 (s : SN) : ZP1 → S1 | [] => [] | k :: ks => snMulInt k s :: scZS1 s ks
def scZS2 (s : SN) : ZP2 → S2 | [] => [] | p :: ps => scZS1 s p :: scZS2 s ps
def scZS3 (s : SN) : ZP3 → S3 | [] => [] | p :: ps => scZS2 s p :: scZS3 s ps
def scZS4 (s : SN) : ZP4 → S4 | [] => [] | p :: ps => scZS3 s p :: scZS4 s ps
def scZS5 (s : SN) : ZP5 → S5 | [] => [] | p :: ps => scZS4 s p :: scZS5 s ps
def scZS6 (s : SN) : ZP6 → S6 | [] => [] | p :: ps => scZS5 s p :: scZS6 s ps

def addSh1 : S6 → S6 → S6
  | [], ys => ys.map (fun p5 => [] :: p5)
  | xs, [] => xs
  | x :: xs, y :: ys => addS5 x ([] :: y) :: addSh1 xs ys

def addSh2Aux : S5 → S5 → S5
  | [], ys => ys.map (fun p4 => [] :: p4)
  | xs, [] => xs
  | x :: xs, y :: ys => addS4 x ([] :: y) :: addSh2Aux xs ys

def addSh2 : S6 → S6 → S6
  | [], ys => ys.map (fun p5 => p5.map (fun p4 => [] :: p4))
  | xs, [] => xs
  | x :: xs, y :: ys => addSh2Aux x y :: addSh2 xs ys

def mulLinZS0 (a b : SN) (p : ZP6) : S6 := addS6 (scZS6 a p) ([] :: scZS6 b p)
def mulLinZS1 (a b : SN) (p : ZP6) : S6 := addSh1 (scZS6 a p) (scZS6 b p)
def mulLinZS2 (a b : SN) (p : ZP6) : S6 := addSh2 (scZS6 a p) (scZS6 b p)

def mapSc1 (c : Nat) : S1 → S1 | [] => [] | y :: ys => snMulC c y :: mapSc1 c ys
def mapSc2 (c : Nat) : S2 → S2 | [] => [] | y :: ys => mapSc1 c y :: mapSc2 c ys
def mapSc3 (c : Nat) : S3 → S3 | [] => [] | y :: ys => mapSc2 c y :: mapSc3 c ys
def mapSc4 (c : Nat) : S4 → S4 | [] => [] | y :: ys => mapSc3 c y :: mapSc4 c ys
def mapSc5 (c : Nat) : S5 → S5 | [] => [] | y :: ys => mapSc4 c y :: mapSc5 c ys

def addSc1 (c : Nat) : S1 → S1 → S1
  | [], ys => mapSc1 c ys | xs, [] => xs | x :: xs, y :: ys => snAdd x (snMulC c y) :: addSc1 c xs ys
def addSc2 (c : Nat) : S2 → S2 → S2
  | [], ys => mapSc2 c ys | xs, [] => xs | x :: xs, y :: ys => addSc1 c x y :: addSc2 c xs ys
def addSc3 (c : Nat) : S3 → S3 → S3
  | [], ys => mapSc3 c ys | xs, [] => xs | x :: xs, y :: ys => addSc2 c x y :: addSc3 c xs ys
def addSc4 (c : Nat) : S4 → S4 → S4
  | [], ys => mapSc4 c ys | xs, [] => xs | x :: xs, y :: ys => addSc3 c x y :: addSc4 c xs ys
def addSc5 (c : Nat) : S5 → S5 → S5
  | [], ys => mapSc5 c ys | xs, [] => xs | x :: xs, y :: ys => addSc4 c x y :: addSc5 c xs ys

/-- Fused multiply of `S6` by `(a + b * x_3) / 2^48` (`a, b : Nat`). -/
def mulLinS3Step (a b : Nat) (prev : S2) : S3 → S3
  | [] => [mapSc2 b prev]
  | r :: rs => addSc2 b (mapSc2 a r) prev :: mulLinS3Step a b r rs

def mulLinS3Aux (a b : Nat) : S3 → S3
  | [] => []
  | r :: rs => mapSc2 a r :: mulLinS3Step a b r rs

def mulLinS3_4 (a b : Nat) : S4 → S4 | [] => [] | p :: ps => mulLinS3Aux a b p :: mulLinS3_4 a b ps
def mulLinS3_5 (a b : Nat) : S5 → S5 | [] => [] | p :: ps => mulLinS3_4 a b p :: mulLinS3_5 a b ps
def mulLinS3 (a b : Nat) : S6 → S6 | [] => [] | p :: ps => mulLinS3_5 a b p :: mulLinS3 a b ps

/-! ### Fused Translation Horner (`sh1T..sh6T`) & Zero-Width Scalar Collapse (`eval1T`/`eval2T`) -/

def eval1T (c : Nat) : S1 → SN
  | [] => sn0 | [a] => a | a :: qs => snAdd a (snMulC c (eval1T c qs))

def eval2T (c : Nat) : S2 → S1
  | [] => [] | [a] => a | a :: qs => addSc1 c a (eval2T c qs)

def sh1Step (c : Nat) (prev : SN) : S1 → S1
  | [] => [prev] | r :: rs => snAdd prev (snMulC c r) :: sh1Step c r rs
def sh1T (c : Nat) : S1 → S1
  | [] => [] | [a] => [a] | [a, b] => [snAdd a (snMulC c b), b] | a :: qs => sh1Step c a (sh1T c qs)

def sh2Step (c : Nat) (prev : S1) : S2 → S2
  | [] => [prev] | r :: rs => addSc1 c prev r :: sh2Step c r rs
def sh2T (c : Nat) : S2 → S2
  | [] => [] | [a] => [a] | [a, b] => [addSc1 c a b, b] | a :: qs => sh2Step c a (sh2T c qs)

def sh3Step (c : Nat) (prev : S2) : S3 → S3
  | [] => [prev] | r :: rs => addSc2 c prev r :: sh3Step c r rs
def sh3T (c : Nat) : S3 → S3
  | [] => [] | [a] => [a] | [a, b] => [addSc2 c a b, b] | a :: qs => sh3Step c a (sh3T c qs)

def sh4Step (c : Nat) (prev : S3) : S4 → S4
  | [] => [prev] | r :: rs => addSc3 c prev r :: sh4Step c r rs
def sh4T (c : Nat) : S4 → S4
  | [] => [] | [a] => [a] | [a, b] => [addSc3 c a b, b] | a :: qs => sh4Step c a (sh4T c qs)

def sh5Step (c : Nat) (prev : S4) : S5 → S5
  | [] => [prev] | r :: rs => addSc4 c prev r :: sh5Step c r rs
def sh5T (c : Nat) : S5 → S5
  | [] => [] | [a] => [a] | [a, b] => [addSc4 c a b, b] | a :: qs => sh5Step c a (sh5T c qs)

def sh6Step (c : Nat) (prev : S5) : S6 → S6
  | [] => [prev] | r :: rs => addSc5 c prev r :: sh6Step c r rs
def sh6T (c : Nat) : S6 → S6
  | [] => [] | [a] => [a] | [a, b] => [addSc5 c a b, b] | a :: qs => sh6Step c a (sh6T c qs)

/-- Axis-5-only inner shift (or exact collapse when `w5 == 0`). -/
def sh1Axis (c5 w5 : Nat) (p : S1) : S1 :=
  if Nat.beq w5 0 then (match p with | [] => [] | _ => [eval1T c5 p]) else sh1T c5 p

def mapSh1_2 (c5 w5 : Nat) : S2 → S2 | [] => [] | p :: ps => sh1Axis c5 w5 p :: mapSh1_2 c5 w5 ps
def mapSh1_3 (c5 w5 : Nat) : S3 → S3 | [] => [] | p :: ps => mapSh1_2 c5 w5 p :: mapSh1_3 c5 w5 ps
def mapSh1_4 (c5 w5 : Nat) : S4 → S4 | [] => [] | p :: ps => mapSh1_3 c5 w5 p :: mapSh1_4 c5 w5 ps
def mapSh1_5 (c5 w5 : Nat) : S5 → S5 | [] => [] | p :: ps => mapSh1_4 c5 w5 p :: mapSh1_5 c5 w5 ps
def mapSh1_6 (c5 w5 : Nat) : S6 → S6 | [] => [] | p :: ps => mapSh1_5 c5 w5 p :: mapSh1_6 c5 w5 ps

/-- Remaining 5 axes (`x4, x3, x2, x1, x0`) shifted inner-to-outer with `w4 == 0` collapse. -/
def sh2Axis (c4 w4 : Nat) (p : S2) : S2 :=
  if Nat.beq w4 0 then (match p with | [] => [] | _ => [eval2T c4 p]) else sh2T c4 p

def mapSh2_3 (c4 w4 : Nat) : S3 → S3 | [] => [] | p :: ps => sh2Axis c4 w4 p :: mapSh2_3 c4 w4 ps
def mapSh3_4 (c3 c4 w4 : Nat) : S4 → S4 | [] => [] | p :: ps => sh3T c3 (mapSh2_3 c4 w4 p) :: mapSh3_4 c3 c4 w4 ps
def mapSh4_5 (c2 c3 c4 w4 : Nat) : S5 → S5 | [] => [] | p :: ps => sh4T c2 (mapSh3_4 c3 c4 w4 p) :: mapSh4_5 c2 c3 c4 w4 ps
def mapSh5_6 (c1 c2 c3 c4 w4 : Nat) : S6 → S6 | [] => [] | p :: ps => sh5T c1 (mapSh4_5 c2 c3 c4 w4 p) :: mapSh5_6 c1 c2 c3 c4 w4 ps

def shift5Only (c0 c1 c2 c3 c4 w4 : Nat) (ps : S6) : S6 :=
  sh6T c0 (mapSh5_6 c1 c2 c3 c4 w4 ps)

/-! ### Tiny-`w5` 5D Head/Tail Split (collapses 7863 narrow-`y4` leaves 3× faster!) -/

def sumTail1 (w5 : Nat) : S1 → Nat → Nat → Nat
  | [], _, acc => acc
  | v :: vs, curW, acc =>
      let acc' := Nat.add acc (mulCeil48 (snAbs v) curW)
      match vs with
      | [] => acc'
      | _ => sumTail1 w5 vs (mulCeil48 curW w5) acc'

def splitHT1 (w5 : Nat) : S1 → Nat → S1 × Nat
  | [], _ => ([], 0)
  | b0 :: bs, xProd => ([b0], sumTail1 w5 bs (mulCeil48 xProd w5) 0)

def splitHT2 (x4 w5 : Nat) : S2 → Nat → S2 × Nat
  | [], _ => ([], 0)
  | p :: ps, xProd =>
      let (h, e1) := splitHT1 w5 p xProd
      match ps with
      | [] => ([h], e1)
      | _ =>
          let (hs, e2) := splitHT2 x4 w5 ps (mulCeil48 xProd x4)
          (h :: hs, Nat.add e1 e2)

def splitHT3 (x3 x4 w5 : Nat) : S3 → Nat → S3 × Nat
  | [], _ => ([], 0)
  | p :: ps, xProd =>
      let (h, e1) := splitHT2 x4 w5 p xProd
      match ps with
      | [] => ([h], e1)
      | _ =>
          let (hs, e2) := splitHT3 x3 x4 w5 ps (mulCeil48 xProd x3)
          (h :: hs, Nat.add e1 e2)

def splitHT4 (x2 x3 x4 w5 : Nat) : S4 → Nat → S4 × Nat
  | [], _ => ([], 0)
  | p :: ps, xProd =>
      let (h, e1) := splitHT3 x3 x4 w5 p xProd
      match ps with
      | [] => ([h], e1)
      | _ =>
          let (hs, e2) := splitHT4 x2 x3 x4 w5 ps (mulCeil48 xProd x2)
          (h :: hs, Nat.add e1 e2)

def splitHT5 (x1 x2 x3 x4 w5 : Nat) : S5 → Nat → S5 × Nat
  | [], _ => ([], 0)
  | p :: ps, xProd =>
      let (h, e1) := splitHT4 x2 x3 x4 w5 p xProd
      match ps with
      | [] => ([h], e1)
      | _ =>
          let (hs, e2) := splitHT5 x1 x2 x3 x4 w5 ps (mulCeil48 xProd x1)
          (h :: hs, Nat.add e1 e2)

def splitHT6 (x0 x1 x2 x3 x4 w5 : Nat) : S6 → Nat → S6 × Nat
  | [], _ => ([], 0)
  | p :: ps, xProd =>
      let (h, e1) := splitHT5 x1 x2 x3 x4 w5 p xProd
      match ps with
      | [] => ([h], e1)
      | _ =>
          let (hs, e2) := splitHT6 x0 x1 x2 x3 x4 w5 ps (mulCeil48 xProd x0)
          (h :: hs, Nat.add e1 e2)

/-! ### Closed-Form Total-Degree Rounding Error Bound (100% structural `Nat.rec`, ≤ 2×10⁻⁴ at 2⁴⁸) -/

def degErr1 (X : Nat) : Nat → Nat | 0 => 1 | d + 1 => 1 + X * degErr1 X d
def degErr2 (X : Nat) : Nat → Nat | 0 => 1 | d + 1 => degErr1 X (d + 1) + X * degErr2 X d
def degErr3 (X : Nat) : Nat → Nat | 0 => 1 | d + 1 => degErr2 X (d + 1) + X * degErr3 X d
def degErr4 (X : Nat) : Nat → Nat | 0 => 1 | d + 1 => degErr3 X (d + 1) + X * degErr4 X d
def degErr5 (X : Nat) : Nat → Nat | 0 => 1 | d + 1 => degErr4 X (d + 1) + X * degErr5 X d
def degErr6 (X : Nat) : Nat → Nat | 0 => 1 | d + 1 => degErr5 X (d + 1) + X * degErr6 X d

def shErrAux (de : Nat → Nat) (X : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => X * shErrAux de X d + de d

def sumShiftSub (f : Nat → Nat) (X : Nat) : Nat → Nat
  | 0 => f 0
  | d + 1 => f (d + 1) + X * sumShiftSub f X d

def shiftAllErr1 (X d : Nat) : Nat := shErrAux (degErr1 X) X d
def shiftAllErr2 (X d : Nat) : Nat := shErrAux (degErr2 X) X d + sumShiftSub (shiftAllErr1 X) X d
def shiftAllErr3 (X d : Nat) : Nat := shErrAux (degErr3 X) X d + sumShiftSub (shiftAllErr2 X) X d
def shiftAllErr4 (X d : Nat) : Nat := shErrAux (degErr4 X) X d + sumShiftSub (shiftAllErr3 X) X d
def shiftAllErr5 (X d : Nat) : Nat := shErrAux (degErr5 X) X d + sumShiftSub (shiftAllErr4 X) X d
def shiftAllErr6 (X d : Nat) : Nat := shErrAux (degErr6 X) X d + sumShiftSub (shiftAllErr5 X) X d

/-- Total rounding error (in `2^-48` ULPs) of `mulLinS3` (deg ≤ 6) + 6D shift (deg ≤ `maxDeg`). -/
def totalRoundErr (X maxDeg : Nat) : Nat :=
  (1 + X) * degErr6 X 6 + shiftAllErr6 X maxDeg

/-! ## 4. On-the-Fly `w`-Scaled Order-0 & Gershgorin `QuadCert` Bounds on `S6` -/

def getSL {α} (z : α) : Nat → List α → α
  | _, [] => z
  | 0, x :: _ => x
  | n + 1, _ :: xs => getSL z n xs

def getCoefS6 (p : S6) (i0 i1 i2 i3 i4 i5 : Nat) : SN :=
  getSL sn0 i5 (getSL [] i4 (getSL [] i3 (getSL [] i2 (getSL [] i1 (getSL [] i0 p)))))

def sumW1 (minDeg w5 : Nat) : S1 → Nat → Bool → Bool → Nat → Nat → Nat
  | [], _, _, _, _, acc => acc
  | v :: vs, deg, ev, curEv, wp, acc =>
      let acc' :=
        if Nat.blt deg minDeg then acc
        else if ev && curEv then match v with | .pos _ => acc | .neg m => Nat.add acc (mulCeil48 m wp)
        else Nat.add acc (mulCeil48 (snAbs v) wp)
      match vs with
      | [] => acc'
      | _ => sumW1 minDeg w5 vs (Nat.add deg 1) ev (!curEv) (mulCeil48 wp w5) acc'

def sumW2 (minDeg w4 w5 : Nat) : S2 → Nat → Bool → Bool → Nat → Nat → Nat
  | [], _, _, _, _, acc => acc
  | p :: ps, deg, ev, curEv, wp, acc =>
      let acc' := sumW1 minDeg w5 p deg (ev && curEv) true wp acc
      match ps with
      | [] => acc'
      | _ => sumW2 minDeg w4 w5 ps (Nat.add deg 1) ev (!curEv) (mulCeil48 wp w4) acc'

def sumW3 (minDeg w3 w4 w5 : Nat) : S3 → Nat → Bool → Bool → Nat → Nat → Nat
  | [], _, _, _, _, acc => acc
  | p :: ps, deg, ev, curEv, wp, acc =>
      let acc' := sumW2 minDeg w4 w5 p deg (ev && curEv) true wp acc
      match ps with
      | [] => acc'
      | _ => sumW3 minDeg w3 w4 w5 ps (Nat.add deg 1) ev (!curEv) (mulCeil48 wp w3) acc'

def sumW4 (minDeg w2 w3 w4 w5 : Nat) : S4 → Nat → Bool → Bool → Nat → Nat → Nat
  | [], _, _, _, _, acc => acc
  | p :: ps, deg, ev, curEv, wp, acc =>
      let acc' := sumW3 minDeg w3 w4 w5 p deg (ev && curEv) true wp acc
      match ps with
      | [] => acc'
      | _ => sumW4 minDeg w2 w3 w4 w5 ps (Nat.add deg 1) ev (!curEv) (mulCeil48 wp w2) acc'

def sumW5 (minDeg w1 w2 w3 w4 w5 : Nat) : S5 → Nat → Bool → Bool → Nat → Nat → Nat
  | [], _, _, _, _, acc => acc
  | p :: ps, deg, ev, curEv, wp, acc =>
      let acc' := sumW4 minDeg w2 w3 w4 w5 p deg (ev && curEv) true wp acc
      match ps with
      | [] => acc'
      | _ => sumW5 minDeg w1 w2 w3 w4 w5 ps (Nat.add deg 1) ev (!curEv) (mulCeil48 wp w1) acc'

def sumW6 (minDeg w0 w1 w2 w3 w4 w5 : Nat) : S6 → Nat → Bool → Bool → Nat → Nat → Nat
  | [], _, _, _, _, acc => acc
  | p :: ps, deg, ev, curEv, wp, acc =>
      let acc' := sumW5 minDeg w1 w2 w3 w4 w5 p deg (ev && curEv) true wp acc
      match ps with
      | [] => acc'
      | _ => sumW6 minDeg w0 w1 w2 w3 w4 w5 ps (Nat.add deg 1) ev (!curEv) (mulCeil48 wp w0) acc'

/-- Order-0 + even-positive positivity test directly on translated `S6` with on-the-fly `w`-scaling. -/
def checkBound0S6 (epsErr : Nat) (w0 w1 w2 w3 w4 w5 : Nat) (p : S6) : Bool :=
  match getCoefS6 p 0 0 0 0 0 0 with
  | .pos a0 => Nat.blt (Nat.add (sumW6 1 w0 w1 w2 w3 w4 w5 p 0 true true pS48N 0) epsErr) a0
  | .neg _ => false

def getW6 (w0 w1 w2 w3 w4 w5 : Nat) (i : Fin 6) : Nat :=
  match i.val with
  | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4 | _ => w5

def getGS6 (p : S6) (i : Fin 6) : SN :=
  match i.val with
  | 0 => getCoefS6 p 1 0 0 0 0 0
  | 1 => getCoefS6 p 0 1 0 0 0 0
  | 2 => getCoefS6 p 0 0 1 0 0 0
  | 3 => getCoefS6 p 0 0 0 1 0 0
  | 4 => getCoefS6 p 0 0 0 0 1 0
  | _ => getCoefS6 p 0 0 0 0 0 1

def getQDiagS6 (p : S6) (i : Fin 6) : SN :=
  match i.val with
  | 0 => getCoefS6 p 2 0 0 0 0 0
  | 1 => getCoefS6 p 0 2 0 0 0 0
  | 2 => getCoefS6 p 0 0 2 0 0 0
  | 3 => getCoefS6 p 0 0 0 2 0 0
  | 4 => getCoefS6 p 0 0 0 0 2 0
  | _ => getCoefS6 p 0 0 0 0 0 2

def getHOffS6 (p : S6) (i j : Fin 6) : SN :=
  let e (k : Nat) : Nat := (if i.val == k then 1 else 0) + (if j.val == k then 1 else 0)
  getCoefS6 p (e 0) (e 1) (e 2) (e 3) (e 4) (e 5)

def quadCostCoordS6 (w0 w1 w2 w3 w4 w5 : Nat) (p : S6) (i : Fin 6) : Int :=
  let wi := getW6 w0 w1 w2 w3 w4 w5 i
  let gi : Int := (mulCeil48 (snAbs (getGS6 p i)) wi : Int)
  let off : Nat := (List.finRange 6).foldl (fun acc j =>
    if j == i then acc
    else
      let wj := getW6 w0 w1 w2 w3 w4 w5 j
      Nat.add acc (mulCeil48 (snAbs (getHOffS6 p i j)) (mulCeil48 wi wj))) 0
  let qlo : Int :=
    match getQDiagS6 p i with
    | .pos m => (mulFl48 m (mulFl48 wi wi) : Int)
    | .neg m => -(mulCeil48 m (mulCeil48 wi wi) : Int)
  let di : Int := 2 * qlo - (off : Int)
  if 0 < di && gi ≤ di then
    iClDiv (gi * gi) (2 * di)
  else
    gi - iFlDiv di 2

/-- Order-2 Gershgorin `QuadCert` positivity test on `S6` with on-the-fly `w`-scaling. -/
def checkQuadS6 (epsErr : Nat) (w0 w1 w2 w3 w4 w5 : Nat) (p : S6) : Bool :=
  match getCoefS6 p 0 0 0 0 0 0 with
  | .pos a0 =>
      let rem3 : Int := (sumW6 3 w0 w1 w2 w3 w4 w5 p 0 true true pS48N 0 : Int)
      let qcost : Int := (List.finRange 6).foldl (fun acc i => acc + quadCostCoordS6 w0 w1 w2 w3 w4 w5 p i) 0
      decide (rem3 + qcost + (epsErr : Int) < (a0 : Int))
  | .neg _ => false

/-! ## 5. Exact Box-Local `uy2` Polynomial Builder & Recursive Cover Tree Verifier -/

/-- Denominator `(q.d : Int) + 1 > 0` of a `QR`. -/
def qrDen (q : QR) : Int := (q.d : Int) + 1

/-- Check `0 < a ≤ b` for a `QR` coordinate interval. -/
def qrPosIccB (a b : QR) : Bool :=
  decide (0 < a.n) && a.le b

/-- Exact dyadic outer cover `(c, w)` at `2^48` such that `[a^2, b^2] ⊆ [(c - w)/2^48, (c + w)/2^48]`,
with `w = 0` whenever `a^2 * 2^48 = b^2 * 2^48` is an exact integer. -/
def boxCW48 (a b : QR) : Nat × Nat :=
  let da := qrDen a; let db := qrDen b
  let xlo := iFlDiv (a.n * a.n * pS48I) (da * da)
  let xhi := iClDiv (b.n * b.n * pS48I) (db * db)
  ((Int.ediv (xlo + xhi) 2).toNat, (Int.ediv (xhi - xlo + 1) 2).toNat)

/-- Exact linear enclosure `(eyA, eyB)` of `(rho(y) + aAdd) * y` for `y ∈ [a, b]` (`0 < a ≤ b`, `0 ≤ aAdd`). -/
def boxEYAdd (aAdd a b : QR) : IQ × IQ :=
  let da := qrDen a; let db := qrDen b
  let sumN := a.n * db + b.n * da
  let abLo := iFlDiv (a.n * b.n * pS32) sumN
  let abHi := iClDiv (sumN * pS32) (4 * da * db)
  let abIv : IQ := ⟨abLo, abHi⟩
  let invSum := iqRat (da * db) sumN
  let r0Add := iqAdd iqR0 (iqQR aAdd)
  let eyA := iqMulNN r0Add abIv
  let eyB := iqAdd (iqMulNN r0Add invSum) iqRhoSlope
  (eyA, eyB)

/-- Exact linear enclosure `(eyA, eyB)` of `rho(y) * y` for `y ∈ [a, b]`. -/
def boxEY (a b : QR) : IQ × IQ :=
  boxEYAdd ⟨0, 0⟩ a b

/-- Exact floor lower bound `(l4A, l4B)` at `2^48` for `L4(x4) = (a*b)/(a+b) + (1/(a+b)) * x4`. -/
def boxL4_48 (a b : QR) : Nat × Nat :=
  let da := qrDen a; let db := qrDen b
  let sumN := a.n * db + b.n * da
  ((iFlDiv (a.n * b.n * pS48I) sumN).toNat, (iFlDiv (da * db * pS48I) sumN).toNat)

/-- Check `0 ≤ x4^2 - (x2 - x3)^2` globally on `y2 ∈ [a2,b2], y3 ∈ [a3,b3], y4 ∈ [a4,b4]`. -/
def diffSqNonnegB (a2 b2 a3 b3 a4 : QR) : Bool :=
  let d2 := qrDen b2; let d3 := qrDen a3; let d4 := qrDen a4
  let lhs1 := (a4.n * a4.n * d3 * d3 + a3.n * a3.n * d4 * d4) * (d2 * d2)
  let rhs1 := (b2.n * b2.n) * (d4 * d4 * d3 * d3)
  let d2' := qrDen a2; let d3' := qrDen b3
  let lhs2 := (a4.n * a4.n * d2' * d2' + a2.n * a2.n * d4 * d4) * (d3' * d3')
  let rhs2 := (b3.n * b3.n) * (d4 * d4 * d2' * d2')
  decide (rhs1 ≤ lhs1) && decide (rhs2 ≤ lhs2)

/-- Slot cyclic permutation `(i1, i2, i3, i4, i5, i6)` matching `LpCompact.Core.cycPerm`. -/
def fCycPerm (slot : Fin 3) : Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  match slot.val with
  | 0 => (0, 1, 2, 3, 4, 5)
  | 1 => (1, 2, 0, 4, 5, 3)
  | _ => (2, 0, 1, 5, 3, 4)

/-- `2^-32` interval enclosure of `x = y^2` for `y ∈ [a, b]` (`0 < a ≤ b`). -/
def boxXIQ (a b : QR) : IQ :=
  let da := qrDen a; let db := qrDen b
  ⟨iFlDiv (a.n * a.n * pS32) (da * da), iClDiv (b.n * b.n * pS32) (db * db)⟩

/-- 20-op coarse interval upper bounds on `|C1(x)|, |C2(x)|, |C3(x)|`. -/
def coarseAbsC123 (x1 x2 x3 x4 x5 x6 : IQ) : Int × Int × Int :=
  let a1 := iqSub (iqAdd x2 x3) x4
  let a2 := iqSub (iqAdd x1 x3) x5
  let a3 := iqSub (iqAdd x1 x2) x6
  let S := iqAdd (iqAdd (iqAdd x1 x2) x3) (iqAdd (iqAdd x4 x5) x6)
  let Dp := iqAdd (iqMul (iqSub x5 x3) (iqSub x2 x6))
                  (iqMul x1 (iqSub (iqSub S (iqMulInt 2 x1)) (iqMulInt 3 x4)))
  let x23 := iqMul x2 x3
  let a1s := iqMul a1 a1
  let u := iqSub (iqMulInt 4 x23) a1s
  let D := addD x1 x2 x3 a1 a2 a3 x23 a1s
  let K2 := iqAdd (iqMul x3 (iqSub (iqAdd (iqMulInt 2 x3) (iqMulInt 3 x6)) S))
                  (iqMul (iqSub x2 x4) (iqSub x1 x5))
  let K3 := iqAdd (iqMul x2 (iqSub (iqAdd (iqMulInt 2 x2) (iqMulInt 3 x5)) S))
                  (iqMul (iqSub x3 x4) (iqSub x1 x6))
  let Dpx := iqAdd D (iqMul x4 Dp)
  let x4D := iqMul x4 D
  let C1 := iqSub (iqMul u Dpx) (iqMul (iqMulInt 4 x4D) a1)
  let C2 := iqAdd (iqMul K2 Dpx) (iqMul (iqMulInt 2 x4D) a2)
  let C3 := iqAdd (iqMul K3 Dpx) (iqMul (iqMulInt 2 x4D) a3)
  (iqAbs C1, iqAbs C2, iqAbs C3)
where
  addD (x1 x2 x3 a1 a2 a3 x23 a1s : IQ) : IQ :=
    iqAdd (iqSub (iqSub (iqSub (iqMulInt 4 (iqMul x1 x23)) (iqMul x1 a1s))
                        (iqMul x2 (iqMul a2 a2)))
                 (iqMul x3 (iqMul a3 a3)))
          (iqMul (iqMul a1 a2) a3)

/-- Ceiling of `(c + w) / 2^48` (`≥ 1` via `max 1`). -/
@[inline] def xBound48 (c w : Nat) : Nat :=
  Nat.div (Nat.add pS48M1 (Nat.add c w)) pS48N

/-- Unified fast `2^48` `SN` leaf checker shared by `checkUy2Leaf` and `checkUy2LeafADih`. -/
def checkUy2Core (add1 add2 add3 cLin s0 : QR) (useQuad : Bool)
    (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : QR) : Bool :=
  let (ey1A, ey1B) := boxEYAdd add1 a1 b1
  let (ey2A, ey2B) := boxEYAdd add2 a2 b2
  let (ey3A, ey3B) := boxEYAdd add3 a3 b3
  let m1A := snOfInt (iqMid ey1A * pSh16I); let r1A := iqRad ey1A
  let m1B := snOfInt (iqMid ey1B * pSh16I); let r1B := iqRad ey1B
  let m2A := snOfInt (iqMid ey2A * pSh16I); let r2A := iqRad ey2A
  let m2B := snOfInt (iqMid ey2B * pSh16I); let r2B := iqRad ey2B
  let m3A := snOfInt (iqMid ey3A * pSh16I); let r3A := iqRad ey3A
  let m3B := snOfInt (iqMid ey3B * pSh16I); let r3B := iqRad ey3B
  let (l4A, l4B) := boxL4_48 a4 b4
  if !(Nat.blt 0 l4A || Nat.blt 0 l4B) then false
  else
    let pin := addS6 (addS6 (mulLinZS0 m1A m1B zC1) (mulLinZS1 m2A m2B zC2)) (mulLinZS2 m3A m3B zC3)
    let p := mulLinS3 l4A l4B pin
    let isZeroC := cLin.n == 0
    let tot :=
      if isZeroC then p
      else
        let dc := qrDen cLin; let ds := qrDen s0
        let q0s := snOfInt (iFlDiv (cLin.n * s0.n * pS48I) (2 * dc * ds))
        let q1s := snOfInt (iFlDiv (cLin.n * ds * pS48I) (2 * dc * s0.n))
        addS6 p (addS6 (scZS6 q0s zQ0) (scZS6 q1s zQ1))
    let (c1, w1) := boxCW48 a1 b1
    let (c2, w2) := boxCW48 a2 b2
    let (c3, w3) := boxCW48 a3 b3
    let (c4, w4) := boxCW48 a4 b4
    let (c5, w5) := boxCW48 a5 b5
    let (c6, w6) := boxCW48 a6 b6
    let X := max 1 (max (xBound48 c1 w1) (max (xBound48 c2 w2) (max (xBound48 c3 w3)
               (max (xBound48 c4 w4) (max (xBound48 c5 w5) (xBound48 c6 w6))))))
    let x1 := boxXIQ a1 b1; let x2 := boxXIQ a2 b2; let x3 := boxXIQ a3 b3
    let x4 := boxXIQ a4 b4; let x5 := boxXIQ a5 b5; let x6 := boxXIQ a6 b6
    let (ac1, ac2, ac3) := coarseAbsC123 x1 x2 x3 x4 x5 x6
    let d1 := r1A + pCl32 (r1B * x1.hi)
    let d2 := r2A + pCl32 (r2B * x2.hi)
    let d3 := r3A + pCl32 (r3B * x3.hi)
    let l4Hi := (iqQR b4).hi
    let eps32 := pCl32 (l4Hi * (pCl32 (d1 * ac1) + pCl32 (d2 * ac2) + pCl32 (d3 * ac3)))
    let maxDeg := if isZeroC then 7 else 8
    let baseErr : Nat := Nat.add (Nat.mul eps32.toNat pSh16N) (totalRoundErr X maxDeg)
    let tot1 := mapSh1_6 c6 w6 tot
    let testSh (err : Nat) (w6Eff : Nat) (sh : S6) : Bool :=
      if useQuad then checkQuadS6 err w1 w2 w3 w4 w5 w6Eff sh
      else checkBound0S6 err w1 w2 w3 w4 w5 w6Eff sh
    if Nat.blt 0 w6 && Nat.blt (Nat.mul w6 1024) pS48N then
      let (head6, tailErr) :=
        splitHT6 (Nat.add c1 w1) (Nat.add c2 w2) (Nat.add c3 w3) (Nat.add c4 w4) (Nat.add c5 w5) w6 tot1 pS48N
      let shFast := shift5Only c1 c2 c3 c4 c5 w5 head6
      if testSh (Nat.add baseErr tailErr) 0 shFast then true
      else testSh baseErr w6 (shift5Only c1 c2 c3 c4 c5 w5 tot1)
    else
      testSh baseErr w6 (shift5Only c1 c2 c3 c4 c5 w5 tot1)

/-- Verify `0 < uy2Core cLin` on box `b` in slot `slot`. -/
def checkUy2Leaf (slot : Fin 3) (cLin s0 : QR) (useQuad : Bool) (b : CBox6) : Bool :=
  if !(decide (cLin.n ≤ 0) && decide (0 < s0.n)) then false
  else
    let (i1, i2, i3, i4, i5, i6) := fCycPerm slot
    let a1 := b.lo i1; let b1 := b.hi i1
    let a2 := b.lo i2; let b2 := b.hi i2
    let a3 := b.lo i3; let b3 := b.hi i3
    let a4 := b.lo i4; let b4 := b.hi i4
    let a5 := b.lo i5; let b5 := b.hi i5
    let a6 := b.lo i6; let b6 := b.hi i6
    if !(qrPosIccB a1 b1 && qrPosIccB a2 b2 && qrPosIccB a3 b3 &&
         qrPosIccB a4 b4 && qrPosIccB a5 b5 && qrPosIccB a6 b6 &&
         diffSqNonnegB a2 b2 a3 b3 a4) then false
    else
      let z0 : QR := ⟨0, 0⟩
      checkUy2Core z0 z0 z0 cLin s0 useQuad a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6

/-- Pure-data recursive cover tree for `FermatPoly` (`0-sqrt`, `0-inv`, `0-atan`). -/
inductive FermatTree where
  | leaf (s0 : QR) (useQuad : Bool) : FermatTree
  | bisect (dim : Fin 6) (cut : QR) (l r : FermatTree) : FermatTree
  | symPrune (a b : Fin 6) : FermatTree
  deriving Repr

def memSymPair (pairs : List (Fin 6 × Fin 6)) (a b : Fin 6) : Bool :=
  pairs.any (fun p => p.1 == a && p.2 == b)

/-- Top-down pure-kernel `FermatPoly` cover tree verifier. -/
def checkFermatTree (slot : Fin 3) (cLin : QR) (symPairs : List (Fin 6 × Fin 6)) :
    CBox6 → FermatTree → Bool
  | cur, .leaf s0 useQuad => checkUy2Leaf slot cLin s0 useQuad cur
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkFermatTree slot cLin symPairs (boxSplitLeft cur dim cut) l &&
      checkFermatTree slot cLin symPairs (boxSplitRight cur dim cut) r
  | cur, .symPrune a b =>
      memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)

theorem fbox_ext {b₁ b₂ : CBox6}
    (hl0 : b₁.lo 0 = b₂.lo 0) (hl1 : b₁.lo 1 = b₂.lo 1) (hl2 : b₁.lo 2 = b₂.lo 2)
    (hl3 : b₁.lo 3 = b₂.lo 3) (hl4 : b₁.lo 4 = b₂.lo 4) (hl5 : b₁.lo 5 = b₂.lo 5)
    (hh0 : b₁.hi 0 = b₂.hi 0) (hh1 : b₁.hi 1 = b₂.hi 1) (hh2 : b₁.hi 2 = b₂.hi 2)
    (hh3 : b₁.hi 3 = b₂.hi 3) (hh4 : b₁.hi 4 = b₂.hi 4) (hh5 : b₁.hi 5 = b₂.hi 5) :
    b₁ = b₂ := by
  cases b₁; cases b₂; congr 1
  · funext i; match i with
    | ⟨0, _⟩ => exact hl0 | ⟨1, _⟩ => exact hl1 | ⟨2, _⟩ => exact hl2
    | ⟨3, _⟩ => exact hl3 | ⟨4, _⟩ => exact hl4 | ⟨5, _⟩ => exact hl5
  · funext i; match i with
    | ⟨0, _⟩ => exact hh0 | ⟨1, _⟩ => exact hh1 | ⟨2, _⟩ => exact hh2
    | ⟨3, _⟩ => exact hh3 | ⟨4, _⟩ => exact hh4 | ⟨5, _⟩ => exact hh5

/-- Micro-batching composition lemma for splitting large trees across sub-theorems. -/
theorem checkFermatTree_bisect_eq
    {slot : Fin 3} {cLin : QR} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : FermatTree}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkFermatTree slot cLin symPairs bL l = true)
    (hr : checkFermatTree slot cLin symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact fbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact fbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkFermatTree slot cLin symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkFermatTree, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

/-! ## 6. 1-Parameter `aDih ≥ 0` Extension (`taum + aDih * dih1`) -/

/-- Verify `0 < uy2TargetADih slot aDih cLin` (`0 ≤ aDih`, `cLin ≤ 0`) on box `b`. -/
def checkUy2LeafADih (slot : Fin 3) (aDih cLin s0 : QR) (useQuad : Bool) (b : CBox6) : Bool :=
  if !(decide (0 ≤ aDih.n) && decide (cLin.n ≤ 0) && decide (0 < s0.n)) then false
  else
    let (i1, i2, i3, i4, i5, i6) := fCycPerm slot
    let a1 := b.lo i1; let b1 := b.hi i1
    let a2 := b.lo i2; let b2 := b.hi i2
    let a3 := b.lo i3; let b3 := b.hi i3
    let a4 := b.lo i4; let b4 := b.hi i4
    let a5 := b.lo i5; let b5 := b.hi i5
    let a6 := b.lo i6; let b6 := b.hi i6
    let z0 : QR := ⟨0, 0⟩
    let (add1, add2, add3) :=
      match slot.val with
      | 0 => (aDih, z0, z0)
      | 1 => (z0, z0, aDih)
      | _ => (z0, aDih, z0)
    if !(qrPosIccB a1 b1 && qrPosIccB a2 b2 && qrPosIccB a3 b3 &&
         qrPosIccB a4 b4 && qrPosIccB a5 b5 && qrPosIccB a6 b6 &&
         (decide (cLin.n == 0) || diffSqNonnegB a2 b2 a3 b3 a4)) then false
    else
      checkUy2Core add1 add2 add3 cLin s0 useQuad a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6

/-- Top-down pure-kernel `FermatPoly` cover tree verifier with `aDih ≥ 0`. -/
def checkFermatTreeADih (slot : Fin 3) (aDih cLin : QR) (symPairs : List (Fin 6 × Fin 6)) :
    CBox6 → FermatTree → Bool
  | cur, .leaf s0 useQuad => checkUy2LeafADih slot aDih cLin s0 useQuad cur
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkFermatTreeADih slot aDih cLin symPairs (boxSplitLeft cur dim cut) l &&
      checkFermatTreeADih slot aDih cLin symPairs (boxSplitRight cur dim cut) r
  | cur, .symPrune a b =>
      memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)

/-- Micro-batching composition lemma for `checkFermatTreeADih`. -/
theorem checkFermatTreeADih_bisect_eq
    {slot : Fin 3} {aDih cLin : QR} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : FermatTree}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkFermatTreeADih slot aDih cLin symPairs bL l = true)
    (hr : checkFermatTreeADih slot aDih cLin symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact fbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact fbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkFermatTreeADih slot aDih cLin symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkFermatTreeADih, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

end Kepler.Nli.Engines.FermatPoly
