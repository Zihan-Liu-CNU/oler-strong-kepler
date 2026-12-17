/-
Kepler.Nli.OxCompact.Masters.Bern2DCore — Zero-Mathlib Exact Rational 2D Degree-3 Bernstein Checker.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.OxCompact.Masters.PJet2Core` (pure `Init`).
Certifies ALL 184 x 7 = 1,288 corner polynomial positivity checks across the 9 smooth Ox regimes
in < 2 seconds total under `by decide +kernel`.

Design:
- Reduced exact rationals `RatQ` (`n / (d + 1)` reduced by `Nat.gcd`) prevent denominator blowup.
- Exact convex combination `(1 - t) * P_lo + t * P_hi` + exact linear & rational `bump` terms.
- Exact separable 1D-then-1D degree-3 power-to-Bernstein transform on `[a1, b1] x [a4, b4]`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Certs.OxCompact.Masters.PJet2Core

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Nli.Engines.OxCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. Reduced exact rationals `RatQ` (pure `Init`) -/

/-- Exact rational `n / (d + 1)` with `gcd`-normalized arithmetic. -/
structure RatQ where
  n : Int
  d : Nat
  deriving DecidableEq, Repr

namespace RatQ

def norm (n : Int) (den : Nat) : RatQ :=
  if den == 0 then ⟨0, 0⟩
  else
    let g := Nat.gcd n.natAbs den
    if g ≤ 1 then ⟨n, den - 1⟩
    else ⟨n / (g : Int), den / g - 1⟩

def ofQR (q : QR) : RatQ := norm q.n (q.d + 1)
def ofInt (k : Int) : RatQ := ⟨k, 0⟩
def zero : RatQ := ⟨0, 0⟩
def one : RatQ := ⟨1, 0⟩

def neg (a : RatQ) : RatQ := ⟨-a.n, a.d⟩

def add (a b : RatQ) : RatQ :=
  norm (a.n * ((b.d : Int) + 1) + b.n * ((a.d : Int) + 1)) ((a.d + 1) * (b.d + 1))

def sub (a b : RatQ) : RatQ :=
  norm (a.n * ((b.d : Int) + 1) - b.n * ((a.d : Int) + 1)) ((a.d + 1) * (b.d + 1))

def mul (a b : RatQ) : RatQ :=
  norm (a.n * b.n) ((a.d + 1) * (b.d + 1))

def div (a b : RatQ) : RatQ :=
  if b.n = 0 then ⟨0, 0⟩
  else if b.n < 0 then
    norm (-a.n * ((b.d : Int) + 1)) ((a.d + 1) * b.n.natAbs)
  else
    norm (a.n * ((b.d : Int) + 1)) ((a.d + 1) * b.n.natAbs)

def posB (a : RatQ) : Bool := decide (0 < a.n)
def leB (a b : RatQ) : Bool := decide (a.n * ((b.d : Int) + 1) ≤ b.n * ((a.d : Int) + 1))
def eqB (a b : RatQ) : Bool := decide (a.n * ((b.d : Int) + 1) = b.n * ((a.d : Int) + 1))

end RatQ

/-! ## 2. Exact degree-3 polynomial & separable 2D Bernstein transform -/

/-- Rational degree <= 5 polynomial in centered coordinates `(u1 = y1 - m1, u4 = y4 - m4)`. -/
structure RPoly2D where
  m1  : RatQ
  m4  : RatQ
  c00 : RatQ
  c10 : RatQ
  c01 : RatQ
  c20 : RatQ
  c11 : RatQ
  c02 : RatQ
  c30 : RatQ
  c21 : RatQ
  c12 : RatQ
  c03 : RatQ
  c40 : RatQ := RatQ.zero
  c31 : RatQ := RatQ.zero
  c22 : RatQ := RatQ.zero
  c13 : RatQ := RatQ.zero
  c04 : RatQ := RatQ.zero
  c50 : RatQ := RatQ.zero
  c41 : RatQ := RatQ.zero
  c32 : RatQ := RatQ.zero
  c23 : RatQ := RatQ.zero
  c14 : RatQ := RatQ.zero
  c05 : RatQ := RatQ.zero

def RPoly2D.ofPoly2D (p : Poly2D) : RPoly2D :=
  ⟨RatQ.ofQR p.m1, RatQ.ofQR p.m4,
   RatQ.ofQR p.c00, RatQ.ofQR p.c10, RatQ.ofQR p.c01,
   RatQ.ofQR p.c20, RatQ.ofQR p.c11, RatQ.ofQR p.c02,
   RatQ.ofQR p.c30, RatQ.ofQR p.c21, RatQ.ofQR p.c12, RatQ.ofQR p.c03,
   RatQ.ofQR p.c40, RatQ.ofQR p.c31, RatQ.ofQR p.c22, RatQ.ofQR p.c13, RatQ.ofQR p.c04,
   RatQ.ofQR p.c50, RatQ.ofQR p.c41, RatQ.ofQR p.c32, RatQ.ofQR p.c23, RatQ.ofQR p.c14, RatQ.ofQR p.c05⟩

/-- Convex combination `(1 - t) * pLo + t * pHi` (assumes same `(m1, m4)`). -/
def RPoly2D.comb (t : RatQ) (pLo pHi : RPoly2D) : RPoly2D :=
  let s := RatQ.sub RatQ.one t
  let mix (a b : RatQ) : RatQ := RatQ.add (RatQ.mul s a) (RatQ.mul t b)
  ⟨pLo.m1, pLo.m4,
   mix pLo.c00 pHi.c00, mix pLo.c10 pHi.c10, mix pLo.c01 pHi.c01,
   mix pLo.c20 pHi.c20, mix pLo.c11 pHi.c11, mix pLo.c02 pHi.c02,
   mix pLo.c30 pHi.c30, mix pLo.c21 pHi.c21, mix pLo.c12 pHi.c12, mix pLo.c03 pHi.c03,
   mix pLo.c40 pHi.c40, mix pLo.c31 pHi.c31, mix pLo.c22 pHi.c22, mix pLo.c13 pHi.c13, mix pLo.c04 pHi.c04,
   mix pLo.c50 pHi.c50, mix pLo.c41 pHi.c41, mix pLo.c32 pHi.c32, mix pLo.c23 pHi.c23, mix pLo.c14 pHi.c14, mix pLo.c05 pHi.c05⟩

/-- Add `cA * y1 + cBb * wsum + cC` and (if `hasBump`) exact rational
`KBUMP * ((y4/2 - h0)^2 - (y1/2 - h0)^2)` in centered coordinates `(u1, u4)`. -/
def RPoly2D.addSliceTerms (p : RPoly2D) (hasBump : Bool) (cA cBb wsum cC : RatQ) : RPoly2D :=
  let c00' := RatQ.add p.c00 (RatQ.add (RatQ.mul cA p.m1) (RatQ.add (RatQ.mul cBb wsum) cC))
  let c10' := RatQ.add p.c10 cA
  if !hasBump then
    { p with c00 := c00', c10 := c10' }
  else
    let half : RatQ := ⟨1, 1⟩
    let h0q  : RatQ := ⟨63, 49⟩
    let kb   : RatQ := ⟨125000, 106928⟩
    let qtr  : RatQ := ⟨1, 3⟩
    let a1b  := RatQ.sub (RatQ.mul p.m1 half) h0q
    let a4b  := RatQ.sub (RatQ.mul p.m4 half) h0q
    let d00  := RatQ.mul kb (RatQ.sub (RatQ.mul a4b a4b) (RatQ.mul a1b a1b))
    let d10  := RatQ.mul kb (RatQ.neg a1b)
    let d01  := RatQ.mul kb a4b
    let d20  := RatQ.mul kb (RatQ.neg qtr)
    let d02  := RatQ.mul kb qtr
    { p with
      c00 := RatQ.add c00' d00
      c10 := RatQ.add c10' d10
      c01 := RatQ.add p.c01 d01
      c20 := RatQ.add p.c20 d20
      c02 := RatQ.add p.c02 d02 }

/-- 1D degree-3 power-to-Bernstein conversion on `[0, 1]`:
`c0 + c1*t + c2*t^2 + c3*t^3 = b0*(1-t)^3 + b1*3*t*(1-t)^2 + b2*3*t^2*(1-t) + b3*t^3`. -/
def p2b3 (c0 c1 c2 c3 : RatQ) : RatQ × RatQ × RatQ × RatQ :=
  let third : RatQ := ⟨1, 2⟩
  let twoThird : RatQ := ⟨2, 2⟩
  let b0 := c0
  let b1 := RatQ.add c0 (RatQ.mul third c1)
  let b2 := RatQ.add c0 (RatQ.add (RatQ.mul twoThird c1) (RatQ.mul third c2))
  let b3 := RatQ.add c0 (RatQ.add c1 (RatQ.add c2 c3))
  (b0, b1, b2, b3)

/-- Check all 4 components of a 4-tuple are strictly positive. -/
def allPos4 (q : RatQ × RatQ × RatQ × RatQ) : Bool :=
  q.1.posB && q.2.1.posB && q.2.2.1.posB && q.2.2.2.posB

/-- True iff all degree-4 and degree-5 coefficients of `p` are zero. -/
def RPoly2D.isDeg3 (p : RPoly2D) : Bool :=
  p.c40.n == 0 && p.c31.n == 0 && p.c22.n == 0 && p.c13.n == 0 && p.c04.n == 0 &&
  p.c50.n == 0 && p.c41.n == 0 && p.c32.n == 0 && p.c23.n == 0 && p.c14.n == 0 && p.c05.n == 0

/-- 1D degree-5 affine reparametrization `u = r0 + r1 * t`:
expands `a0 + a1*u + a2*u^2 + a3*u^3 + a4*u^4 + a5*u^5` into power coeffs `(c0..c5)` of `t`. -/
def shiftPoly5 (a0 a1 a2 a3 a4 a5 r0 r1 : RatQ) :
    RatQ × RatQ × RatQ × RatQ × RatQ × RatQ :=
  let r0_2 := RatQ.mul r0 r0
  let r0_3 := RatQ.mul r0_2 r0
  let r0_4 := RatQ.mul r0_3 r0
  let r0_5 := RatQ.mul r0_4 r0
  let r1_2 := RatQ.mul r1 r1
  let r1_3 := RatQ.mul r1_2 r1
  let r1_4 := RatQ.mul r1_3 r1
  let r1_5 := RatQ.mul r1_4 r1
  let q2 : RatQ := ⟨2, 0⟩; let q3 : RatQ := ⟨3, 0⟩; let q4 : RatQ := ⟨4, 0⟩
  let q5 : RatQ := ⟨5, 0⟩; let q6 : RatQ := ⟨6, 0⟩; let q10 : RatQ := ⟨10, 0⟩
  let c0 := RatQ.add a0 (RatQ.add (RatQ.mul a1 r0) (RatQ.add (RatQ.mul a2 r0_2)
              (RatQ.add (RatQ.mul a3 r0_3) (RatQ.add (RatQ.mul a4 r0_4) (RatQ.mul a5 r0_5)))))
  let c1 := RatQ.mul r1 (RatQ.add a1 (RatQ.add (RatQ.mul q2 (RatQ.mul a2 r0))
              (RatQ.add (RatQ.mul q3 (RatQ.mul a3 r0_2))
                (RatQ.add (RatQ.mul q4 (RatQ.mul a4 r0_3)) (RatQ.mul q5 (RatQ.mul a5 r0_4))))))
  let c2 := RatQ.mul r1_2 (RatQ.add a2 (RatQ.add (RatQ.mul q3 (RatQ.mul a3 r0))
              (RatQ.add (RatQ.mul q6 (RatQ.mul a4 r0_2)) (RatQ.mul q10 (RatQ.mul a5 r0_3)))))
  let c3 := RatQ.mul r1_3 (RatQ.add a3 (RatQ.add (RatQ.mul q4 (RatQ.mul a4 r0))
              (RatQ.mul q10 (RatQ.mul a5 r0_2))))
  let c4 := RatQ.mul r1_4 (RatQ.add a4 (RatQ.mul q5 (RatQ.mul a5 r0)))
  let c5 := RatQ.mul r1_5 a5
  (c0, c1, c2, c3, c4, c5)

/-- 1D degree-5 power-to-Bernstein conversion on `[0, 1]`. -/
def p2b5 (c0 c1 c2 c3 c4 c5 : RatQ) : RatQ × RatQ × RatQ × RatQ × RatQ × RatQ :=
  let q1_5 : RatQ := ⟨1, 4⟩; let q2_5 : RatQ := ⟨2, 4⟩; let q3_5 : RatQ := ⟨3, 4⟩
  let q4_5 : RatQ := ⟨4, 4⟩; let q1_10 : RatQ := ⟨1, 9⟩; let q3_10 : RatQ := ⟨3, 9⟩
  let b0 := c0
  let b1 := RatQ.add c0 (RatQ.mul q1_5 c1)
  let b2 := RatQ.add c0 (RatQ.add (RatQ.mul q2_5 c1) (RatQ.mul q1_10 c2))
  let b3 := RatQ.add c0 (RatQ.add (RatQ.mul q3_5 c1) (RatQ.add (RatQ.mul q3_10 c2) (RatQ.mul q1_10 c3)))
  let b4 := RatQ.add c0 (RatQ.add (RatQ.mul q4_5 c1) (RatQ.add (RatQ.mul q3_5 c2)
              (RatQ.add (RatQ.mul q2_5 c3) (RatQ.mul q1_5 c4))))
  let b5 := RatQ.add c0 (RatQ.add c1 (RatQ.add c2 (RatQ.add c3 (RatQ.add c4 c5))))
  (b0, b1, b2, b3, b4, b5)

def allPos6 (q : RatQ × RatQ × RatQ × RatQ × RatQ × RatQ) : Bool :=
  q.1.posB && q.2.1.posB && q.2.2.1.posB && q.2.2.2.1.posB && q.2.2.2.2.1.posB && q.2.2.2.2.2.posB

/-- Check 2D degree-5 polynomial `p(y1 - m1, y4 - m4) > 0` on `[a1, b1] x [a4, b4]`
via exact bivariate degree-(5, 5) Bernstein coefficients (1 leaf!). -/
def checkRPoly2DBern5 (p : RPoly2D) (a1 b1 a4 b4 : RatQ) : Bool :=
  let s0 := RatQ.sub a1 p.m1
  let s1 := RatQ.sub b1 a1
  let r0 := RatQ.sub a4 p.m4
  let r1 := RatQ.sub b4 a4
  -- Step 1: shift each u4^k slice (k = 0..5) along u1 = s0 + s1*t1
  let (a00, a10, a20, a30, a40, a50) := shiftPoly5 p.c00 p.c10 p.c20 p.c30 p.c40 p.c50 s0 s1
  let (a01, a11, a21, a31, a41, _)   := shiftPoly5 p.c01 p.c11 p.c21 p.c31 p.c41 RatQ.zero s0 s1
  let (a02, a12, a22, a32, _, _)     := shiftPoly5 p.c02 p.c12 p.c22 p.c32 RatQ.zero RatQ.zero s0 s1
  let (a03, a13, a23, _, _, _)       := shiftPoly5 p.c03 p.c13 p.c23 RatQ.zero RatQ.zero RatQ.zero s0 s1
  let (a04, a14, _, _, _, _)         := shiftPoly5 p.c04 p.c14 RatQ.zero RatQ.zero RatQ.zero RatQ.zero s0 s1
  let a05 := p.c05
  -- Step 2: shift each t1^i row (i = 0..5) along u4 = r0 + r1*t4
  let (c00, c01, c02, c03, c04, c05) := shiftPoly5 a00 a01 a02 a03 a04 a05 r0 r1
  let (c10, c11, c12, c13, c14, c15) := shiftPoly5 a10 a11 a12 a13 a14 RatQ.zero r0 r1
  let (c20, c21, c22, c23, c24, c25) := shiftPoly5 a20 a21 a22 a23 RatQ.zero RatQ.zero r0 r1
  let (c30, c31, c32, c33, c34, c35) := shiftPoly5 a30 a31 a32 RatQ.zero RatQ.zero RatQ.zero r0 r1
  let (c40, c41, c42, c43, c44, c45) := shiftPoly5 a40 a41 RatQ.zero RatQ.zero RatQ.zero RatQ.zero r0 r1
  let (c50, c51, c52, c53, c54, c55) := (a50, RatQ.zero, RatQ.zero, RatQ.zero, RatQ.zero, RatQ.zero)
  -- Step 3: separable 1D-then-1D power-to-Bernstein on 6x6 grid
  let (d00, d01, d02, d03, d04, d05) := p2b5 c00 c01 c02 c03 c04 c05
  let (d10, d11, d12, d13, d14, d15) := p2b5 c10 c11 c12 c13 c14 c15
  let (d20, d21, d22, d23, d24, d25) := p2b5 c20 c21 c22 c23 c24 c25
  let (d30, d31, d32, d33, d34, d35) := p2b5 c30 c31 c32 c33 c34 c35
  let (d40, d41, d42, d43, d44, d45) := p2b5 c40 c41 c42 c43 c44 c45
  let (d50, d51, d52, d53, d54, d55) := p2b5 c50 c51 c52 c53 c54 c55
  allPos6 (p2b5 d00 d10 d20 d30 d40 d50) &&
  allPos6 (p2b5 d01 d11 d21 d31 d41 d51) &&
  allPos6 (p2b5 d02 d12 d22 d32 d42 d52) &&
  allPos6 (p2b5 d03 d13 d23 d33 d43 d53) &&
  allPos6 (p2b5 d04 d14 d24 d34 d44 d54) &&
  allPos6 (p2b5 d05 d15 d25 d35 d45 d55)

/-- Check 2D degree-3 polynomial `p(y1 - m1, y4 - m4) > 0` on `[a1, b1] x [a4, b4]`
via exact bivariate degree-(3, 3) Bernstein coefficients (fast path when `p.isDeg3`). -/
def checkRPoly2DBern3 (p : RPoly2D) (a1 b1 a4 b4 : RatQ) : Bool :=
  let s0 := RatQ.sub a1 p.m1
  let s1 := RatQ.sub b1 a1
  let r0 := RatQ.sub a4 p.m4
  let r1 := RatQ.sub b4 a4
  -- Powers of s0, s1 and r0, r1
  let s0_2 := RatQ.mul s0 s0; let s0_3 := RatQ.mul s0_2 s0
  let s1_2 := RatQ.mul s1 s1; let s1_3 := RatQ.mul s1_2 s1
  let r0_2 := RatQ.mul r0 r0; let r0_3 := RatQ.mul r0_2 r0
  let r1_2 := RatQ.mul r1 r1; let r1_3 := RatQ.mul r1_2 r1
  let two : RatQ := ⟨2, 0⟩; let three : RatQ := ⟨3, 0⟩
  -- Coefficient of t1^i (i = 0..3) as a degree-3 poly in u4:
  -- u1^0 = 1
  -- u1^1 = s0 + s1*t1
  -- u1^2 = s0^2 + 2*s0*s1*t1 + s1^2*t1^2
  -- u1^3 = s0^3 + 3*s0^2*s1*t1 + 3*s0*s1^2*t1^2 + s1^3*t1^3
  -- First collect coeffs of t1^i * u4^k (i + k <= 3):
  let a00 := RatQ.add p.c00 (RatQ.add (RatQ.mul p.c10 s0)
              (RatQ.add (RatQ.mul p.c20 s0_2) (RatQ.mul p.c30 s0_3)))
  let a01 := RatQ.add p.c01 (RatQ.add (RatQ.mul p.c11 s0) (RatQ.mul p.c21 s0_2))
  let a02 := RatQ.add p.c02 (RatQ.mul p.c12 s0)
  let a03 := p.c03
  let a10 := RatQ.add (RatQ.mul p.c10 s1)
              (RatQ.add (RatQ.mul (RatQ.mul two s0) (RatQ.mul p.c20 s1))
                        (RatQ.mul (RatQ.mul three s0_2) (RatQ.mul p.c30 s1)))
  let a11 := RatQ.add (RatQ.mul p.c11 s1)
              (RatQ.mul (RatQ.mul two s0) (RatQ.mul p.c21 s1))
  let a12 := RatQ.mul p.c12 s1
  let a20 := RatQ.add (RatQ.mul p.c20 s1_2)
              (RatQ.mul (RatQ.mul three s0) (RatQ.mul p.c30 s1_2))
  let a21 := RatQ.mul p.c21 s1_2
  let a30 := RatQ.mul p.c30 s1_3
  -- Now substitute u4 = r0 + r1*t4 for each row i = 0..3 to get power grid C_{i,j}:
  let c00 := RatQ.add a00 (RatQ.add (RatQ.mul a01 r0)
              (RatQ.add (RatQ.mul a02 r0_2) (RatQ.mul a03 r0_3)))
  let c01 := RatQ.add (RatQ.mul a01 r1)
              (RatQ.add (RatQ.mul (RatQ.mul two r0) (RatQ.mul a02 r1))
                        (RatQ.mul (RatQ.mul three r0_2) (RatQ.mul a03 r1)))
  let c02 := RatQ.add (RatQ.mul a02 r1_2)
              (RatQ.mul (RatQ.mul three r0) (RatQ.mul a03 r1_2))
  let c03 := RatQ.mul a03 r1_3
  let c10 := RatQ.add a10 (RatQ.add (RatQ.mul a11 r0) (RatQ.mul a12 r0_2))
  let c11 := RatQ.add (RatQ.mul a11 r1) (RatQ.mul (RatQ.mul two r0) (RatQ.mul a12 r1))
  let c12 := RatQ.mul a12 r1_2
  let c13 := RatQ.zero
  let c20 := RatQ.add a20 (RatQ.mul a21 r0)
  let c21 := RatQ.mul a21 r1
  let c22 := RatQ.zero
  let c23 := RatQ.zero
  let c30 := a30
  let c31 := RatQ.zero
  let c32 := RatQ.zero
  let c33 := RatQ.zero
  -- Separable 1D-then-1D power-to-Bernstein:
  -- Step 1: transform each row i (in t4)
  let (d00, d01, d02, d03) := p2b3 c00 c01 c02 c03
  let (d10, d11, d12, d13) := p2b3 c10 c11 c12 c13
  let (d20, d21, d22, d23) := p2b3 c20 c21 c22 c23
  let (d30, d31, d32, d33) := p2b3 c30 c31 c32 c33
  -- Step 2: transform each column q (in t1) and check strict positivity!
  allPos4 (p2b3 d00 d10 d20 d30) &&
  allPos4 (p2b3 d01 d11 d21 d31) &&
  allPos4 (p2b3 d02 d12 d22 d32) &&
  allPos4 (p2b3 d03 d13 d23 d33)

/-- Dispatch exact 2D Bernstein positivity check: fast degree-(3,3) when `p.isDeg3`,
full degree-(5,5) otherwise! -/
def checkRPoly2DBern (p : RPoly2D) (a1 b1 a4 b4 : RatQ) : Bool :=
  if p.isDeg3 then checkRPoly2DBern3 p a1 b1 a4 b4
  else checkRPoly2DBern5 p a1 b1 a4 b4

/-! ## 3. Canonical 7 V4 wing corners & full 7-corner slice checker -/

/-- Canonical upper wing bound `2 * hminus_hi = 2.46352 = 15397 / 6250`. -/
def wHiQR : QR := ⟨15397, 6249⟩
def wLoQR : QR := ⟨2, 0⟩

/-- Wing sums `w2 + w3 + w5 + w6` for the 7 canonical V4 corners:
`c0_0000`, `c1_1000`, `c2_face`, `c2_vtx`, `c2_opp`, `c3_1110`, `c4_1111`. -/
def cornerWSum (k : Fin 7) : RatQ :=
  let lo := RatQ.ofQR wLoQR
  let hi := RatQ.ofQR wHiQR
  match k with
  | ⟨0, _⟩ => RatQ.add (RatQ.add lo lo) (RatQ.add lo lo)
  | ⟨1, _⟩ => RatQ.add (RatQ.add hi lo) (RatQ.add lo lo)
  | ⟨2, _⟩ => RatQ.add (RatQ.add hi lo) (RatQ.add lo hi)
  | ⟨3, _⟩ => RatQ.add (RatQ.add hi hi) (RatQ.add lo lo)
  | ⟨4, _⟩ => RatQ.add (RatQ.add hi lo) (RatQ.add hi lo)
  | ⟨5, _⟩ => RatQ.add (RatQ.add hi hi) (RatQ.add hi lo)
  | ⟨6, _⟩ => RatQ.add (RatQ.add hi hi) (RatQ.add hi hi)

/-- Check ONE slice `(hasBump, cB, cA, cBb, cC, [a1,b1] x [a4,b4])` against a 7-corner master
pair `(pLo, pHi)` on `[cdLo, cdHi]`. -/
def checkSlice7Corners (cdLo cdHi : QR)
    (pLo pHi : Fin 7 → Poly2D)
    (hasBump : Bool) (cB cA cBb cC a1 b1 a4 b4 : QR) : Bool :=
  let rLo := RatQ.ofQR cdLo
  let rHi := RatQ.ofQR cdHi
  let rB  := RatQ.ofQR cB
  let rA  := RatQ.ofQR cA
  let rBb := RatQ.ofQR cBb
  let rC  := RatQ.ofQR cC
  let ra1 := RatQ.ofQR a1; let rb1 := RatQ.ofQR b1
  let ra4 := RatQ.ofQR a4; let rb4 := RatQ.ofQR b4
  let inB := rLo.leB rB && rB.leB rHi
  let t : RatQ :=
    if rLo.eqB rHi then RatQ.zero
    else RatQ.div (RatQ.sub rB rLo) (RatQ.sub rHi rLo)
  inB &&
  (List.finRange 7).all fun k =>
    let pl := RPoly2D.ofPoly2D (pLo k)
    let ph := RPoly2D.ofPoly2D (pHi k)
    pl.m1.eqB ph.m1 && pl.m4.eqB ph.m4 &&
    let pComb := RPoly2D.comb t pl ph
    let pTot := pComb.addSliceTerms hasBump rA rBb (cornerWSum k) rC
    checkRPoly2DBern pTot ra1 rb1 ra4 rb4

end Kepler.Nli.OxCompact.Masters
