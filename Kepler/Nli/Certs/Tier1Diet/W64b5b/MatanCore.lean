/-
Kepler.Nli.Tier1Diet.W64b5b.MatanCore — Zero-Mathlib Pure-Kernel `OP_MATAN` (`op = 12`) & W6 Checker.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.CoreL2Plus`.
Provides:
1. A-posteriori-verified `pSqrtPInt` (`0 < slo ∧ slo^2 ≤ a * pS ∧ a * pS ≤ shi^2`).
2. Pure-`Int` 2^-96 interval evaluator `pMatanPt` / `pMatanInterval` / `pMatanJet` for
   `matan`, `matan'`, `matan''` on `(-3/4, ∞)`, reusing `OxCompact.SymK2.pAtanLoPoly` / `pAtanHiPoly`
   after 4 half-angle reductions for `x > 1/4`, and exact power series for `-3/4 < x ≤ 1/4`.
3. `wtLit7P` (extending `OxCompact.oxLit7P` with `6 => √2`) + `pRuleMatan` + `pEvalRootMatan`.
4. Parametric 3D DAG builder `mkWtDivSqrtDeltaNodes (m4 : Bool) (sub008 : Bool)` for
   `nliCell3QZECFICwt1` and `nliCell3QZECFICwt0`.
5. Pure-kernel cover tree `MatanTree` (`k2t`, `dualChol`, `bisect`, `monoPin`, `symPrune`)
   with micro-batching composition lemmas (`checkMatanTree_bisect_eq`, `checkMatanTree_monoPin_eq`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.CoreL2Plus

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 qrMid qrRad boxValidB
  boxSplitLeft boxSplitRight oxLit7P pCst6 mk2 mkc mk7)
open Kepler.Nli.Engines.OxCompact.SymK2 (pMulS pMulJetK pMulJetS pInvJetS pSqrtJetS
  pAtanNativeJetSX pAtanClassOK pjConstB)
open Kepler.Nli.Engines.LpCompact (pFloorDiv pCeilDiv pCheckDualChol wpOfBox
  boxPinFace memSymPair cbox_ext pSymE)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. Exact `2^-96` Constants & A-Posteriori-Verified Integer Square Root -/

/-- Exact `2^-96` bracket of `√2`: `112045541949572279837463876454 / 2^96 < √2 < (... + 1) / 2^96`. -/
def pSqrt2 : PQI :=
  ⟨⟨112045541949572279837463876454⟩, ⟨112045541949572279837463876455⟩⟩

/-- Tag-7 literal table for W6 `wt1`/`wt0`: reuses `OxCompact.oxLit7P` (`0..5`) + `6 => √2`. -/
def wtLit7P (nd : NNode 6) : Option (PJet 6) :=
  if nd.a == 6 then some (pCst6 pSqrt2) else oxLit7P nd

/-- `pS / 4 = 2^94` (`1/4` at scale `2^96`). -/
def mQuarter : Int := (pS : Int) / 4

/-- `pS / 2 = 2^95` (`1/2` at scale `2^96`). -/
def mHalf : Int := (pS : Int) / 2

/-- `3 * pS / 4` (`3/4` at scale `2^96`). -/
def mThreeQuarter : Int := 3 * mQuarter

/-- Fixed-step Heron iteration for `isqrt(v)`. Soundness does NOT depend on this loop:
`pSqrtPInt` checks `0 < slo ∧ slo * slo ≤ v ∧ v ≤ shi * shi` a posteriori! -/
def heronLoop (v : Int) : Nat → Int → Int
  | 0, s => s
  | n + 1, s =>
      if s ≤ 0 then 1
      else heronLoop v n ((s + v.ediv s).ediv 2)

/-- A-posteriori-verified `2^-96` square root of `a > 0`:
returns `(slo, shi)` satisfying `0 < slo ∧ slo^2 ≤ a * pS ∧ a * pS ≤ shi^2`. -/
def pSqrtPInt (a : Int) : Option (Int × Int) :=
  if decide (a ≤ 0) then none
  else
    let v := a * (pS : Int)
    let s0 := max 1 (a.ediv 2 + mHalf)
    let s1 := heronLoop v 14 s0
    let slo := if decide (s1 * s1 ≤ v) then s1 else s1 - 1
    let shi := if slo * slo == v then slo else slo + 1
    if decide (0 < slo) && decide (slo * slo ≤ v) && decide (v ≤ shi * shi) then
      some (slo, shi)
    else none

/-! ## 2. Pure-`Int` `2^-96` `OP_MATAN` Evaluator (`pMatanPt`, `pMatanInterval`, `pMatanJet`) -/

/-- Forward alternating series loop for `0 < x ≤ 1/4` (`k = 0..n`).
Maintains `(plo, phi, flo, fhi, fplo, fphi, fpplo, fpphi)` with `plo ≤ x^k ≤ phi`. -/
def matanPosSeriesAux (x : Int) : Nat → Nat → Int → Int → Int → Int → Int → Int → Int → Int →
    (Int × Int) × (Int × Int) × (Int × Int) × Int
  | 0, _, _, phi, flo, fhi, fplo, fphi, fpplo, fpphi =>
      ((flo, fhi), (fplo, fphi), (fpplo, fpphi), phi)
  | rem + 1, k, plo, phi, flo, fhi, fplo, fphi, fpplo, fpphi =>
      let d0 : Int := Int.ofNat (2 * k + 1)
      let d1 : Int := Int.ofNat (2 * k + 3)
      let d2 : Int := Int.ofNat (2 * k + 5)
      let m1 : Int := Int.ofNat (k + 1)
      let m2 : Int := Int.ofNat ((k + 2) * (k + 1))
      let t0lo := pFloorDiv plo d0; let t0hi := pCeilDiv phi d0
      let t1lo := pFloorDiv (plo * m1) d1; let t1hi := pCeilDiv (phi * m1) d1
      let t2lo := pFloorDiv (plo * m2) d2; let t2hi := pCeilDiv (phi * m2) d2
      let (flo', fhi', fplo', fphi', fpplo', fpphi') :=
        if k % 2 == 0 then
          (flo + t0lo, fhi + t0hi, fplo - t1hi, fphi - t1lo, fpplo + t2lo, fpphi + t2hi)
        else
          (flo - t0hi, fhi - t0lo, fplo + t1lo, fphi + t1hi, fpplo - t2hi, fpphi - t2lo)
      let plo' := pFloor (plo * x)
      let phi' := pCeil (phi * x)
      matanPosSeriesAux x rem (k + 1) plo' phi' flo' fhi' fplo' fphi' fpplo' fpphi'

/-- Forward positive-term series loop for `-3/4 < x < 0` (`r = -x ∈ (0, 3/4)`). -/
def matanNegSeriesAux (r : Int) : Nat → Nat → Int → Int → Int → Int → Int → Int → Int → Int →
    (Int × Int) × (Int × Int) × (Int × Int) × Int
  | 0, _, _, phi, flo, fhi, fplo, fphi, fpplo, fpphi =>
      ((flo, fhi), (fplo, fphi), (fpplo, fpphi), phi)
  | rem + 1, k, plo, phi, flo, fhi, fplo, fphi, fpplo, fpphi =>
      let d0 : Int := Int.ofNat (2 * k + 1)
      let d1 : Int := Int.ofNat (2 * k + 3)
      let d2 : Int := Int.ofNat (2 * k + 5)
      let m1 : Int := Int.ofNat (k + 1)
      let m2 : Int := Int.ofNat ((k + 2) * (k + 1))
      let flo' := flo + pFloorDiv plo d0
      let fhi' := fhi + pCeilDiv phi d0
      let fplo' := fplo - pCeilDiv (phi * m1) d1
      let fphi' := fphi - pFloorDiv (plo * m1) d1
      let fpplo' := fpplo + pFloorDiv (plo * m2) d2
      let fpphi' := fpphi + pCeilDiv (phi * m2) d2
      let plo' := pFloor (plo * r)
      let phi' := pCeil (phi * r)
      matanNegSeriesAux r rem (k + 1) plo' phi' flo' fhi' fplo' fphi' fpplo' fpphi'

/-- One rigorous half-angle reduction step `g(u) = u / (1 + √(1 + u^2))` on `[ulo, uhi]`. -/
def halfAngleStep (ulo uhi : Int) : Option (Int × Int) :=
  if decide (ulo ≤ 0) || decide (uhi < ulo) then none
  else
    match pSqrtPInt ((pS : Int) + pCeil (ulo * ulo)),
          pSqrtPInt ((pS : Int) + pFloor (uhi * uhi)) with
    | some (_, rHi), some (rLo, _) =>
        let denHi := (pS : Int) + rHi
        let denLo := (pS : Int) + rLo
        if decide (0 < denLo) && decide (0 < denHi) then
          let tlo := pFloorDiv (ulo * (pS : Int)) denHi
          let thi := pCeilDiv (uhi * (pS : Int)) denLo
          if decide (0 < tlo) && decide (tlo ≤ thi) then some (tlo, thi) else none
        else none
    | _, _ => none

/-- Four half-angle reduction steps `g^4` on `[ulo, uhi]`. -/
def halfAngle4 (ulo uhi : Int) : Option (Int × Int) := do
  let (u1l, u1h) ← halfAngleStep ulo uhi
  let (u2l, u2h) ← halfAngleStep u1l u1h
  let (u3l, u3h) ← halfAngleStep u2l u2h
  halfAngleStep u3l u3h

/-- Point evaluator for `(matan x, matan' x, matan'' x)` at `x = x96 / 2^96` (`x > -3/4`). -/
def pMatanPt (x : Int) : Option (PQI × PQI × PQI) :=
  if decide (x ≤ -mThreeQuarter) then none
  else if x == 0 then
    let ps : Int := pS
    some (⟨⟨ps⟩, ⟨ps⟩⟩,
          ⟨⟨pFloorDiv (-ps) 3⟩, ⟨pCeilDiv (-ps) 3⟩⟩,
          ⟨⟨pFloorDiv (2 * ps) 5⟩, ⟨pCeilDiv (2 * ps) 5⟩⟩)
  else if decide (0 < x) && decide (x ≤ mQuarter) then
    let N : Nat := 40
    let ((flo, fhi), (fplo, fphi), (fpplo, fpphi), phi) :=
      matanPosSeriesAux x (N + 1) 0 (pS : Int) (pS : Int) 0 0 0 0 0 0
    let k1 : Int := Int.ofNat (N + 1)
    let flo' := flo - pCeilDiv phi (2 * k1 + 1)
    let fphi' := fphi + pCeilDiv (phi * (k1 + 1)) (2 * k1 + 3)
    let fpplo' := fpplo - pCeilDiv (phi * (k1 + 2) * (k1 + 1)) (2 * k1 + 5)
    some (⟨⟨flo'⟩, ⟨fhi⟩⟩, ⟨⟨fplo⟩, ⟨fphi'⟩⟩, ⟨⟨fpplo'⟩, ⟨fpphi⟩⟩)
  else if decide (x < 0) then
    let r := -x
    let omr := (pS : Int) - r
    let N : Nat := if decide (r ≤ mQuarter) then 40 else if decide (r ≤ mHalf) then 80 else 190
    let ((flo, fhi), (fplo, fphi), (fpplo, fpphi), phi) :=
      matanNegSeriesAux r (N + 1) 0 (pS : Int) (pS : Int) 0 0 0 0 0 0
    let k1 : Int := Int.ofNat (N + 1)
    let tail1 := pCeilDiv (phi * (pS : Int)) omr
    let fhi' := fhi + pCeilDiv tail1 (2 * k1 + 1)
    let tail2 := pCeilDiv (tail1 * (pS : Int)) omr
    let fplo' := fplo - pCeilDiv (tail2 * (k1 + 1)) (2 * k1 + 3)
    let tail3 := pCeilDiv (tail2 * (pS : Int)) omr
    let fpphi' := fpphi + pCeilDiv (tail3 * (k1 + 2) * (k1 + 1)) (2 * k1 + 5)
    some (⟨⟨flo⟩, ⟨fhi'⟩⟩, ⟨⟨fplo'⟩, ⟨fphi⟩⟩, ⟨⟨fpplo⟩, ⟨fpphi'⟩⟩)
  else
    -- x > 1/4: 4 half-angle reductions + OxCompact `pAtanLoPoly`/`pAtanHiPoly`
    match pSqrtPInt x with
    | none => none
    | some (slo, shi) =>
      match halfAngle4 slo shi with
      | none => none
      | some (ulo, uhi) =>
        if decide (uhi < (pS : Int)) then
          let atlo := (pAtanLoPoly ⟨ulo⟩).n * 16
          let athi := (pAtanHiPoly ⟨uhi⟩).n * 16
          let ps : Int := pS
          let flo := pFloorDiv (atlo * ps) shi
          let fhi := pCeilDiv (athi * ps) slo
          let opx := ps + x
          let invLo := pFloorDiv (ps * ps) opx
          let invHi := pCeilDiv (ps * ps) opx
          let twoX := 2 * x
          let fplo := pFloorDiv ((invLo - fhi) * ps) twoX
          let fphi := pCeilDiv ((invHi - flo) * ps) twoX
          let opx2Lo := pFloor (opx * opx)
          let opx2Hi := pCeil (opx * opx)
          let num35 := 3 * ps + 5 * x
          let qLo := pFloorDiv (num35 * ps) opx2Hi
          let qHi := pCeilDiv (num35 * ps) opx2Lo
          let nlo := 3 * flo - qHi
          let nhi := 3 * fhi - qLo
          let fx2Lo := pFloor (twoX * twoX)
          let fx2Hi := pCeil (twoX * twoX)
          let fpplo := if decide (0 ≤ nlo) then pFloorDiv (nlo * ps) fx2Hi else pFloorDiv (nlo * ps) fx2Lo
          let fpphi := if decide (0 ≤ nhi) then pCeilDiv (nhi * ps) fx2Lo else pCeilDiv (nhi * ps) fx2Hi
          some (⟨⟨flo⟩, ⟨fhi⟩⟩, ⟨⟨fplo⟩, ⟨fphi⟩⟩, ⟨⟨fpplo⟩, ⟨fpphi⟩⟩)
        else none

/-- Interval evaluator for `(matan, matan', matan'')` on `V = [V.lo, V.hi] ⊂ (-3/4, ∞)`:
uses exact monotonicity (`matan` decreasing, `matan'` increasing, `matan''` decreasing). -/
def pMatanInterval (V : PQI) : Option (PQI × PQI × PQI) :=
  if decide (V.hi.n < V.lo.n) then none
  else
    match pMatanPt V.lo.n, pMatanPt V.hi.n with
    | some (fa, fpa, fppa), some (fb, fpb, fppb) =>
        some (⟨fb.lo, fa.hi⟩, ⟨fpa.lo, fpb.hi⟩, ⟨fppb.lo, fppa.hi⟩)
    | _, _ => none

/-- `OP_MATAN` second-order jet rule (`op = 12`). -/
def pMatanJet {n : Nat} (w : Fin n → PInt) (A : PJet n) : Option (PJet n) :=
  let VB := pVB w A
  match pMatanInterval A.v, pMatanInterval VB with
  | some (Fv, Fpv, _), some (_, Fpb, Fppb) =>
      let PA : Fin n → PQI := fun i => pPB w A i
      some {
        v := Fv
        g := fun i => pMulS Fpv (A.g i)
        e := fun i j => (pMulS (pMulS Fppb (PA j)) (PA i)).add (pMulS Fpb (A.e i j))
      }
  | _, _ => none

/-! ## 3. Fused Rule & Evaluator with `OP_MATAN` (`op = 12`) -/

noncomputable def pRuleMatan {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  if nd.op = 12 then
    match idxGetG pre nd.a with
    | some A => pMatanJet wp A
    | none => none
  else if nd.op = 11 then
    match idxGetG pre nd.a with
    | some A => if pAtanClassOK A.v then some (pAtanNativeJetSX wp A) else none
    | none => none
  else if nd.op = 4 then
    match idxGetG pre nd.a, idxGetG pre nd.b with
    | some A, some B =>
      some (if pjConstB B then pMulJetK A B
            else if pjConstB A then pMulJetK B A
            else pMulJetS wp A B)
    | _, _ => none
  else if nd.op = 5 then
    match idxGetG pre nd.a with
    | some A =>
      if dInvOK A.toJet.v && dInvOK (pVB wp A).toQI
      then some (pInvJetS wp A) else none
    | none => none
  else if nd.op = 6 then
    match idxGetG pre nd.a with
    | some A =>
      if dSqrtOK A.toJet.v ⟨nd.p0, nd.p1⟩
           && dSqrtOK (pVB wp A).toQI ⟨nd.p2, nd.p3⟩
      then
        (if pScaleTwoOK ⟨nd.p0, nd.p1⟩
             && pScaleTwoOK ⟨nd.p2, nd.p3⟩
             && pScaleTwoPOK (pVB wp A)
         then some (pSqrtJetS wp ⟨nd.p0, nd.p1⟩ ⟨nd.p2, nd.p3⟩ A) else none)
      else none
    | none => none
  else pRuleXWith lit7 wp cert pre nd

noncomputable def pFuseNodesMatan {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    List (NNode n) → List (PJet n) → Option (List (PJet n))
  | [], pre => some pre
  | nd :: rest, pre =>
      if pKidsOK pre.length nd then
        match pRuleMatan lit7 wp cert pre nd with
        | some R => pFuseNodesMatan lit7 wp cert rest (R :: pre)
        | none => none
      else none

noncomputable def pEvalRootMatan (wp : Fin 6 → PInt) (cert : NLICert 6) : Option (PJet 6) :=
  match pFuseNodesMatan wtLit7P wp cert cert.nodes [] with
  | some (root :: _) => some root
  | _ => none

def mkMatanCert (cur : CBox6) (nodes : List (NNode 6)) : NLICert 6 :=
  ⟨cur.lo, cur.hi, fun i => qrMid (cur.lo i) (cur.hi i), fun i => qrRad (cur.lo i) (cur.hi i), nodes⟩

/-! ## 4. Parametric 3D DAG Builder for `W6_wt1` & `W6_wt0` -/

/-- Exact 3D DAG for
`gamma3fXDivSqrtdelta (if m4 then 1 else 0) 1 1 (2,2,2,y4^2,y5^2,y6^2)
 - (if sub008 then 0.008 else 0) * dih4XDivSqrtdeltaPosbranch (2,2,2,y4^2,y5^2,y6^2) + cC`.
Uses ONLY `+`, `-`, `*`, `inv`, `lit7` (`4*mm1/pi`, `gchi1`, `√2`), and `OP_MATAN` (`op = 12`). -/
def mkWtDivSqrtDeltaNodes (m4 sub008 : Bool) (cC : QR := ⟨0, 0⟩) : List (NNode 6) :=
  -- 0..2: y4, y5, y6 (vars 3, 4, 5)
  -- 3..6: constants 2, 4, 1/2, 63/25 (2.52)
  -- 7..8: sqrt(2) (lit7 6), sqrt(2)/2
  -- 9..11: x4, x5, x6
  -- 12..25: delta = 4*(x4*x5+x4*x6+x5*x6) - 2*(x4^2+x5^2+x6^2) - x4*x5*x6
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
  -- Helper: 14-node sol_div_sqrtdelta block at `base` (result at `base + 13`)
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
  -- Helper: 10-node dih_div_sqrtdelta block at `base` (result at `base + 9`)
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
  -- 28..42: s1 (42), 43..57: s2 (57), 58..72: s3 (72)
  let bS1 := mkSol 1 0 10 9 11 28
  let bS2 := mkSol 2 1 11 10 9 43
  let bS3 := mkSol 0 2 9 11 10 58
  -- 73..82: d4 (82), 83..92: d5 (92), 93..102: d6 (102)
  let bD4 := mkDih 0 9 10 11 73
  let bD5 := mkDih 1 10 11 9 83
  let bD6 := mkDih 2 11 9 10 93
  -- 103..117: combine 1/12 - (2*mm1/pi)*(s1+s2+s3) + gchi1*(w5+w6 [+ w4]) [- 0.008*d4] [+ cC]
  let tailBase : List (NNode 6) := [
    mk7 3,                    -- 103: 4*mm1/pi
    mk7 5,                    -- 104: gchi1
    mk2 4 103 5,              -- 105: 2*mm1/pi
    mkc ⟨1, 11⟩,              -- 106: 1/12
    mk2 2 42 57,              -- 107: s1+s2
    mk2 2 107 72,             -- 108: s1+s2+s3
    mk2 4 105 108,            -- 109: (2*mm1/pi)*(s1+s2+s3)
    mk2 3 106 109,            -- 110: acc0 = 1/12 - (2*mm1/pi)*(s1+s2+s3)
    mk2 3 6 1,                -- 111: 2.52 - y5
    mk2 4 111 92,             -- 112: w5 = (2.52 - y5)*d5
    mk2 3 6 2,                -- 113: 2.52 - y6
    mk2 4 113 102,            -- 114: w6 = (2.52 - y6)*d6
    mk2 2 112 114             -- 115: w5 + w6
  ]
  let (bM4, wSumIdx, cur1) : List (NNode 6) × Nat × Nat :=
    if m4 then
      ([mk2 3 6 0,            -- 116: 2.52 - y4
        mk2 4 116 82,         -- 117: w4 = (2.52 - y4)*d4
        mk2 2 115 117],       -- 118: w5 + w6 + w4
       118, 119)
    else ([], 115, 116)
  let bAddW : List (NNode 6) := [
    mk2 4 104 wSumIdx,        -- cur1+0: gchi1 * wSum
    mk2 2 110 cur1            -- cur1+1: acc1
  ]
  let acc1 := cur1 + 1
  let cur2 := cur1 + 2
  let (b008, acc2, cur3) : List (NNode 6) × Nat × Nat :=
    if sub008 then
      ([mkc ⟨1, 124⟩,         -- cur2+0: 1/125 = 0.008
        mk2 4 cur2 82,        -- cur2+1: 0.008 * d4
        mk2 3 acc1 (cur2+1)], -- cur2+2: acc2
       cur2 + 2, cur2 + 3)
    else ([], acc1, cur2)
  let bC : List (NNode 6) :=
    if cC.n == 0 then []
    else [mkc cC, mk2 2 acc2 cur3]
  head ++ bS1 ++ bS2 ++ bS3 ++ bD4 ++ bD5 ++ bD6 ++ tailBase ++ bM4 ++ bAddW ++ b008 ++ bC

/-! ## 5. `MatanTree` Cover Tree Checker & Micro-Batching Lemmas -/

inductive MatanTree where
  | k2t : MatanTree
  | dualChol (lam : Fin 6 → Nat) : MatanTree
  | bisect (dim : Fin 6) (cut : QR) (l r : MatanTree) : MatanTree
  | monoPin (dim : Fin 6) (toHi : Bool) (child : MatanTree) : MatanTree
  | symPrune (a b : Fin 6) : MatanTree

/-- Pure-kernel monotonicity check for `MatanTree.monoPin`. -/
noncomputable def checkMatanMonoStep (nodes : List (NNode 6)) (cur : CBox6)
    (dim : Fin 6) (toHi : Bool) : Bool :=
  if boxValidB cur.lo cur.hi then
    let wp := wpOfBox cur
    match pEvalRootMatan wp (mkMatanCert cur nodes) with
    | some root =>
        let pb := pPB wp root dim
        if toHi then decide (pb.hi.n ≤ 0) else decide (0 ≤ pb.lo.n)
    | none => false
  else false

/-- Pure-kernel cover tree verifier for `OP_MATAN` DAGs. -/
noncomputable def checkMatanTree (nodes : List (NNode 6))
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → MatanTree → Bool
  | cur, .k2t =>
      if boxValidB cur.lo cur.hi then
        let wp := wpOfBox cur
        match pEvalRootMatan wp (mkMatanCert cur nodes) with
        | some root => pSlackOk wp root
        | none => false
      else false
  | cur, .dualChol lam =>
      if boxValidB cur.lo cur.hi then
        let wp := wpOfBox cur
        match pEvalRootMatan wp (mkMatanCert cur nodes) with
        | some root => pCheckDualChol wp root lam
        | none => false
      else false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkMatanTree nodes symPairs (boxSplitLeft cur dim cut) l &&
      checkMatanTree nodes symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi child =>
      if checkMatanMonoStep nodes cur dim toHi then
        let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
        checkMatanTree nodes nsp (boxPinFace cur dim toHi) child
      else false
  | cur, .symPrune a b =>
      memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)

theorem checkMatanTree_bisect_eq
    {nodes : List (NNode 6)} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : MatanTree}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkMatanTree nodes symPairs bL l = true)
    (hr : checkMatanTree nodes symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkMatanTree nodes symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkMatanTree, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkMatanTree_monoPin_eq
    {nodes : List (NNode 6)} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool} {child : MatanTree}
    (bC : CBox6)
    (hstep : checkMatanMonoStep nodes cur dim toHi = true)
    (hch : checkMatanTree nodes
      (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkMatanTree nodes symPairs cur (.monoPin dim toHi child) = true := by
  subst hbC
  unfold checkMatanTree
  dsimp only
  rw [if_pos hstep]
  exact hch

end Kepler.Nli.Tier1Diet.W64b5b
