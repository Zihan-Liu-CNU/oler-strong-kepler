/-
Kepler.Nli.Engines.OxCompact.Core — Zero-Mathlib OxCompact Core Checker & Data Layer.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.OxIsland.PackedFastDefs` (which itself
has zero imports, pure `Init`). Every generated Ox shard (`Shard00..N`, `Cfg`, `NegCtl`)
imports ONLY this module, eliminating the ~5.2 GiB / 5.4 s Mathlib startup tax per shard.

Contents:
1. Pure-`Init` 6-vector constructor `vec6` (replaces Mathlib `![...]`).
2. `SymK2` executable mirrors (`pMulS`, `pMulJetK`, `pMulJetS`, `pInvJetS`, `pSqrtJetS`,
   `pAtanValuePX`, `pAtanNativeJetSX`, `pAtanClassOK`, `pRuleSymK2`, `pFuseNodesSymK2S`,
   `pCheckFuseSymK2S`) matching `Kepler.Text.TaylorCert.PackedFuseSymK2` verbatim on tags `{0..7, 11}`.
3. Six pre-packed `2^-96` tag-7 Ox constants (`pi/2`, `pi/4`, `8*mm1`, `4*mm1/pi`, `gchi0`, `gchi1`).
4. Parametric 6-dihedral factored DAG builder `mkOxNodes` for ALL 103 open Ox `gamma4fgcy` debts.
5. Batch leaf checker `checkLeafBatch`, generic root-box checker `checkOxRootB`,
   and top-down V4 orbit cover tree checker `checkCompactTree`.

Soundness & Mathlib/SphereKit bridge live in `Kepler.Nli.Engines.OxCompact.CoreSound`
and `Kepler.Nli.Engines.OxCompact.ShapeBank` (compiled ONCE for the entire Ox family).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.OxCompact.PackedFastDefs

@[expose] public section

namespace Kepler.Nli.Engines.OxCompact

open OxI

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. Pure-`Init` 6-vector & box data structures -/

/-- Pure-`Init` 6-element vector constructor (zero Mathlib `VecNotation` dependency). -/
def vec6 {α : Type} (a0 a1 a2 a3 a4 a5 : α) : Fin 6 → α
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5

/-- Pure-`Init` 6D rational box (`OxI.QR` endpoints). -/
structure CBox6 where
  lo : Fin 6 → QR
  hi : Fin 6 → QR

/-- Parameter tuple characterizing ANY of the 103 open Ox `gamma4fgcy` debts. -/
structure OxDebtCfg where
  gHalf : Bool           -- false => gcoef = 1 (n=2,3,4), true => gcoef = 1/2 (n=1)
  hasBump : Bool         -- true => + (bump (y0/2) - bump (y3/2)) (n=1)
  lmMask : Fin 6 → Bool  -- false => zero branch (y_i >= 2*h0), true => linear branch (y_i <= 2*h0)
  cB : QR                -- coefficient on `dihY`
  cA : QR                -- coefficient on `y0`
  cBb : QR               -- coefficient on `y1 + y2 + y4 + y5`
  cC : QR                -- constant term

/-- Compact per-leaf payload: ONLY 16 rationals + 6-bit dihedral signature.
Midpoint `cq` and radius `wq` are derived on the fly from `(lo, hi)` with zero storage. -/
structure CompactLeaf where
  lo : Fin 6 → QR
  hi : Fin 6 → QR
  sig : Nat
  s0 : QR
  s1 : QR
  s2 : QR
  s3 : QR

/-- Exact midpoint of `[a, b]` in `OxI.QR`. -/
def qrMid (a b : QR) : QR :=
  if a.d == b.d then ⟨a.n + b.n, 2 * a.d + 1⟩ else (a.add b).mul dHalf

/-- Exact half-width (radius) of `[a, b]` in `OxI.QR`. -/
def qrRad (a b : QR) : QR :=
  if a.d == b.d then ⟨b.n - a.n, 2 * a.d + 1⟩ else (b.sub a).mul dHalf

/-! ## 2. Zero-Mathlib `SymK2` executable mirrors (tags `{0..7, 11}`) -/

namespace SymK2

/-- Sign-dispatched packed interval product (verbatim `Packed.PQI.mulS`). -/
def pMulS (I J : PQI) : PQI :=
  if 0 ≤ J.lo.n then
    if 0 ≤ I.lo.n then ⟨⟨pFloor (I.lo.n * J.lo.n)⟩, ⟨pCeil (I.hi.n * J.hi.n)⟩⟩
    else if I.hi.n ≤ 0 then ⟨⟨pFloor (I.lo.n * J.hi.n)⟩, ⟨pCeil (I.hi.n * J.lo.n)⟩⟩
    else ⟨⟨pFloor (I.lo.n * J.hi.n)⟩, ⟨pCeil (I.hi.n * J.hi.n)⟩⟩
  else if J.hi.n ≤ 0 then
    if 0 ≤ I.lo.n then ⟨⟨pFloor (I.hi.n * J.lo.n)⟩, ⟨pCeil (I.lo.n * J.hi.n)⟩⟩
    else if I.hi.n ≤ 0 then ⟨⟨pFloor (I.hi.n * J.hi.n)⟩, ⟨pCeil (I.lo.n * J.lo.n)⟩⟩
    else ⟨⟨pFloor (I.hi.n * J.lo.n)⟩, ⟨pCeil (I.lo.n * J.lo.n)⟩⟩
  else
    if 0 ≤ I.lo.n then ⟨⟨pFloor (I.hi.n * J.lo.n)⟩, ⟨pCeil (I.hi.n * J.hi.n)⟩⟩
    else if I.hi.n ≤ 0 then ⟨⟨pFloor (I.lo.n * J.hi.n)⟩, ⟨pCeil (I.lo.n * J.lo.n)⟩⟩
    else ⟨⟨pFloor (min (I.lo.n * J.hi.n) (I.hi.n * J.lo.n))⟩,
          ⟨pCeil (max (I.lo.n * J.lo.n) (I.hi.n * J.hi.n))⟩⟩

/-- Exact zero test for a packed interval (verbatim `Packed.pqiZeroB`). -/
def pqiZeroB (I : PQI) : Bool := (I.lo.n == 0) && (I.hi.n == 0)

/-- Exact constant-jet test (verbatim `Packed.pjConstB`). -/
def pjConstB {n : Nat} (X : PJet n) : Bool :=
  ((List.finRange n).all (fun i => pqiZeroB (X.g i))) &&
  ((List.finRange n).all (fun i => (List.finRange n).all (fun j => pqiZeroB (X.e i j))))

/-- Scalar product jet for constant `B` (verbatim `Packed.pMulJetK`). -/
def pMulJetK {n : Nat} (A B : PJet n) : PJet n :=
  { v := pMulS A.v B.v
    g := fun i => pMulS B.v (A.g i)
    e := fun i j => if j ≤ i then pMulS B.v (A.e i j) else pMulS B.v (A.e j i) }

/-- Symmetric-Hessian `mulS` product jet (verbatim `Packed.pMulJetS`). -/
def pMulJetS {n : Nat} (w : Fin n → PInt) (A B : PJet n) : PJet n :=
  let VA := pVB w A
  let VB := pVB w B
  let PA : Fin n → PQI := fun i => pPB w A i
  let PB : Fin n → PQI := fun i => pPB w B i
  { v := pMulS A.v B.v
    g := fun i => (pMulS A.v (B.g i)).add (pMulS B.v (A.g i))
    e := fun i j =>
      if j ≤ i then
        (((pMulS VA (B.e i j)).add (pMulS (PB i) (PA j))).add
          (((pMulS VB (A.e i j)).add (pMulS (PA i) (PB j)))))
      else
        (((pMulS VA (B.e j i)).add (pMulS (PB j) (PA i))).add
          (((pMulS VB (A.e j i)).add (pMulS (PA j) (PB i))))) }

/-- Sign-dispatched `inv` jet (verbatim `Packed.pInvJetS`). -/
def pInvJetS {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := pInv A.v
    g := fun i => pMulS (pInvFirst A.v) (A.g i)
    e := fun i j => (pMulS (pMulS (pInvSecond VB) (PA j)) (PA i)).add
      (pMulS (pInvFirst VB) (A.e i j)) }

/-- Sign-dispatched `sqrt` jet (verbatim `Packed.pSqrtJetS`). -/
def pSqrtJetS {n : Nat} (w : Fin n → PInt) (V1 V2 : QI) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  { v := packQI V1
    g := fun i => pMulS (pSqFactor V1) (A.g i)
    e := fun i j => (pMulS (pMulS (pSqSecond V2 VB) (PA j)) (PA i)).add
      (pMulS (pSqFactor V2) (A.e i j)) }

/-- Sign-dispatched native `atan` jet (verbatim `Packed.pAtanNativeJetTS`). -/
def pAtanNativeJetTS {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  let VB := pVB w A
  let PA : Fin n → PQI := fun i => pPB w A i
  let UFv : PQI := packQI (atanFirstRaw A.v.toQI)
  let UFb : PQI := packQI (atanFirstRaw VB.toQI)
  let CT : PQI := pCapTight VB
  { v := pAtanValueP A.v
    g := fun i => pMulS UFv (A.g i)
    e := fun i j => (pMulS (pMulS CT (PA j)) (PA i)).add (pMulS UFb (A.e i j)) }

/-- Packed half-pi lower bracket (verbatim `Packed.pHalfPiLoP`). -/
def pHalfPiLoP : PInt := ⟨124451306656115542615156257110⟩

/-- Packed half-pi upper bracket (verbatim `Packed.pHalfPiHiP`). -/
def pHalfPiHiP : PInt := ⟨124451306656115542615552397924⟩

/-- Rounded-down dyadic approximation of `-1/q` for `q.n < 0` (verbatim `Packed.pRecipNegLo`). -/
def pRecipNegLo (q : PInt) : PInt := ⟨(pS * pS / (-q.n).natAbs : Nat)⟩

/-- Rounded-up dyadic approximation of `-1/q` for `q.n < 0` (verbatim `Packed.pRecipNegHi`). -/
def pRecipNegHi (q : PInt) : PInt :=
  ⟨((pS * pS + (-q.n).natAbs - 1) / (-q.n).natAbs : Nat)⟩

/-- Rounded-down dyadic approximation of `1/q` for `q.n > 0` (verbatim `Packed.pRecipPosLo`). -/
def pRecipPosLo (q : PInt) : PInt := ⟨(pS * pS / q.n.natAbs : Nat)⟩

/-- Rounded-up dyadic approximation of `1/q` for `q.n > 0` (verbatim `Packed.pRecipPosHi`). -/
def pRecipPosHi (q : PInt) : PInt :=
  ⟨((pS * pS + q.n.natAbs - 1) / q.n.natAbs : Nat)⟩

/-- Packed branch-4 lower endpoint (verbatim `Packed.pAtanLoB4`). -/
def pAtanLoB4 (q : PInt) : PInt := PInt.sub (pAtanLoPoly (pRecipNegLo q)) pHalfPiHiP

/-- Packed branch-4 upper endpoint (verbatim `Packed.pAtanHiB4`). -/
def pAtanHiB4 (q : PInt) : PInt := PInt.sub (pAtanHiPoly (pRecipNegHi q)) pHalfPiLoP

/-- Endpoint-wise wide packed `atan` lower envelope (verbatim `Packed.pAtanLoPt`). -/
def pAtanLoPt (q : PInt) : PInt :=
  if dOne.le q.toQR = true then PInt.sub pHalfPiLoP (pAtanHiPoly (pRecipPosHi q))
  else if dZero.le q.toQR = true then pAtanLoPoly q
  else if (QR.neg dOne).le q.toQR = true then (pAtanHiPoly q.neg).neg
  else pAtanLoB4 q

/-- Endpoint-wise wide packed `atan` upper envelope (verbatim `Packed.pAtanHiPt`). -/
def pAtanHiPt (q : PInt) : PInt :=
  if dOne.le q.toQR = true then PInt.sub pHalfPiHiP (pAtanLoPoly (pRecipPosLo q))
  else if dZero.le q.toQR = true then pAtanHiPoly q
  else if (QR.neg dOne).le q.toQR = true then (pAtanLoPoly q.neg).neg
  else pAtanHiB4 q

/-- Endpoint-wise wide packed `atan` value bracket (verbatim `Packed.pAtanValuePX`). -/
def pAtanValuePX (V : PQI) : PQI := ⟨pAtanLoPt V.lo, pAtanHiPt V.hi⟩

/-- Wide tag-11 packed `atan` jet (verbatim `Packed.pAtanNativeJetSX`). -/
def pAtanNativeJetSX {n : Nat} (w : Fin n → PInt) (A : PJet n) : PJet n :=
  { v := pAtanValuePX A.v
    g := (pAtanNativeJetTS w A).g
    e := (pAtanNativeJetTS w A).e }

/-- Tag-11 value-class guard (verbatim `Packed.pAtanClassOK`). -/
def pAtanClassOK (V : PQI) : Bool :=
  pAtanValOK V || PInt.lt V.hi pNegOne || PInt.lt pOne V.lo

/-- Symmetric fused rule on Ox tags `{0..7, 11}` (agrees with `Packed.pRuleSymK2` on all `nd.op ≠ 12`). -/
noncomputable def pRuleSymK2 {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) (pre : List (PJet n)) (nd : NNode n) :
    Option (PJet n) :=
  if nd.op = 11 then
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

/-- Static-wf SymK2 fused walk: skips redundant `pjWfB` on tag 11 (statically proved in `CoreSound`). -/
noncomputable def pFuseNodesSymK2S {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) :
    List (NNode n) → List (PJet n) → Option (List (PJet n))
  | [], pre => some pre
  | nd :: rest, pre =>
      if pKidsOK pre.length nd then
        match pRuleSymK2 lit7 wp cert pre nd with
        | some R => pFuseNodesSymK2S lit7 wp cert rest (R :: pre)
        | none => none
      else none

/-- Top-level static-wf SymK2 fused certificate checker. -/
noncomputable def pCheckFuseSymK2S {n : Nat} (lit7 : NNode n → Option (PJet n))
    (wp : Fin n → PInt) (cert : NLICert n) : Bool :=
  match pFuseNodesSymK2S lit7 wp cert cert.nodes [] with
  | some (root :: _) => pSlackOk wp root
  | _ => false

end SymK2

/-- Exported alias for `SymK2.pCheckFuseSymK2S`. -/
noncomputable abbrev pCheckFuseSymK2S := @SymK2.pCheckFuseSymK2S

/-! ## 3. Six pre-packed `2^-96` Ox constants (tag-7 literals) -/

def pPi2 : PQI := ⟨⟨124451306655252223495945759180⟩, ⟨124451306656916014908745310271⟩⟩
def pPi4 : PQI := ⟨⟨62225653327229970935401557902⟩, ⟨62225653328893762348201108992⟩⟩
def p8Mm1 : PQI := ⟨⟨641482436764437969594622718926⟩, ⟨641482475239218249771670341104⟩⟩
def p4Mm1Pi : PQI := ⟨⟨102095100714315126907495758233⟩, ⟨102095106848159468761840774726⟩⟩
def pGchi0 : PQI := ⟨⟨77246689473637395805984618552⟩, ⟨77246700829251472650463597161⟩⟩
def pGchi1 : PQI := ⟨⟨9860478578138205273617914954⟩, ⟨9860480651856130921972687128⟩⟩

def pCst6 (v : PQI) : PJet 6 := ⟨v, fun _ => ⟨⟨0⟩, ⟨0⟩⟩, fun _ _ => ⟨⟨0⟩, ⟨0⟩⟩⟩

def oxLit7P (nd : NNode 6) : Option (PJet 6) :=
  match nd.a with
  | 0 => some (pCst6 pPi2)
  | 1 => some (pCst6 pPi4)
  | 2 => some (pCst6 p8Mm1)
  | 3 => some (pCst6 p4Mm1Pi)
  | 4 => some (pCst6 pGchi0)
  | 5 => some (pCst6 pGchi1)
  | _ => none

/-! ## 4. Parametric 6-dihedral factored DAG builder -/

def mk2 (op a b : Nat) : NNode 6 :=
  ⟨op, a, b, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
def mkc (q : QR) : NNode 6 :=
  ⟨0, 0, 0, q, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩
def mks (a : Nat) (p0 p1 p2 p3 : QR) : NNode 6 :=
  ⟨6, a, 0, p0, p1, p2, p3, 0, 0, dZeroJet 6⟩
def mk7 (a : Nat) : NNode 6 :=
  ⟨7, a, 0, dZero, dZero, dZero, dZero, 0, 0, dZeroJet 6⟩

/-- The 6 canonical dihedral edge permutations of `vol4f_eq`. -/
def dihPerm (k : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match k with
  | 0 => (0, 1, 2, 3, 4, 5)
  | 1 => (1, 2, 0, 4, 5, 3)
  | 2 => (2, 0, 1, 5, 3, 4)
  | 3 => (3, 2, 4, 0, 5, 1)
  | 4 => (4, 0, 5, 1, 3, 2)
  | _ => (5, 0, 4, 2, 3, 1)

/-- 50-node prelude: `y0..y5`, `x0..x5`, small ints `0..4`, Euler `deltaX`,
`sqrt(deltaX)`, `S = sum x_i`, 6 tag-7 Ox constants, and `2*sqrt(deltaX)`.
Constants are placed on the RIGHT of `mul` so `pjConstB B` succeeds on the first check. -/
def preludeNodes (s0 s1 s2 s3 : QR) : List (NNode 6) := [
  -- 0..5: y0..y5
  mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
  -- 6..11: x0..x5 = y_i * y_i
  mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5,
  -- 12..16: 0, 1, 2, 3, 4
  mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
  -- 17..37: Euler Delta(x0..x5)
  mk2 2 7 8,       -- 17: x1+x2
  mk2 3 17 9,      -- 18: a1 = x1+x2-x3
  mk2 4 18 18,     -- 19: a1^2
  mk2 4 6 19,      -- 20: x0*a1^2
  mk2 2 6 8,       -- 21: x0+x2
  mk2 3 21 10,     -- 22: a2 = x0+x2-x4
  mk2 4 22 22,     -- 23: a2^2
  mk2 4 7 23,      -- 24: x1*a2^2
  mk2 2 6 7,       -- 25: x0+x1
  mk2 3 25 11,     -- 26: a3 = x0+x1-x5
  mk2 4 26 26,     -- 27: a3^2
  mk2 4 8 27,      -- 28: x2*a3^2
  mk2 4 6 16,      -- 29: x0*4 (const right)
  mk2 4 7 8,       -- 30: x1*x2
  mk2 4 29 30,     -- 31: 4*x0*x1*x2
  mk2 3 31 20,     -- 32
  mk2 3 32 24,     -- 33
  mk2 3 33 28,     -- 34
  mk2 4 18 22,     -- 35: a1*a2
  mk2 4 35 26,     -- 36: a1*a2*a3
  mk2 2 34 36,     -- 37: idxD = deltaX
  -- 38: sqrt(Delta) -- THE ONLY LEAF-DEPENDENT SQRT
  mks 37 s0 s1 s2 s3,
  -- 39..42: S = x0+x1+x2+x3+x4+x5
  mk2 2 9 10,      -- 39
  mk2 2 39 11,     -- 40
  mk2 2 25 8,      -- 41
  mk2 2 41 40,     -- 42: idxS
  -- 43..48: pre-packed tag-7 Ox constants
  mk7 0,           -- 43: pi/2
  mk7 1,           -- 44: pi/4
  mk7 2,           -- 45: 8*mm1
  mk7 3,           -- 46: 4*mm1/pi
  mk7 4,           -- 47: gchi0
  mk7 5,           -- 48: gchi1
  -- 49: 2*sqrt(Delta) (const right)
  mk2 4 38 14
]

/-- Dihedral block `k` (15 nodes if `plain`, 19 nodes if `shift_lo`),
evaluating `dihY (perm_k y)` using factored `deltaX4` and `2*y_{i1}*sqrt(Delta)`. -/
def dihNodes (k : Nat) (shifted : Bool) (base : Nat) : List (NNode 6) :=
  let (i1, i2, i3, i4, i5, i6) := dihPerm k
  let x1 := 6 + i1; let x2 := 6 + i2; let x3 := 6 + i3
  let x4 := 6 + i4; let x5 := 6 + i5; let x6 := 6 + i6
  let core : List (NNode 6) := [
    mk2 3 x5 x3,               -- base+0: x5 - x3
    mk2 3 x2 x6,               -- base+1: x2 - x6
    mk2 4 base (base+1),       -- base+2: (x5-x3)*(x2-x6)
    mk2 4 x4 15,               -- base+3: x4*3 (const right)
    mk2 4 x1 14,               -- base+4: x1*2 (const right)
    mk2 3 42 (base+4),         -- base+5: S - 2*x1
    mk2 3 (base+5) (base+3),   -- base+6: S - 2*x1 - 3*x4
    mk2 4 x1 (base+6),         -- base+7: x1*(S - 2*x1 - 3*x4)
    mk2 2 (base+2) (base+7),   -- base+8: deltaX4
    mk2 3 12 (base+8),         -- base+9: -deltaX4
    mk2 4 i1 49,               -- base+10: y_{i1} * (2*sqrt(Delta))
    mk2 5 (base+10) 0,         -- base+11: inv(denom)
    mk2 4 (base+9) (base+11)   -- base+12: t = -deltaX4 / (2*y_{i1}*sqrt(Delta))
  ]
  if !shifted then
    core ++ [mk2 11 (base+12) 0, mk2 2 43 (base+13)]
  else
    core ++ [
      mk2 2 (base+12) 13,        -- base+13: t + 1
      mk2 3 13 (base+12),        -- base+14: 1 - t
      mk2 5 (base+14) 0,         -- base+15: inv(1 - t)
      mk2 4 (base+13) (base+15), -- base+16: u = (t+1)/(1-t)
      mk2 11 (base+16) 0,        -- base+17: atan(u)
      mk2 2 44 (base+17)         -- base+18: pi/4 + atan(u)
    ]

def sigBit (sig k : Nat) : Bool := (sig / (2 ^ k)) % 2 == 1

/-- Bump tail for `n=1` debts: `bump(y0/2) - bump(y3/2) = KB * ((y3/2 - h0)^2 - (y0/2 - h0)^2)`,
where `KB = (1/200) * (5000/327)^2 = 125000 / 106929`. -/
def bumpNodes (accIdx base : Nat) : List (NNode 6) := [
  mkc ⟨1, 1⟩,                -- base+0: 1/2
  mkc ⟨63, 49⟩,              -- base+1: h0 = 63/50
  mk2 4 0 base,              -- base+2: y0 * (1/2)
  mk2 3 (base+2) (base+1),   -- base+3: d0 = y0/2 - h0
  mk2 4 (base+3) (base+3),   -- base+4: d0^2
  mk2 4 3 base,              -- base+5: y3 * (1/2)
  mk2 3 (base+5) (base+1),   -- base+6: d3 = y3/2 - h0
  mk2 4 (base+6) (base+6),   -- base+7: d3^2
  mk2 3 (base+7) (base+4),   -- base+8: d3^2 - d0^2
  mkc ⟨125000, 106928⟩,      -- base+9: KB = 125000/106929
  mk2 4 (base+8) (base+9),   -- base+10: KB * (d3^2 - d0^2)
  mk2 2 accIdx (base+10)     -- base+11: acc + bump_diff
]

/-- Single dihedral weight-and-accumulate block for axis `k`. -/
def dihAccBlock (isLin isZeroAxis : Bool) (k negGIdx bIdx accIdx di curBase : Nat) :
    List (NNode 6) :=
  let blk : List (NNode 6) :=
    if !isLin then
      [mk2 4 46 negGIdx]                   -- curBase+0: (4*mm1/pi) * (-gcoef)
    else
      [mk2 4 k 48,                         -- curBase+0: y_k * gchi1
       mk2 2 47 curBase,                   -- curBase+1: gchi(y_k)
       mk2 4 (curBase+1) negGIdx]          -- curBase+2: gchi(y_k) * (-gcoef)
  let wIdx := curBase + blk.length - 1
  let cur2 := curBase + blk.length
  let blkB : List (NNode 6) :=
    if isZeroAxis then [mk2 2 wIdx bIdx] else []
  let wIdx2 := if isZeroAxis then cur2 else wIdx
  let cur3 := cur2 + blkB.length
  blk ++ blkB ++ [mk2 4 di wIdx2, mk2 2 accIdx cur3]

/-- Full parametric Ox DAG for ANY debt `cfg`, signature `sig`, and `sqrt(Delta)` bracket. -/
def mkOxNodes (cfg : OxDebtCfg) (sig : Nat) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let n0 := preludeNodes s0 s1 s2 s3
  let b0 := 50
  let d0 := dihNodes 0 (sigBit sig 0) b0; let idx0 := b0 + d0.length - 1
  let b1 := b0 + d0.length
  let d1 := dihNodes 1 (sigBit sig 1) b1; let idx1 := b1 + d1.length - 1
  let b2 := b1 + d1.length
  let d2 := dihNodes 2 (sigBit sig 2) b2; let idx2 := b2 + d2.length - 1
  let b3 := b2 + d2.length
  let d3 := dihNodes 3 (sigBit sig 3) b3; let idx3 := b3 + d3.length - 1
  let b4 := b3 + d3.length
  let d4 := dihNodes 4 (sigBit sig 4) b4; let idx4 := b4 + d4.length - 1
  let b5 := b4 + d4.length
  let d5 := dihNodes 5 (sigBit sig 5) b5; let idx5 := b5 + d5.length - 1
  let base := b5 + d5.length
  let cVol : QR := if cfg.gHalf then ⟨1, 23⟩ else ⟨1, 11⟩
  let cG : QR := if cfg.gHalf then ⟨1, 1⟩ else ⟨1, 0⟩
  let cNegG : QR := if cfg.gHalf then ⟨-1, 1⟩ else ⟨-1, 0⟩
  let tHead : List (NNode 6) := [
    mkc cVol,                -- base+0: gcoef/12
    mk2 4 38 base,           -- base+1: sqrt(Delta)*(gcoef/12)
    mkc cG,                  -- base+2: gcoef
    mk2 4 45 (base+2),       -- base+3: (8*mm1)*gcoef
    mk2 2 (base+1) (base+3), -- base+4: acc0
    mkc cNegG,               -- base+5: -gcoef
    mkc cfg.cB               -- base+6: B
  ]
  let negGIdx := base + 5
  let bIdx := base + 6
  let a0 := dihAccBlock (cfg.lmMask 0) true  0 negGIdx bIdx (base + 4) idx0 (base + 7)
  let c1 := base + 7 + a0.length
  let a1 := dihAccBlock (cfg.lmMask 1) false 1 negGIdx bIdx (c1 - 1) idx1 c1
  let c2 := c1 + a1.length
  let a2 := dihAccBlock (cfg.lmMask 2) false 2 negGIdx bIdx (c2 - 1) idx2 c2
  let c3 := c2 + a2.length
  let a3 := dihAccBlock (cfg.lmMask 3) false 3 negGIdx bIdx (c3 - 1) idx3 c3
  let c4 := c3 + a3.length
  let a4 := dihAccBlock (cfg.lmMask 4) false 4 negGIdx bIdx (c4 - 1) idx4 c4
  let c5 := c4 + a4.length
  let a5 := dihAccBlock (cfg.lmMask 5) false 5 negGIdx bIdx (c5 - 1) idx5 c5
  let c6 := c5 + a5.length
  let tBump : List (NNode 6) := if cfg.hasBump then bumpNodes (c6 - 1) c6 else []
  let curLin := c6 + tBump.length
  let accBeforeLin := curLin - 1
  let tLin : List (NNode 6) := [
    mk2 2 1 2,                   -- curLin+0: y1+y2
    mk2 2 4 5,                   -- curLin+1: y4+y5
    mk2 2 curLin (curLin+1),     -- curLin+2: y1+y2+y4+y5
    mkc cfg.cA,                  -- curLin+3: a
    mk2 4 0 (curLin+3),          -- curLin+4: y0*a
    mkc cfg.cBb,                 -- curLin+5: b
    mk2 4 (curLin+2) (curLin+5), -- curLin+6: (y1+y2+y4+y5)*b
    mk2 2 (curLin+4) (curLin+6), -- curLin+7: a*y0 + b*(...)
    mkc cfg.cC,                  -- curLin+8: c
    mk2 2 (curLin+7) (curLin+8), -- curLin+9: lin
    mk2 2 accBeforeLin (curLin+9) -- curLin+10: root!
  ]
  n0 ++ d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ tHead ++ a0 ++ a1 ++ a2 ++ a3 ++ a4 ++ a5 ++ tBump ++ tLin

def mkOxCert (cfg : OxDebtCfg) (lf : CompactLeaf) : NLICert 6 :=
  ⟨lf.lo, lf.hi, fun i => qrMid (lf.lo i) (lf.hi i), fun i => qrRad (lf.lo i) (lf.hi i),
   mkOxNodes cfg lf.sig lf.s0 lf.s1 lf.s2 lf.s3⟩

def wpOfLeaf (lf : CompactLeaf) : Fin 6 → PInt :=
  fun i => packQRup (qrRad (lf.lo i) (lf.hi i))

/-! ## 5. Batch leaf checker -/

def boxSubB (bSub bSup : CBox6) : Bool :=
  (List.finRange 6).all fun i =>
    (bSup.lo i).le (bSub.lo i) && (bSub.hi i).le (bSup.hi i)

def boxValidB (lo hi : Fin 6 → QR) : Bool :=
  (List.finRange 6).all fun i => (lo i).le (hi i)

noncomputable def checkCompactLeaf (cfg : OxDebtCfg) (root : CBox6) (lf : CompactLeaf) : Bool :=
  boxSubB ⟨lf.lo, lf.hi⟩ root &&
  boxValidB lf.lo lf.hi &&
  SymK2.pCheckFuseSymK2S oxLit7P (wpOfLeaf lf) (mkOxCert cfg lf)

noncomputable def checkLeafBatch (cfg : OxDebtCfg) (root : CBox6) (leaves : List CompactLeaf) : Bool :=
  leaves.all (checkCompactLeaf cfg root)

/-! ## 6. Generic root-box numeric checker (`BoxBounds` replacement) -/

/-- Exact rational lower bound on `deltaX4` for permutation `k` on box `root`,
using `deltaX4 = -(x3-x5)(x2-x6) + x1*(x2+x3+x5+x6 - x1 - 2*x4)` and `x_i = y_i^2`. -/
def dX4LowerQR (root : CBox6) (k : Nat) : QR :=
  let (i1, i2, i3, i4, i5, i6) := dihPerm k
  let xl (i : Nat) : QR :=
    if h : i < 6 then let v := root.lo ⟨i, h⟩; v.mul v else dZero
  let xh (i : Nat) : QR :=
    if h : i < 6 then let v := root.hi ⟨i, h⟩; v.mul v else dZero
  let a1 := (xh i3).sub (xl i5)
  let a2 := (xh i5).sub (xl i3)
  let aMax := a1.max a2
  let b1 := (xh i2).sub (xl i6)
  let b2 := (xh i6).sub (xl i2)
  let bMax := b1.max b2
  let prodLo := (aMax.mul bMax).neg
  let linLo := (((((xl i2).add (xl i3)).add (xl i5)).add (xl i6)).sub (xh i1)).sub
                ((⟨2, 0⟩ : QR).mul (xh i4))
  let x1Mul := if dZero.le linLo then (xl i1).mul linLo else (xh i1).mul linLo
  prodLo.add x1Mul

/-- Check `t_k < 1` on `root` given `Delta >= 50`: either `dX4LowerQR >= 0`, or
`dX4LowerQR^2 < 200 * (root.lo i1)^2` (since `4 * x1 * Delta >= 200 * x1`). -/
def checkDihShiftOKB (root : CBox6) (k : Nat) : Bool :=
  let (i1, _, _, _, _, _) := dihPerm k
  let d4 := dX4LowerQR root k
  let x1lo := if h : i1 < 6 then let v := root.lo ⟨i1, h⟩; v.mul v else dZero
  dZero.le d4 || (d4.mul d4).lt ((⟨200, 0⟩ : QR).mul x1lo)

/-- Generic Bool checker for all root-box analytic side-conditions:
1. `root` valid (`lo <= hi`) and `2 <= lo i` (all coords positive);
2. `root` contained in `dX_box_ge_wide`'s y-domain `[2.463, 2.6508] x [2, 2.8284]^5`
   (implies `Delta >= 50 > 0`);
3. `lmMask` matches `2*h0 = 63/25` on every axis;
4. All 6 dihedrals satisfy `t_k < 1` on `root` (justifies `shift_lo` anywhere in `root`). -/
def checkOxRootB (cfg : OxDebtCfg) (root : CBox6) : Bool :=
  boxValidB root.lo root.hi &&
  ((⟨2463, 999⟩ : QR).le (root.lo 0)) && ((root.hi 0).le ⟨26508, 9999⟩) &&
  ((List.finRange 6).all fun i =>
    (⟨2, 0⟩ : QR).le (root.lo i) &&
    (root.hi i).le ⟨28284, 9999⟩ &&
    (if cfg.lmMask i then (root.hi i).le ⟨63, 24⟩ else (⟨63, 24⟩ : QR).le (root.lo i))) &&
  ((List.range 6).all fun k => checkDihShiftOKB root k)

/-! ## 7. Compact V4 orbit cover tree (zero `Boxes.lean`) -/

/-- Pure-data M4b orbit cover tree: internal nodes store ONLY `(dim, cut)` —
child boxes are computed top-down; mirror leaves reference a cert leaf index + V4 perm. -/
inductive CompactTree where
  | cert (idx : Nat) : CompactTree
  | mirror (perm : Fin 3) (idx : Nat) : CompactTree
  | node (dim : Fin 6) (cut : QR) (l r : CompactTree) : CompactTree

def cOxIdx1 : Fin 6 → Fin 6 := vec6 0 2 1 3 5 4
def cOxIdx2 : Fin 6 → Fin 6 := vec6 0 4 5 3 1 2
def cOxIdx3 : Fin 6 → Fin 6 := vec6 0 5 4 3 2 1

def oxIdxOf : Fin 3 → Fin 6 → Fin 6
  | ⟨0, _⟩ => cOxIdx1
  | ⟨1, _⟩ => cOxIdx2
  | ⟨2, _⟩ => cOxIdx3

def cBoxPermSubB (p : Fin 6 → Fin 6) (bSub bSup : CBox6) : Bool :=
  (List.finRange 6).all fun i =>
    (bSup.lo i).le (bSub.lo (p i)) && (bSub.hi (p i)).le (bSup.hi i)

def boxSplitLeft (b : CBox6) (d : Fin 6) (c : QR) : CBox6 :=
  ⟨b.lo, fun i => if i = d then c else b.hi i⟩

def boxSplitRight (b : CBox6) (d : Fin 6) (c : QR) : CBox6 :=
  ⟨fun i => if i = d then c else b.lo i, b.hi⟩

def checkCompactTree (certBoxes : Array CBox6) : CBox6 → CompactTree → Bool
  | cur, .cert idx =>
      match certBoxes[idx]? with
      | some cb => boxSubB cur cb
      | none => false
  | cur, .mirror p idx =>
      match certBoxes[idx]? with
      | some cb => cBoxPermSubB (oxIdxOf p) cur cb
      | none => false
  | cur, .node d c l r =>
      checkCompactTree certBoxes (boxSplitLeft cur d c) l &&
      checkCompactTree certBoxes (boxSplitRight cur d c) r

end Kepler.Nli.Engines.OxCompact
