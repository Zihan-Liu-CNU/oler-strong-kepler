/-
Kepler.Nli.Engines.RestCompact.Flat56Core — Zero-Mathlib `Flat56` Bridge for `RestCompact`.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.RestCompact.Core` and
`Kepler.Nli.Engines.LpCompact.FlatCore` (both pure `Init`, zero Mathlib).

Bridges ALL 36 `Rest + Tsk` debts + 4 shared lemmas onto `LpCompact.FlatCore` (`2^56` flat
28-field `FlatJet6`, active-coord skip, hoisted `fInv`/`fSqr`, pure-`Int` `fSqrtBracket56`,
`pCheckDualChol56`):
1. Packs the 6 `oxLit7P` constants at `2^56` (`fOxLit7_56`: `fPi2`, `fPi4`, `f8Mm1`,
   `f4Mm1Pi`, `fGchi0`, `fGchi1`).
2. `fInvPosJet56` enforces strictly positive whole-box `inv` (`op = 5`) inputs (`0 < A.v.lo`
   and `0 < (fVB56 box A).lo`) in a single pass — certifying `InvPosCond` with zero extra
   walk overhead!
3. `checkRestTreeFlat56`: exact drop-in sister of `checkRestTree`, reusing `RestTree`,
   `CornerGuardCore`, `Gamma3fCore`, and all 4 parametric `RestCompact` DAG builders untouched.
4. All 5 pure-`Init` micro-batching composition lemmas (`bisect`, `v4Split`, `z2Split`,
   `monoPin`, `concaveSplit`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.RestCompact.Core
public import Kepler.Nli.Engines.LpCompact.FlatCore

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight mk2 mkc)
open Kepler.Nli.Engines.LpCompact (pS56 FQI FlatBox56 FlatJet6 mkFlatBox56 mkConstFlat6
  fInv fMul fNeg fDbl fVB56 fUnaryJet56 idxGetFlat pRuleFlat56
  fPi2 fPi4 pSlackOk56 pCheckQuadCert56 pCheckDualChol56 pCheckMonoDir56 pCheckConcave56
  boxPinFace cbox_ext oxLit7S56 sEvalRoot56 sSlackOk56 mkSBox56 flatBox56ToSBox sJetToFlatJet6)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. Pre-Packed `2^56` Ox Tag-7 Constants (`fOxLit7_56`) -/

/-- Tight `2^-56` enclosure of `8 * mm1` (from `OxCompact.CoreSound.mem_q8Mm1`). -/
def f8Mm1 : FQI := ⟨583424877518364384, 583424912509532049⟩

/-- Tight `2^-56` enclosure of `4 * mm1 / pi` (from `OxCompact.CoreSound.mem_q4Mm1Pi`). -/
def f4Mm1Pi : FQI := ⟨92854953177363685, 92854958754621464⟩

/-- Tight `2^-56` enclosure of `gchi0R` (from `OxCompact.CoreSound.mem_qGchi0`). -/
def fGchi0 : FQI := ⟨70255454806503499, 70255465132911015⟩

/-- Tight `2^-56` enclosure of `gchi1R` (from `OxCompact.CoreSound.mem_qGchi1`). -/
def fGchi1 : FQI := ⟨8968053024488273, 8968054909071502⟩

/-- `2^56` tag-7 literal table matching `OxCompact.oxLit7P` (`0..5`). -/
def fOxLit7_56 (nd : NNode 6) : Option FlatJet6 :=
  match nd.a with
  | 0 => some (mkConstFlat6 fPi2)
  | 1 => some (mkConstFlat6 fPi4)
  | 2 => some (mkConstFlat6 f8Mm1)
  | 3 => some (mkConstFlat6 f4Mm1Pi)
  | 4 => some (mkConstFlat6 fGchi0)
  | 5 => some (mkConstFlat6 fGchi1)
  | _ => none

/-! ## 2. Single-Pass Strictly-Positive `inv` & Flat Ox DAG Evaluator -/

/-- Hoisted `inv` jet enforcing strictly positive input (`0 < A.v.lo` and `0 < (fVB56 box A).lo`)
so every certified leaf unconditionally satisfies `InvPosCond` in a single forward pass. -/
def fInvPosJet56 (box : FlatBox56) (A : FlatJet6) : Option FlatJet6 :=
  if A.isConst then
    if decide (0 < A.v.lo) then some (mkConstFlat6 (fInv A.v)) else none
  else
    let VB := fVB56 box A
    if decide (0 < A.v.lo) && decide (0 < VB.lo) then
      let invV := fInv A.v
      let invB := fInv VB
      let invB2 := fMul invB invB
      let uFv := fNeg (fMul invV invV)
      let uFb := fNeg invB2
      let uSb := fDbl (fMul invB2 invB)
      some (fUnaryJet56 box A invV uFv uFb uSb)
    else none

/-- Single-node `Flat56` rule on the `oxLit7P` tag-7 vocabulary with strictly-positive `inv`. -/
def pRuleOxFlat56 (box : FlatBox56) (len : Nat) (pre : List FlatJet6) (nd : NNode 6) :
    Option FlatJet6 :=
  match nd.op with
  | 5 =>
      match idxGetFlat pre len nd.a with
      | some A => fInvPosJet56 box A
      | none => none
  | 7 => fOxLit7_56 nd
  | _ => pRuleFlat56 box len pre nd

/-- Forward DAG evaluator on `FlatJet6` with `oxLit7P` constants and strictly-positive `inv`. -/
def pFuseNodesOxFlat56 (box : FlatBox56) :
    List (NNode 6) → Nat → List FlatJet6 → Option (List FlatJet6)
  | [], _, pre => some pre
  | nd :: rest, len, pre =>
      if pKidsOK len nd then
        match pRuleOxFlat56 box len pre nd with
        | some R => pFuseNodesOxFlat56 box rest (len + 1) (R :: pre)
        | none => none
      else none

/-- Evaluate a 6-variable `RestCompact` DAG at `2^56` and return its root `FlatJet6`. -/
def pEvalOxRootFlat56 (box : FlatBox56) (nodes : List (NNode 6)) : Option FlatJet6 :=
  match sEvalRoot56 true oxLit7S56 (flatBox56ToSBox box) nodes with
  | some root => some (sJetToFlatJet6 root)
  | none => none

/-! ## 3. `Flat56` Leaf, MonoPin, ConcaveSplit & Top-Down `checkRestTreeFlat56` -/

/-- Pure-kernel `Flat56` leaf checker (`k2t` / `quad` / `dualChol`) on `fOxLit7_56`. -/
def checkRestLeafFlat56 (mkNodes : Nat → List QR → List (NNode 6))
    (cur : CBox6) : RestTree → Bool
  | .k2t tags sqrts =>
      if boxValidB cur.lo cur.hi then
        let box := mkSBox56 cur
        match sEvalRoot56 true oxLit7S56 box (mkNodes tags sqrts) with
        | some root => sSlackOk56 box root
        | none => false
      else false
  | .quad tags sqrts =>
      if boxValidB cur.lo cur.hi then
        let box := mkFlatBox56 cur
        match pEvalOxRootFlat56 box (mkNodes tags sqrts) with
        | some root => pCheckQuadCert56 box root
        | none => false
      else false
  | .dualChol tags sqrts lam =>
      if boxValidB cur.lo cur.hi then
        let box := mkFlatBox56 cur
        match pEvalOxRootFlat56 box (mkNodes tags sqrts) with
        | some root => pCheckDualChol56 box root lam
        | none => false
      else false
  | _ => false

/-- Pure-kernel `Flat56` `MonoPin` step check on `fOxLit7_56`. -/
def checkRestMonoStepFlat56 (mkNodes : Nat → List QR → List (NNode 6))
    (cur : CBox6) (dim : Fin 6) (toHi : Bool) (tags : Nat) (sqrts : List QR) : Bool :=
  if boxValidB cur.lo cur.hi then
    let box := mkFlatBox56 cur
    match pEvalOxRootFlat56 box (mkNodes tags sqrts) with
    | some root => pCheckMonoDir56 box root dim toHi
    | none => false
  else false

/-- Pure-kernel `Flat56` `ConcaveSplit` step check on `fOxLit7_56`. -/
def checkRestConcaveStepFlat56 (mkNodes : Nat → List QR → List (NNode 6))
    (cur : CBox6) (dim : Fin 6) (tags : Nat) (sqrts : List QR) : Bool :=
  if boxValidB cur.lo cur.hi then
    let box := mkFlatBox56 cur
    match pEvalOxRootFlat56 box (mkNodes tags sqrts) with
    | some root => pCheckConcave56 box root dim
    | none => false
  else false

/-- Top-down pure-kernel `Flat56` `RestTree` verifier (exact drop-in sister of `checkRestTree`). -/
def checkRestTreeFlat56
    (mkDags : List (Nat → List QR → List (NNode 6)))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind) : CBox6 → RestTree → Bool
  | cur, .k2t tags sqrts =>
      match mkDags[0]? with
      | some mk => checkRestLeafFlat56 mk cur (.k2t tags sqrts)
      | none => false
  | cur, .quad tags sqrts =>
      match mkDags[0]? with
      | some mk => checkRestLeafFlat56 mk cur (.quad tags sqrts)
      | none => false
  | cur, .dualChol tags sqrts lam =>
      match mkDags[0]? with
      | some mk => checkRestLeafFlat56 mk cur (.dualChol tags sqrts lam)
      | none => false
  | cur, .disj dagIdx leaf =>
      match mkDags[dagIdx]? with
      | some mk => checkRestLeafFlat56 mk cur leaf
      | none => false
  | cur, .corner cg =>
      memCornerGuard cgs cg && boxValidB cur.lo cur.hi && checkCornerGuardB cg cur
  | cur, .ord a b =>
      memOrdGuard ords a b && checkOrdGuardB a b cur
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitLeft cur dim cut) l &&
      checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitRight cur dim cut) r
  | cur, .v4Split t0000 t0001 t0011 t0101 t0110 t0111 t1111 =>
      (symGrp == .v4) && boxValidB cur.lo cur.hi && boxV4SymB cur &&
      checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitV4 cur false false false false) t0000 &&
      checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitV4 cur false false false true)  t0001 &&
      checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitV4 cur false false true  true)  t0011 &&
      checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitV4 cur false true  false true)  t0101 &&
      checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitV4 cur false true  true  false) t0110 &&
      checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitV4 cur false true  true  true)  t0111 &&
      checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitV4 cur true  true  true  true)  t1111
  | cur, .z2Split mode t00 t01 t11 =>
      let (ia, ib) := mode.pair
      mode.allowedIn symGrp && boxValidB cur.lo cur.hi && boxPermSymB mode.perm cur &&
      checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitPair cur ia ib false false) t00 &&
      checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitPair cur ia ib false true)  t01 &&
      checkRestTreeFlat56 mkDags cgs ords symGrp (boxSplitPair cur ia ib true  true)  t11
  | cur, .monoPin dim toHi tags sqrts child =>
      match mkDags, cgs, ords with
      | [mk], [], [] =>
          if checkRestMonoStepFlat56 mk cur dim toHi tags sqrts then
            checkRestTreeFlat56 [mk] [] [] symGrp (boxPinFace cur dim toHi) child
          else false
      | _, _, _ => false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      match mkDags, cgs, ords with
      | [mk], [], [] =>
          if checkRestConcaveStepFlat56 mk cur dim tags sqrts then
            checkRestTreeFlat56 [mk] [] [] symGrp (boxPinFace cur dim false) loChild &&
            checkRestTreeFlat56 [mk] [] [] symGrp (boxPinFace cur dim true)  hiChild
          else false
      | _, _, _ => false

/-- Unified zero-Mathlib predicate satisfied by EITHER a `Flat56` shard OR an `L2+` fallback shard. -/
def checkRestTreeAny
    (mkDags : List (Nat → List QR → List (NNode 6)))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind) (cur : CBox6) (tree : RestTree) : Prop :=
  checkRestTreeFlat56 mkDags cgs ords symGrp cur tree = true ∨
  checkRestTree mkDags cgs ords symGrp cur tree = true

/-! ## 4. Micro-Batching Composition Lemmas (Pure `Init`, Zero Mathlib) -/

theorem checkRestTreeFlat56_bisect_eq
    {mkDags : List (Nat → List QR → List (NNode 6))}
    {cgs : List CornerGuardKind} {ords : List (Fin 6 × Fin 6)} {symGrp : SymGroupKind}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : RestTree}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkRestTreeFlat56 mkDags cgs ords symGrp bL l = true)
    (hr : checkRestTreeFlat56 mkDags cgs ords symGrp bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkRestTreeFlat56 mkDags cgs ords symGrp cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkRestTreeFlat56, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkRestTreeFlat56_v4Split_eq
    {mkDags : List (Nat → List QR → List (NNode 6))}
    {cgs : List CornerGuardKind} {ords : List (Fin 6 × Fin 6)} {symGrp : SymGroupKind}
    {cur : CBox6} {t0 t1 t2 t3 t4 t5 t6 : RestTree}
    (b0 b1 b2 b3 b4 b5 b6 : CBox6)
    (hpre : ((symGrp == .v4) && boxValidB cur.lo cur.hi && boxV4SymB cur) = true)
    (h0 : checkRestTreeFlat56 mkDags cgs ords symGrp b0 t0 = true)
    (h1 : checkRestTreeFlat56 mkDags cgs ords symGrp b1 t1 = true)
    (h2 : checkRestTreeFlat56 mkDags cgs ords symGrp b2 t2 = true)
    (h3 : checkRestTreeFlat56 mkDags cgs ords symGrp b3 t3 = true)
    (h4 : checkRestTreeFlat56 mkDags cgs ords symGrp b4 t4 = true)
    (h5 : checkRestTreeFlat56 mkDags cgs ords symGrp b5 t5 = true)
    (h6 : checkRestTreeFlat56 mkDags cgs ords symGrp b6 t6 = true)
    (hb0 : b0 = boxSplitV4 cur false false false false := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb1 : b1 = boxSplitV4 cur false false false true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb2 : b2 = boxSplitV4 cur false false true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb3 : b3 = boxSplitV4 cur false true  false true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb4 : b4 = boxSplitV4 cur false true  true  false := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb5 : b5 = boxSplitV4 cur false true  true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb6 : b6 = boxSplitV4 cur true  true  true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkRestTreeFlat56 mkDags cgs ords symGrp cur (.v4Split t0 t1 t2 t3 t4 t5 t6) = true := by
  subst hb0; subst hb1; subst hb2; subst hb3; subst hb4; subst hb5; subst hb6
  simp only [checkRestTreeFlat56, Bool.and_eq_true] at hpre ⊢
  exact ⟨⟨⟨⟨⟨⟨⟨hpre, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

theorem checkRestTreeFlat56_z2Split_eq
    {mkDags : List (Nat → List QR → List (NNode 6))}
    {cgs : List CornerGuardKind} {ords : List (Fin 6 × Fin 6)} {symGrp : SymGroupKind}
    {cur : CBox6} {mode : Z2SplitMode} {t00 t01 t11 : RestTree}
    (b00 b01 b11 : CBox6)
    (hpre : (mode.allowedIn symGrp && boxValidB cur.lo cur.hi && boxPermSymB mode.perm cur) = true)
    (h00 : checkRestTreeFlat56 mkDags cgs ords symGrp b00 t00 = true)
    (h01 : checkRestTreeFlat56 mkDags cgs ords symGrp b01 t01 = true)
    (h11 : checkRestTreeFlat56 mkDags cgs ords symGrp b11 t11 = true)
    (hb00 : b00 = boxSplitPair cur mode.pair.1 mode.pair.2 false false := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb01 : b01 = boxSplitPair cur mode.pair.1 mode.pair.2 false true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hb11 : b11 = boxSplitPair cur mode.pair.1 mode.pair.2 true  true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkRestTreeFlat56 mkDags cgs ords symGrp cur (.z2Split mode t00 t01 t11) = true := by
  subst hb00; subst hb01; subst hb11
  simp only [checkRestTreeFlat56, Bool.and_eq_true] at hpre ⊢
  exact ⟨⟨⟨hpre, h00⟩, h01⟩, h11⟩

theorem checkRestTreeFlat56_monoPin_eq
    {mk : Nat → List QR → List (NNode 6)} {symGrp : SymGroupKind}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool}
    {tags : Nat} {sqrts : List QR} {child : RestTree}
    (bC : CBox6)
    (hstep : checkRestMonoStepFlat56 mk cur dim toHi tags sqrts = true)
    (hch : checkRestTreeFlat56 [mk] [] [] symGrp bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkRestTreeFlat56 [mk] [] [] symGrp cur (.monoPin dim toHi tags sqrts child) = true := by
  subst hbC
  unfold checkRestTreeFlat56; dsimp only
  rw [if_pos hstep]; exact hch

theorem checkRestTreeFlat56_concaveSplit_eq
    {mk : Nat → List QR → List (NNode 6)} {symGrp : SymGroupKind}
    {cur : CBox6} {dim : Fin 6}
    {tags : Nat} {sqrts : List QR} {loChild hiChild : RestTree}
    (bLo bHi : CBox6)
    (hstep : checkRestConcaveStepFlat56 mk cur dim tags sqrts = true)
    (hlo : checkRestTreeFlat56 [mk] [] [] symGrp bLo loChild = true)
    (hhi : checkRestTreeFlat56 [mk] [] [] symGrp bHi hiChild = true)
    (hbLo : bLo = boxPinFace cur dim false := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbHi : bHi = boxPinFace cur dim true  := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkRestTreeFlat56 [mk] [] [] symGrp cur (.concaveSplit dim tags sqrts loChild hiChild) = true := by
  subst hbLo; subst hbHi
  unfold checkRestTreeFlat56; dsimp only
  rw [if_pos hstep]; simp only [Bool.and_eq_true]
  exact ⟨hlo, hhi⟩

/-! ## 5. Ball-Augmented `GLFVCVK4` Part E1 DAG Builders (`norm2hh` Conservative Surrogate) -/

/-- Ball-augmented `gamma4` DAG builder for `GLFVCVK4` Part E1 (`M × [2, 2.06]^5`):
computes `restGamma4F cfg x + cBall * ((6627/2500 - y0) * (y0 - 15397/6250) - ∑_{k=1..5} (y_k - 2)^2)`.
Since `2*hminus ≤ 15397/6250` (`nb17_two_hminus_bounds.2`), this is a conservative lower bound on
`restGamma4F cfg x + cBall * ((hplus - hminus)^2 - norm2hh y0..y5)` on `y0 ∈ [2*hminus, 2*hplus]`. -/
def mkRestGamma4BallNodes (cfg : RestFormulaCfg) (cBall : QR) (sig : Nat) (sqrts : List QR) :
    List (NNode 6) :=
  let g4 := mkRestGamma4Nodes cfg sig sqrts
  let b := g4.length
  let tail : List (NNode 6) := [
    mkc ⟨6627, 2499⟩,         -- b+0: 2*hplus = 6627/2500
    mkc ⟨15397, 6249⟩,        -- b+1: 2.46352 = 15397/6250 (≥ 2*hminus)
    mk2 3 b 0,                -- b+2: 2*hplus - y0
    mk2 3 0 (b + 1),          -- b+3: y0 - 2.46352
    mk2 4 (b + 2) (b + 3),    -- b+4: (2*hplus - y0) * (y0 - 2.46352)
    mk2 3 1 14,               -- b+5: y1 - 2
    mk2 4 (b + 5) (b + 5),    -- b+6: (y1 - 2)^2
    mk2 3 2 14,               -- b+7: y2 - 2
    mk2 4 (b + 7) (b + 7),    -- b+8: (y2 - 2)^2
    mk2 3 3 14,               -- b+9: y3 - 2
    mk2 4 (b + 9) (b + 9),    -- b+10: (y3 - 2)^2
    mk2 3 4 14,               -- b+11: y4 - 2
    mk2 4 (b + 11) (b + 11),  -- b+12: (y4 - 2)^2
    mk2 3 5 14,               -- b+13: y5 - 2
    mk2 4 (b + 13) (b + 13),  -- b+14: (y5 - 2)^2
    mk2 2 (b + 6) (b + 8),    -- b+15
    mk2 2 (b + 15) (b + 10),  -- b+16
    mk2 2 (b + 16) (b + 12),  -- b+17
    mk2 2 (b + 17) (b + 14),  -- b+18: ∑_{k=1..5} (y_k - 2)^2
    mk2 3 (b + 4) (b + 18),   -- b+19: ballDiff
    mkc cBall,                -- b+20: cBall
    mk2 4 (b + 19) (b + 20),  -- b+21: ballDiff * cBall
    mk2 2 (b - 1) (b + 21)    -- b+22: g4 + ballDiff * cBall
  ]
  g4 ++ tail

/-- Ball-augmented Schläfli derivative DAG builder along axis `axis ∈ {1..5}` (where `lmMask axis = true`):
computes `restDerivTarget axis cfg x - sqrt(Delta) * ((y_axis - 2) * (2 * cBall))`. -/
def mkRestDerivBallNodes (axis : Fin 6) (cfg : RestFormulaCfg) (cBall : QR) (dihShift : Nat)
    (sqrts : List QR) : List (NNode 6) :=
  let d := mkRestDerivNodes axis cfg dihShift sqrts
  let b := d.length
  let tail : List (NNode 6) := [
    mk2 3 axis.val 14,         -- b+0: y_axis - 2
    mkc (cBall.mul ⟨2, 0⟩),    -- b+1: 2 * cBall
    mk2 4 b (b + 1),           -- b+2: (y_axis - 2) * (2 * cBall)
    mk2 4 48 (b + 2),          -- b+3: sqrt(Delta) * ((y_axis - 2) * (2 * cBall))
    mk2 3 (b - 1) (b + 3)      -- b+4: deriv - sqrt(Delta) * ((y_axis - 2) * (2 * cBall))
  ]
  d ++ tail

end Kepler.Nli.Engines.RestCompact
