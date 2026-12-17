/-
Kepler.Nli.Tier1Diet.W64b5b.W6Flat56Core — Zero-Mathlib `FlatCoreV2` (`2^-56` `SI`/`SJet56`) Engine for Wave W6.

STRICT ZERO-MATHLIB MODULE: imports ONLY `MatanCore` and `LpCompact.FlatCore` (both pure `Init`).
Accelerates all 3 Wave W6 straggler shards (`W6_Qitnpea`, `W6_Wt0`, `W6_Wt1`):
1. `checkQitLeafFlat56` / `checkQitBatchFlat56`: rides `FlatCoreV2`'s `sEvalRoot56 true oxLit7S56` + `sSlackOk56`.
2. `siMatanPt56` / `siMatanInterval56` / `sMatanJet56`: pure-`Nat`/shift `2^-56` `OP_MATAN`
   reusing `FlatCoreV2`'s 1-step `atanLoNonNeg56`/`atanHiNonNeg56` (zero half-angle reductions!)
   for `x > 1/4` and short `2^-56` series (`N = 26` vs `40`, `50` vs `80`, `110` vs `190`) for `-3/4 < x ≤ 1/4`.
3. `evalWtFlat56`: direct 3D `SJet56` evaluator (mapping `(y4,y5,y6) → (0,1,2)` so `r3=r4=r5=none`,
   zero `NNode 6`, zero `Tree4`!) for `wtTargetFun m4 sub008`, with `checkWtTreeFlat56` +
   `checkWtTreeFlat56_{bisect,monoPin}_eq` micro-batching lemmas.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.MatanCore
public import Kepler.Nli.Engines.LpCompact.FlatCore
public import Kepler.Nli.Engines.RestCompact.Flat56Core

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 OxDebtCfg CompactLeaf
  boxValidB boxSubB boxSplitLeft boxSplitRight mkOxNodes)
open Kepler.Nli.Engines.LpCompact (pS56 pSNat56 natCeilShift56 natCeilDiv
  pFloorDiv pCeilDiv vec6Nat boxPinFace memSymPair cbox_ext
  FQI SI siAdd siSub siMul56 siNeg siToFQI siOne56
  atanLoNonNeg56 atanHiNonNeg56
  SBox56 SJet56 mkSBox56 sVB56 sSlackOk56 sJetToFlatJet6
  sAddJet56 sSubJet56 sMulJetK56 sMulJetS56 sSqrJet56 sInvJet56 sUnaryJet56
  mkFlatBox56 pSlackOk56 pCheckDualChol56 pCheckMonoDir56)
open Kepler.Nli.Engines.RestCompact (pEvalOxRootFlat56)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## 1. `W6_Qitnpea` `FlatCoreV2` Batch Checker -/

def checkQitLeafFlat56 (cfg : OxDebtCfg) (root : CBox6) (lf : CompactLeaf) : Bool :=
  let b : CBox6 := ⟨lf.lo, lf.hi⟩
  boxSubB b root &&
  boxValidB lf.lo lf.hi &&
  let fb := mkFlatBox56 b
  match pEvalOxRootFlat56 fb (mkOxNodes cfg lf.sig lf.s0 lf.s1 lf.s2 lf.s3) with
  | some r => pSlackOk56 fb r
  | none => false

def checkQitBatchFlat56 (cfg : OxDebtCfg) (root : CBox6) (leaves : List CompactLeaf) : Bool :=
  leaves.all (checkQitLeafFlat56 cfg root)

theorem checkQitBatchFlat56_append {cfg : OxDebtCfg} {root : CBox6}
    {l1 l2 : List CompactLeaf}
    (h1 : checkQitBatchFlat56 cfg root l1 = true)
    (h2 : checkQitBatchFlat56 cfg root l2 = true) :
    checkQitBatchFlat56 cfg root (l1 ++ l2) = true := by
  unfold checkQitBatchFlat56 at *
  rw [List.all_append, h1, h2]; rfl

/-! ## 2. Exact `2^-56` Constants & Pure-`Nat` `OP_MATAN` Evaluator -/

def qtrNat56 : Nat := 18014398509481984
def halfNat56 : Nat := 36028797018963968
def threeQtrNat56 : Nat := 54043195528445952
def qtrInt56 : Int := 18014398509481984
def threeQtrInt56 : Int := 54043195528445952

def siTwo56W6 : SI := .pos (2 * pSNat56) (2 * pSNat56)
def siFour56W6 : SI := .pos (4 * pSNat56) (4 * pSNat56)
def siHalf56W6 : SI := .pos halfNat56 halfNat56
def siQtr56W6 : SI := .pos qtrNat56 qtrNat56
def siSqrt2_56 : SI := .pos 101904826760412361 101904826760412362
def siSqrt2Half_56 : SI := .pos 50952413380206180 50952413380206181
def siTwoMm1Pi_56 : SI := .pos 46427476588681842 46427479377310732
def siGchi1_56 : SI := .pos 8968053024488273 8968054909071502
def siOne12_56 : SI := .pos 6004799503160661 6004799503160662
def siOne125_56 : SI := .pos 576460752303423 576460752303424
def si252_56 : SI := .pos 181585136975578398 181585136975578399

/-- Convert an `Int` bracket `(lo, hi)` (with `lo ≤ hi`) into sign-tagged `SI`. -/
def intBoundsToSI (lo hi : Int) : SI :=
  match lo, hi with
  | Int.ofNat 0, Int.ofNat 0 => .zero
  | Int.ofNat a, Int.ofNat b => .pos a b
  | Int.negSucc a, Int.negSucc b => .neg (a + 1) (b + 1)
  | Int.negSucc a, Int.ofNat b => .mix (a + 1) b
  | Int.ofNat a, Int.negSucc _ => .pos a a

/-- Fixed-step `Nat` Heron loop for `isqrt(v)`. Soundness does NOT depend on this loop:
`natSqrt56` checks `0 < slo && slo * slo ≤ v && v ≤ shi * shi` a posteriori! -/
def natHeronLoop (v : Nat) : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s =>
      if s == 0 then 1
      else natHeronLoop v n ((s + v / s) >>> 1)

/-- A-posteriori verifier for `natSqrt56`: independent of how `s1` was computed! -/
def natSqrt56Check (v s1 : Nat) : Option (Nat × Nat) :=
  let slo := if decide (s1 * s1 ≤ v) then s1 else s1 - 1
  let shi := if slo * slo == v then slo else slo + 1
  if decide (0 < slo) && decide (slo * slo ≤ v) && decide (v ≤ shi * shi) then
    some (slo, shi)
  else none

/-- A-posteriori-verified `2^-56` square root of `x > 0`:
returns `(slo, shi)` satisfying `0 < slo ∧ slo^2 ≤ x * 2^56 ∧ x * 2^56 ≤ shi^2`. -/
def natSqrt56 (x : Nat) : Option (Nat × Nat) :=
  if x == 0 then none
  else
    let v := x <<< 56
    let s0 := (x >>> 1) + halfNat56
    let s1 := natHeronLoop v 12 (if s0 == 0 then 1 else s0)
    natSqrt56Check v s1

/-- Forward alternating series loop at `2^-56` for `0 < x ≤ 1/4` (`k = 0..N`).
Uses pure-`Nat` power tracking `(plo * x) >>> 56` and `natCeilShift56 (phi * x)`. -/
def matanPosSeries56 (x : Nat) : Nat → Nat → Nat → Nat → Int → Int → Int → Int → Int → Int →
    (Int × Int) × (Int × Int) × (Int × Int) × Nat
  | 0, _, _, phi, flo, fhi, fplo, fphi, fpplo, fpphi =>
      ((flo, fhi), (fplo, fphi), (fpplo, fpphi), phi)
  | rem + 1, k, plo, phi, flo, fhi, fplo, fphi, fpplo, fpphi =>
      let d0 := 2 * k + 1
      let d1 := 2 * k + 3
      let d2 := 2 * k + 5
      let m1 := k + 1
      let m2 := (k + 2) * (k + 1)
      let t0lo : Int := Int.ofNat (plo / d0)
      let t0hi : Int := Int.ofNat (natCeilDiv phi d0)
      let t1lo : Int := Int.ofNat ((plo * m1) / d1)
      let t1hi : Int := Int.ofNat (natCeilDiv (phi * m1) d1)
      let t2lo : Int := Int.ofNat ((plo * m2) / d2)
      let t2hi : Int := Int.ofNat (natCeilDiv (phi * m2) d2)
      let (flo', fhi', fplo', fphi', fpplo', fpphi') :=
        if k % 2 == 0 then
          (flo + t0lo, fhi + t0hi, fplo - t1hi, fphi - t1lo, fpplo + t2lo, fpphi + t2hi)
        else
          (flo - t0hi, fhi - t0lo, fplo + t1lo, fphi + t1hi, fpplo - t2hi, fpphi - t2lo)
      let plo' := (plo * x) >>> 56
      let phi' := natCeilShift56 (phi * x)
      matanPosSeries56 x rem (k + 1) plo' phi' flo' fhi' fplo' fphi' fpplo' fpphi'

/-- Forward positive-term series loop at `2^-56` for `-3/4 < x < 0` (`r = -x ∈ (0, 3/4)`). -/
def matanNegSeries56 (r : Nat) : Nat → Nat → Nat → Nat → Int → Int → Int → Int → Int → Int →
    (Int × Int) × (Int × Int) × (Int × Int) × Nat
  | 0, _, _, phi, flo, fhi, fplo, fphi, fpplo, fpphi =>
      ((flo, fhi), (fplo, fphi), (fpplo, fpphi), phi)
  | rem + 1, k, plo, phi, flo, fhi, fplo, fphi, fpplo, fpphi =>
      let d0 := 2 * k + 1
      let d1 := 2 * k + 3
      let d2 := 2 * k + 5
      let m1 := k + 1
      let m2 := (k + 2) * (k + 1)
      let flo' := flo + Int.ofNat (plo / d0)
      let fhi' := fhi + Int.ofNat (natCeilDiv phi d0)
      let fplo' := fplo - Int.ofNat (natCeilDiv (phi * m1) d1)
      let fphi' := fphi - Int.ofNat ((plo * m1) / d1)
      let fpplo' := fpplo + Int.ofNat ((plo * m2) / d2)
      let fpphi' := fpphi + Int.ofNat (natCeilDiv (phi * m2) d2)
      let plo' := (plo * r) >>> 56
      let phi' := natCeilShift56 (phi * r)
      matanNegSeries56 r rem (k + 1) plo' phi' flo' fhi' fplo' fphi' fpplo' fpphi'

/-- Point evaluator for `(matan x, matan' x, matan'' x)` at `x / 2^56` (`x > -3/4`).
Uses `FlatCoreV2`'s 1-step `atanLoNonNeg56`/`atanHiNonNeg56` for `x > 1/4` (zero half-angle loops!)
and short pure-`Nat`-shift power series for `-3/4 < x ≤ 1/4`. -/
def siMatanPt56 (x : Int) : Option ((Int × Int) × (Int × Int) × (Int × Int)) :=
  if decide (x ≤ -threeQtrInt56) then none
  else if x == 0 then
    some ((pS56, pS56),
          (pFloorDiv (-pS56) 3, pCeilDiv (-pS56) 3),
          (pFloorDiv (2 * pS56) 5, pCeilDiv (2 * pS56) 5))
  else if decide (0 < x) && decide (x ≤ qtrInt56) then
    let xN := x.toNat
    let N : Nat := 26
    let ((flo, fhi), (fplo, fphi), (fpplo, fpphi), phi) :=
      matanPosSeries56 xN (N + 1) 0 pSNat56 pSNat56 0 0 0 0 0 0
    let k1 : Nat := N + 1
    let flo' := flo - Int.ofNat (natCeilDiv phi (2 * k1 + 1))
    let fphi' := fphi + Int.ofNat (natCeilDiv (phi * (k1 + 1)) (2 * k1 + 3))
    let fpplo' := fpplo - Int.ofNat (natCeilDiv (phi * (k1 + 2) * (k1 + 1)) (2 * k1 + 5))
    some ((flo', fhi), (fplo, fphi'), (fpplo', fpphi))
  else if decide (x < 0) then
    let rN := (-x).toNat
    let omr := pSNat56 - rN
    let N : Nat := if decide (rN ≤ qtrNat56) then 26 else if decide (rN ≤ halfNat56) then 50 else 110
    let ((flo, fhi), (fplo, fphi), (fpplo, fpphi), phi) :=
      matanNegSeries56 rN (N + 1) 0 pSNat56 pSNat56 0 0 0 0 0 0
    let k1 : Nat := N + 1
    let tail1 := natCeilDiv (phi <<< 56) omr
    let fhi' := fhi + Int.ofNat (natCeilDiv tail1 (2 * k1 + 1))
    let tail2 := natCeilDiv (tail1 <<< 56) omr
    let fplo' := fplo - Int.ofNat (natCeilDiv (tail2 * (k1 + 1)) (2 * k1 + 3))
    let tail3 := natCeilDiv (tail2 <<< 56) omr
    let fpphi' := fpphi + Int.ofNat (natCeilDiv (tail3 * (k1 + 2) * (k1 + 1)) (2 * k1 + 5))
    some ((flo, fhi'), (fplo', fphi), (fpplo, fpphi'))
  else
    -- x > 1/4: 1-step `natSqrt56` + `FlatCoreV2` `atanLoNonNeg56`/`atanHiNonNeg56`!
    let xN := x.toNat
    match natSqrt56 xN with
    | none => none
    | some (slo, shi) =>
      let atlo := atanLoNonNeg56 slo
      let athi := atanHiNonNeg56 shi
      let flo : Int := Int.ofNat ((atlo <<< 56) / shi)
      let fhi : Int := Int.ofNat (natCeilDiv (athi <<< 56) slo)
      let opx := pSNat56 + xN
      let invLo : Int := Int.ofNat ((pSNat56 <<< 56) / opx)
      let invHi : Int := Int.ofNat (natCeilDiv (pSNat56 <<< 56) opx)
      let twoXN := 2 * xN
      let twoX : Int := Int.ofNat twoXN
      let fplo := pFloorDiv ((invLo - fhi) * pS56) twoX
      let fphi := pCeilDiv ((invHi - flo) * pS56) twoX
      let opx2Lo := (opx * opx) >>> 56
      let opx2Hi := natCeilShift56 (opx * opx)
      let num35 := 3 * pSNat56 + 5 * xN
      let qLo : Int := Int.ofNat ((num35 <<< 56) / opx2Hi)
      let qHi : Int := Int.ofNat (natCeilDiv (num35 <<< 56) opx2Lo)
      let nlo := 3 * flo - qHi
      let nhi := 3 * fhi - qLo
      let fx2Lo : Int := Int.ofNat ((twoXN * twoXN) >>> 56)
      let fx2Hi : Int := Int.ofNat (natCeilShift56 (twoXN * twoXN))
      if decide (0 < fx2Lo) && decide (0 < opx2Lo) then
        let fpplo := if decide (0 ≤ nlo) then pFloorDiv (nlo * pS56) fx2Hi else pFloorDiv (nlo * pS56) fx2Lo
        let fpphi := if decide (0 ≤ nhi) then pCeilDiv (nhi * pS56) fx2Lo else pCeilDiv (nhi * pS56) fx2Hi
        some ((flo, fhi), (fplo, fphi), (fpplo, fpphi))
      else none

/-- Interval evaluator for `(matan, matan', matan'')` on `V : SI` (`V ⊂ (-3/4, ∞)`). -/
def siMatanInterval56 (V : SI) : Option (SI × SI × SI) :=
  let fq := siToFQI V
  if decide (fq.hi < fq.lo) then none
  else
    match siMatanPt56 fq.lo, siMatanPt56 fq.hi with
    | some ((_, faHi), (fpaLo, _), (_, fppaHi)), some ((fbLo, _), (_, fpbHi), (fppbLo, _)) =>
        if decide (fbLo ≤ faHi) && decide (fpaLo ≤ fpbHi) && decide (fppbLo ≤ fppaHi) then
          some (intBoundsToSI fbLo faHi, intBoundsToSI fpaLo fpbHi, intBoundsToSI fppbLo fppaHi)
        else none
    | _, _ => none

/-- Second-order `SJet56` rule for `OP_MATAN`. -/
def sMatanJet56 (sb : SBox56) (A : SJet56) : Option SJet56 :=
  match A with
  | .const v =>
      match siMatanInterval56 v with
      | some (Fv, _, _) => some (.const Fv)
      | none => none
  | _ =>
      match siMatanInterval56 A.val, siMatanInterval56 (sVB56 sb A) with
      | some (Fv, Fpv, _), some (_, Fpb, Fppb) =>
          some (sUnaryJet56 sb A Fv Fpv Fpb Fppb)
      | _, _ => none

/-! ## 3. Direct 3D `SJet56` Evaluator & Tree Checker for `W6_Wt0` and `W6_Wt1` -/

/-- Compress the 3 active coords `(y4, y5, y6)` (`3, 4, 5`) of a W6 `CBox6` into coords `(0, 1, 2)`
so `SBox56.a` has `a3 = a4 = a5 = false` (`r3 = r4 = r5 = none`, 6 Hessian entries instead of 21!). -/
def cbox3dOf6 (cur : CBox6) : CBox6 :=
  ⟨vec6 (cur.lo 3) (cur.lo 4) (cur.lo 5) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩,
   vec6 (cur.hi 3) (cur.hi 4) (cur.hi 5) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩⟩

def lam3dOf6 (lam : Fin 6 → Nat) : Fin 6 → Nat :=
  vec6Nat (lam 3) (lam 4) (lam 5) 0 0 0

def dim3dOf6 (d : Fin 6) : Option (Fin 6) :=
  match d.val with
  | 3 => some 0
  | 4 => some 1
  | 5 => some 2
  | _ => none

/-- Direct 3D `SJet56` evaluation of `wtSolTerm ya yb xa xb xc d`. -/
def evalWtSol56 (sb : SBox56) (ya yb xa xb xc d : SJet56) : Option SJet56 :=
  let sumY := sAddJet56 ya yb
  let halfSumY := sMulJetK56 sumY siHalf56W6
  let s2Plus := sAddJet56 (.const siSqrt2_56) halfSumY
  let term1 := sMulJetS56 sb (sMulJetS56 sb ya yb) s2Plus
  let term2 := sMulJetK56 (sSubJet56 (sAddJet56 xa xb) xc) siSqrt2Half_56
  let A := sAddJet56 term1 term2
  match sInvJet56 true sb A with
  | none => none
  | some invA =>
      let t := sMulJetS56 sb d (sMulJetK56 (sSqrJet56 sb invA) siQtr56W6)
      match sMatanJet56 sb t with
      | none => none
      | some mt => some (sMulJetS56 sb mt invA)

/-- Direct 3D `SJet56` evaluation of `wtDihTerm ya xa xb xc d`. -/
def evalWtDih56 (sb : SBox56) (ya xa xb xc d d4x : SJet56) : Option SJet56 :=
  let f := sMulJetS56 sb ya (sSubJet56 (sAddJet56 xb xc) xa)
  match sInvJet56 true sb f with
  | none => none
  | some invF =>
      let t := sMulJetS56 sb d4x (sSqrJet56 sb invF)
      match sMatanJet56 sb t with
      | none => none
      | some mt => some (sMulJetS56 sb (sMulJetK56 invF siTwo56W6) mt)

def evalWtFlat56Body (m4 sub008 : Bool) (sb : SBox56)
    (y4 y5 y6 x4 x5 x6 d d4x : SJet56) : Option SJet56 :=
  match evalWtSol56 sb y5 y4 x5 x4 x6 d with
  | none => none
  | some s1 =>
  match evalWtSol56 sb y6 y5 x6 x5 x4 d with
  | none => none
  | some s2 =>
  match evalWtSol56 sb y4 y6 x4 x6 x5 d with
  | none => none
  | some s3 =>
  match evalWtDih56 sb y4 x4 x5 x6 d d4x with
  | none => none
  | some d4 =>
  match evalWtDih56 sb y5 x5 x6 x4 d d4x with
  | none => none
  | some d5 =>
  match evalWtDih56 sb y6 x6 x4 x5 d d4x with
  | none => none
  | some d6 =>
      let acc0 := sSubJet56 (.const siOne12_56)
        (sMulJetK56 (sAddJet56 (sAddJet56 s1 s2) s3) siTwoMm1Pi_56)
      let w5 := sMulJetS56 sb (sSubJet56 (.const si252_56) y5) d5
      let w6 := sMulJetS56 sb (sSubJet56 (.const si252_56) y6) d6
      let wSum :=
        if m4 then sAddJet56 (sAddJet56 w5 w6) (sMulJetS56 sb (sSubJet56 (.const si252_56) y4) d4)
        else sAddJet56 w5 w6
      let acc1 := sAddJet56 acc0 (sMulJetK56 wSum siGchi1_56)
      let acc2 := if sub008 then sSubJet56 acc1 (sMulJetK56 d4 siOne125_56) else acc1
      some acc2

/-- Direct 3D `SJet56` evaluator for `wtTargetFun m4 sub008` on `sb = mkSBox56 (cbox3dOf6 cur)`. -/
def evalWtFlat56 (m4 sub008 : Bool) (sb : SBox56) : Option SJet56 :=
  let y4 : SJet56 := if sb.a.a0 then .lin sb.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const sb.c.c0
  let y5 : SJet56 := if sb.a.a1 then .lin sb.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const sb.c.c1
  let y6 : SJet56 := if sb.a.a2 then .lin sb.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const sb.c.c2
  let x4 := sSqrJet56 sb y4
  let x5 := sSqrJet56 sb y5
  let x6 := sSqrJet56 sb y6
  let sqSum := sAddJet56 (sAddJet56 (sSqrJet56 sb x4) (sSqrJet56 sb x5)) (sSqrJet56 sb x6)
  let x45 := sMulJetS56 sb x4 x5
  let pairSum := sAddJet56 (sAddJet56 x45 (sMulJetS56 sb x4 x6)) (sMulJetS56 sb x5 x6)
  let triple := sMulJetS56 sb x45 x6
  let d := sSubJet56 (sSubJet56 (sMulJetK56 pairSum siFour56W6) (sMulJetK56 sqSum siTwo56W6)) triple
  let d4x := sMulJetK56 d siFour56W6
  evalWtFlat56Body m4 sub008 sb y4 y5 y6 x4 x5 x6 d d4x

/-- Pure-kernel `FlatCoreV2` monotonicity check for `MatanTree.monoPin`. -/
def checkWtMonoStepFlat56 (m4 sub008 : Bool) (cur : CBox6) (dim : Fin 6) (toHi : Bool) : Bool :=
  if boxValidB cur.lo cur.hi then
    match dim3dOf6 dim with
    | none => false
    | some d3 =>
        let b3 := cbox3dOf6 cur
        match evalWtFlat56 m4 sub008 (mkSBox56 b3) with
        | some root => pCheckMonoDir56 (mkFlatBox56 b3) (sJetToFlatJet6 root) d3 toHi
        | none => false
  else false

/-- Pure-kernel `FlatCoreV2` cover tree verifier for W6 `wt0`/`wt1` (`MatanTree`). -/
def checkWtTreeFlat56 (m4 sub008 : Bool)
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → MatanTree → Bool
  | cur, .k2t =>
      if boxValidB cur.lo cur.hi then
        let sb := mkSBox56 (cbox3dOf6 cur)
        match evalWtFlat56 m4 sub008 sb with
        | some root => sSlackOk56 sb root
        | none => false
      else false
  | cur, .dualChol lam =>
      if boxValidB cur.lo cur.hi then
        let b3 := cbox3dOf6 cur
        match evalWtFlat56 m4 sub008 (mkSBox56 b3) with
        | some root => pCheckDualChol56 (mkFlatBox56 b3) (sJetToFlatJet6 root) (lam3dOf6 lam)
        | none => false
      else false
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkWtTreeFlat56 m4 sub008 symPairs (boxSplitLeft cur dim cut) l &&
      checkWtTreeFlat56 m4 sub008 symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi child =>
      if checkWtMonoStepFlat56 m4 sub008 cur dim toHi then
        let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
        checkWtTreeFlat56 m4 sub008 nsp (boxPinFace cur dim toHi) child
      else false
  | cur, .symPrune a b =>
      memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)

theorem checkWtTreeFlat56_bisect_eq
    {m4 sub008 : Bool} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : MatanTree}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkWtTreeFlat56 m4 sub008 symPairs bL l = true)
    (hr : checkWtTreeFlat56 m4 sub008 symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkWtTreeFlat56 m4 sub008 symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkWtTreeFlat56, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

theorem checkWtTreeFlat56_monoPin_eq
    {m4 sub008 : Bool} {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {toHi : Bool} {child : MatanTree}
    (bC : CBox6)
    (hstep : checkWtMonoStepFlat56 m4 sub008 cur dim toHi = true)
    (hch : checkWtTreeFlat56 m4 sub008
      (symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)) bC child = true)
    (hbC : bC = boxPinFace cur dim toHi := by exact Kepler.Nli.Engines.LpCompact.cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkWtTreeFlat56 m4 sub008 symPairs cur (.monoPin dim toHi child) = true := by
  subst hbC
  unfold checkWtTreeFlat56; dsimp only; rw [if_pos hstep]; exact hch

end Kepler.Nli.Tier1Diet.W64b5b
