/-
Kepler.Nli.Masters.RestDagCore — Zero-Mathlib `FlatCore` DAG Builders for RM2_5400b_g3f, RM3b, RM5.
Exact node-for-node mirror of `gen_rest_flat56_seeds.py` using ONLY `DagBuilderCore` (`FlatCore`).
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Masters.DagBuilderCore

@[expose] public section

namespace Kepler.Nli.Masters

open OxI
open Kepler.Nli.Engines.OxCompact (vec6)

set_option autoImplicit false

/-- Helper `QR` from signed numerator and positive denominator `den ≥ 1`. -/
def mkQR (n : Int) (den : Nat) : QR := ⟨n, den - 1⟩

/-- The 6 dihedral permutations matching `DIH_PERMS` and `OxCompact.dihPerm`. -/
def restDihPerm (k : Nat) : Fin 6 → Fin 6 :=
  match k with
  | 0 => vec6 0 1 2 3 4 5
  | 1 => vec6 1 2 0 4 5 3
  | 2 => vec6 2 0 1 5 3 4
  | 3 => vec6 3 2 4 0 5 1
  | 4 => vec6 4 0 5 1 3 2
  | _ => vec6 5 0 4 2 3 1

/-- Rest derived constants built strictly from `lpPreludeNodes` (`pi`, `sol0`, `sqrt8`). -/
structure RestConsts where
  pi2 : Nat
  pi4 : Nat
  c8mm1 : Nat
  c4mm1_pi : Nat
  c8mm2_pi : Nat
  gchi0 : Nat
  gchi1 : Nat

def buildRestConsts : DagM RestConsts := do
  let pi := idxPi
  let sol0 := idxSol0
  let sq8 := idxSqrt8
  let cHalf ← dRat (mkQR 1 2)
  let pi2 ← dMul pi cHalf
  let cQuarter ← dRat (mkQR 1 4)
  let pi4 ← dMul pi cQuarter
  let c20 ← dRat (mkQR 20 1)
  let p4pi ← dMul idxC4 pi
  let p20s ← dMul c20 sol0
  let tau0 ← dSub p4pi p20s
  let invTau0 ← dInv tau0
  let invPi ← dInv pi
  let sSq8 ← dMul sol0 sq8
  let mm1 ← dMul sSq8 invTau0
  let c6 ← dRat (mkQR 6 1)
  let p6s ← dMul c6 sol0
  let d6s ← dSub p6s pi
  let num2 ← dMul d6s sq8
  let c12th ← dRat (mkQR 1 12)
  let den2 ← dMul c12th invTau0
  let mm2 ← dMul num2 den2
  let c8 ← dRat (mkQR 8 1)
  let c8mm1 ← dMul c8 mm1
  let p4m1 ← dMul idxC4 mm1
  let c4mm1_pi ← dMul p4m1 invPi
  let p8m2 ← dMul c8 mm2
  let c8mm2_pi ← dMul p8m2 invPi
  let c63_13 ← dRat (mkQR 63 13)
  let g0Sub ← dMul c63_13 c8mm2_pi
  let gchi0 ← dSub c4mm1_pi g0Sub
  let c25_13 ← dRat (mkQR 25 13)
  let gchi1 ← dMul c25_13 c8mm2_pi
  pure ⟨pi2, pi4, c8mm1, c4mm1_pi, c8mm2_pi, gchi0, gchi1⟩

/-- Pure polynomial `deltaX(x1..x6)` (18 nodes). -/
def buildDeltaOnly (xs : Fin 6 → Nat) : DagM Nat := do
  let x1 := xs 0; let x2 := xs 1; let x3 := xs 2
  let x4 := xs 3; let x5 := xs 4; let x6 := xs 5
  let a23 ← dAdd x2 x3; let a56 ← dAdd x5 x6; let a2356 ← dAdd a23 a56
  let a14 ← dAdd x1 x4; let s1 ← dSub a2356 a14
  let a13 ← dAdd x1 x3; let a46 ← dAdd x4 x6; let a1346 ← dAdd a13 a46
  let a25 ← dAdd x2 x5; let s2 ← dSub a1346 a25
  let a12 ← dAdd x1 x2; let a45 ← dAdd x4 x5; let a1245 ← dAdd a12 a45
  let a36 ← dAdd x3 x6; let s3 ← dSub a1245 a36
  let p14 ← dMul x1 x4; let t1 ← dMul p14 s1
  let p25 ← dMul x2 x5; let t2 ← dMul p25 s2
  let p36 ← dMul x3 x6; let t3 ← dMul p36 s3
  let p23 ← dMul x2 x3; let m1 ← dMul p23 x4
  let p13 ← dMul x1 x3; let m2 ← dMul p13 x5
  let p12 ← dMul x1 x2; let m3 ← dMul p12 x6
  let p45 ← dMul x4 x5; let m4 ← dMul p45 x6
  let t12 ← dAdd t1 t2; let t123 ← dAdd t12 t3
  let m12 ← dAdd m1 m2; let m34 ← dAdd m3 m4; let mAll ← dAdd m12 m34
  dSub t123 mAll

/-- `deltaX4` for a single dihedral permutation `p`. -/
def buildDx4Perm (xs : Fin 6 → Nat) (p : Fin 6 → Fin 6) : DagM Nat := do
  let xa := xs (p 0); let xb := xs (p 1); let xc := xs (p 2)
  let xd := xs (p 3); let xe := xs (p 4); let xf := xs (p 5)
  let sbc ← dAdd xb xc; let sef ← dAdd xe xf; let sbcef ← dAdd sbc sef
  let sad ← dAdd xa xd; let sp ← dSub sbcef sad
  let t0 ← dMul xa sp; let tbe ← dMul xb xe; let tcf ← dMul xc xf
  let tbecf ← dAdd tbe tcf; let pos ← dAdd t0 tbecf
  let tbc ← dMul xb xc; let tad ← dMul xa xd; let tef ← dMul xe xf
  let tadef ← dAdd tad tef; let neg ← dAdd tbc tadef
  dSub pos neg

/-- Build `deltaX` plus the 6 `dx4_by_dih` (`k = 0..5`) and `dxs` (`dxs j = ∂deltaX/∂x_j`). -/
def buildDeltaAndDxs (xs : Fin 6 → Nat) : DagM (Nat × (Fin 6 → Nat) × (Fin 6 → Nat)) := do
  let dNode ← buildDeltaOnly xs
  let dx0 ← buildDx4Perm xs (restDihPerm 0)
  let dx1 ← buildDx4Perm xs (restDihPerm 1)
  let dx2 ← buildDx4Perm xs (restDihPerm 2)
  let dx3 ← buildDx4Perm xs (restDihPerm 3)
  let dx4 ← buildDx4Perm xs (restDihPerm 4)
  let dx5 ← buildDx4Perm xs (restDihPerm 5)
  let dxByDih : Fin 6 → Nat := vec6 dx0 dx1 dx2 dx3 dx4 dx5
  -- restDihPerm k has opposite edge p 3: 0->3, 1->4, 2->5, 3->0, 4->1, 5->2
  let dxs : Fin 6 → Nat := vec6 dx3 dx4 dx5 dx0 dx1 dx2
  pure (dNode, dxByDih, dxs)

/-- `upsX(xa, xb, xc) = 2*(xa*xb + xb*xc + xc*xa) - (xa^2 + xb^2 + xc^2)`. -/
def buildUps (xa xb xc : Nat) : DagM Nat := do
  let ab ← dMul xa xb; let bc ← dMul xb xc; let ca ← dMul xc xa
  let s1 ← dAdd ab bc; let s2 ← dAdd s1 ca; let p2 ← dMul idxC2 s2
  let qa ← dMul xa xa; let qb ← dMul xb xb; let qc ← dMul xc xc
  let q1 ← dAdd qa qb; let sq ← dAdd q1 qc
  dSub p2 sq

/-- Shifted dihedral angle `dihY = pi/2 + atan(-dx4 / (y_edge * 2 * sqrt(D)))`. -/
def buildDihFromDx4 (yEdge dx4 twoSD sm pi2 pi4 : Nat) : DagM Nat := do
  let negDx ← dNeg dx4
  let den ← dMul yEdge twoSD
  let invDen ← dInv den
  let t ← dMul negDx invDen
  if sm == 0 then
    let at0 ← dAtan t
    dAdd pi2 at0
  else if sm == 1 then
    let num ← dAdd t idxC1
    let d1 ← dSub idxC1 t
    let id1 ← dInv d1
    let u ← dMul num id1
    let at1 ← dAtan u
    dAdd pi4 at1
  else
    let num ← dSub t idxC1
    let d1 ← dAdd idxC1 t
    let id1 ← dInv d1
    let u ← dMul num id1
    let p34 ← dAdd pi2 pi4
    let at2 ← dAtan u
    dAdd p34 at2

/-! ### 1. `deltaX > 0` -/

def buildDeltaPosM : DagM Nat :=
  buildDeltaOnly (vec6 6 7 8 9 10 11)

def mkDeltaPosAdapter : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag buildDeltaPosM sqrts

/-! ### 2. `H(x) = rhoX(x) - 8 * deltaX(x) > 0` (`rad2X > 2`) -/

def buildRad2Gt2M : DagM Nat := do
  let p14 ← dMul 6 9
  let p25 ← dMul 7 10
  let p36 ← dMul 8 11
  let a1 ← dMul p14 p25; let a2 ← dMul p14 p36; let a3 ← dMul p25 p36
  let s1 ← dAdd a1 a2; let s2 ← dAdd s1 a3; let pos ← dMul idxC2 s2
  let q1 ← dMul p14 p14; let q2 ← dMul p25 p25; let q3 ← dMul p36 p36
  let sq1 ← dAdd q1 q2; let sqAll ← dAdd sq1 q3
  let rho ← dSub pos sqAll
  let (dNode, _, _) ← buildDeltaAndDxs (vec6 6 7 8 9 10 11)
  let c8 ← dRat (mkQR 8 1)
  let d8 ← dMul c8 dNode
  dSub rho d8

def mkRad2Gt2Adapter : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag buildRad2Gt2M sqrts

/-! ### 3. `x1*x2*x6 - (4489/2500) * upsX(x1,x2,x6) > 0` (`eta_y(y1,y2,y6)^2 > 1.34^2`) -/

def buildEta126GtM : DagM Nat := do
  let p12 ← dMul 6 7
  let prod ← dMul p12 11
  let u ← buildUps 6 7 11
  let cEta ← dRat (mkQR 4489 2500)
  let rhs ← dMul cEta u
  dSub prod rhs

def mkEta126GtAdapter : Nat → List QR → List (NNode 6) :=
  fun _ sqrts => runDag buildEta126GtM sqrts

/-! ### 4. `gamma4fgcy / w + cC > 0` -/

def buildGamma4M (w : Nat) (lmMask : Fin 6 → Bool) (cC : QR) (sig : Nat) : DagM Nat := do
  let C ← buildRestConsts
  let (dNode, dxByDih, _) ← buildDeltaAndDxs (vec6 6 7 8 9 10 11)
  let sD ← dSqrt dNode
  let twoSD ← dMul idxC2 sD
  let d0 ← buildDihFromDx4 (restDihPerm 0 0).val (dxByDih 0) twoSD ((sig >>> 0) &&& 3) C.pi2 C.pi4
  let d1 ← buildDihFromDx4 (restDihPerm 1 0).val (dxByDih 1) twoSD ((sig >>> 2) &&& 3) C.pi2 C.pi4
  let d2 ← buildDihFromDx4 (restDihPerm 2 0).val (dxByDih 2) twoSD ((sig >>> 4) &&& 3) C.pi2 C.pi4
  let d3 ← buildDihFromDx4 (restDihPerm 3 0).val (dxByDih 3) twoSD ((sig >>> 6) &&& 3) C.pi2 C.pi4
  let d4 ← buildDihFromDx4 (restDihPerm 4 0).val (dxByDih 4) twoSD ((sig >>> 8) &&& 3) C.pi2 C.pi4
  let d5 ← buildDihFromDx4 (restDihPerm 5 0).val (dxByDih 5) twoSD ((sig >>> 10) &&& 3) C.pi2 C.pi4
  let dihs : Fin 6 → Nat := vec6 d0 d1 d2 d3 d4 d5
  let cG12 ← dRat (mkQR 1 (12 * w))
  let tVol ← dMul sD cG12
  let cG ← dRat (mkQR 1 w)
  let t8m ← dMul C.c8mm1 cG
  let mut acc ← dAdd tVol t8m
  let cNegG ← dRat (mkQR (-1) w)
  for k in List.finRange 6 do
    let wk ←
      if !lmMask k then
        dMul C.c4mm1_pi cNegG
      else
        let p ← dMul k.val C.gchi1
        let s ← dAdd C.gchi0 p
        dMul s cNegG
    let term ← dMul (dihs k) wk
    acc ← dAdd acc term
  if cC.n != 0 then
    let cNode ← dRat cC
    acc ← dAdd acc cNode
  pure acc

/-- Mode-validity guard so `mk tags sqrts ≠ []` guarantees each dihedral slot only uses
Möbius shift modes whose denominator sign holds globally on the root box:
`allowHi k = true` permits `sm ∈ {0, 2}` (`-1 < t`); `allowHi k = false` permits `sm ∈ {0, 1}` (`t < 1`). -/
def sigModeOK (allowHi : Fin 6 → Bool) (sig : Nat) : Bool :=
  (List.finRange 6).all fun k =>
    let sm := (sig >>> (2 * k.val)) &&& 3
    if allowHi k then sm == 0 || sm == 2 else sm == 0 || sm == 1

def mkGamma4Adapter (allowHi : Fin 6 → Bool) (w : Nat) (lmMask : Fin 6 → Bool) (cC : QR) :
    Nat → List QR → List (NNode 6) :=
  fun sig sqrts => if sigModeOK allowHi sig then runDag (buildGamma4M w lmMask cC sig) sqrts else []

/-! ### 5. Schläfli derivative `√Δ * ∂(gamma4/w)/∂y_axis > 0` (0-`atan` when `lmMask axis = false`!) -/

/-- Exact opposite-slot face & `dx` lookup matching `gen_rest_flat56_seeds.py` lines 253-273.
For each dihedral `k ≠ axis`, returns either `none` (opposite edge, slot = 3) or
`some (face, dxEdge)` where `face` is the sorted 3-tuple of edge indices and `dxEdge` is the `dxs` edge index. -/
def schlafliSlotInfo (axis k : Fin 6) : Option ((Nat × Nat × Nat) × Fin 6) :=
  let p := restDihPerm k.val
  let sort3 (a b c : Nat) : Nat × Nat × Nat :=
    let (a, b) := if a ≤ b then (a, b) else (b, a)
    let (b, c) := if b ≤ c then (b, c) else (c, b)
    let (a, b) := if a ≤ b then (a, b) else (b, a)
    (a, b, c)
  if p 3 == axis then none
  else if p 1 == axis then some (sort3 (p 0).val (p 1).val (p 5).val, p 2)
  else if p 2 == axis then some (sort3 (p 0).val (p 2).val (p 4).val, p 1)
  else if p 4 == axis then some (sort3 (p 0).val (p 2).val (p 4).val, p 5)
  else some (sort3 (p 0).val (p 1).val (p 5).val, p 4)

def buildDiffC (C : RestConsts) (w : Nat) (lmMask : Fin 6 → Bool) (axis k : Fin 6) : DagM Nat := do
  if lmMask k && lmMask axis then
    let cG ← dRat (mkQR 1 w)
    let p ← dMul C.gchi0 cG
    let d ← dSub k.val axis.val
    dMul p d
  else if !lmMask k && !lmMask axis then
    let cG ← dRat (mkQR 1 w)
    let p ← dMul C.c4mm1_pi cG
    let d ← dSub k.val axis.val
    dMul p d
  else if !lmMask k && lmMask axis then
    let d1 ← dSub k.val axis.val
    let t1 ← dMul C.gchi0 d1
    let ga ← dMul C.gchi1 axis.val
    let ch0 ← dRat (mkQR 63 25)
    let d2 ← dSub k.val ch0
    let t2 ← dMul ga d2
    let cG ← dRat (mkQR 1 w)
    let s ← dAdd t1 t2
    dMul cG s
  else
    let d1 ← dSub k.val axis.val
    let t1 ← dMul C.gchi0 d1
    let gk ← dMul C.gchi1 k.val
    let ch0 ← dRat (mkQR 63 25)
    let d2 ← dSub ch0 axis.val
    let t2 ← dMul gk d2
    let cG ← dRat (mkQR 1 w)
    let s ← dAdd t1 t2
    dMul cG s

def buildSchlafliM (axis : Fin 6) (w : Nat) (lmMask : Fin 6 → Bool) (sm : Nat) : DagM Nat := do
  let C ← buildRestConsts
  let (dNode, dxByDih, dxs) ← buildDeltaAndDxs (vec6 6 7 8 9 10 11)
  let cNegG ← dRat (mkQR (-1) w)
  let ydx ← dMul axis.val (dxs axis)
  let cG12 ← dRat (mkQR 1 (12 * w))
  let mut acc ← dMul ydx cG12
  -- Group face terms in exact insertion order matching Python dict!
  let mut faces : List ((Nat × Nat × Nat) × List Nat) := []
  for k in List.finRange 6 do
    if k != axis then
      let diffC ← buildDiffC C w lmMask axis k
      match schlafliSlotInfo axis k with
      | none =>
          let dk ← dMul diffC k.val
          let t ← dMul dk idxC2
          acc ← dAdd acc t
      | some (face, dxEdge) =>
          let ndc ← dNeg diffC
          let ndck ← dMul ndc k.val
          let term ← dMul ndck (dxs dxEdge)
          if faces.any (fun p => p.1 == face) then
            faces := faces.map (fun p => if p.1 == face then (p.1, p.2 ++ [term]) else p)
          else
            faces := faces ++ [(face, [term])]
  for (face, terms) in faces do
    match terms with
    | [] => pure ()
    | t0 :: ts =>
        let mut sNum := t0
        for t in ts do
          sNum ← dAdd sNum t
        let (ia, ib, ic) := face
        let u ← buildUps (6 + ia) (6 + ib) (6 + ic)
        let uInv ← dInv u
        let p1 ← dMul sNum uInv
        let p2 ← dMul p1 idxC2
        acc ← dAdd acc p2
  if lmMask axis then
    let sD ← dSqrt dNode
    let twoSD ← dMul idxC2 sD
    let dihA ← buildDihFromDx4 axis.val (dxByDih axis) twoSD sm C.pi2 C.pi4
    let sdDih ← dMul sD dihA
    let gc ← dMul C.gchi1 cNegG
    let t ← dMul sdDih gc
    acc ← dAdd acc t
  pure acc

def mkSchlafliAdapter (axis : Fin 6) (w : Nat) (lmMask : Fin 6 → Bool) :
    Nat → List QR → List (NNode 6) :=
  fun sm sqrts => if sm ≤ 1 then runDag (buildSchlafliM axis w lmMask sm) sqrts else []

/-! ### 6. 3D `gamma3f(y1, y2, y6, √2, lmfun) + cC > 0` (vars `0=y1, 1=y2, 5=y6`) -/

def buildGamma3fM (lm1 : Bool) (cC : QR) (sig : Nat) : DagM Nat := do
  let C ← buildRestConsts
  let cHalf ← dRat (mkQR 1 2)
  let r ← dMul cHalf idxSqrt8
  let ysT : Fin 6 → Nat := vec6 r r r 0 1 5
  let xsT : Fin 6 → Nat := vec6 idxC2 idxC2 idxC2 6 7 11
  let (dNode, dx4T, _) ← buildDeltaAndDxs xsT
  let sD ← dSqrt dNode
  let twoSD ← dMul idxC2 sD
  let d0 ← buildDihFromDx4 (ysT (restDihPerm 0 0)) (dx4T 0) twoSD ((sig >>> 0) &&& 3) C.pi2 C.pi4
  let d1 ← buildDihFromDx4 (ysT (restDihPerm 1 0)) (dx4T 1) twoSD ((sig >>> 2) &&& 3) C.pi2 C.pi4
  let d2 ← buildDihFromDx4 (ysT (restDihPerm 2 0)) (dx4T 2) twoSD ((sig >>> 4) &&& 3) C.pi2 C.pi4
  let d3 ← buildDihFromDx4 (ysT (restDihPerm 3 0)) (dx4T 3) twoSD ((sig >>> 6) &&& 3) C.pi2 C.pi4
  let d4 ← buildDihFromDx4 (ysT (restDihPerm 4 0)) (dx4T 4) twoSD ((sig >>> 8) &&& 3) C.pi2 C.pi4
  let d5 ← buildDihFromDx4 (ysT (restDihPerm 5 0)) (dx4T 5) twoSD ((sig >>> 10) &&& 3) C.pi2 C.pi4
  let sr01 ← dAdd d0 d1; let sumR ← dAdd sr01 d2
  let sy01 ← dAdd d3 d4; let sumY ← dAdd sy01 d5
  let twoSumY ← dMul idxC2 sumY
  let sumAll ← dAdd twoSumY sumR
  let c3 ← dRat (mkQR 3 1)
  let p3pi ← dMul c3 idxPi
  let sumSol ← dSub sumAll p3pi
  let c12th ← dRat (mkQR 1 12)
  let vol3r ← dMul sD c12th
  let cHalf2 ← dRat (mkQR 1 2)
  let c2mm1Pi ← dMul cHalf2 C.c4mm1_pi
  let lmTerm (yIdx dNode : Nat) : DagM Nat := do
    let c63 ← dRat (mkQR 63 13)
    let c25 ← dRat (mkQR 25 13)
    let py ← dMul c25 yIdx
    let lm ← dSub c63 py
    dMul lm dNode
  let lY2 ← lmTerm 1 d4
  let lY6 ← lmTerm 5 d5
  let lmSum ←
    if lm1 then do
      let lY1 ← lmTerm 0 d3
      let s26 ← dAdd lY2 lY6
      dAdd lY1 s26
    else
      dAdd lY2 lY6
  let v1 ← dMul c2mm1Pi sumSol
  let v2 ← dMul C.c8mm2_pi lmSum
  let vol3f ← dSub v1 v2
  let g3f ← dSub vol3r vol3f
  if cC.n != 0 then
    let cNode ← dRat cC
    dAdd g3f cNode
  else
    pure g3f

def mkGamma3fAdapter (lm1 : Bool) (cC : QR) : Nat → List QR → List (NNode 6) :=
  fun sig sqrts =>
    if sigModeOK (vec6 true true true false false false) sig then
      runDag (buildGamma3fM lm1 cC sig) sqrts
    else []

end Kepler.Nli.Masters
