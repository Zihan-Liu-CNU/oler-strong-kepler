/-
Kepler.Text.Local.QuadDirect.CertCoreQuad — Zero-Mathlib Tag-Guarded Adapters.

Imports ONLY `Kepler.Text.Local.QuadDirect.CertCore` (zero Mathlib).
Guards `mkIneq2G`, `mkIneq4aG`, `mkIneq4bG`, `mkIneq3G`, `mkIneq5G` with `tagsOkQuad`:
  - slot 0 (`dih1`, opposite long diagonal `y4`): `t0 ∈ {0, 2}` (only plain or `shift_hi`, valid for `t0 > -1`)
  - slots 1, 2 (`dih2`, `dih3`, opposite short edges `y5, y6`): `t1, t2 ∈ {0, 1}` (only plain or `shift_lo`, valid for `t1, t2 < 1`).
This eliminates impossible global `shift_lo` on `k=0` (where `t0 > 1`) and `shift_hi` on `k=1,2` (where `t1, t2 < -1`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Text.Local.QuadDirect.CertCore

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 boxValidB boxSplitLeft boxSplitRight)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false

def tagsOkQuad (sig : Nat) : Bool :=
  (sig % 4 == 0 || sig % 4 == 2) &&
  ((sig / 4) % 4 == 0 || (sig / 4) % 4 == 1) &&
  ((sig / 16) % 4 == 0 || (sig / 16) % 4 == 1)

def mkIneq2G (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkQuad tags then mkIneq2 tags sqrts else []

def mkIneq4aG (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkQuad tags then mkIneq4a tags sqrts else []

def mkIneq4bG (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkQuad tags then mkIneq4b tags sqrts else []

def mkIneq3G (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkQuad tags then mkIneq3 tags sqrts else []

def mkIneq5G (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  if tagsOkQuad tags then mkIneq5 tags sqrts else []

/-! ## Direct `SJet56` Evaluators & Tree Checker (Zero `NNode`/`Tree4` Overhead) -/

/-- Exact `2^56`-scaled `SI` integer constants (`2, 3, 4`). -/
def qSiTwo : SI := .pos 144115188075855872 144115188075855872
def qSiThree : SI := .pos 216172782113783808 216172782113783808
def qSiFour : SI := .pos 288230376151711744 288230376151711744

/-- Pre-packed `2^56`-scaled `SI` transcendental constants matching `lpLit7S56`. -/
def qSiPi2 : SI := .pos 113187804032455044 113187804032455045
def qSiPi4 : SI := .pos 56593902016227522 56593902016227523
noncomputable def qSiThreePi4 : SI := siMul56 qSiThree qSiPi4
def qSiPi : SI := .pos 226375608064910088 226375608064910089
def qSiSol0 : SI := .pos 39724313675525148 39724313963755525
def qSiRhoSlope : SI := .pos 24316618734433944 24316619011578537
def qSiHalfRhoSlope : SI := .pos 12158309367216972 12158309505789269

/-- Fast multiplication of 1-variable affine jet `av + s * (y_0 - c_0)` by `B : SJet56`. -/
noncomputable def qMulAff0 (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflate av (natCeilShift56 (wAbs box.w.w0 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56 av bv) ⟨siMul56 s bv, .zero, .zero, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg0 := siMul56 s bg.p0
      .full (siMul56 av bv)
        ⟨siAdd (siMul56 bg.p0 av) (siMul56 s bv), siMul56 bg.p1 av, siMul56 bg.p2 av,
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨siAdd sg0 sg0, siMul56 s bg.p1, .zero, siMul56 s bg.p2, .zero, .zero⟩,
         if box.a.a3 then some ⟨siMul56 s bg.p3, .zero, .zero, .zero⟩ else none,
         if box.a.a4 then some ⟨siMul56 s bg.p4, .zero, .zero, .zero, .zero⟩ else none,
         if box.a.a5 then some ⟨siMul56 s bg.p5, .zero, .zero, .zero, .zero, .zero⟩ else none⟩
  | .full bv bg be =>
      let PB := sPB56 box B; let b0 := be.r012; let sp0 := siMul56 s PB.p0
      .full (siMul56 av bv)
        ⟨siAdd (siMul56 bg.p0 av) (siMul56 s bv), siMul56 bg.p1 av, siMul56 bg.p2 av,
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨siAdd (siAdd (siMul56 b0.e00 VA) sp0) sp0,
          siAdd (siMul56 b0.e10 VA) (siMul56 s PB.p1), siMul56 b0.e11 VA,
          siAdd (siMul56 b0.e20 VA) (siMul56 s PB.p2), siMul56 b0.e21 VA, siMul56 b0.e22 VA⟩,
         if box.a.a3 then
           let rb := be.r3.getD sRow3Zero
           some ⟨siAdd (siMul56 rb.e30 VA) (siMul56 s PB.p3), siMul56 rb.e31 VA, siMul56 rb.e32 VA, siMul56 rb.e33 VA⟩
         else none,
         if box.a.a4 then
           let rb := be.r4.getD sRow4Zero
           some ⟨siAdd (siMul56 rb.e40 VA) (siMul56 s PB.p4), siMul56 rb.e41 VA, siMul56 rb.e42 VA, siMul56 rb.e43 VA, siMul56 rb.e44 VA⟩
         else none,
         if box.a.a5 then
           let rb := be.r5.getD sRow5Zero
           some ⟨siAdd (siMul56 rb.e50 VA) (siMul56 s PB.p5), siMul56 rb.e51 VA, siMul56 rb.e52 VA, siMul56 rb.e53 VA, siMul56 rb.e54 VA, siMul56 rb.e55 VA⟩
         else none⟩

/-- Fast multiplication of 1-variable affine jet `av + s * (y_1 - c_1)` by `B : SJet56`. -/
noncomputable def qMulAff1 (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflate av (natCeilShift56 (wAbs box.w.w1 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56 av bv) ⟨.zero, siMul56 s bv, .zero, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg1 := siMul56 s bg.p1
      .full (siMul56 av bv)
        ⟨siMul56 bg.p0 av, siAdd (siMul56 bg.p1 av) (siMul56 s bv), siMul56 bg.p2 av,
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨.zero, siMul56 s bg.p0, siAdd sg1 sg1, .zero, siMul56 s bg.p2, .zero⟩,
         if box.a.a3 then some ⟨.zero, siMul56 s bg.p3, .zero, .zero⟩ else none,
         if box.a.a4 then some ⟨.zero, siMul56 s bg.p4, .zero, .zero, .zero⟩ else none,
         if box.a.a5 then some ⟨.zero, siMul56 s bg.p5, .zero, .zero, .zero, .zero⟩ else none⟩
  | .full bv bg be =>
      let PB := sPB56 box B; let b0 := be.r012; let sp1 := siMul56 s PB.p1
      .full (siMul56 av bv)
        ⟨siMul56 bg.p0 av, siAdd (siMul56 bg.p1 av) (siMul56 s bv), siMul56 bg.p2 av,
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨siMul56 b0.e00 VA, siAdd (siMul56 b0.e10 VA) (siMul56 s PB.p0),
          siAdd (siAdd (siMul56 b0.e11 VA) sp1) sp1,
          siMul56 b0.e20 VA, siAdd (siMul56 b0.e21 VA) (siMul56 s PB.p2), siMul56 b0.e22 VA⟩,
         if box.a.a3 then
           let rb := be.r3.getD sRow3Zero
           some ⟨siMul56 rb.e30 VA, siAdd (siMul56 rb.e31 VA) (siMul56 s PB.p3), siMul56 rb.e32 VA, siMul56 rb.e33 VA⟩
         else none,
         if box.a.a4 then
           let rb := be.r4.getD sRow4Zero
           some ⟨siMul56 rb.e40 VA, siAdd (siMul56 rb.e41 VA) (siMul56 s PB.p4), siMul56 rb.e42 VA, siMul56 rb.e43 VA, siMul56 rb.e44 VA⟩
         else none,
         if box.a.a5 then
           let rb := be.r5.getD sRow5Zero
           some ⟨siMul56 rb.e50 VA, siAdd (siMul56 rb.e51 VA) (siMul56 s PB.p5), siMul56 rb.e52 VA, siMul56 rb.e53 VA, siMul56 rb.e54 VA, siMul56 rb.e55 VA⟩
         else none⟩

/-- Fast multiplication of 1-variable affine jet `av + s * (y_2 - c_2)` by `B : SJet56`. -/
noncomputable def qMulAff2 (box : SBox56) (av s : SI) (B : SJet56) : SJet56 :=
  let VA := siInflate av (natCeilShift56 (wAbs box.w.w2 s))
  match B with
  | .const .zero => .const .zero
  | .const bv => .lin (siMul56 av bv) ⟨.zero, .zero, siMul56 s bv, .zero, .zero, .zero⟩
  | .lin bv bg =>
      let sg2 := siMul56 s bg.p2
      .full (siMul56 av bv)
        ⟨siMul56 bg.p0 av, siMul56 bg.p1 av, siAdd (siMul56 bg.p2 av) (siMul56 s bv),
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨.zero, .zero, .zero, siMul56 s bg.p0, siMul56 s bg.p1, siAdd sg2 sg2⟩,
         if box.a.a3 then some ⟨.zero, .zero, siMul56 s bg.p3, .zero⟩ else none,
         if box.a.a4 then some ⟨.zero, .zero, siMul56 s bg.p4, .zero, .zero⟩ else none,
         if box.a.a5 then some ⟨.zero, .zero, siMul56 s bg.p5, .zero, .zero, .zero⟩ else none⟩
  | .full bv bg be =>
      let PB := sPB56 box B; let b0 := be.r012; let sp2 := siMul56 s PB.p2
      .full (siMul56 av bv)
        ⟨siMul56 bg.p0 av, siMul56 bg.p1 av, siAdd (siMul56 bg.p2 av) (siMul56 s bv),
         siMul56 bg.p3 av, siMul56 bg.p4 av, siMul56 bg.p5 av⟩
        ⟨⟨siMul56 b0.e00 VA, siMul56 b0.e10 VA, siMul56 b0.e11 VA,
          siAdd (siMul56 b0.e20 VA) (siMul56 s PB.p0), siAdd (siMul56 b0.e21 VA) (siMul56 s PB.p1),
          siAdd (siAdd (siMul56 b0.e22 VA) sp2) sp2⟩,
         if box.a.a3 then
           let rb := be.r3.getD sRow3Zero
           some ⟨siMul56 rb.e30 VA, siMul56 rb.e31 VA, siAdd (siMul56 rb.e32 VA) (siMul56 s PB.p3), siMul56 rb.e33 VA⟩
         else none,
         if box.a.a4 then
           let rb := be.r4.getD sRow4Zero
           some ⟨siMul56 rb.e40 VA, siMul56 rb.e41 VA, siAdd (siMul56 rb.e42 VA) (siMul56 s PB.p4), siMul56 rb.e43 VA, siMul56 rb.e44 VA⟩
         else none,
         if box.a.a5 then
           let rb := be.r5.getD sRow5Zero
           some ⟨siMul56 rb.e50 VA, siMul56 rb.e51 VA, siAdd (siMul56 rb.e52 VA) (siMul56 s PB.p5), siMul56 rb.e53 VA, siMul56 rb.e54 VA, siMul56 rb.e55 VA⟩
         else none⟩

/-- Top-level `SJet56` Cayley-Menger `deltaY` polynomial on `(x0..x5)`. -/
noncomputable def evalDeltaDirect56 (box : SBox56) (x0 x1 x2 x3 x4 x5 : SJet56) :
    SJet56 × SJet56 × SJet56 × SJet56 :=
  let a1 := sSubJet56 (sAddJet56 x1 x2) x3
  let a2 := sSubJet56 (sAddJet56 x0 x2) x4
  let a3 := sSubJet56 (sAddJet56 x0 x1) x5
  let xa1 := sMulJetS56 box x0 (sSqrJet56 box a1)
  let xa2 := sMulJetS56 box x1 (sSqrJet56 box a2)
  let xa3 := sMulJetS56 box x2 (sSqrJet56 box a3)
  let t4x := sMulJetS56 box (sMulJetK56 x0 qSiFour) (sMulJetS56 box x1 x2)
  let ta123 := sMulJetS56 box (sMulJetS56 box a1 a2) a3
  let delta := sSubJet56 (sAddJet56 t4x ta123) (sAddJet56 (sAddJet56 xa1 xa2) xa3)
  (delta, a1, a2, a3)

/-- Top-level `SJet56` Euler solid angle `sol = 2 * atan(sqrtD / (2 * eulerA))`. -/
noncomputable def evalSolDirect56 (box : SBox56) (y2 a1 a2 a3 sqrtD : SJet56) : Option SJet56 :=
  let my0 := qMulAff0 box box.c.c0 (if box.a.a0 then siOne56 else .zero)
  let my1 := qMulAff1 box box.c.c1 (if box.a.a1 then siOne56 else .zero)
  let my2 := qMulAff2 box box.c.c2 (if box.a.a2 then siOne56 else .zero)
  let eA2 := sAddJet56 (sMulJetK56 (my0 (my1 y2)) qSiTwo)
               (sAddJet56 (sAddJet56 (my0 a1) (my1 a2)) (my2 a3))
  match sInvJet56 true box eA2 with
  | none => none
  | some invEA2 =>
    match sAtanJet56 box (sMulJetS56 box sqrtD invEA2) with
    | none => none
    | some atSol => some (sMulJetK56 atSol qSiTwo)

/-- Top-level `SJet56` dihedral angle (`tag = 0`: pole-free `pi/2 + atan(t)`,
`tag = 1`: `pi/4 + atan((t+1)/(1-t))`, `tag = 2`: `3*pi/4 + atan((t-1)/(t+1))`). -/
noncomputable def evalDihDirect56 (box : SBox56) (tag : Nat) (S yTwoSqrtD xk xb xc xd xe xf : SJet56) :
    Option SJet56 :=
  let d4 := sAddJet56 (sMulJetS56 box (sSubJet56 xe xc) (sSubJet56 xb xf))
              (sMulJetS56 box xk (sSubJet56 (sSubJet56 S (sMulJetK56 xk qSiTwo)) (sMulJetK56 xd qSiThree)))
  match sInvJet56 true box yTwoSqrtD with
  | none => none
  | some invDen =>
    let t := sMulJetS56 box (sSubJet56 (.const .zero) d4) invDen
    if tag == 0 then
      match sAtanJet56 box t with
      | none => none
      | some atT => some (sAddJet56 (.const qSiPi2) atT)
    else if tag == 1 then
      match sInvJet56 true box (sSubJet56 (.const siOne56) t) with
      | none => none
      | some inv1mt =>
        match sAtanJet56 box (sMulJetS56 box (sAddJet56 t (.const siOne56)) inv1mt) with
        | none => none
        | some atT => some (sAddJet56 (.const qSiPi4) atT)
    else
      match sInvJet56 true box (sAddJet56 t (.const siOne56)) with
      | none => none
      | some invtp1 =>
        match sAtanJet56 box (sMulJetS56 box (sSubJet56 t (.const siOne56)) invtp1) with
        | none => none
        | some atT => some (sAddJet56 (.const qSiThreePi4) atT)

/-- Direct `SJet56` tetrahedron geometry `(sol, dih0, dih1, dih2)`. -/
noncomputable def evalTetraGeom56 (box : SBox56) (tags : Nat) (s0 s1 s2 s3 : QR) :
    Option (SJet56 × SJet56 × SJet56 × SJet56) :=
  let t0 := tags % 4
  let t1 := (tags / 4) % 4
  let t2 := (tags / 16) % 4
  let y0 : SJet56 := if box.a.a0 then .lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const box.c.c0
  let y1 : SJet56 := if box.a.a1 then .lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const box.c.c1
  let y2 : SJet56 := if box.a.a2 then .lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const box.c.c2
  let y3 : SJet56 := if box.a.a3 then .lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩ else .const box.c.c3
  let y4 : SJet56 := if box.a.a4 then .lin box.c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩ else .const box.c.c4
  let y5 : SJet56 := if box.a.a5 then .lin box.c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩ else .const box.c.c5
  let x0 := sSqrJet56 box y0; let x1 := sSqrJet56 box y1; let x2 := sSqrJet56 box y2
  let x3 := sSqrJet56 box y3; let x4 := sSqrJet56 box y4; let x5 := sSqrJet56 box y5
  let (delta, a1, a2, a3) := evalDeltaDirect56 box x0 x1 x2 x3 x4 x5
  match sSqrtJet56 box s0 s1 s2 s3 delta with
  | none => none
  | some sqrtD =>
    let S := sAddJet56 (sAddJet56 (sAddJet56 x0 x1) x2) (sAddJet56 (sAddJet56 x3 x4) x5)
    let twoSqrtD := sMulJetK56 sqrtD qSiTwo
    match evalSolDirect56 box y2 a1 a2 a3 sqrtD with
    | none => none
    | some sol =>
      match evalDihDirect56 box t0 S (qMulAff0 box box.c.c0 (if box.a.a0 then siOne56 else .zero) twoSqrtD) x0 x1 x2 x3 x4 x5 with
      | none => none
      | some dih0 =>
        match evalDihDirect56 box t1 S (qMulAff1 box box.c.c1 (if box.a.a1 then siOne56 else .zero) twoSqrtD) x1 x2 x0 x4 x5 x3 with
        | none => none
        | some dih1 =>
          match evalDihDirect56 box t2 S (qMulAff2 box box.c.c2 (if box.a.a2 then siOne56 else .zero) twoSqrtD) x2 x0 x1 x5 x3 x4 with
          | none => none
          | some dih2 => some (sol, dih0, dih1, dih2)

/-- Direct `SJet56` Euler-factored `taum + c0 + cy1*y1 + cy2*y2 + cy3*y3` evaluator. -/
noncomputable def evalEulerDirect56 (c0Eff cy1 cy2 cy3 : SI) (box : SBox56) (tags : Nat) (sqrts : List QR) :
    Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    match evalTetraGeom56 box tags s0 s1 s2 s3 with
    | none => none
    | some (sol, dih0, dih1, dih2) =>
      let s0' := if box.a.a0 then qSiRhoSlope else .zero
      let s1' := if box.a.a1 then qSiRhoSlope else .zero
      let s2' := if box.a.a2 then qSiRhoSlope else .zero
      let v0 := siMul56 (siSub box.c.c0 qSiTwo) qSiRhoSlope
      let v1 := siMul56 (siSub box.c.c1 qSiTwo) qSiRhoSlope
      let v2 := siMul56 (siSub box.c.c2 qSiTwo) qSiRhoSlope
      let main := sAddJet56 sol
                    (sAddJet56 (sAddJet56 (qMulAff0 box v0 s0' dih0) (qMulAff1 box v1 s1' dih1))
                               (qMulAff2 box v2 s2' dih2))
      let acc0 := sAddJet56 main (.const c0Eff)
      let y1 : SJet56 := if box.a.a1 then .lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const box.c.c1
      let y2 : SJet56 := if box.a.a2 then .lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const box.c.c2
      let y3 : SJet56 := if box.a.a3 then .lin box.c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩ else .const box.c.c3
      let acc1 := match cy1 with | .zero => acc0 | _ => sAddJet56 acc0 (sMulJetK56 y1 cy1)
      let acc2 := match cy2 with | .zero => acc1 | _ => sAddJet56 acc1 (sMulJetK56 y2 cy2)
      let acc3 := match cy3 with | .zero => acc2 | _ => sAddJet56 acc2 (sMulJetK56 y3 cy3)
      some acc3
  | _ => none

/-- Direct `SJet56` Lagrange-factored `0.5*taum + cDih*(dih1 - dih2 - dih3) + r1*(2*y0 - y1 - y2) + c0`. -/
noncomputable def evalLagrangeDirect56 (cHalfSub cTwoDih cR1 c0Eff : SI) (box : SBox56)
    (tags : Nat) (sqrts : List QR) : Option SJet56 :=
  match sqrts with
  | [s0, s1, s2, s3] =>
    match evalTetraGeom56 box tags s0 s1 s2 s3 with
    | none => none
    | some (sol, dih0, dih1, dih2) =>
      let s0' := if box.a.a0 then qSiHalfRhoSlope else .zero
      let s1' := if box.a.a1 then qSiHalfRhoSlope else .zero
      let s2' := if box.a.a2 then qSiHalfRhoSlope else .zero
      let v0 := siAdd (siMul56 (siSub box.c.c0 qSiTwo) qSiHalfRhoSlope) cTwoDih
      let v1 := siMul56 (siSub box.c.c1 qSiTwo) qSiHalfRhoSlope
      let v2 := siMul56 (siSub box.c.c2 qSiTwo) qSiHalfRhoSlope
      let main := sAddJet56 (sMulJetK56 sol cHalfSub)
                    (sAddJet56 (sAddJet56 (qMulAff0 box v0 s0' dih0) (qMulAff1 box v1 s1' dih1))
                               (qMulAff2 box v2 s2' dih2))
      let y0 : SJet56 := if box.a.a0 then .lin box.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const box.c.c0
      let y1 : SJet56 := if box.a.a1 then .lin box.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const box.c.c1
      let y2 : SJet56 := if box.a.a2 then .lin box.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const box.c.c2
      let lin := sMulJetK56 (sSubJet56 (sMulJetK56 y0 qSiTwo) (sAddJet56 y1 y2)) cR1
      some (sAddJet56 (sAddJet56 main (.const c0Eff)) lin)
  | _ => none

/-! ### Concrete Pre-Packed Direct Adapters for All 5 Sharded `QuadDirect` Families -/

noncomputable def c0EffIneq2 : SI := siSub (siPackQR56 ⟨-103, 999⟩) qSiSol0
noncomputable def c0EffIneq4a : SI := siSub (siPackQR56 ⟨-159408, 999999⟩) qSiSol0
noncomputable def c0EffIneq4b : SI := siSub (siPackQR56 ⟨-317592, 999999⟩) qSiSol0

noncomputable def cHalfSubQuadLag : SI := siPackQR56 ⟨13, 39⟩
noncomputable def cTwoDihQuadLag : SI := siPackQR56 ⟨7, 19⟩
noncomputable def cR1QuadLag : SI := siPackQR56 ⟨-3, 19⟩
noncomputable def c0EffIneq3 : SI :=
  siAdd (siSub (siSub .zero (siMul56 qSiSol0 (siPackQR56 ⟨1, 1⟩)))
               (siMul56 qSiPi (siPackQR56 ⟨7, 39⟩)))
        (siPackQR56 ⟨-467, 3999⟩)
noncomputable def c0EffIneq5 : SI :=
  siAdd (siSub (siSub .zero (siMul56 qSiSol0 (siPackQR56 ⟨1, 1⟩)))
               (siMul56 qSiPi (siPackQR56 ⟨7, 39⟩)))
        (siPackQR56 ⟨-487, 3999⟩)

noncomputable def evIneq2 : SBox56 → Nat → List QR → Option SJet56 :=
  evalEulerDirect56 c0EffIneq2 .zero .zero .zero

noncomputable def evIneq4a : SBox56 → Nat → List QR → Option SJet56 :=
  evalEulerDirect56 c0EffIneq4a (siPackQR56 ⟨-3, 39⟩) (siPackQR56 ⟨-3, 39⟩) (siPackQR56 ⟨3, 24⟩)

noncomputable def evIneq4b : SBox56 → Nat → List QR → Option SJet56 :=
  evalEulerDirect56 c0EffIneq4b (siPackQR56 ⟨3, 39⟩) (siPackQR56 ⟨3, 39⟩) (siPackQR56 ⟨-3, 24⟩)

noncomputable def evIneq3 : SBox56 → Nat → List QR → Option SJet56 :=
  evalLagrangeDirect56 cHalfSubQuadLag cTwoDihQuadLag cR1QuadLag c0EffIneq3

noncomputable def evIneq5 : SBox56 → Nat → List QR → Option SJet56 :=
  evalLagrangeDirect56 cHalfSubQuadLag cTwoDihQuadLag cR1QuadLag c0EffIneq5

/-! ### Direct Single-Evaluator Tree Checker (`checkQuadTreeDirect`) -/

noncomputable def checkQuadLeafDirect (ev : SBox56 → Nat → List QR → Option SJet56)
    (cur : CBox6) : LpTreeL2Plus → Bool
  | .k2t tags sqrts =>
      if boxValidB cur.lo cur.hi then
        let box := mkSBox56 cur
        match ev box tags sqrts with
        | some root => sSlackOk56 box root
        | none => false
      else false
  | .quad tags sqrts =>
      if boxValidB cur.lo cur.hi then
        let box := mkSBox56 cur
        match ev box tags sqrts with
        | some root => pCheckQuadCert56 (mkFlatBox56 cur) (sJetToFlatJet6 root)
        | none => false
      else false
  | .dualChol tags sqrts lam =>
      if boxValidB cur.lo cur.hi then
        let box := mkSBox56 cur
        match ev box tags sqrts with
        | some root => pCheckDualChol56 (mkFlatBox56 cur) (sJetToFlatJet6 root) lam
        | none => false
      else false
  | _ => false

noncomputable def checkQuadTreeDirect (ev : SBox56 → Nat → List QR → Option SJet56)
    (symPairs : List (Fin 6 × Fin 6)) : CBox6 → LpTreeL2Plus → Bool
  | cur, .k2t t s => checkQuadLeafDirect ev cur (.k2t t s)
  | cur, .quad t s => checkQuadLeafDirect ev cur (.quad t s)
  | cur, .dualChol t s l => checkQuadLeafDirect ev cur (.dualChol t s l)
  | cur, .bisect dim cut l r =>
      (cur.lo dim).le cut && cut.le (cur.hi dim) &&
      checkQuadTreeDirect ev symPairs (boxSplitLeft cur dim cut) l &&
      checkQuadTreeDirect ev symPairs (boxSplitRight cur dim cut) r
  | cur, .monoPin dim toHi tags sqrts child =>
      if boxValidB cur.lo cur.hi then
        let box := mkSBox56 cur
        match ev box tags sqrts with
        | some root =>
            if pCheckMonoDir56 (mkFlatBox56 cur) (sJetToFlatJet6 root) dim toHi then
              let nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
              checkQuadTreeDirect ev nsp (boxPinFace cur dim toHi) child
            else false
        | none => false
      else false
  | cur, .concaveSplit dim tags sqrts loChild hiChild =>
      if boxValidB cur.lo cur.hi then
        let box := mkSBox56 cur
        match ev box tags sqrts with
        | some root =>
            if pCheckConcave56 (mkFlatBox56 cur) (sJetToFlatJet6 root) dim then
              let nspLo := symPairs.filter (fun p => p.2 != dim)
              let nspHi := symPairs.filter (fun p => p.1 != dim)
              checkQuadTreeDirect ev nspLo (boxPinFace cur dim false) loChild &&
              checkQuadTreeDirect ev nspHi (boxPinFace cur dim true) hiChild
            else false
        | none => false
      else false
  | cur, .symPrune a b => memSymPair symPairs a b && (cur.hi b).lt (cur.lo a)
  | _, _ => false

theorem checkQuadTreeDirect_bisect_eq
    {ev : SBox56 → Nat → List QR → Option SJet56}
    {symPairs : List (Fin 6 × Fin 6)}
    {cur : CBox6} {dim : Fin 6} {cut : QR} {l r : LpTreeL2Plus}
    (bL bR : CBox6)
    (hc : ((cur.lo dim).le cut && cut.le (cur.hi dim)) = true)
    (hl : checkQuadTreeDirect ev symPairs bL l = true)
    (hr : checkQuadTreeDirect ev symPairs bR r = true)
    (hbL : bL = boxSplitLeft cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (hbR : bR = boxSplitRight cur dim cut := by exact cbox_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) :
    checkQuadTreeDirect ev symPairs cur (.bisect dim cut l r) = true := by
  subst hbL; subst hbR
  simp only [checkQuadTreeDirect, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨hc, hl⟩, hr⟩

end Kepler.Text.Local.QuadDirect
