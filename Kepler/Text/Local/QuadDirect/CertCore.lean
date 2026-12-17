/-
Kepler.Text.Local.QuadDirect.CertCore — Zero-Mathlib DAG builders for Pilot B4b.

STRICT ZERO-MATHLIB MODULE: imports ONLY `Kepler.Nli.Engines.LpCompact.FlatCore`.
Defines the two custom 6D DAG builders for our 4-triangle Lagrange decoupling:
  1. `mkLagrangeNum1Nodes`: `num1(0.5*rho(y1) + cDih, 0.5*rho(y2) - cDih, 0.5*rho(y3) - cDih, u, v, w)`
     (0-atan, 0-sqrt — certifies parabolic y4-unimodality at y4 = 3.00 and y4 = 3.05).
  2. `mkLagrangeTaumNodes`: `(0.5 - cDih)*sol + (0.5*w1 + 2*cDih)*dih1 + 0.5*w2*dih2 + 0.5*w3*dih3
       - 0.5*sol0 - cDih*pi + c0 + r1*(2*y1 - y2 - y3)`
     (equals `0.5*taum + cDih*(dih1 - dih2 - dih3) + r1*(2*y1 - y2 - y3) + c0`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCore

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-- Zero-`atan`, zero-`sqrt` DAG for `num1(0.5*rho(y0)+cDih, 0.5*rho(y1)-cDih, 0.5*rho(y2)-cDih, u, v, w)`. -/
def mkLagrangeNum1Nodes (cDih : QR) : List (NNode 6) :=
  let p0 := lpPreludeNodes                     -- 0..23
  let bu := xrrBlock 1 2 3 24                  -- 24..30, u = 30
  let bv := xrrBlock 0 2 4 31                  -- 31..37, v = 37
  let bw := xrrBlock 0 1 5 38                  -- 38..44, w = 44
  let br1 := rhoBlock 0 45                     -- 45..47, r1 = 47
  let br2 := rhoBlock 1 48                     -- 48..50, r2 = 50
  let br3 := rhoBlock 2 51                     -- 51..53, r3 = 53
  let be : List (NNode 6) := [
    mkc ⟨1, 1⟩,                                -- 54: 1/2
    mkc cDih,                                  -- 55: cDih
    mk2 4 47 54,                               -- 56: 0.5*rho1
    mk2 2 56 55,                               -- 57: e1 = 0.5*rho1 + cDih
    mk2 4 50 54,                               -- 58: 0.5*rho2
    mk2 3 58 55,                               -- 59: e2 = 0.5*rho2 - cDih
    mk2 4 53 54,                               -- 60: 0.5*rho3
    mk2 3 60 55                                -- 61: e3 = 0.5*rho3 - cDih
  ]
  -- 62..78: num1(e1, e2, e3, u, v, w) = 4 * (u * ((16-u)*e1 - (8-v)*e2 - (8-w)*e3) - 8*(v-w)*(e2-e3))
  let body : List (NNode 6) := [
    mkc ⟨8, 0⟩,                                -- 62: 8
    mkc ⟨16, 0⟩,                               -- 63: 16
    mk2 3 63 30,                               -- 64: 16 - u
    mk2 3 62 37,                               -- 65: 8 - v
    mk2 3 62 44,                               -- 66: 8 - w
    mk2 4 64 57,                               -- 67: (16 - u)*e1
    mk2 4 65 59,                               -- 68: (8 - v)*e2
    mk2 4 66 61,                               -- 69: (8 - w)*e3
    mk2 3 67 68,                               -- 70
    mk2 3 70 69,                               -- 71
    mk2 4 30 71,                               -- 72: u * (...)
    mk2 3 37 44,                               -- 73: v - w
    mk2 3 59 61,                               -- 74: e2 - e3
    mk2 4 73 74,                               -- 75: (v - w)*(e2 - e3)
    mk2 4 75 62,                               -- 76: 8*(v - w)*(e2 - e3)
    mk2 3 72 76,                               -- 77: inner
    mk2 4 77 16                                -- 78: num1
  ]
  p0 ++ bu ++ bv ++ bw ++ br1 ++ br2 ++ br3 ++ be ++ body

/-- Euler-factored DAG for `0.5*taum + cDih*(dih1 - dih2 - dih3) + r1*(2*y0 - y1 - y2) + c0`. -/
def mkLagrangeTaumNodes (cDih r1 c0 : QR) (sig : Nat) (s0 s1 s2 s3 : QR) : List (NNode 6) :=
  let t0 := sig % 4
  let t1 := (sig / 4) % 4
  let t2 := (sig / 16) % 4
  let p0 := lpPreludeNodes                     -- 0..23 (14=2, 19=pi, 20=sol0, 22=rhoSlope)
  let bd := lpDeltaBlock s0 s1 s2 s3 24        -- 24..50 (a1=25, a2=29, a3=33, sqrtD=45, S=49, 2*sqrtD=50)
  let bSol : List (NNode 6) := [
    mk2 4 1 2,                                 -- 51: y1*y2
    mk2 4 0 51,                                -- 52: y0*y1*y2
    mk2 4 52 14,                               -- 53: 2*y0*y1*y2
    mk2 4 0 25,                                -- 54: y0*a1
    mk2 4 1 29,                                -- 55: y1*a2
    mk2 2 54 55,                               -- 56: y0*a1 + y1*a2
    mk2 4 2 33,                                -- 57: y2*a3
    mk2 2 56 57,                               -- 58: y0*a1 + y1*a2 + y2*a3
    mk2 2 53 58,                               -- 59: 2*eulerA
    mk2 5 59 0,                                -- 60: inv(2*eulerA)
    mk2 4 45 60,                               -- 61: sqrtD * inv(2*eulerA)
    mk2 11 61 0,                               -- 62: atan(...)
    mk2 4 62 14                                -- 63: sol = 2*atan(...)
  ]
  let b0 := 64
  let d0 := lpDihBlock 0 t0 b0; let idx0 := b0 + d0.length - 1
  let b1 := b0 + d0.length
  let d1 := lpDihBlock 1 t1 b1; let idx1 := b1 + d1.length - 1
  let b2 := b1 + d1.length
  let d2 := lpDihBlock 2 t2 b2; let idx2 := b2 + d2.length - 1
  let b := b2 + d2.length
  let bTail : List (NNode 6) := [
    mkc ⟨1, 1⟩,                                -- b+0: 1/2
    mkc cDih,                                  -- b+1: cDih
    mk2 3 b (b+1),                             -- b+2: 1/2 - cDih
    mk2 4 (b+1) 14,                            -- b+3: 2*cDih
    mk2 3 0 14,                                -- b+4: y0 - 2
    mk2 4 (b+4) 22,                            -- b+5: (y0 - 2)*rhoSlope
    mk2 4 (b+5) b,                             -- b+6: 0.5*(y0 - 2)*rhoSlope
    mk2 2 (b+6) (b+3),                         -- b+7: 0.5*w0 + 2*cDih
    mk2 3 1 14,                                -- b+8: y1 - 2
    mk2 4 (b+8) 22,                            -- b+9: w1
    mk2 4 (b+9) b,                             -- b+10: 0.5*w1
    mk2 3 2 14,                                -- b+11: y2 - 2
    mk2 4 (b+11) 22,                           -- b+12: w2
    mk2 4 (b+12) b,                            -- b+13: 0.5*w2
    mk2 4 63 (b+2),                            -- b+14: sol * (0.5 - cDih)
    mk2 4 idx0 (b+7),                          -- b+15: dih0 * (0.5*w0 + 2*cDih)
    mk2 4 idx1 (b+10),                         -- b+16: dih1 * 0.5*w1
    mk2 4 idx2 (b+13),                         -- b+17: dih2 * 0.5*w2
    mk2 2 (b+15) (b+16),                       -- b+18
    mk2 2 (b+18) (b+17),                       -- b+19
    mk2 2 (b+14) (b+19),                       -- b+20: main
    mk2 4 20 b,                                -- b+21: sol0 * 0.5
    mk2 4 19 (b+1),                            -- b+22: pi * cDih
    mk2 3 (b+20) (b+21),                       -- b+23
    mk2 3 (b+23) (b+22),                       -- b+24
    mkc c0,                                    -- b+25: c0
    mk2 2 (b+24) (b+25),                       -- b+26
    mk2 4 0 14,                                -- b+27: y0 * 2
    mk2 2 1 2,                                 -- b+28: y1 + y2
    mk2 3 (b+27) (b+28),                       -- b+29: 2*y0 - (y1 + y2)
    mkc r1,                                    -- b+30: r1
    mk2 4 (b+29) (b+30),                       -- b+31: r1*(2*y0 - y1 - y2)
    mk2 2 (b+26) (b+31)                        -- b+32: final result
  ]
  p0 ++ bd ++ bSol ++ d0 ++ d1 ++ d2 ++ bTail

/-! ## Concrete DAG Adapters for All 11 Pilot Certificates -/

def mkCleanY4 (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkCleanDerivNodes 0 false ⟨0, 0⟩

def mkDirtyY1 (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [s0, s1, s2, s3] => mkDirtyDerivNodes 0 false ⟨0, 0⟩ tags s0 s1 s2 s3
  | _ => []

def mkCleanY5 (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkCleanDerivNodes 1 false ⟨0, 0⟩

def mkCleanY6 (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkCleanDerivNodes 2 false ⟨0, 0⟩

def mkLagNum1 (_ : Nat) (_ : List QR) : List (NNode 6) :=
  mkLagrangeNum1Nodes ⟨7, 39⟩

def mkIneq2 (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [s0, s1, s2, s3] =>
      mkEulerTaumNodes ⟨0, 0⟩ ⟨-103, 999⟩
        (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩) tags s0 s1 s2 s3
  | _ => []

def mkIneq4a (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [s0, s1, s2, s3] =>
      mkEulerTaumNodes ⟨0, 0⟩ ⟨-159408, 999999⟩
        (vec6 ⟨0, 0⟩ ⟨-3, 39⟩ ⟨-3, 39⟩ ⟨3, 24⟩ ⟨0, 0⟩ ⟨0, 0⟩) tags s0 s1 s2 s3
  | _ => []

def mkIneq4b (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [s0, s1, s2, s3] =>
      mkEulerTaumNodes ⟨0, 0⟩ ⟨-317592, 999999⟩
        (vec6 ⟨0, 0⟩ ⟨3, 39⟩ ⟨3, 39⟩ ⟨-3, 24⟩ ⟨0, 0⟩ ⟨0, 0⟩) tags s0 s1 s2 s3
  | _ => []

def mkIneq3 (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [s0, s1, s2, s3] =>
      mkLagrangeTaumNodes ⟨7, 39⟩ ⟨-3, 19⟩ ⟨-467, 3999⟩ tags s0 s1 s2 s3
  | _ => []

def mkIneq5 (tags : Nat) (sqrts : List QR) : List (NNode 6) :=
  match sqrts with
  | [s0, s1, s2, s3] =>
      mkLagrangeTaumNodes ⟨7, 39⟩ ⟨-3, 19⟩ ⟨-487, 3999⟩ tags s0 s1 s2 s3
  | _ => []

end Kepler.Text.Local.QuadDirect
