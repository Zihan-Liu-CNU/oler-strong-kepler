/-
Kepler.Nli.T11Direct.K2DerivDag — lane `t11-direct-20-close-w1` (2026-12-10).

Strictly ZERO-Mathlib (`Init` + `K2Core` only) 5D DAG builder for exact `∂taum/∂y5`
derivative bounds on `9563139965_d` (`y4 = 3` fixed, 0 `atan` nodes, 1 `sqrt` node).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; pure `Init` only.
-/
module

public import Kepler.Nli.Certs.T11Direct.K2Core

@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.T11Direct.K2DerivDag

open Kepler.Nli.T11Direct.K2Core

/-- Push `xrr(ya, yb, √xc) = 4 * (xc - (ya - yb)^2) / (ya * yb)` (8 nodes; head at `off + 7`). -/
def pushXrr (off ya yb xc : Nat) : List CNode :=
  [ nSub ya yb,                  -- off + 0: ya - yb
    nMul (off + 0) (off + 0),    -- off + 1: (ya - yb)^2
    nSub xc (off + 1),           -- off + 2: xc - (ya - yb)^2
    nCst ⟨4, 0⟩,                 -- off + 3: 4
    nMul (off + 3) (off + 2),    -- off + 4: 4*(xc - (ya - yb)^2)
    nMul ya yb,                  -- off + 5: ya*yb
    nInv (off + 5),              -- off + 6: (ya*yb)⁻¹
    nMul (off + 4) (off + 6) ]   -- off + 7: xrr

/-- 5D DAG (variables `0=y1, 1=y2, 2=y3, 3=y5, 4=y6`, with `y4 = 3` fixed) evaluating
`if upper then twoM * u5 * (16 - u5) * √Δ - num1(ρ₂,ρ₃,ρ₁,u₅,u₆,u₄) * y2 * y5
          else num1(ρ₂,ρ₃,ρ₁,u₅,u₆,u₄) * y2 * y5 - twoM * u5 * (16 - u5) * √Δ`. -/
def mk9563dDerivDag5D (twoM : CQR) (upper : Bool) (sq : SqHint) : List CNode :=
  [ nVar 0, nVar 1, nVar 2, nVar 3, nVar 4,
    nMul 0 0, nMul 1 1, nMul 2 2, nCst ⟨9, 0⟩, nMul 3 3, nMul 4 4 ] ++
  pushDelta 11 5 6 7 8 9 10 ++
  [ nSqrt 45 sq.s0 sq.s1 sq.s2 sq.s3 ] ++
  pushXrr 47 1 2 8 ++
  pushXrr 55 0 2 9 ++
  pushXrr 63 0 1 10 ++
  pushRho 71 0 ++
  pushRho 77 1 ++
  pushRho 83 2 ++
  [ nCst ⟨16, 0⟩,                -- 89
    nSub 89 62,                  -- 90: 16 - u5
    nMul 62 90,                  -- 91: A = u5*(16 - u5)
    nMul 91 82,                  -- 92: A*rho2
    nAdd 70 54,                  -- 93: u6 + u4
    nSub 93 89,                  -- 94: u6 + u4 - 16
    nMul 62 94,                  -- 95: C = u5*(u6 + u4 - 16)
    nMul 95 76,                  -- 96: C*rho1
    nCst ⟨8, 0⟩,                 -- 97
    nSub 70 97,                  -- 98: u6 - 8
    nMul 62 98,                  -- 99: u5*(u6 - 8)
    nSub 70 54,                  -- 100: u6 - u4
    nMul 97 100,                 -- 101: 8*(u6 - u4)
    nSub 99 101,                 -- 102: D = u5*(u6 - 8) - 8*(u6 - u4)
    nSub 88 76,                  -- 103: rho3 - rho1
    nMul 102 103,                -- 104: D*(rho3 - rho1)
    nAdd 92 96,                  -- 105: A*rho2 + C*rho1
    nAdd 105 104,                -- 106: A*rho2 + C*rho1 + D*(rho3 - rho1)
    nCst ⟨4, 0⟩,                 -- 107
    nMul 107 106,                -- 108: num1
    nMul 1 3,                    -- 109: y2*y5
    nMul 108 109,                -- 110: num1*y2*y5
    nCst twoM,                   -- 111: 2*M
    nMul 111 91,                 -- 112: 2*M*A
    nMul 112 46,                 -- 113: 2*M*A*sD
    if upper then nSub 113 110 else nSub 110 113 ]

end Kepler.Nli.T11Direct.K2DerivDag
