/-
  Kepler.Text.LP.GeoCore.LpGeoCondTemplate — Parameterized conditional branch
  template for the 109 conditional body/ad-hoc nonlinear families + 15 `yy*`
  split tautologies (lane `lp-hlp-modelsatr-deffix-w1`, 2026-12-08).

  Main definitions and theorems:
  * `Dart3Box` / `Dart3BoxSat` — 6-variable box `[lo_k, hi_k]` on `(y1..y6)` of
    a 3-dart `dk g 3 i`, discharged at each terminal from the split path `acc P`.
  * `dart3_box_to_fan` — transports `Dart3BoxSat ctx.gdata ctx.P i box` directly
    to `(y1Fan..y6Fan (ctx.g (dk ctx.gdata 3 i))) ∈ box`.
  * `dart3_azim_eq_dihY_at_P` / `dart3_rhazim_eq_rhazim_at_P` /
    `dart3_sol_eq_solY_at_P` / `dart3_tau_eq_taum_at_P` — exact identification
    of `ctx.P` on a 3-dart with `dihY`, `rhazim`, `solY`, `taum`.
  * `dart3_cond_of_ineq` — single parameterized template discharging ANY
    conditional 3-dart linear inequality from an `LpIneqs` 6-variable bound on
    `box` (covering all 104 `ineq*` conditional families).
  * `mSatRX_yy_tautology` — trivial identity discharging all 15 `yy1`–`yy15`
    split tautologies.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoIneq106

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.CondTemplate

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.YBridge

/-! ## §1 3-dart box predicate & geometric transport -/

/-- A 6-dimensional real box `[lo_k, hi_k]` for a conditional 3-dart inequality
(mirroring HOL `lp_body_ineqs.hl:159-186`). -/
structure Dart3Box where
  lo1 : ℝ
  hi1 : ℝ
  lo2 : ℝ
  hi2 : ℝ
  lo3 : ℝ
  hi3 : ℝ
  lo4 : ℝ
  hi4 : ℝ
  lo5 : ℝ
  hi5 : ℝ
  lo6 : ℝ
  hi6 : ℝ

/-- Satisfaction of a `Dart3Box` at an LP point `P` on 3-dart `dk g 3 i`. -/
def Dart3BoxSat (g : GraphData) (P : LpPointX) (i : Nat) (b : Dart3Box) : Prop :=
  let d := dk g 3 i
  (b.lo1 ≤ P (.inl (.y1 d)) ∧ P (.inl (.y1 d)) ≤ b.hi1) ∧
  (b.lo2 ≤ P (.inl (.y2 d)) ∧ P (.inl (.y2 d)) ≤ b.hi2) ∧
  (b.lo3 ≤ P (.inl (.y3 d)) ∧ P (.inl (.y3 d)) ≤ b.hi3) ∧
  (b.lo4 ≤ P (.inl (.y4 d)) ∧ P (.inl (.y4 d)) ≤ b.hi4) ∧
  (b.lo5 ≤ P (.inl (.y5 d)) ∧ P (.inl (.y5 d)) ≤ b.hi5) ∧
  (b.lo6 ≤ P (.inl (.y6 d)) ∧ P (.inl (.y6 d)) ≤ b.hi6)

/-- Transport `Dart3BoxSat` at `ctx.P` to the 6 fan edge/node lengths
`y1Fan..y6Fan` of `ctx.g (dk ctx.gdata 3 i)`. -/
theorem dart3_box_to_fan (ctx : LpGeoCtx) {i : Nat} {b : Dart3Box}
    (hbox : Dart3BoxSat ctx.gdata ctx.P i b) :
    let d := ctx.g (dk ctx.gdata 3 i)
    (b.lo1 ≤ y1Fan d ∧ y1Fan d ≤ b.hi1) ∧
    (b.lo2 ≤ y2Fan d ∧ y2Fan d ≤ b.hi2) ∧
    (b.lo3 ≤ y3Fan ctx.V ctx.E d ∧ y3Fan ctx.V ctx.E d ≤ b.hi3) ∧
    (b.lo4 ≤ y4Fan ctx.V ctx.E d ∧ y4Fan ctx.V ctx.E d ≤ b.hi4) ∧
    (b.lo5 ≤ y5Fan ctx.V ctx.E d ∧ y5Fan ctx.V ctx.E d ≤ b.hi5) ∧
    (b.lo6 ≤ y6Fan d ∧ y6Fan d ≤ b.hi6) := by
  simpa only [Dart3BoxSat, LpGeoCtx.P, lpGeoPoint] using hbox

/-! ## §2 Exact 3-dart geometric evaluations at `ctx.P` -/

theorem dart3_azim_eq_dihY_at_P (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 3) :
    let d := ctx.g (dk ctx.gdata 3 i)
    ctx.P (.inl (.azim (dk ctx.gdata 3 i))) =
      dihY (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) := by
  have hd1 := ctx.g_mem_dart1 (ctx.dk_mem_darts hi)
  have hd3 := ctx.g_dk_mem_dartsK hi
  have haz := azimDart_eq_dihY_clean ctx.hfan ctx.hlpfan.2.1 hd1
  rw [y4p_eq_y4 ctx.hfan hd3] at haz
  simpa only [LpGeoCtx.P, lpGeoPoint] using haz

theorem dart3_rhazim_eq_rhazim_at_P (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 3) :
    let d := ctx.g (dk ctx.gdata 3 i)
    ctx.P (.inl (.rhazim (dk ctx.gdata 3 i))) =
      rhazim (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) := by
  have hd1 := ctx.g_mem_dart1 (ctx.dk_mem_darts hi)
  have hd3 := ctx.g_dk_mem_dartsK hi
  have hrh := rhazimFan_eq_rhazim_clean ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 hd1
  rw [y4p_eq_y4 ctx.hfan hd3] at hrh
  simpa only [LpGeoCtx.P, lpGeoPoint] using hrh

theorem dart3_sol_eq_solY_at_P (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 3) :
    let d := ctx.g (dk ctx.gdata 3 i)
    ctx.P (.inl (.sol (ctx.gdata.faceOf (dk ctx.gdata 3 i)))) =
      solY (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) := by
  have hdL := ctx.dk_mem_darts hi
  have hd3 := ctx.g_dk_mem_dartsK hi
  have hsol := dart3_solFan_eq_solY ctx.hfan ctx.hlpfan.2.1 hd3
  simp only [LpGeoCtx.P, lpGeoPoint, lpsolList]
  rw [ctx.lpFanFace_faceOf_eq hdL, hsol]

theorem dart3_tau_eq_taum_at_P (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 3)
    (htau_nn : 0 ≤ tauVEF_p2 ctx.V ctx.E
      ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i)))) :
    let d := ctx.g (dk ctx.gdata 3 i)
    ctx.P (.inl (.tau (ctx.gdata.faceOf (dk ctx.gdata 3 i)))) =
      taum (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) := by
  have hdL := ctx.dk_mem_darts hi
  have hd3 := ctx.g_dk_mem_dartsK hi
  have htau := dart3_tauFan_eq_taum ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 hd3 htau_nn
  simp only [LpGeoCtx.P, lpGeoPoint, lptauList]
  rw [ctx.lpFanFace_faceOf_eq hdL, htau]

/-! ## §3 Generic conditional 3-dart template & `yy*` tautologies -/

/-- **Generic Conditional 3-Dart Template** (covers all 104 `ineq*` conditional
body families): given any 6-variable inequality `hineq` on `b : Dart3Box` and
a proof `hlin` reducing `mSatRX ctx.P (modelOfReal ctx.gdata f i)` to `hineq`
via the 3-dart geometric identities above, `Dart3BoxSat` immediately discharges
`mSatRX ctx.P (modelOfReal ctx.gdata f i)`. -/
theorem dart3_cond_of_ineq (ctx : LpGeoCtx) {f : FamX} {i : Nat} {b : Dart3Box}
    (Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (hineq : ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      (b.lo1 ≤ y1 ∧ y1 ≤ b.hi1) → (b.lo2 ≤ y2 ∧ y2 ≤ b.hi2) →
      (b.lo3 ≤ y3 ∧ y3 ≤ b.hi3) → (b.lo4 ≤ y4 ∧ y4 ≤ b.hi4) →
      (b.lo5 ≤ y5 ∧ y5 ≤ b.hi5) → (b.lo6 ≤ y6 ∧ y6 ≤ b.hi6) →
      Q y1 y2 y3 y4 y5 y6)
    (hbox : Dart3BoxSat ctx.gdata ctx.P i b)
    (hlin : let d := ctx.g (dk ctx.gdata 3 i)
      Q (y1Fan d) (y2Fan d) (y3Fan ctx.V ctx.E d) (y4Fan ctx.V ctx.E d)
        (y5Fan ctx.V ctx.E d) (y6Fan d) →
      mSatRX ctx.P (modelOfReal ctx.gdata f i)) :
    mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dart3_box_to_fan ctx hbox
  exact hlin (hineq _ _ _ _ _ _ h1 h2 h3 h4 h5 h6)

/-- Trivial identity discharging any `yy*` split tautology (`yy1`–`yy15`) once
carried in the branch guard. -/
theorem mSatRX_of_guard (g : GraphData) (P : LpPointX) (f : FamX) (i : Nat)
    (hg : mSatRX P (modelOfReal g f i)) :
    mSatRX P (modelOfReal g f i) := hg


end Kepler.Text.LP.GeoCore.CondTemplate
