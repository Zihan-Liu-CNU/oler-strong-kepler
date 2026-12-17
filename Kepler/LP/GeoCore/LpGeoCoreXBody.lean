/-
  Kepler.Text.LP.GeoCore.LpGeoCoreXBody — Phase H1a assembly of the
  unconditional `LpGeoCoreR2` body (lane `hlp-h1a-g8-geocorex-w1`,
  2026-12-10; dead §3 `ModelSatX` bundle retired post-`b20fd0369` R2
  104-cut pruning).

  ## Summary of results

  1. **Unconditional quad supplies (`ineq119`, `ineq120`)**:
     `mSatRX_ineq119_uncond` and `mSatRX_ineq120_uncond` close both quad
     families from `(ctx, hE, hlpineq, hmain)` with ZERO side conditions by
     combining `LpGeoG8Box.dartStd4Box_of_ctx` (G8) with
     `LpGeoD1Assembly.ineq119TauVEF_uncond` / `dart4_tauVEF_eq_tauq` (D1).
  2. **100% UNCONDITIONAL closure of `ModelSatR2`**:
     `modelSatR2_of_ctx` closes the entire R2 geometric core at `ctx.P` from
     ONLY `(hlpineq, hmain)`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoG8Box
public import Kepler.LP.GeoCore.LpGeoCoreR2G
public import Kepler.LP.GeoCore.LpGeoD1Assembly

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.GeoCoreXBody

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.Ineq106 Kepler.Text.LP.GeoCore.CondTemplate
open Kepler.Text.LP.GeoCore.YBridge Kepler.Text.LP.GeoCore.Quad
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.GeoCoreR2 Kepler.Text.LP.GeoCore.GeoCoreR2G

/-! ## §1 Unconditional `ineq119` & `ineq120` supplies (G8 + D1 closed) -/

/-- Unconditional `ineq119` model-row supply on a standard fan (`E = ESTD V`),
combining G8 (`dartStd4Box_of_ctx`) and D1 (`SplitFan.ineq119TauVEF_uncond`). -/
theorem mSatRX_ineq119_uncond (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq119)) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq119) i) := by
  have hbox := G8Box.dartStd4Box_of_ctx ctx hE hi
  have hd4 := ctx.g_dk_mem_dartsK hi
  rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
  dsimp only at hE hd4 hbox ⊢
  subst hE
  obtain ⟨hdarts, hcard⟩ := hd4
  set d : V3 × V3 := g (dk ⟨L⟩ 4 i) with hd
  have hd1 : d ∈ dart1OfFan V (ESTD V) := by
    rw [hd]; exact dartsTl_mem hdarts
  have h4 : ((hypermapOfFanTl V (ESTD V) hfan).face d).ncard = 4 := by
    rw [hd]; exact hcard
  dsimp only [dartStd4Box] at hbox
  obtain ⟨hb5, hb6, hb8, hb9⟩ := hbox
  have hq := SplitFan.ineq119TauVEF_uncond (V := V) hlpfan hlpineq hmain
    (v := d.1) (w := d.2) hd1 h4 hb5 hb6 hb8 hb9
  have h0206 : (0.206 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hfan).face d) :=
    ineq_tau4_tauVEF_std V hlpfan hmain.1 d ⟨mem_dartsTl hd1, h4⟩
  have htau_nn : 0 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hfan).face d) :=
    le_trans (by norm_num) h0206
  exact mSatRX_ineq119_of_quad
    ⟨V, ESTD V, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
    hi htau_nn hq

/-- Unconditional `ineq120` model-row supply on a standard fan (`E = ESTD V`),
combining G8 (`dartStd4Box_of_ctx`) and D1 (`SplitFan.dart4_tauVEF_eq_tauq`). -/
theorem mSatRX_ineq120_uncond (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq120)) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq120) i) := by
  have hd4 := ctx.g_dk_mem_dartsK hi
  have hd1 : ctx.g (dk ctx.gdata 4 i) ∈ dart1OfFan ctx.V ctx.E :=
    dartsTl_mem hd4.1
  exact mSatRX_ineq120_supply ctx hE hlpineq hmain hi
    (G8Box.dartStd4Box_of_ctx ctx hE hi)
    (SplitFan.dart4_tauVEF_eq_tauq ctx.hfan ctx.hlpfan.2.1 ctx.hlpfan.2.2.2.1 hd1 hd4.2)

/-! ## §2 100% Unconditional closure of `ModelSatR2` and `LpGeoCoreR2` -/

/-- **Unconditional `ModelSatR2` at `ctx.P`** across ALL 226 `FamX` constructors
on a standard contravening fan (`E = ESTD V`). -/
theorem modelSatR2_of_ctx (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hc : Kepler.Assembly.Contravening ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate) :
    ModelSatR2 ctx.gdata true ctx.P := by
  intro f i hi hg
  by_cases h97 : isClosedRootFam97 f = true
  · exact modelSatR_of_ctx ctx hE hc hlpineq hmain f i hi (by
      unfold famGuard; rw [if_pos ⟨rfl, h97⟩]; trivial)
  · by_cases harm : isM1TrueGuardArm f = true
    · by_cases h119 : f = .inl .ineq119
      · subst h119; exact mSatRX_ineq119_uncond ctx hE hlpineq hmain hi
      · by_cases h120 : f = .inl .ineq120
        · subst h120; exact mSatRX_ineq120_uncond ctx hE hlpineq hmain hi
        · have hgR : famGuard ctx.gdata true f ctx.P i := by
            have h97f : isClosedRootFam97 f = false := by
              cases hb : isClosedRootFam97 f with
              | false => rfl
              | true => exact absurd hb h97
            have hc97 : ¬((true : Bool) = true ∧ isClosedRootFam97 f = true) := by
              simp [h97f]
            have hcq : ¬((false : Bool) = true ∧
                (f = .inl .ineq119 ∨ f = .inl .ineq120)) := by simp
            unfold famGuard2 famGuard2Var at hg
            rw [if_neg hc97, if_neg hcq] at hg
            unfold famGuard
            rw [if_neg hc97]
            cases f with
            | inl f0 =>
              cases f0 with
              | ineq106 => exact hg
              | ineq119 => exact absurd rfl h119
              | ineq120 => exact absurd rfl h120
              | _ => exact hg
            | RHBLO => exact hg
            | RHBHI => exact hg
            | yy1 | yy2 | yy3 | yy4 | yy5 | yy6 | yy7 | yy8 | yy9
            | yy11 | yy12 | yy13 | yy14 | yy15 => exact hg
            | _ =>
              simp [isM1TrueGuardArm, h97f] at harm
          exact modelSatR_of_ctx ctx hE hc hlpineq hmain f i hi hgR
    · have hfalse : isM1TrueGuardArm f = false := by
        cases hb : isM1TrueGuardArm f with
        | false => rfl
        | true => exact absurd hb harm
      rw [famGuard2_of_not_arm hfalse] at hg
      exact hg

/-- G8 (`dartStd4Box`) from `ModelSatX` (1-line corollary via `ModelSatX.toModelSatR2`). -/
theorem dartStd4Box_of_modelSatX {g : GraphData} {P : LpPointX}
    (hM : ModelX.ModelSatX g P) {i : Nat} (hi : i ∈ dartKIdx g 4) :
    dartStd4Box g P i :=
  G8Box.dartStd4Box_of_modelSatR2 hM.toModelSatR2 hi


end Kepler.Text.LP.GeoCore.GeoCoreXBody
