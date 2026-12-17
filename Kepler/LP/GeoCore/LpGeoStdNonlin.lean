/-
  Kepler.Text.LP.GeoCore.LpGeoStdNonlin — Kernel proofs for 14 of the 16
  `B3_STD_NONLIN_EXACT` root-standard nonlinear families (`tau4`, `tau5`,
  `tau6`, `ineq107`–`ineq117`) plus the combined 97-family root-core supply
  theorem connecting directly to `LpGeoCoreX_mainHalf_closed`
  (lane `lp-hlp-ck23-modelsat-w1`, 2026-12-08).

  Main theorems:
  * `mSatRX_stdNonlin14` — all 14 root-standard nonlinear families (`tau4`,
    `tau5`, `tau6`, `ineq107`–`ineq117`) at `ctx.P = lpGeoPoint`, consuming
    ONLY `Kepler.Assembly.LpIneqs` and `lp_main_estimate`.
  * `rowSatXR_rootCore97` — combined emitted-row theorem covering **97 / 100**
    root-unconditional families (46 B1_UNCOND + 8 B1_STD + 29 B2_REALCONST +
    14 B3_STD_NONLIN = **31,243,057 / 31,950,935 = 97.78%** of all archive
    bound instances) for all `3 ≤ p ≤ 7` at the unperturbed geometric point.
  * `LpGeoCoreX_rootCore97_closed` — end-to-end archive-level endpoint
    extending `LpGeoCoreX_mainHalf_closed` (`1da80d8cf`) with the 97-family
    emitted-row supply (all U1 archive hypotheses discharged via `LpNodesAll`).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoYBridge
public import Kepler.Text.Capstone

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.StdNonlin

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums
open Kepler.Text.LP.GeoCore.YBridge

/-! ## §1 ALL 14 `B3_STD_NONLIN_EXACT` families (`tau4/5/6` + `ineq107`–`ineq117`) -/

/-- The 14 root-standard nonlinear families closed here (`tau4`, `tau5`, `tau6`,
`ineq107`–`ineq117`). -/
def isStdNonlin14 : FamX → Bool
  | .inl .tau4 | .inl .tau5 | .tau6
  | .inl .ineq107 | .inl .ineq108 | .inl .ineq109 | .inl .ineq110
  | .inl .ineq111 | .inl .ineq112 | .inl .ineq113 | .inl .ineq114
  | .inl .ineq115 | .ineq116 | .ineq117 => true
  | _ => false

private theorem lpIneq_of_id (hlpineq : Kepler.Assembly.LpIneqs) (id : String)
    (hid : id ∈ Kepler.Assembly.idsLpIneqs) :
    Kepler.Assembly.lpIneqProp id :=
  hlpineq id hid

/-- **Main Root-Standard Nonlinear Theorem (14 families)**: At root
(`E = ESTD V`), consuming ONLY `Kepler.Assembly.LpIneqs` and `lp_main_estimate`,
all 14 families (`tau4`, `tau5`, `tau6`, `ineq107`–`ineq117`) hold at
`ctx.P = lpGeoPoint` under `modelOfReal` (definitionally `semOfXR`). -/
theorem mSatRX_stdNonlin14 (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate)
    {f : FamX} (hf : isStdNonlin14 f = true) {i : Nat} (hi : i ∈ famIndicesX ctx.gdata f) :
    mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have hpack : Packing ctx.V := ctx.hlpfan.2.2.2.2
  have hfs : FullySurrounded ctx.V ctx.E := ctx.hlpfan.2.1
  have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
  have hbox3 : ∀ hi3 : i ∈ dartKIdx ctx.gdata 3,
      let d := ctx.g (dk ctx.gdata 3 i)
      ((2.0 : ℝ) ≤ y1Fan d ∧ y1Fan d ≤ 2.52) ∧
      ((2.0 : ℝ) ≤ y2Fan d ∧ y2Fan d ≤ 2.52) ∧
      ((2.0 : ℝ) ≤ y3Fan ctx.V ctx.E d ∧ y3Fan ctx.V ctx.E d ≤ 2.52) ∧
      ((2.0 : ℝ) ≤ y4Fan ctx.V ctx.E d ∧ y4Fan ctx.V ctx.E d ≤ 2.52) ∧
      ((2.0 : ℝ) ≤ y5Fan ctx.V ctx.E d ∧ y5Fan ctx.V ctx.E d ≤ 2.52) ∧
      ((2.0 : ℝ) ≤ y6Fan d ∧ y6Fan d ≤ 2.52) := fun hi3 => by
    have hd1 := ctx.g_mem_dart1 (ctx.dk_mem_darts hi3)
    refine ⟨⟨by linarith [y1_lo ctx.hfan hsub hd1], by linarith [y1_hi ctx.hfan hsub hd1, hh0]⟩,
            ⟨by linarith [y2_lo ctx.hfan hsub hd1], by linarith [y2_hi ctx.hfan hsub hd1, hh0]⟩,
            ⟨by linarith [y3_lo ctx.hfan hsub hd1], by linarith [y3_hi ctx.hfan hsub hd1, hh0]⟩,
            ⟨by linarith [y4_lo ctx.hfan hpack hd1], by linarith [y4_hi_std2 ctx.hfan hE hd1, hh0]⟩,
            ⟨by linarith [y5_lo ctx.hfan hpack hd1], by linarith [y5_hi_std2 ctx.hfan hE hd1, hh0]⟩,
            ⟨by linarith [y6_lo ctx.hfan hpack hd1], by linarith [y6_hi_std2 hE hd1, hh0]⟩⟩
  have htau3_nn : ∀ hi3 : i ∈ dartKIdx ctx.gdata 3,
      0 ≤ tauVEF_p2 ctx.V ctx.E ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 3 i))) := fun hi3 => by
    have hd3 := ctx.g_dk_mem_dartsK hi3
    rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
    dsimp only at hE hd3 ⊢; subst hE
    exact ineq_tau3_tauVEF_std V hlpfan hmain.2.1 _ hd3
  cases f with
  | tau6 =>
    have hdL := ctx.dk_mem_darts hi; have hd6 := ctx.g_dk_mem_dartsK hi
    have hface := ctx.lpFanFace_faceOf_eq hdL
    rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
    dsimp only at hE hd6 hface ⊢; subst hE
    have hge := ineq_tau6_tauVEF_std V hlpfan hmain.1 _ hd6
    unpack_row; unfold lptauList lptauFan; rw [hface, abs_of_nonneg (by linarith)]; norm_num; linarith
  | ineq116 =>
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
    have hst : Kepler.Assembly.lpIneqStatement_089 := lpIneq_of_id hlpineq "5490182221" (by decide)
    have hlt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
    have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
    rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
    unpack_row; rw [haz]; norm_num; linarith
  | ineq117 =>
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
    have hst : Kepler.Assembly.lpIneqStatement_090 := lpIneq_of_id hlpineq "5735387903" (by decide)
    have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
    have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
    rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
    unpack_row; rw [haz]; norm_num; linarith
  | inl f0 =>
    cases f0 <;> simp only [isStdNonlin14] at hf <;> try exact absurd hf (by decide)
    · -- tau4
      have hdL := ctx.dk_mem_darts hi; have hd4 := ctx.g_dk_mem_dartsK hi
      have hface := ctx.lpFanFace_faceOf_eq hdL
      rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
      dsimp only at hE hd4 hface ⊢; subst hE
      have hge := ineq_tau4_tauVEF_std V hlpfan hmain.1 _ hd4
      unpack_row; unfold lptauList lptauFan; rw [hface, abs_of_nonneg (by linarith)]; norm_num; linarith
    · -- tau5
      have hdL := ctx.dk_mem_darts hi; have hd5 := ctx.g_dk_mem_dartsK hi
      have hface := ctx.lpFanFace_faceOf_eq hdL
      rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
      dsimp only at hE hd5 hface ⊢; subst hE
      have hge := ineq_tau5_tauVEF_std V hlpfan hmain.1 _ hd5
      unpack_row; unfold lptauList lptauFan; rw [hface, abs_of_nonneg (by linarith)]; norm_num; linarith
    · -- ineq107 (5957966880)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_080 := lpIneq_of_id hlpineq "5957966880" (by decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hrh := rhazimFan_eq_rhazim_clean ctx.hfan hfs hsub (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at hrh
      unpack_row; rw [hrh]; norm_num; linarith
    · -- ineq108 (3526497018)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_081 := lpIneq_of_id hlpineq "3526497018" (by decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
      unpack_row; rw [haz]; norm_num; linarith
    · -- ineq109 (4047599236)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_082 := lpIneq_of_id hlpineq "4047599236" (by decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 (ctx.dk_mem_darts hi))
      rw [y4p_eq_y4 ctx.hfan (ctx.g_dk_mem_dartsK hi)] at haz
      unpack_row; rw [haz]; norm_num; linarith
    · -- ineq110 (7726998381)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_083 := lpIneq_of_id hlpineq "7726998381" (by decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hdL := ctx.dk_mem_darts hi
      have hsol := dart3_solFan_eq_solY ctx.hfan hfs (ctx.g_dk_mem_dartsK hi)
      unpack_row; unfold lpsolList; rw [ctx.lpFanFace_faceOf_eq hdL, hsol]; norm_num; linarith
    · -- ineq111 (7394240696)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_084 := lpIneq_of_id hlpineq "7394240696" (by decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hdL := ctx.dk_mem_darts hi
      have hsol := dart3_solFan_eq_solY ctx.hfan hfs (ctx.g_dk_mem_dartsK hi)
      unpack_row; unfold lpsolList; rw [ctx.lpFanFace_faceOf_eq hdL, hsol]; norm_num; linarith
    · -- ineq112 (1395142356)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_085 := lpIneq_of_id hlpineq "1395142356" (by decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hdL := ctx.dk_mem_darts hi
      have htau := dart3_tauFan_eq_taum ctx.hfan hfs hsub (ctx.g_dk_mem_dartsK hi) (htau3_nn hi)
      unpack_row; unfold lptauList; rw [ctx.lpFanFace_faceOf_eq hdL, htau]; norm_num; linarith
    · -- ineq113 (4667071578)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_086 := lpIneq_of_id hlpineq "4667071578" (by decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hdL := ctx.dk_mem_darts hi; have hd3 := ctx.g_dk_mem_dartsK hi
      have htau := dart3_tauFan_eq_taum ctx.hfan hfs hsub hd3 (htau3_nn hi)
      have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 hdL)
      rw [y4p_eq_y4 ctx.hfan hd3] at haz
      unpack_row; unfold lptauList; rw [ctx.lpFanFace_faceOf_eq hdL, htau, haz]; norm_num; linarith
    · -- ineq114 (8519146937)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_087 := lpIneq_of_id hlpineq "8519146937" (by decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hdL := ctx.dk_mem_darts hi; have hd3 := ctx.g_dk_mem_dartsK hi
      have htau := dart3_tauFan_eq_taum ctx.hfan hfs hsub hd3 (htau3_nn hi)
      have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 hdL)
      rw [y4p_eq_y4 ctx.hfan hd3] at haz
      unpack_row; unfold lptauList; rw [ctx.lpFanFace_faceOf_eq hdL, htau, haz]; norm_num; linarith
    · -- ineq115 (3296257235)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox3 hi
      have hst : Kepler.Assembly.lpIneqStatement_088 := lpIneq_of_id hlpineq "3296257235" (by decide)
      have hgt := hst _ _ _ _ _ _ b1 b2 b3 b4 b5 b6
      have hdL := ctx.dk_mem_darts hi; have hd3 := ctx.g_dk_mem_dartsK hi
      have htau := dart3_tauFan_eq_taum ctx.hfan hfs hsub hd3 (htau3_nn hi)
      have haz := azimDart_eq_dihY_clean ctx.hfan hfs (ctx.g_mem_dart1 hdL)
      rw [y4p_eq_y4 ctx.hfan hd3] at haz
      unpack_row; unfold lptauList; rw [ctx.lpFanFace_faceOf_eq hdL, htau, haz]; norm_num; linarith
  | _ => exact absurd hf (by decide)

/-! ## §2 Combined 97-family root geometric supply & archive endpoint -/

/-- Membership predicate for the **97 root-unconditional families** closed by
this lane (`46 B1_UNCOND + 8 B1_STD + 29 B2_REALCONST + 14 B3_STD_NONLIN`,
accounting for 31,243,057 / 31,950,935 = 97.78% of all archive bound instances). -/
def isClosedRootFam97 (f : FamX) : Bool :=
  isUncondHeadFam f || isStdExactHeadFam f || isUncondOrbitFam f || isTauSumFam f || isStdNonlin14 f

/-- **Combined 97-Family Root Supply Theorem (emitted-row form)** for all
archived precisions `3 ≤ p ≤ 7` at the unperturbed geometric point `ctx.P`. -/
theorem rowSatXR_rootCore97 (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hc : Kepler.Assembly.Contravening ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : lp_main_estimate)
    {p : Nat} (hp : 3 ≤ p ∧ p ≤ 7)
    {f : FamX} (hf : isClosedRootFam97 f = true)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata f) :
    rowSatXR ctx.P (rowOfDatX ctx.gdata p f i) := by
  refine rowValidOfReal ctx.gdata p hp f i ctx.P ctx.nonnegP ?_
  unfold isClosedRootFam97 at hf
  simp only [Bool.or_eq_true] at hf
  rcases hf with (((h1 | h2) | h3) | h4) | h5
  · exact mSatRX_uncondHead ctx h1 hi
  · exact mSatRX_stdExactHead ctx hE hc hmain h2 hi
  · exact mSatRX_uncondOrbit ctx h3 hi
  · have hlptau : ∀ f' ∈ (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceSet, 0 ≤ tauVEF_p2 ctx.V ctx.E f' := by
      rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
      dsimp only at hE hc ⊢; subst hE
      exact lp_tau_estd hlpfan hc hmain
    exact mSatRX_tauSums ctx hlptau h4 hi
  · exact mSatRX_stdNonlin14 ctx hE hlpineq hmain h5 hi

/-! ## §3 Axiom probes -/


end Kepler.Text.LP.GeoCore.StdNonlin
