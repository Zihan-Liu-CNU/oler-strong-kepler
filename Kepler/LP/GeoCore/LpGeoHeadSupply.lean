/-
  Kepler.Text.LP.GeoCore.LpGeoHeadSupply — Kernel proofs for ALL 46
  `B1_UNCOND_EXACT` families, ALL 8 `B1_STD_EXACT` families, ALL 8 non-sum
  `B2_UNCOND_REALCONST` families, and the 2 guarded `RHBLO`/`RHBHI` families
  (64 families total = 26,407,288 / 31,950,935 = 82.65% of all archive bound
  instances!) at the exact unperturbed geometric point `ctx.P = lpGeoPoint`
  (lane `lp-hlp-ck23-modelsat-w1`, 2026-12-08).

  Every family is proved as `mSatRX ctx.P (modelOfReal ctx.gdata f i)`, which:
  * equals `semOfXR ctx.gdata ctx.P f i` definitionally on all 54 B1 families;
  * immediately yields `rowSatXR ctx.P (rowOfDatX ctx.gdata p f i)` for ALL
    `3 ≤ p ≤ 7` via `RealEmit.rowValidOfReal` (dissolving D1 with zero
    perturbation).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGraphIsoBridge
public import Kepler.Text.Local.PolarPerimeter
public import Kepler.Text.Local.FullySurroundedSlice

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.HeadSupply

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs
open Kepler.Text.LP Kepler.Text.LP.G5
open GraphData (oppDart)
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge

/-! ## §1 Fan-side arithmetic helpers -/

theorem lmfun_le_one_of_ge_one {t : ℝ} (ht : 1 ≤ t) : lmfun t ≤ 1 := by
  unfold lmfun
  split
  · have hh0 : (0 : ℝ) < h0 - 1 := by show (0 : ℝ) < 1.26 - 1; norm_num
    rw [div_le_iff₀ hh0]
    have : h0 = 1.26 := rfl
    nlinarith
  · norm_num

theorem lplnFan_eq_linear {v : V3} (hv : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0) :
    lplnFan v = ((lndefM : ℚ) : ℝ) - ((inv052M : ℚ) : ℝ) * lpynFan v := by
  unfold lplnFan lpynFan lmfun lndefM inv052M
  have hh0 : h0 = 1.26 := rfl
  rw [if_pos (by rw [hh0] at hv ⊢; linarith)]
  rw [hh0]; norm_num; ring

theorem lprhoFan_eq_exact {v : V3} (hv : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0) :
    lprhoFan v = 1 + lpConst1 * (1 - lplnFan v) := by
  have hle : lplnFan v ≤ 1 := lmfun_le_one_of_ge_one (by unfold lpynFan; linarith [hv.1])
  have hpos : 0 ≤ 1 + lpConst1 * (1 - lplnFan v) := by
    have := mul_nonneg lpConst1_nonneg_clean (show 0 ≤ 1 - lplnFan v by linarith)
    linarith
  exact abs_of_nonneg hpos

theorem lprhoFan_bounds {v : V3} (hv : 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0) :
    1 ≤ lprhoFan v ∧ lprhoFan v ≤ 1 + lpConst1 := by
  rw [lprhoFan_eq_exact hv]
  have h0 : 0 ≤ lplnFan v := lmfun_nonneg _
  have h1 : lplnFan v ≤ 1 := lmfun_le_one_of_ge_one (by unfold lpynFan; linarith [hv.1])
  have hm0 := mul_nonneg lpConst1_nonneg_clean h0
  have hm1 := mul_nonneg lpConst1_nonneg_clean (show 0 ≤ 1 - lplnFan v by linarith)
  constructor <;> linarith

/-! ## §2 Dispatch predicates & helper macro -/

/-- The 54 unconditional head families (`46 B1_UNCOND_EXACT + 8 non-sum B2_UNCOND_REALCONST`)
that hold for EVERY `LpGeoCtx` (root or split graph). -/
def isUncondHeadFam : FamX → Bool
  | .inl .yn_lo | .inl .yn_hi | .inl .ln_lo | .inl .ln_hi
  | .inl .ln_def | .inl .ln_def_neg | .inl .rho_lo | .inl .rho_hi
  | .inl .rho_def | .rho_def_neg
  | .inl .tau_lo | .sol_lo
  | .inl .azim_lo | .inl .azim_hi | .azim2_lo | .azim2_hi | .azim3_lo | .azim3_hi
  | .inl .rhazim_lo | .inl .rhazim_hi
  | .inl .ye_lo | .inl .y1_lo | .inl .y1_hi | .inl .y2_lo | .inl .y2_hi
  | .inl .y3_lo | .inl .y3_hi | .inl .y4_lo | .inl .y5_lo | .inl .y6_lo
  | .inl .edge_sym | .inl .edge_sym_neg
  | .inl .y1_def | .inl .y1_def_neg | .inl .y2_def | .inl .y2_def_neg
  | .inl .y3_def | .inl .y3_def_neg | .inl .y4_def | .inl .y4_def_neg
  | .inl .y5_def | .inl .y5_def_neg | .inl .y6_def | .inl .y6_def_neg
  | .y8_def_neg | .y9_def_neg
  | .azim2c | .azim2c_neg | .azim3c | .azim3c_neg | .rhazim2c | .rhazim3c
  | .inl .RHA | .inl .RHB => true
  | _ => false

/-- The 8 root-standard (`E = ESTD V`) exact head families (`B1_STD_EXACT`). -/
def isStdExactHeadFam : FamX → Bool
  | .inl .ye_hi | .yy10 | .inl .y4_hi | .inl .y5_hi | .inl .y6_hi
  | .y8_hi | .y9_hi | .inl .tau_hi => true
  | _ => false

macro "unpack_row" : tactic =>
  `(tactic| (
    simp only [mSatRX, modelOfReal, modelOfXR, modelOfX, castModelXR, liftModel, modelOf,
      LpGeoCtx.P, lpGeoPoint, List.map_cons, List.map_nil, lsumR, add_zero,
      Rat.cast_neg, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_div,
      Rat.cast_add, Rat.cast_mul, one_mul, neg_one_mul, mul_one]))

/-! ## §3 ALL 54 unconditional head families (`46 B1_UNCOND_EXACT + 8 B2`) -/

/-- **Main Unconditional Head Theorem (54 families)**: For ANY `LpGeoCtx`
(root OR split graph!), all 54 unconditional head/bound/def/symmetry/RHA/RHB
families hold at `ctx.P = lpGeoPoint` under `modelOfReal`. -/
theorem mSatRX_uncondHead (ctx : LpGeoCtx) {f : FamX}
    (hf : isUncondHeadFam f = true) {i : Nat} (hi : i ∈ famIndicesX ctx.gdata f) :
    mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have hpack : Packing ctx.V := ctx.hlpfan.2.2.2.2
  have hfs : FullySurrounded ctx.V ctx.E := ctx.hlpfan.2.1
  have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
  cases f with
  | inl f0 =>
    cases f0 <;> simp only [isUncondHeadFam] at hf <;> try exact absurd hf (by decide)
    · -- rho_def
      unpack_row; rw [lprhoFan_eq_exact (yk_norm_v hsub (ctx.h_el_mem_V hi))]; linarith
    · -- ln_def
      unpack_row; rw [lplnFan_eq_linear (yk_norm_v hsub (ctx.h_el_mem_V hi))]; linarith
    · -- ln_def_neg
      unpack_row; rw [lplnFan_eq_linear (yk_norm_v hsub (ctx.h_el_mem_V hi))]; linarith
    · -- ln_hi
      unpack_row
      exact lmfun_le_one_of_ge_one (by unfold lpynFan; linarith [(yk_norm_v hsub (ctx.h_el_mem_V hi)).1])
    · -- ln_lo
      unpack_row; unfold lplnFan; linarith [lmfun_nonneg (lpynFan (ctx.h (el ctx.gdata i)) / 2)]
    · -- azim_hi
      unpack_row; exact le_of_lt (hfs _ (Set.mem_union_right _ (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))))
    · -- azim_lo
      unpack_row; linarith [azimDart_nonneg ctx.V ctx.E (ctx.g (dr ctx.gdata i))]
    · -- rhazim_hi
      have hd1 := ctx.g_mem_dart1 (ctx.dr_mem_darts hi)
      have hrho := (lprhoFan_bounds (yk_norm_v hsub (yk_in_dart_inV ctx.hfan hd1).1)).2
      have haz : azimDart ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ≤ Real.pi :=
        le_of_lt (hfs _ (Set.mem_union_right _ hd1))
      have h1 : lprhoFan (ctx.g (dr ctx.gdata i)).1 * azimDart ctx.V ctx.E (ctx.g (dr ctx.gdata i))
          ≤ (1 + lpConst1) * Real.pi :=
        mul_le_mul hrho haz (azimDart_nonneg _ _ _) (by linarith [lpConst1_nonneg_clean])
      have h2 : (1 + lpConst1) * Real.pi = Real.pi + sol0 := by
        unfold lpConst1; field_simp [ne_of_gt Real.pi_pos]
      unpack_row; change lprhoFan _ * azimDart _ _ _ ≤ _; linarith
    · -- rhazim_lo
      unpack_row
      have h0 : 0 ≤ lprhazimFan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) :=
        ctx.nonnegP (.inl (.rhazim (dr ctx.gdata i)))
      linarith
    · -- rho_hi
      unpack_row; exact (lprhoFan_bounds (yk_norm_v hsub (ctx.h_el_mem_V hi))).2
    · -- rho_lo
      unpack_row; linarith [(lprhoFan_bounds (yk_norm_v hsub (ctx.h_el_mem_V hi))).1]
    · -- tau_lo
      unpack_row
      have h0 : 0 ≤ lptauList ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i := ctx.nonnegP (.inl (.tau i))
      linarith
    · -- yn_lo
      unpack_row; unfold lpynFan; linarith [(yk_norm_v hsub (ctx.h_el_mem_V hi)).1]
    · -- yn_hi
      unpack_row; unfold lpynFan; norm_num; linarith [(yk_norm_v hsub (ctx.h_el_mem_V hi)).2, hh0]
    · -- ye_lo
      unpack_row; unfold lpyeFan; linarith [yk_pack_dist ctx.hfan hpack (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · -- y1_def
      unpack_row; unfold y1Fan lpynFan; rw [ctx.hgdec]; linarith
    · -- y1_def_neg
      unpack_row; unfold y1Fan lpynFan; rw [ctx.hgdec]; linarith
    · -- y2_def
      unpack_row; unfold y2Fan lpynFan; rw [ctx.hgdec]; linarith
    · -- y2_def_neg
      unpack_row; unfold y2Fan lpynFan; rw [ctx.hgdec]; linarith
    · -- y3_def
      unpack_row; unfold y3Fan lpynFan; rw [← ctx.g_prevDart (ctx.dr_mem_darts hi), ctx.hgdec]; linarith
    · -- y3_def_neg
      unpack_row; unfold y3Fan lpynFan; rw [← ctx.g_prevDart (ctx.dr_mem_darts hi), ctx.hgdec]; linarith
    · -- y4_def
      unpack_row; unfold y4Fan lpyeFan; rw [← ctx.g_nextDart (ctx.dr_mem_darts hi)]; linarith
    · -- y4_def_neg
      unpack_row; unfold y4Fan lpyeFan; rw [← ctx.g_nextDart (ctx.dr_mem_darts hi)]; linarith
    · -- y5_def
      unpack_row; unfold y5Fan lpyeFan; rw [← ctx.g_prevDart (ctx.dr_mem_darts hi)]; linarith
    · -- y5_def_neg
      unpack_row; unfold y5Fan lpyeFan; rw [← ctx.g_prevDart (ctx.dr_mem_darts hi)]; linarith
    · -- y6_def
      unpack_row; unfold y6Fan lpyeFan; linarith
    · -- y6_def_neg
      unpack_row; unfold y6Fan lpyeFan; linarith
    · -- y1_lo..y6_lo, y1_hi..y3_hi
      unpack_row; linarith [y1_lo ctx.hfan hsub (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · unpack_row; norm_num; linarith [y1_hi ctx.hfan hsub (ctx.g_mem_dart1 (ctx.dr_mem_darts hi)), hh0]
    · unpack_row; linarith [y2_lo ctx.hfan hsub (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · unpack_row; norm_num; linarith [y2_hi ctx.hfan hsub (ctx.g_mem_dart1 (ctx.dr_mem_darts hi)), hh0]
    · unpack_row; linarith [y3_lo ctx.hfan hsub (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · unpack_row; norm_num; linarith [y3_hi ctx.hfan hsub (ctx.g_mem_dart1 (ctx.dr_mem_darts hi)), hh0]
    · unpack_row; linarith [y4_lo ctx.hfan hpack (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · unpack_row; linarith [y5_lo ctx.hfan hpack (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · unpack_row; linarith [y6_lo ctx.hfan hpack (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))]
    · -- RHA
      have hd1 := ctx.g_mem_dart1 (ctx.dr_mem_darts hi)
      have hrho := (lprhoFan_bounds (yk_norm_v hsub (yk_in_dart_inV ctx.hfan hd1).1)).1
      have hmul := mul_le_mul_of_nonneg_right hrho (azimDart_nonneg ctx.V ctx.E (ctx.g (dr ctx.gdata i)))
      unpack_row; change azimDart _ _ _ + -(lprhoFan _ * azimDart _ _ _) ≤ 0; linarith
    · -- RHB
      have hd1 := ctx.g_mem_dart1 (ctx.dr_mem_darts hi)
      have hrho := (lprhoFan_bounds (yk_norm_v hsub (yk_in_dart_inV ctx.hfan hd1).1)).2
      have hmul := mul_le_mul_of_nonneg_right hrho (azimDart_nonneg ctx.V ctx.E (ctx.g (dr ctx.gdata i)))
      unpack_row; change lprhoFan _ * azimDart _ _ _ + -(1 + lpConst1) * azimDart _ _ _ ≤ 0; linarith
    · -- edge_sym
      unpack_row; unfold lpyeFan oppDart; rw [ctx.hgdec, ctx.hgdec, dist_comm]; linarith
    · -- edge_sym_neg
      unpack_row; unfold lpyeFan oppDart; rw [ctx.hgdec, ctx.hgdec, dist_comm]; linarith
  | azim2_hi =>
    unpack_row; exact le_of_lt (hfs _ (Set.mem_union_right _ (yk_fd_in ctx.hfan (ctx.g_mem_dart1 (ctx.dr_mem_darts hi)))))
  | azim2_lo =>
    unpack_row; unfold lpazim2Fan; linarith [azimDart_nonneg ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E (ctx.g (dr ctx.gdata i)))]
  | azim2c =>
    unpack_row; unfold lpazim2Fan; rw [ctx.g_nextDart (ctx.dr_mem_darts hi)]; linarith
  | azim2c_neg =>
    unpack_row; unfold lpazim2Fan; rw [ctx.g_nextDart (ctx.dr_mem_darts hi)]; linarith
  | azim3_hi =>
    unpack_row; exact le_of_lt (hfs _ (Set.mem_union_right _ (yk_ifd_in ctx.hfan (ctx.g_mem_dart1 (ctx.dr_mem_darts hi)))))
  | azim3_lo =>
    unpack_row; unfold lpazim3Fan; linarith [azimDart_nonneg ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) (ctx.g (dr ctx.gdata i)))]
  | azim3c =>
    unpack_row; unfold lpazim3Fan; rw [ctx.g_prevDart (ctx.dr_mem_darts hi)]; linarith
  | azim3c_neg =>
    unpack_row; unfold lpazim3Fan; rw [ctx.g_prevDart (ctx.dr_mem_darts hi)]; linarith
  | rhazim2c =>
    unpack_row; unfold lprhazim2Fan; rw [ctx.g_nextDart (ctx.dr_mem_darts hi)]; linarith
  | rhazim3c =>
    unpack_row; unfold lprhazim3Fan; rw [ctx.g_prevDart (ctx.dr_mem_darts hi)]; linarith
  | rho_def_neg =>
    unpack_row; rw [lprhoFan_eq_exact (yk_norm_v hsub (ctx.h_el_mem_V hi))]; linarith
  | sol_lo =>
    unpack_row
    have h0 : 0 ≤ lpsolList ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i := ctx.nonnegP (.inl (.sol i))
    linarith
  | y8_def_neg =>
    unpack_row; unfold y8Fan; rw [ctx.g_prevDart (ctx.dr_mem_darts hi)]; linarith
  | y9_def_neg =>
    unpack_row; unfold y9Fan lpyeFan; rw [ctx.g_nextDart (ctx.dr_mem_darts hi)]; linarith
  | _ => exact absurd hf (by decide)

/-! ## §4 ALL 8 root-standard exact head families (`B1_STD_EXACT`) -/

theorem lpFanFace_mem_faceSet (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ faceIdx ctx.gdata) :
    lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i ∈
      (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceSet := by
  have hlt : i < ctx.L.length := List.mem_range.mp hi
  have hl_mem : ctx.L[i] ∈ ctx.L := List.getElem_mem hlt
  have hget : ctx.gdata.faces.getD i [] = ctx.L[i] := by
    show ctx.L.getD i [] = ctx.L[i]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hpos : 0 < (Kepler.Assembly.listPairs ctx.L[i]).length := by
    rw [listPairs_length]; exact List.length_pos_of_ne_nil (ctx.hL.2.1 _ hl_mem)
  have hrep_in_lp : repDart ctx.gdata i ∈ Kepler.Assembly.listPairs ctx.L[i] := by
    unfold repDart
    rw [hget, graphData_listPairs_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hpos, Option.getD_some]
    exact List.getElem_mem hpos
  have hrep_L : repDart ctx.gdata i ∈ listOfDarts ctx.L := by
    unfold listOfDarts; rw [List.mem_flatten]
    exact ⟨Kepler.Assembly.listPairs ctx.L[i], List.mem_map_of_mem hl_mem, hrep_in_lp⟩
  exact ⟨ctx.g (repDart ctx.gdata i), ctx.g_mem_dartsTl hrep_L, rfl⟩

/-- Direct standard-three `PerimeterBound` from `FAN_PERIMETER_LE_2PI` + `p21_hL_of_fullySurrounded`
(replaces obsolete `Kepler.Text.TameLpPerimeter.fully_surrounded_perimeter_bound'`). -/
theorem fully_surrounded_perimeter_bound_direct (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) (hsurr : FullySurrounded V E) :
    PerimeterBound V E hfan := by
  intro f hf
  obtain ⟨d, hd, rfl⟩ := p20_face_representation (hypermapOfFanTl V E hfan) hf
  have hcl := p21_hL_of_fullySurrounded hfan hsurr d hd
  have hhedge : ∀ v ∈ vPrime_p2 V ((hypermapOfFanTl V E hfan).face d),
      ∃ w, {v, w} ∈ ePrime_p2 E ((hypermapOfFanTl V E hfan).face d) :=
    LOCAL_FAN_IMP_HEDGE hcl.1
  have hfin : ((hypermapOfFanTl V E hfan).face d).Finite :=
    orbitMap_finite (hypermapOfFanTl V E hfan).faceMap_permutes d
  rw [perimSumFaceArc V E _ hcl.1 hhedge hfin]
  rw [← FAN_PERIMETER hcl.1 hhedge]
  exact Kepler.Text.Local.FAN_PERIMETER_LE_2PI hcl hhedge

/-- Unconditional `Tame9a` on `hypermapOfFanTl V (ESTD V) hfan` for any contravening fan. -/
theorem contravening_tame9a (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) : Tame9a (hypermapOfFanTl V (ESTD V) hfan) :=
  CRTTXAT (fun V' hfan' hc' => JGTDEBU4 V' hc' hfan') V hc hfan
    (fully_surrounded_perimeter_bound_direct V (ESTD V) hfan
      (contravening_lp_fan_of_fan V hfan hc).2.1)

/-- Helper for `tau_hi` at `E = ESTD V`. -/
private theorem tau_hi_estd {V : Set V3} {hfan : FAN 0 V (ESTD V)}
    (hlpfan : LpFan V (ESTD V)) (hc : Kepler.Assembly.Contravening V)
    (hmain : lp_main_estimate) {f : Set (V3 × V3)}
    (hf : f ∈ (hypermapOfFanTl V (ESTD V) hfan).faceSet) :
    |tauVEF_p2 V (ESTD V) f| ≤ ((tgtM : ℚ) : ℝ) := by
  have h9a : Tame9a (hypermapOfFanTl V (ESTD V) hlpfan.1) :=
    contravening_tame9a V hlpfan.1 hc
  have hadm1 := MQMSMAB_adm1 V hlpfan hmain h9a
  have hnonneg : ∀ f' ∈ (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet,
      0 ≤ tauVEF_p2 V (ESTD V) f' := by
    rintro f' ⟨d, hd, rfl⟩
    have hdt := hadm1 d hd
    have hd0 : 0 ≤ dTame ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard := by
      unfold dTame; split <;> try norm_num
      split <;> try norm_num
      split <;> try norm_num
      split <;> try norm_num
      unfold tgt; norm_num
    exact le_trans hd0 hdt
  have hfinFS : (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet.Finite :=
    (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet_finite
  have hle_sum : tauVEF_p2 V (ESTD V) f
      ≤ setSum (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet
          (fun f' => tauVEF_p2 V (ESTD V) f') := by
    rw [setSum, dif_pos hfinFS]
    exact Finset.single_le_sum (fun x hx => hnonneg x (hfinFS.mem_toFinset.mp hx))
      (hfinFS.mem_toFinset.mpr hf)
  have hsum := sum_tauVEF_upper_bound V (ESTD V) hlpfan.1 hlpfan.2.1 (le_of_lt hc.2.2.1)
  rw [abs_of_nonneg (hnonneg _ hf)]
  have htgt_eq : tgt = ((tgtM : ℚ) : ℝ) := by unfold tgt tgtM; norm_num
  linarith [four_pi_sub_20_sol0_lt_tgt]

/-- **Main Root-Standard Exact Head Theorem (8 families: `ye_hi, yy10, y4_hi,
y5_hi, y6_hi, y8_hi, y9_hi, tau_hi`)**: At root (`E = ESTD V`, `Contravening V`,
`lp_main_estimate`), all 8 `B1_STD_EXACT` families hold at `ctx.P = lpGeoPoint`. -/
theorem mSatRX_stdExactHead (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hc : Kepler.Assembly.Contravening ctx.V) (hmain : lp_main_estimate)
    {f : FamX} (hf : isStdExactHeadFam f = true) {i : Nat} (hi : i ∈ famIndicesX ctx.gdata f) :
    mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
  cases f with
  | inl f0 =>
    cases f0 <;> simp only [isStdExactHeadFam] at hf <;> try exact absurd hf (by decide)
    · -- tau_hi
      have hf_mem := lpFanFace_mem_faceSet ctx hi
      rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
      dsimp only at hE hc hf_mem ⊢
      subst hE
      unpack_row; exact tau_hi_estd hlpfan hc hmain hf_mem
    · unpack_row; unfold lpyeFan; exact (yk_in_std hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))).2
    · unpack_row; exact y4_hi_std ctx.hfan hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))
    · unpack_row; exact y5_hi_std ctx.hfan hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))
    · unpack_row; exact y6_hi_std hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))
  | y8_hi =>
    unpack_row; norm_num; linarith [y8_hi_std ctx.hfan hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi)), hh0]
  | y9_hi =>
    unpack_row; norm_num; linarith [y9_hi_std ctx.hfan hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi)), hh0]
  | yy10 =>
    unpack_row; unfold lpyeFan; norm_num
    linarith [(yk_in_std hE (ctx.g_mem_dart1 (ctx.dr_mem_darts hi))).1, hh0]
  | _ => exact absurd hf (by decide)

/-! ## §5 Guarded `RHBLO` and `RHBHI` (HOL `lp_ineqs_proofs.vhl:1359-1379`) -/

theorem mSatRX_RHBLO_guarded (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartIdx ctx.gdata)
    (hguard : ctx.P (.inl (.yn (dr ctx.gdata i).1)) ≤ 2.18) :
    mSatRX ctx.P (modelOfReal ctx.gdata .RHBLO i) := by
  have hd1 := ctx.g_mem_dart1 (ctx.dr_mem_darts hi)
  have hv := yk_norm_v ctx.hlpfan.2.2.2.1 (yk_in_dart_inV ctx.hfan hd1).1
  have hyn : lpynFan (ctx.g (dr ctx.gdata i)).1 ≤ 2.18 := by
    unfold lpynFan; rw [ctx.hgdec]; exact hguard
  have hrho : lprhoFan (ctx.g (dr ctx.gdata i)).1 ≤ lpRho218 := by
    rw [lprhoFan_eq_exact hv, lplnFan_eq_linear hv]
    unfold lpRho218 lndefM inv052M
    have hlin : (1 : ℝ) - ((2.52 / 0.52 : ℝ) - (1 / 0.52 : ℝ) * lpynFan (ctx.g (dr ctx.gdata i)).1) ≤ 9 / 26 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlin lpConst1_nonneg_clean
    norm_num at hmul ⊢; linarith
  have hmul := mul_le_mul_of_nonneg_right hrho (azimDart_nonneg ctx.V ctx.E (ctx.g (dr ctx.gdata i)))
  unpack_row; change lprhoFan _ * azimDart _ _ _ + -lpRho218 * azimDart _ _ _ ≤ 0; linarith

theorem mSatRX_RHBHI_guarded (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ dartIdx ctx.gdata)
    (hguard : 2.18 ≤ ctx.P (.inl (.yn (dr ctx.gdata i).1))) :
    mSatRX ctx.P (modelOfReal ctx.gdata .RHBHI i) := by
  have hd1 := ctx.g_mem_dart1 (ctx.dr_mem_darts hi)
  have hv := yk_norm_v ctx.hlpfan.2.2.2.1 (yk_in_dart_inV ctx.hfan hd1).1
  have hyn : 2.18 ≤ lpynFan (ctx.g (dr ctx.gdata i)).1 := by
    unfold lpynFan; rw [ctx.hgdec]; exact hguard
  have hrho : lpRho218 ≤ lprhoFan (ctx.g (dr ctx.gdata i)).1 := by
    rw [lprhoFan_eq_exact hv, lplnFan_eq_linear hv]
    unfold lpRho218 lndefM inv052M
    have hlin : (9 / 26 : ℝ) ≤ (1 : ℝ) - ((2.52 / 0.52 : ℝ) - (1 / 0.52 : ℝ) * lpynFan (ctx.g (dr ctx.gdata i)).1) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlin lpConst1_nonneg_clean
    norm_num at hmul ⊢; linarith
  have hmul := mul_le_mul_of_nonneg_right hrho (azimDart_nonneg ctx.V ctx.E (ctx.g (dr ctx.gdata i)))
  unpack_row; change lpRho218 * azimDart _ _ _ + -(lprhoFan _ * azimDart _ _ _) ≤ 0; linarith

/-! ## §6 Axiom probes -/


end Kepler.Text.LP.GeoCore.HeadSupply
