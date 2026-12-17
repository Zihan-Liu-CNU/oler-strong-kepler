/-
  Kepler.Text.LP.GeoCore.LpGeoIneq106 — Complete guarded geometric closure of
  `ineq106` (HOL `3020140039`, 41,712 archive bound instances) + quad reduction
  interfaces for `ineq119` / `ineq120` (lane `lp-hlp-modelsatr-deffix-w1`,
  2026-12-08).

  Main results:
  * `deltaY_pos_of_Icc_252` — `0 < deltaY y1 y2 y3 2.52 y5 y6` on `[2, 2.52]^5`.
  * `y4pFan_ge_252_of_card_gt_3` — on an `LpFan V (ESTD V)`, any dart `d` with
    `3 < (H.face d).ncard` satisfies `2.52 ≤ y4pFan V (ESTD V) d` (via
    `conforming_diagonal`, mirroring HOL `y4'_lo_2h0`).
  * `mSatRX_ineq106_guarded` — for any `i ∈ dartIdx ctx.gdata` whose face has
    length `> 3`, `mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq106) i)`.
  * `mSatRX_ineq119_of_quad` / `mSatRX_ineq120_of_quad` — exact bridge from
    4-dart `tauVEF` quad inequalities (`Lp_details.quad_3862621143_revised` /
    `quad_4240815464_a`) to `modelOfReal` for `ineq119` and `ineq120`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoStdNonlin
public import Kepler.Text.Local.TrigHelpersCompat


@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.Ineq106

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Assembly (listOfDarts GoodList findFaceDarts)
open Kepler.Text.TameLp (findFaceDarts_nodup)
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.YBridge Kepler.Text.LP.GeoCore.StdNonlin

/-! ## §1 Positivity of `deltaY` on `[2, 2.52]^5 × {2.52}` -/

/-- `deltaX` is strictly positive on `[4, 6.3504]^5 × {6.3504}` (in particular
for `y1, y2, y3, y5, y6 ∈ [2, 2.52]` and `y4 = 2.52`). -/
theorem deltaY_pos_of_Icc_252 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h5 : 2 ≤ y5 ∧ y5 ≤ 2.52)
    (h6 : 2 ≤ y6 ∧ y6 ≤ 2.52) :
    0 < deltaY y1 y2 y3 2.52 y5 y6 := by
  unfold deltaY deltaX
  set x1 := y1 * y1
  set x2 := y2 * y2
  set x3 := y3 * y3
  set x5 := y5 * y5
  set x6 := y6 * y6
  have hx1 : 4 ≤ x1 ∧ x1 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : 4 ≤ x2 ∧ x2 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : 4 ≤ x3 ∧ x3 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : 4 ≤ x5 ∧ x5 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : 4 ≤ x6 ∧ x6 ≤ 6.3504 := ⟨by nlinarith, by nlinarith⟩
  have ha : 0 ≤ x1 - 4 := by linarith
  have hb : 0 ≤ 6.3504 - x1 := by linarith
  have hc : 0 ≤ x2 - 4 := by linarith
  have hd : 0 ≤ 6.3504 - x2 := by linarith
  have he : 0 ≤ x3 - 4 := by linarith
  have hf : 0 ≤ 6.3504 - x3 := by linarith
  have hg : 0 ≤ x5 - 4 := by linarith
  have hh : 0 ≤ 6.3504 - x5 := by linarith
  have hi : 0 ≤ x6 - 4 := by linarith
  have hj : 0 ≤ 6.3504 - x6 := by linarith
  have hbound :
      x1 * (2.52 * 2.52) * (-x1 + x2 + x3 - 2.52 * 2.52 + x5 + x6) +
      x2 * x5 * (x1 - x2 + x3 + 2.52 * 2.52 - x5 + x6) +
      x3 * x6 * (x1 + x2 - x3 + 2.52 * 2.52 + x5 - x6) -
      x2 * x3 * (2.52 * 2.52) - x1 * x3 * x5 - x1 * x2 * x6 - (2.52 * 2.52) * x5 * x6
      ≥ 4 * (6.3504) * (4 + 4 + 4 + 4 - 6.3504 - 6.3504)
        - (6.3504 - 4) * (6.3504 - 4) * 6.3504 * 2 := by
    nlinarith [mul_nonneg ha hc, mul_nonneg ha he, mul_nonneg ha hg, mul_nonneg ha hi,
      mul_nonneg hb hd, mul_nonneg hb hf, mul_nonneg hb hh, mul_nonneg hb hj,
      mul_nonneg hc he, mul_nonneg hc hg, mul_nonneg hc hi,
      mul_nonneg hd hf, mul_nonneg hd hh, mul_nonneg hd hj,
      mul_nonneg he hg, mul_nonneg he hi, mul_nonneg hf hh, mul_nonneg hf hj,
      mul_nonneg hg hi, mul_nonneg hh hj,
      sq_nonneg (x2 - x6), sq_nonneg (x3 - x5), sq_nonneg (x2 - x3), sq_nonneg (x5 - x6)]
  linarith

/-! ## §2 Non-triangular face diagonal bound (`y4'_lo_2h0`) -/

private theorem fullySurrounded_conforming_106 (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) (hsurr : FullySurrounded V E) :
    conformingFan 0 V E hfan := by
  have hsN : ∀ v ∈ V, surroundedNode V E v := fun v _ d hd _ => hsurr d hd
  have hcard3 : ∀ v ∈ V, 3 ≤ (setOfEdge v V E).ncard := fun v hv =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (hsN v hv)
  have hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard := fun v hv =>
    lt_of_lt_of_le (by omega) (hcard3 v hv)
  have hfan80 : fan80 0 V E := by
    intro v u he
    have hvV : v ∈ V := (FAN_in_setOfEdge 0 V E v u hfan he).1
    have hlt : azimDart V E (v, u) < Real.pi := hsN v hvV (v, u) (Set.mem_union_right _ he) rfl
    have hne : v ≠ u := edge_ne_of_fan hfan he
    have heq : azimDart V E (v, u) = azim 0 v u (sigmaFan 0 V E v u) := by
      show (if (v, u).1 = (v, u).2 then 2 * Real.pi else
        if (setOfEdge (v, u).1 V E).ncard > 1 then
          azim 0 (v, u).1 (v, u).2 (sigmaFan 0 V E (v, u).1 (v, u).2) else 2 * Real.pi) = _
      rw [if_neg hne, if_pos (hcard v hvV)]
    rw [heq] at hlt
    refine ⟨lt_of_le_of_ne (azim_nonneg 0 v u _) (fun h0 => ?_), hlt⟩
    have hsoene : setOfEdge v V E ≠ {u} := by
      intro h1; have hcp := hcard3 v hvV; rw [h1, Set.ncard_singleton] at hcp; omega
    have hsig := SIGMA_FAN hsoene hfan ((properties_of_setOfEdge_fan 0 V E v u hfan).mp he)
    exact hsig.2.1 (unique_azim0_point_fan hfan he
      ((properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v u) hfan).mpr hsig.1) h0.symm).symm
  exact PIIJBJK 0 V E hfan ⟨hfan, hcard, hfan80⟩

/-- On an `LpFan V (ESTD V)`, any dart `d ∈ dart1OfFan V (ESTD V)` whose face
has `> 3` darts satisfies `2.52 ≤ y4pFan V (ESTD V) d` (HOL `y4'_lo_2h0`). -/
theorem y4pFan_ge_252_of_card_gt_3 {V : Set V3} (hlpfan : LpFan V (ESTD V))
    {d : V3 × V3} (hd : d ∈ dart1OfFan V (ESTD V))
    (hgt : 3 < ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard) :
    (2.52 : ℝ) ≤ y4pFan V (ESTD V) d := by
  rcases d with ⟨v, w⟩
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hconf := fullySurrounded_conforming_106 V (ESTD V) hfan hfs
  have hvwE : {v, w} ∈ ESTD V := hd
  have hvV : v ∈ V := (FAN_in_setOfEdge 0 V (ESTD V) v w hfan hvwE).1
  have hwV : w ∈ V := (FAN_in_setOfEdge 0 V (ESTD V) v w hfan hvwE).2.1
  set u := sigmaFan 0 V (ESTD V) v w with hu_def
  have hvu1 : (v, u) ∈ dart1OfFan V (ESTD V) := sigmaFan_mem_dart1_clean hfan hd
  have huV : u ∈ V := (FAN_in_setOfEdge 0 V (ESTD V) v u hfan hvu1).2.1
  have hsoene : setOfEdge v V (ESTD V) ≠ {w} := by
    intro h1; have hcp := hconf.1 v hvV; rw [h1, Set.ncard_singleton] at hcp; omega
  have hsig := SIGMA_FAN hsoene hfan ((properties_of_setOfEdge_fan 0 V (ESTD V) v w hfan).mp hvwE)
  have hwu : w ≠ u := hsig.2.1.symm
  have hy4p : y4pFan V (ESTD V) (v, w) = dist w u := (ys_eq_alt hfan hd).2.2.2.1
  rw [hy4p]
  have h252 : (2.52 : ℝ) = 2 * h0 := by norm_num [h0]
  rw [h252]
  by_contra hlt
  have hlt' : dist w u < 2 * h0 := lt_of_not_ge hlt
  have hwuE : {w, u} ∈ ESTD V := by
    by_contra hnotE
    have hge := hlpfan.2.2.1 w u hwV huV hwu hnotE
    linarith
  let H := hypermapOfFanTl V (ESTD V) hfan
  let f := H.face (v, w)
  have hfs_face : f ∈ @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V (ESTD V) hfan) := by
    show H.face (v, w) ∈ H.faceSet
    exact ⟨(v, w), mem_dartsTl hd, rfl⟩
  -- Face iteration via wk_fan3 toolkit: f d = (w, u), f² d = (u, v), f³ d = d
  have hba : {w, v} ∈ ESTD V := by rw [Set.pair_comm]; exact hd
  set u' := inverse1SigmaFan 0 V (ESTD V) w v with hu'_def
  have hfw : H.faceMap (v, w) = (w, u') := by
    have h6 : H.faceMap (v, w) = (w, inverseSigmaFan 0 V (ESTD V) w v) := by
      rw [faceMapTl_apply hd]; rfl
    rw [h6, ← inverse_sigma_fan_eq_inverse1 hfan hba]
  have hww'1 : (w, u') ∈ dart1OfFan V (ESTD V) := (INVERSE1_SIGMA_FAN hfan).1 v hba
  have hww'_f : (w, u') ∈ f := ⟨1, by simp [Function.iterate_one, hfw]⟩
  have huv1 : (u, v) ∈ dart1OfFan V (ESTD V) := by
    show {u, v} ∈ ESTD V
    rw [Set.pair_comm]; exact hvu1
  have hz : H.faceMap (u, v) = (v, w) := by
    have hsym : {u, v} ∈ ESTD V := by rw [Set.pair_comm]; exact hvu1
    have hz1 : (u, v) ∈ dart1OfFan V (ESTD V) :=
      (properties_of_setOfEdge_fan 0 V (ESTD V) u v hfan).mpr
        ⟨hsym, FAN_EDGE_EL_V hfan hsym⟩
    have hz2 : H.faceMap (u, v) = fFanPairExt 0 V (ESTD V) (u, v) := by
      rw [faceMapTl_apply hz1]
      simp only [fFanPairExt, if_pos hz1]
    have hedg : {v, u} ∈ ESTD V := by
      rw [Set.pair_comm]; exact hz1
    have hinv : inverseSigmaFan 0 V (ESTD V) v u = w := by
      have h3' := (INVERSE1_SIGMA_FAN hfan).2.2 w hd
      rw [inverse_sigma_fan_eq_inverse1 hfan hedg] at h3'
      exact h3'
    rw [hz2]
    simp only [fFanPairExt, if_pos hz1, fFanPair]
    rw [hinv]
  have huv_f : (u, v) ∈ f := by
    have hfin := H.face_finite (v, w)
    have hmaps : ∀ x ∈ hfin.toFinset, H.faceMap x ∈ hfin.toFinset := by
      intro x hx
      rcases hfin.mem_toFinset.mp hx with ⟨n, rfl⟩
      exact hfin.mem_toFinset.mpr ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (f := fun x _ => H.faceMap x)
      (s := hfin.toFinset) (t := hfin.toFinset)
      hmaps (fun a _ b _ h => H.faceMap.injective h) le_rfl
    obtain ⟨z, hz_mem, hfz⟩ := hsurj (v, w) (hfin.mem_toFinset.mpr ⟨0, rfl⟩)
    have hzu : z = (u, v) := H.faceMap.injective (hfz.symm.trans hz.symm)
    exact hzu ▸ hfin.mem_toFinset.mp hz_mem
  have hne_d : (w, u') ≠ (u, v) := by
    intro heq
    exact hwu (congrArg Prod.fst heq)
  obtain ⟨_, h3way⟩ := hconf.2.2.2.2.2 f hfs_face (w, u') hww'_f (u, v) huv_f hne_d
  rcases h3way with h1 | h1 | h1
  · have hfst := congrArg Prod.fst h1
    simp only [f1Fan] at hfst
    exact (edge_ne_of_fan hfan hvwE) hfst.symm
  · have huw' : {u', w} ∈ ESTD V := by
      rw [Set.pair_comm]; exact hww'1
    have hstep2 : H.faceMap (w, u') = (u, v) := by
      rw [faceMapTl_apply hww'1]
      have hiff : fFanPair 0 V (ESTD V) (w, u') = f1Fan 0 V (ESTD V) (w, u') := by
        unfold fFanPair f1Fan; dsimp only
        rw [← inverse_sigma_fan_eq_inverse1 hfan huw']
      rw [hiff, ← h1]
    have hfix : (H.faceMap^[3]) (v, w) = (v, w) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hfw, hstep2, hz]
    have hle3 : (H.face (v, w)).ncard ≤ 3 :=
      card_orbit_le H.faceMap (by omega) hfix
    change 3 < (H.face (v, w)).ncard at hgt
    omega
  · have h0V : (0 : V3) ∉ V := hfan.2.2.2.1
    have hdis : Disjoint ({0} : Set V3) ({w, u} : Set V3) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [Set.mem_singleton_iff] at hz1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz2
      rcases hz2 with rfl | rfl
      · exact h0V (hz1 ▸ hwV)
      · exact h0V (hz1 ▸ huV)
    have hmid : ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u) ∈ affGt ({0} : Set V3) ({w, u} : Set V3) := by
      rw [aff_gt_1_2 hdis]
      refine ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      module
    have hmid_in : ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u) ∈ dartsetLeadsIntoFan 0 V (ESTD V) f :=
      h1 hmid
    have hmid_yfan : ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u) ∈ yfan 0 V (ESTD V) :=
      dartset_leads_into_subset_yfan hfan hconf.1 hconf.2.1 hfs_face hmid_in
    have hmid_xfan : ((1 / 2 : ℝ) • w + (1 / 2 : ℝ) • u) ∈ xfan 0 V (ESTD V) :=
      AFF_GE_SUBSET_XFAN 0 V (ESTD V) w u hwuE (aff_gt_subset_aff_ge hdis hmid)
    exact hmid_yfan.2 hmid_xfan

/-! ## §3 Guarded `ineq106` geometric closure (`3020140039`, 41,712 instances) -/

private theorem lpIneq_of_id' (hlpineq : Kepler.Assembly.LpIneqs) (id : String)
    (hid : id ∈ Kepler.Assembly.idsLpIneqs) :
    Kepler.Assembly.lpIneqProp id :=
  hlpineq id hid

/-- The `GraphData` face (raw `Nat` list) has the same length as the
hypermap `findFaceDarts` orbit list. -/
private theorem faceLen_eq_findFaceDarts (ctx : LpGeoCtx) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts ctx.L) :
    (ctx.gdata.faces.getD (GraphData.faceOf ctx.gdata d) []).length
      = (findFaceDarts ctx.L d).length := by
  have h1 : pk ctx.gdata (GraphData.faceOf ctx.gdata d)
      = Kepler.Assembly.listPairs (ctx.L.getD (GraphData.faceOf ctx.gdata d) []) :=
    pk_eq_listPairs_getD ctx.L (GraphData.faceOf ctx.gdata d)
  have h2 : pk ctx.gdata (GraphData.faceOf ctx.gdata d) = findFaceDarts ctx.L d :=
    graphData_faceAt_eq_findFaceDarts hd
  have h3 : (Kepler.Assembly.listPairs (ctx.L.getD (GraphData.faceOf ctx.gdata d) [])).length
      = (findFaceDarts ctx.L d).length := congrArg List.length (h1.symm.trans h2)
  rw [listPairs_length] at h3
  exact h3

/-- **Guarded `ineq106` closure**: For any `i ∈ dartIdx ctx.gdata` whose face
has length `> 3`, the unperturbed geometric point `ctx.P` satisfies
`modelOfReal ctx.gdata (.inl .ineq106) i` (and hence `rowOfDatX` for all
`3 ≤ p ≤ 7` via `rowValidOfReal`). -/
theorem mSatRX_ineq106_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    (hlpineq : Kepler.Assembly.LpIneqs)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq106))
    (hgt : 3 < (ctx.gdata.faces.getD (ctx.gdata.faceOf (dr ctx.gdata i)) []).length) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq106) i) := by
  have hdL : dr ctx.gdata i ∈ listOfDarts ctx.L := ctx.dr_mem_darts hi
  have hd1 : ctx.g (dr ctx.gdata i) ∈ dart1OfFan ctx.V ctx.E := ctx.g_mem_dart1 hdL
  have hfs : FullySurrounded ctx.V ctx.E := ctx.hlpfan.2.1
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have hpack : Packing ctx.V := ctx.hlpfan.2.2.2.2
  have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
  have hface_card : 3 < ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dr ctx.gdata i))).ncard := by
    have hfeq := ctx.face_image_eq hdL
    have hlen := ctx.list_face_eq_findFaceDarts hdL
    have hinj : Set.InjOn ctx.g {x | x ∈ findFaceDarts ctx.L (dr ctx.gdata i)} := fun a ha b hb =>
      ctx.hgBij.injOn
        (Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_darts_of_mem_findFace ctx.L ha)))
        (Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_darts_of_mem_findFace ctx.L hb)))
    have hcoe : ({x | x ∈ findFaceDarts ctx.L (dr ctx.gdata i)} : Set (ℕ × ℕ)) =
        ↑(findFaceDarts ctx.L (dr ctx.gdata i)).toFinset := by ext x; simp
    have himg : (ctx.g '' {x | x ∈ findFaceDarts ctx.L (dr ctx.gdata i)}).ncard =
        (findFaceDarts ctx.L (dr ctx.gdata i)).length := by
      rw [hinj.ncard_image, hcoe, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup (findFaceDarts_nodup ctx.hL.1 _)]
    have hfacelen := faceLen_eq_findFaceDarts ctx hdL
    rw [← hfeq, hlen, himg, ← hfacelen]
    exact hgt
  have hy4p_ge : (2.52 : ℝ) ≤ y4pFan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) := by
    rcases ctx with ⟨V, E, hfan, L, hL, hnodes, g, h, hlpfan, hgBij, hcomm, hbijH, hgdec, hiff⟩
    dsimp only at hE hd1 hface_card ⊢; subst hE
    exact y4pFan_ge_252_of_card_gt_3 hlpfan hd1 hface_card
  have hb1 : (2 : ℝ) ≤ y1Fan (ctx.g (dr ctx.gdata i)) ∧ y1Fan (ctx.g (dr ctx.gdata i)) ≤ 2.52 :=
    ⟨by linarith [y1_lo ctx.hfan hsub hd1], by linarith [y1_hi ctx.hfan hsub hd1, hh0]⟩
  have hb2 : (2 : ℝ) ≤ y2Fan (ctx.g (dr ctx.gdata i)) ∧ y2Fan (ctx.g (dr ctx.gdata i)) ≤ 2.52 :=
    ⟨by linarith [y2_lo ctx.hfan hsub hd1], by linarith [y2_hi ctx.hfan hsub hd1, hh0]⟩
  have hb3 : (2 : ℝ) ≤ y3Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ∧
      y3Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ≤ 2.52 :=
    ⟨by linarith [y3_lo ctx.hfan hsub hd1], by linarith [y3_hi ctx.hfan hsub hd1, hh0]⟩
  have hb5 : (2 : ℝ) ≤ y5Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ∧
      y5Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i)) ≤ 2.52 :=
    ⟨by linarith [y5_lo ctx.hfan hpack hd1], by linarith [y5_hi_std2 ctx.hfan hE hd1, hh0]⟩
  have hb6 : (2 : ℝ) ≤ y6Fan (ctx.g (dr ctx.gdata i)) ∧ y6Fan (ctx.g (dr ctx.gdata i)) ≤ 2.52 :=
    ⟨by linarith [y6_lo ctx.hfan hpack hd1], by linarith [y6_hi_std2 hE hd1, hh0]⟩
  have hst : Kepler.Assembly.lpIneqStatement_079 :=
    lpIneq_of_id' hlpineq "3020140039" (by decide)
  have hgt79 := hst _ _ _ 2.52 _ _
    ⟨by linarith [hb1.1], hb1.2⟩ ⟨by linarith [hb2.1], hb2.2⟩
    ⟨by linarith [hb3.1], hb3.2⟩ ⟨le_refl _, le_refl _⟩
    ⟨by linarith [hb5.1], hb5.2⟩ ⟨by linarith [hb6.1], hb6.2⟩
  have hd_pos : 0 < deltaY (y1Fan (ctx.g (dr ctx.gdata i))) (y2Fan (ctx.g (dr ctx.gdata i)))
      (y3Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i))) 2.52
      (y5Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i))) (y6Fan (ctx.g (dr ctx.gdata i))) :=
    deltaY_pos_of_Icc_252 hb1 hb2 hb3 hb5 hb6
  have hd'_nn : 0 ≤ deltaY (y1Fan (ctx.g (dr ctx.gdata i))) (y2Fan (ctx.g (dr ctx.gdata i)))
      (y3Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i))) (y4pFan ctx.V ctx.E (ctx.g (dr ctx.gdata i)))
      (y5Fan ctx.V ctx.E (ctx.g (dr ctx.gdata i))) (y6Fan (ctx.g (dr ctx.gdata i))) := by
    rcases hdg : ctx.g (dr ctx.gdata i) with ⟨v, w⟩
    have h4 := DELTA_Y_POS_4POINTS (0 : V3) v w (sigmaFan 0 ctx.V ctx.E v w)
    have hy := ys_eq_alt ctx.hfan (hdg ▸ hd1)
    simpa [hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1, hy.2.2.2.2.2, dist_zero_left,
      dist_comm] using h4
  have hmono := dih_y_mono_p22 _ _ _ 2.52 _ _ _ hy4p_ge (by linarith [hb1.1]) (by norm_num) hd_pos hd'_nn
  have haz := azimDart_eq_dihY_clean ctx.hfan hfs hd1
  simp only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, liftModel, modelOf, lsumR,
    List.map_cons, List.map_nil, Rat.cast_neg, Rat.cast_one, Rat.cast_intCast, LpGeoCtx.P, lpGeoPoint]
  rw [haz]
  norm_num
  linarith

/-! ## §4 Quad reduction interfaces for `ineq119` and `ineq120` -/

/-- Exact bridge from a 4-dart `tauVEF` inequality (HOL `ineq119_tauVEF`,
`Lp_details.quad_3862621143_revised`) to `modelOfReal` for `ineq119`. -/
theorem mSatRX_ineq119_of_quad (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq119))
    (htau_nn : 0 ≤ tauVEF_p2 ctx.V ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i))))
    (hq : 0 ≤ tauVEF_p2 ctx.V ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i)))
      - 0.453 * azimDart ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) + 0.777) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq119) i) := by
  have hdL := ctx.dk_mem_darts hi
  simp only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, liftModel, modelOf, lsumR,
    List.map_cons, List.map_nil, Rat.cast_neg, Rat.cast_one, Rat.cast_intCast, LpGeoCtx.P,
    lpGeoPoint, lptauList, lptauFan]
  rw [ctx.lpFanFace_faceOf_eq hdL, abs_of_nonneg htau_nn]
  norm_num
  linarith

/-- Exact bridge from a 4-dart `tauVEF` inequality (HOL `ineq120_tauVEF`,
`Lp_details.quad_4240815464_a`) to `modelOfReal` for `ineq120`. -/
theorem mSatRX_ineq120_of_quad (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata (.inl .ineq120))
    (htau_nn : 0 ≤ tauVEF_p2 ctx.V ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i))))
    (hq : 0 ≤ tauVEF_p2 ctx.V ctx.E
        ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face (ctx.g (dk ctx.gdata 4 i)))
      + 0.7573 * azimDart ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) - 1.433) :
    mSatRX ctx.P (modelOfReal ctx.gdata (.inl .ineq120) i) := by
  have hdL := ctx.dk_mem_darts hi
  simp only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, liftModel, modelOf, lsumR,
    List.map_cons, List.map_nil, Rat.cast_neg, Rat.cast_one, Rat.cast_intCast, LpGeoCtx.P,
    lpGeoPoint, lptauList, lptauFan]
  rw [ctx.lpFanFace_faceOf_eq hdL, abs_of_nonneg htau_nn]
  norm_num
  linarith


end Kepler.Text.LP.GeoCore.Ineq106
