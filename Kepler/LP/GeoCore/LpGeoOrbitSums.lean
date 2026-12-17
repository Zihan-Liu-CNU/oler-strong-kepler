/-
  Kepler.Text.LP.GeoCore.LpGeoOrbitSums — Kernel proofs for ALL 21 remaining
  `B2_UNCOND_REALCONST` orbit-sum and `sol_hi` families at the exact
  unperturbed geometric point `ctx.P = lpGeoPoint` under `modelOfReal`
  (lane `lp-hlp-ck23-modelsat-w1`, 2026-12-08):

  * Node sums (4 families, unconditional for any `LpGeoCtx`):
    `azim_sum`, `azim_sum_neg`, `rhazim_sum`, `rhazim_sum_neg`
    (via `GoodListNodesTl` + `TameLp.SUM_AZIM_DART_NODE_TL`).
  * Face `sol` sums & upper bound (9 families, unconditional for any `LpGeoCtx`):
    `sol_sum3..6`, `sol_sum3..6_neg`, `sol_hi`
    (via `p6g_fullySurrounded_conforming` + `SUM_SOL_IN_FACE_SET_EQ_4PI`).
  * Face `tau` sums (8 families, under `lp_tau` and unconditionally at root
    `E = ESTD V` via `MQMSMAB_adm1` + `fully_surrounded_perimeter_bound'`):
    `tau_sum3..6`, `tau_sum3..6_neg`.

  Together with `RealEmit.rowValidOfReal`, all 21 families immediately produce
  `rowSatXR ctx.P (rowOfDatX ctx.gdata p f i)` for every `3 ≤ p ≤ 7` with zero
  perturbation.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoHeadSupply

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.OrbitSums

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listPairs listOfDarts findFaceDarts GoodList)
open Kepler.Graphs
open Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.RealConst
open Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge
open Kepler.Text.LP.GeoCore.HeadSupply

/-! ## §1 Node-orbit sums (`azim_sum/_neg`, `rhazim_sum/_neg`) -/

private theorem node_image_eq (ctx : LpGeoCtx) {d : ℕ × ℕ} (hd : d ∈ listOfDarts ctx.L) :
    ctx.g '' (hypermapOfList ctx.L ctx.hL).node d
      = (hypermapOfFanTl ctx.V ctx.E ctx.hfan).node (ctx.g d) := by
  have hdH : d ∈ (hypermapOfList ctx.L ctx.hL).darts := List.mem_toFinset.mpr hd
  have hiter : ∀ n : ℕ,
      (hypermapOfFanTl ctx.V ctx.E ctx.hfan).nodeMap^[n] (ctx.g d)
        = ctx.g ((hypermapOfList ctx.L ctx.hL).nodeMap^[n] d) ∧
      (hypermapOfList ctx.L ctx.hL).nodeMap^[n] d ∈ (hypermapOfList ctx.L ctx.hL).darts := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hdH⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1,
          (ctx.hcomm _ ih.2).2.1]
      refine ⟨rfl, ?_⟩
      by_contra hnot
      have hfix := (hypermapOfList ctx.L ctx.hL).nodeMap_permutes _ hnot
      have hinj := (hypermapOfList ctx.L ctx.hL).nodeMap.injective hfix
      exact hnot (hinj.symm ▸ ih.2)
  ext y
  constructor
  · rintro ⟨x, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, by simpa [Equiv.Perm.coe_pow] using (hiter n).1⟩
  · rintro ⟨n, rfl⟩
    exact ⟨(hypermapOfList ctx.L ctx.hL).nodeMap^[n] d,
      ⟨n, by simp [Equiv.Perm.coe_pow]⟩,
      by simpa [Equiv.Perm.coe_pow] using (hiter n).1.symm⟩

private theorem nodeDarts_eq_node_orbit (ctx : LpGeoCtx) {i : Nat}
    (hi : i ∈ nodeIdx ctx.gdata) :
    ∃ d0 ∈ listOfDarts ctx.L,
      d0.1 = el ctx.gdata i ∧
      (ctx.gdata.nodeDarts (el ctx.gdata i)).Nodup ∧
      ctx.g '' (↑(ctx.gdata.nodeDarts (el ctx.gdata i)).toFinset : Set (ℕ × ℕ))
        = (hypermapOfFanTl ctx.V ctx.E ctx.hfan).node (ctx.g d0) := by
  set x := el ctx.gdata i
  have hx_el : x ∈ Kepler.Text.TameLp.elementsOfList ctx.L := by
    have h1 := ctx.el_mem_elements hi
    rw [Point.mem_elements] at h1
    exact (List.mem_eraseDups).mpr h1
  have hmem_ns : {d | d ∈ listOfDarts ctx.L ∧ d.1 = x} ∈ nodesOfListSet ctx.L :=
    ⟨x, hx_el, rfl⟩
  rw [← ctx.hnodes] at hmem_ns
  rcases hmem_ns with ⟨d0, hd0H, hd0_eq⟩
  have hd0L : d0 ∈ listOfDarts ctx.L := List.mem_toFinset.mp hd0H
  have hd0_in : d0 ∈ orbitMap (hypermapOfList ctx.L ctx.hL).nodeMap d0 := ⟨0, rfl⟩
  rw [hd0_eq] at hd0_in
  have hnod : (ctx.gdata.nodeDarts x).Nodup := by
    unfold GraphData.nodeDarts
    rw [LpGeoCtx.gdata, graphData_darts_eq]
    exact ctx.hL.1.filter _
  have hcoe : (↑(ctx.gdata.nodeDarts x).toFinset : Set (ℕ × ℕ))
      = (hypermapOfList ctx.L ctx.hL).node d0 := by
    change _ = orbitMap (hypermapOfList ctx.L ctx.hL).nodeMap d0
    rw [hd0_eq]; ext d
    simp only [Finset.mem_coe, List.mem_toFinset, GraphData.nodeDarts,
      LpGeoCtx.gdata, graphData_darts_eq, List.mem_filter, beq_iff_eq, Set.mem_setOf_eq]
  refine ⟨d0, hd0L, hd0_in.2, hnod, ?_⟩
  rw [hcoe, node_image_eq ctx hd0L]

/-- Exact geometric node sum: `∑_{d ∈ nodeDarts x} azim(d) = 2π`. -/
theorem lsumR_nodeDarts_azim (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ nodeIdx ctx.gdata) :
    lsumR ((ctx.gdata.nodeDarts (el ctx.gdata i)).map (fun d => ctx.P (.inl (.azim d))))
      = 2 * Real.pi := by
  obtain ⟨d0, hd0L, _, hnod, himg⟩ := nodeDarts_eq_node_orbit ctx hi
  have hfin : ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).node (ctx.g d0)).Finite :=
    orbitMap_finite (hypermapOfFanTl ctx.V ctx.E ctx.hfan).nodeMap_permutes (ctx.g d0)
  have hbij : Set.BijOn ctx.g (↑(ctx.gdata.nodeDarts (el ctx.gdata i)).toFinset : Set (ℕ × ℕ))
      ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).node (ctx.g d0)) := by
    refine ⟨fun d hd => himg ▸ Set.mem_image_of_mem _ hd, ?_, fun y hy => by
      rw [← himg] at hy; exact hy⟩
    intro a ha b hb hab
    have haL : a ∈ listOfDarts ctx.L := by
      have := List.mem_toFinset.mp ha
      simp only [GraphData.nodeDarts, LpGeoCtx.gdata, graphData_darts_eq, List.mem_filter] at this
      exact this.1
    have hbL : b ∈ listOfDarts ctx.L := by
      have := List.mem_toFinset.mp hb
      simp only [GraphData.nodeDarts, LpGeoCtx.gdata, graphData_darts_eq, List.mem_filter] at this
      exact this.1
    exact ctx.hgBij.injOn (Finset.mem_coe.mpr (List.mem_toFinset.mpr haL))
      (Finset.mem_coe.mpr (List.mem_toFinset.mpr hbL)) hab
  rw [lsumR_map_toFinset _ _ hnod]
  have htr := lsumR_bijOn (F := fun y => azimDart ctx.V ctx.E y) (f := ctx.g)
    (ctx.gdata.nodeDarts (el ctx.gdata i)) hnod _ hbij hfin
  change ∑ d ∈ (ctx.gdata.nodeDarts (el ctx.gdata i)).toFinset, azimDart ctx.V ctx.E (ctx.g d) = _
  rw [htr]
  have hsum := SUM_AZIM_DART_NODE_TL ctx.hfan (ctx.g_mem_dart1 hd0L)
    (fun d hd _ => ctx.hlpfan.2.1 d hd)
  rw [setSum, dif_pos hfin] at hsum
  exact hsum

/-- Exact geometric node sum: `∑_{d ∈ nodeDarts x} rhazim(d) = 2π · rho(x)`. -/
theorem lsumR_nodeDarts_rhazim (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ nodeIdx ctx.gdata) :
    lsumR ((ctx.gdata.nodeDarts (el ctx.gdata i)).map (fun d => ctx.P (.inl (.rhazim d))))
      = 2 * Real.pi * ctx.P (.inl (.rho (el ctx.gdata i))) := by
  have hpt : ∀ d ∈ ctx.gdata.nodeDarts (el ctx.gdata i),
      ctx.P (.inl (.rhazim d)) = ctx.P (.inl (.rho (el ctx.gdata i))) * ctx.P (.inl (.azim d)) := by
    intro d hd
    have hd1 : d.1 = el ctx.gdata i := by
      simp only [GraphData.nodeDarts, List.mem_filter, beq_iff_eq] at hd; exact hd.2
    show lprhoFan (ctx.g d).1 * azimDart ctx.V ctx.E (ctx.g d)
      = lprhoFan (ctx.h (el ctx.gdata i)) * azimDart ctx.V ctx.E (ctx.g d)
    rw [ctx.hgdec, hd1]
  have hfac : ∀ l : List (ℕ × ℕ),
      (∀ d ∈ l, ctx.P (.inl (.rhazim d)) = ctx.P (.inl (.rho (el ctx.gdata i))) * ctx.P (.inl (.azim d))) →
      lsumR (l.map (fun d => ctx.P (.inl (.rhazim d))))
        = ctx.P (.inl (.rho (el ctx.gdata i))) * lsumR (l.map (fun d => ctx.P (.inl (.azim d)))) := by
    intro l hl
    induction l with
    | nil => simp [lsumR]
    | cons a t ih =>
      simp only [List.map_cons, lsumR]
      rw [hl a (List.mem_cons_self ..), ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
      ring
  rw [hfac _ hpt, lsumR_nodeDarts_azim ctx hi]; ring

/-! ## §2 Face-orbit sums (`sol_sum3..6`, `tau_sum3..6`, `sol_hi`) -/

private theorem sol_nonneg_clean (x : V3) (C : Set V3) : 0 ≤ sol x C := by
  unfold sol
  split
  · rename_i h
    exact div_nonneg (mul_nonneg (by norm_num) MeasureTheory.measureReal_nonneg)
      (pow_nonneg (le_of_lt (Classical.choose_spec h).1) 3)
  · exact le_refl 0

private theorem fullySurrounded_conforming_local (V : Set V3) (E : Set (Set V3))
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

/-- Under `FAN + FullySurrounded`, on any face `f ∈ faceSet`, `lpsolFan V E f`
equals both `sol 0 (dartsetLeadsIntoFan 0 V E f)` and the un-abs sum
`∑ azimDart - f.ncard * π + 2π`, and is bounded above by `4π`. -/
theorem lpsolFan_face_spec {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {f : Set (V3 × V3)}
    (hf : f ∈ (hypermapOfFanTl V E hfan).faceSet) :
    ∃ hfin : f.Finite,
      lpsolFan V E f = (∑ d ∈ hfin.toFinset, azimDart V E d) - (f.ncard : ℝ) * Real.pi + 2 * Real.pi ∧
      lpsolFan V E f ≤ 4 * Real.pi := by
  classical
  set H := hypermapOfFanTl V E hfan
  have hconf := fullySurrounded_conforming_local V E hfan hfs
  have hfeq2 : H.faceSet = @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) := rfl
  obtain ⟨d0, hd0, rfl⟩ := hf
  have hfin : (H.face d0).Finite := H.face_finite d0
  have hdartmem : ∀ y ∈ H.face d0, y ∈ dartOfFan V E := fun y hy =>
    Set.mem_union_right _ (dartsTl_mem (H.face_subset_darts hd0 hy))
  have hA : ∀ y ∈ H.face d0, azimDart V E y = azimFan 0 V E y.1 y.2 := by
    intro y hy
    have hlt : azimDart V E y < Real.pi := hfs y (hdartmem y hy)
    have hyne : y.1 ≠ y.2 := by
      intro heq
      have h2 : azimDart V E y = 2 * Real.pi := by simp only [azimDart, if_pos heq]
      linarith [Real.pi_pos]
    show (if y.1 = y.2 then 2 * Real.pi else azimFan 0 V E y.1 y.2) = _
    rw [if_neg hyne]
  have h5 := hconf.2.2.2.2.1 (H.face d0) (by rw [← hfeq2]; exact ⟨d0, hd0, rfl⟩)
  have hsol_eq : sol 0 (dartsetLeadsIntoFan 0 V E (H.face d0))
      = (∑ x ∈ hfin.toFinset, azimDart V E x) - ((H.face d0).ncard : ℝ) * Real.pi + 2 * Real.pi := by
    have h6 := h5.2.2
    have hz : ∑ᶠ y ∈ H.face d0, (azimFan 0 V E y.1 y.2 - Real.pi)
        = ∑ x ∈ hfin.toFinset, (azimFan 0 V E x.1 x.2 - Real.pi) := by
      conv_lhs => rw [← hfin.coe_toFinset, finsum_mem_coe_finset]
    have hS1 : ∑ x ∈ hfin.toFinset, azimFan 0 V E x.1 x.2
        = ∑ x ∈ hfin.toFinset, azimDart V E x :=
      Finset.sum_congr rfl fun x hx => (hA x (hfin.mem_toFinset.mp hx)).symm
    rw [hz, Finset.sum_sub_distrib, hS1, Finset.sum_const, nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card (H.face d0) hfin] at h6
    linarith
  have hsol_nn : 0 ≤ (∑ x ∈ hfin.toFinset, azimDart V E x)
      - ((H.face d0).ncard : ℝ) * Real.pi + 2 * Real.pi := by
    rw [← hsol_eq]; exact sol_nonneg_clean 0 _
  have hlpsol : lpsolFan V E (H.face d0)
      = (∑ x ∈ hfin.toFinset, azimDart V E x) - ((H.face d0).ncard : ℝ) * Real.pi + 2 * Real.pi := by
    unfold lpsolFan
    rw [dif_pos hfin, abs_of_nonneg hsol_nn]
  have hle4 : lpsolFan V E (H.face d0) ≤ 4 * Real.pi := by
    rw [hlpsol, ← hsol_eq]
    have h4pi := SUM_SOL_IN_FACE_SET_EQ_4PI hfan hconf
    have hfinFS : H.faceSet.Finite := H.faceSet_finite
    have hsum : ∑ f' ∈ hfinFS.toFinset, sol 0 (dartsetLeadsIntoFan 0 V E f') = 4 * Real.pi := by
      have h1 : ∑ᶠ f' ∈ H.faceSet, sol 0 (dartsetLeadsIntoFan 0 V E f') = 4 * Real.pi := by
        simpa only [← hfeq2] using h4pi
      rw [← hfinFS.coe_toFinset, finsum_mem_coe_finset] at h1
      exact h1
    rw [← hsum]
    exact Finset.single_le_sum (fun x _ => sol_nonneg_clean 0 _)
      (hfinFS.mem_toFinset.mpr ⟨d0, hd0, rfl⟩)
  exact ⟨hfin, hlpsol, hle4⟩

private theorem face_pk_bij (ctx : LpGeoCtx) {i : Nat} (hi : i ∈ faceIdx ctx.gdata) :
    (pk ctx.gdata i).Nodup ∧
    (lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i).Finite ∧
    Set.BijOn ctx.g (↑(pk ctx.gdata i).toFinset : Set (ℕ × ℕ))
      (lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i) ∧
    (lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i).ncard = (ctx.L.getD i []).length := by
  have hlt : i < ctx.L.length := List.mem_range.mp hi
  have hl_mem : ctx.L[i] ∈ ctx.L := List.getElem_mem hlt
  have hget : ctx.L.getD i [] = ctx.L[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hpk_eq : pk ctx.gdata i = Kepler.Assembly.listPairs ctx.L[i] := by
    rw [LpGeoCtx.gdata, pk_eq_listPairs_getD, hget]
  have hpos : 0 < (pk ctx.gdata i).length := by
    rw [hpk_eq, listPairs_length]; exact List.length_pos_of_ne_nil (ctx.hL.2.1 _ hl_mem)
  have hrep_in : repDart ctx.gdata i ∈ pk ctx.gdata i := by
    unfold repDart
    have hf : GraphData.listPairs (ctx.gdata.faces.getD i []) = pk ctx.gdata i := by
      rw [graphData_listPairs_eq, hpk_eq]; show Kepler.Assembly.listPairs (ctx.L.getD i []) = _; rw [hget]
    rw [hf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    exact List.getElem_mem hpos
  have hrep_L : repDart ctx.gdata i ∈ listOfDarts ctx.L := by
    unfold listOfDarts; rw [List.mem_flatten]
    exact ⟨Kepler.Assembly.listPairs ctx.L[i], List.mem_map_of_mem hl_mem, hpk_eq ▸ hrep_in⟩
  have hfind : findFaceDarts ctx.L (repDart ctx.gdata i) = pk ctx.gdata i :=
    hpk_eq ▸ findFaceDarts_eq_of_mem ctx.hL.1 hl_mem (hpk_eq ▸ hrep_in)
  have hnod : (pk ctx.gdata i).Nodup := hfind ▸ findFaceDarts_nodup ctx.hL.1 _
  have hface_eq : lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i
      = ctx.g '' (↑(pk ctx.gdata i).toFinset : Set (ℕ × ℕ)) := by
    unfold lpFanFace; rw [← ctx.face_image_eq hrep_L, ctx.list_face_eq_findFaceDarts hrep_L, hfind]
    congr 1; ext x; simp
  have hinj : Set.InjOn ctx.g (↑(pk ctx.gdata i).toFinset : Set (ℕ × ℕ)) := fun a ha b hb =>
    ctx.hgBij.injOn
      (Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_darts_of_mem_findFace ctx.L (hfind.symm ▸ List.mem_toFinset.mp ha))))
      (Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_darts_of_mem_findFace ctx.L (hfind.symm ▸ List.mem_toFinset.mp hb))))
  exact ⟨hnod, (hypermapOfFanTl ctx.V ctx.E ctx.hfan).face_finite _,
    ⟨fun x hx => hface_eq.symm ▸ Set.mem_image_of_mem _ hx, hinj, fun y hy => hface_eq ▸ hy⟩,
    by rw [hface_eq, hinj.ncard_image, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnod,
           hpk_eq, listPairs_length, hget]⟩

/-- Exact face `azim` sum for any `k`-face (`i ∈ faceKIdx g k`). -/
theorem lsumR_pk_azim (ctx : LpGeoCtx) {k i : Nat} (hi : i ∈ faceKIdx ctx.gdata k) :
    lsumR ((pk ctx.gdata i).map (fun d => ctx.P (.inl (.azim d))))
      = ctx.P (.inl (.sol i)) + ((k : ℝ) - 2) * Real.pi := by
  have hi_f : i ∈ faceIdx ctx.gdata := (List.mem_filter.mp hi).1
  have hlen : (ctx.L.getD i []).length = k := beq_iff_eq.mp (List.mem_filter.mp hi).2
  obtain ⟨hnod, _, hbij, hcard⟩ := face_pk_bij ctx hi_f
  obtain ⟨hfin2, hsol, _⟩ := lpsolFan_face_spec ctx.hfan ctx.hlpfan.2.1 (lpFanFace_mem_faceSet ctx hi_f)
  rw [lsumR_map_toFinset _ _ hnod]
  have htr := lsumR_bijOn (F := fun y => azimDart ctx.V ctx.E y) (f := ctx.g)
    (pk ctx.gdata i) hnod _ hbij hfin2
  change ∑ d ∈ (pk ctx.gdata i).toFinset, azimDart ctx.V ctx.E (ctx.g d) = _
  rw [htr]
  show _ = lpsolFan ctx.V ctx.E (lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i) + _
  rw [hsol, hcard, hlen]; ring

/-- Exact face `rhazim` sum for any `k`-face where `0 ≤ tauVEF_p2`. -/
theorem lsumR_pk_rhazim (ctx : LpGeoCtx) {k i : Nat} (hi : i ∈ faceKIdx ctx.gdata k)
    (htau_nn : 0 ≤ tauVEF_p2 ctx.V ctx.E (lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i)) :
    lsumR ((pk ctx.gdata i).map (fun d => ctx.P (.inl (.rhazim d))))
      = ctx.P (.inl (.tau i)) + ((k : ℝ) - 2) * (Real.pi + sol0) := by
  have hi_f : i ∈ faceIdx ctx.gdata := (List.mem_filter.mp hi).1
  have hlen : (ctx.L.getD i []).length = k := beq_iff_eq.mp (List.mem_filter.mp hi).2
  obtain ⟨hnod, hfin, hbij, hcard⟩ := face_pk_bij ctx hi_f
  rw [lsumR_map_toFinset _ _ hnod]
  have htr := lsumR_bijOn (F := fun y => lprhazimFan ctx.V ctx.E y) (f := ctx.g)
    (pk ctx.gdata i) hnod _ hbij hfin
  change ∑ d ∈ (pk ctx.gdata i).toFinset, lprhazimFan ctx.V ctx.E (ctx.g d) = _
  rw [htr]
  show _ = |tauVEF_p2 ctx.V ctx.E (lpFanFace ctx.V ctx.E ctx.hfan ctx.g ctx.gdata i)| + _
  rw [abs_of_nonneg htau_nn]
  unfold tauVEF_p2
  rw [setSum, dif_pos hfin, hcard, hlen]
  have hsum_eq : ∑ x ∈ hfin.toFinset, lprhazimFan ctx.V ctx.E x
      = ∑ x ∈ hfin.toFinset, azimDart ctx.V ctx.E x * (1 + sol0 / Real.pi * (1 - lmfun (hDart_p2 x))) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_f := hfin.mem_toFinset.mp hx
    obtain ⟨d0, hd0, heq⟩ := lpFanFace_mem_faceSet ctx hi_f
    have hx_f' : x ∈ (hypermapOfFanTl ctx.V ctx.E ctx.hfan).face d0 := by
      change x ∈ orbitMap (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceMap d0
      rw [heq]; exact hx_f
    have hx1 : x ∈ dart1OfFan ctx.V ctx.E :=
      dartsTl_mem ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face_subset_darts hd0 hx_f')
    have hv := yk_norm_v ctx.hlpfan.2.2.2.1 (yk_in_dart_inV ctx.hfan hx1).1
    have hrho := lprhoFan_eq_exact hv
    show lprhoFan x.1 * azimDart ctx.V ctx.E x = _
    rw [hrho]
    unfold lpConst1 lplnFan lpynFan hDart_p2; ring
  rw [hsum_eq]; ring

/-! ## §3 Unified dispatch for all 21 `B2_UNCOND_REALCONST` orbit-sum/sol_hi families -/

/-- The 13 unconditional orbit-sum & `sol_hi` families (valid for ANY `LpGeoCtx`). -/
def isUncondOrbitFam : FamX → Bool
  | .inl .azim_sum | .inl .azim_sum_neg | .inl .rhazim_sum | .inl .rhazim_sum_neg
  | .inl .sol_sum3 | .inl .sol_sum3_neg | .inl .sol_sum4 | .inl .sol_sum4_neg
  | .inl .sol_sum5 | .inl .sol_sum5_neg | .inl .sol_sum6 | .inl .sol_sum6_neg
  | .sol_hi => true
  | _ => false

/-- The 8 face `tau_sum` families (`tau_sum3..6`, `tau_sum3..6_neg`). -/
def isTauSumFam : FamX → Bool
  | .inl .tau_sum3 | .inl .tau_sum3_neg | .inl .tau_sum4 | .inl .tau_sum4_neg
  | .inl .tau_sum5 | .inl .tau_sum5_neg | .inl .tau_sum6 | .inl .tau_sum6_neg => true
  | _ => false

private theorem lsumR_map_one {α : Type} (l : List α) (f : α → ℝ) :
    lsumR (l.map (fun d => (1 : ℝ) * f d)) = lsumR (l.map f) :=
  lsumR_map_congr l _ _ (fun _ _ => one_mul _)

private theorem lsumR_map_neg_one {α : Type} (l : List α) (f : α → ℝ) :
    lsumR (l.map (fun d => (-1 : ℝ) * f d)) = -lsumR (l.map f) := by
  induction l with
  | nil => simp [lsumR]
  | cons a t ih => simp only [List.map_cons, lsumR, ih]; ring

/-- **Main Unconditional Orbit-Sum Theorem (13 families)**: All 4 node sums,
all 8 `sol_sum3..6/_neg` face sums, and `sol_hi` hold at `ctx.P` under `modelOfReal`. -/
theorem mSatRX_uncondOrbit (ctx : LpGeoCtx) {f : FamX}
    (hf : isUncondOrbitFam f = true) {i : Nat} (hi : i ∈ famIndicesX ctx.gdata f) :
    mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  cases f with
  | sol_hi =>
    obtain ⟨_, _, hle4⟩ := lpsolFan_face_spec ctx.hfan ctx.hlpfan.2.1 (lpFanFace_mem_faceSet ctx hi)
    simp only [mSatRX, modelOfReal, LpGeoCtx.P, lpGeoPoint, List.map_cons, List.map_nil,
      lsumR, one_mul, add_zero]
    exact hle4
  | inl f0 =>
    cases f0 <;> simp only [isUncondOrbitFam] at hf <;> try exact absurd hf (by decide)
    · simp only [mSatRX, modelOfReal, List.map_map, Function.comp_def]
      rw [lsumR_map_one, lsumR_nodeDarts_azim ctx hi]
    · simp only [mSatRX, modelOfReal, List.map_map, Function.comp_def]
      rw [lsumR_map_neg_one, lsumR_nodeDarts_azim ctx hi]
    · simp only [mSatRX, modelOfReal, List.map_cons, List.map_map, Function.comp_def, lsumR]
      rw [lsumR_map_one, lsumR_nodeDarts_rhazim ctx hi]; linarith
    · simp only [mSatRX, modelOfReal, List.map_cons, List.map_map, Function.comp_def, lsumR]
      rw [lsumR_map_neg_one, lsumR_nodeDarts_rhazim ctx hi]; linarith
    all_goals
      simp only [mSatRX, modelOfReal, List.map_cons, List.map_map, Function.comp_def, lsumR]
      first | rw [lsumR_map_one, lsumR_pk_azim ctx hi] | rw [lsumR_map_neg_one, lsumR_pk_azim ctx hi]
      push_cast; linarith
  | _ => exact absurd hf (by decide)

/-- **Main `tau_sum` Theorem (8 families)**: All 8 `tau_sum3..6/_neg` families
hold at `ctx.P` under `modelOfReal` whenever `lp_tau` holds on `faceSet`. -/
theorem mSatRX_tauSums (ctx : LpGeoCtx)
    (hlptau : ∀ f ∈ (hypermapOfFanTl ctx.V ctx.E ctx.hfan).faceSet, 0 ≤ tauVEF_p2 ctx.V ctx.E f)
    {f : FamX} (hf : isTauSumFam f = true) {i : Nat} (hi : i ∈ famIndicesX ctx.gdata f) :
    mSatRX ctx.P (modelOfReal ctx.gdata f i) := by
  cases f with
  | inl f0 =>
    cases f0 <;> simp only [isTauSumFam] at hf <;> try exact absurd hf (by decide)
    all_goals
      have ht := hlptau _ (lpFanFace_mem_faceSet ctx (List.mem_filter.mp hi).1)
      simp only [mSatRX, modelOfReal, List.map_cons, List.map_map, Function.comp_def, lsumR]
      first | rw [lsumR_map_one, lsumR_pk_rhazim ctx hi ht] | rw [lsumR_map_neg_one, lsumR_pk_rhazim ctx hi ht]
      push_cast; linarith
  | _ => exact absurd hf (by decide)

/-- Root `lp_tau` discharge: at `E = ESTD V`, `Contravening V + lp_main_estimate`
gives `0 ≤ tauVEF_p2 V (ESTD V) f` for every face `f ∈ faceSet`. -/
theorem lp_tau_estd {V : Set V3} {hfan : FAN 0 V (ESTD V)}
    (hlpfan : LpFan V (ESTD V)) (hc : Kepler.Assembly.Contravening V)
    (hmain : lp_main_estimate) :
    ∀ f ∈ (hypermapOfFanTl V (ESTD V) hfan).faceSet, 0 ≤ tauVEF_p2 V (ESTD V) f := by
  have h9a : Tame9a (hypermapOfFanTl V (ESTD V) hlpfan.1) :=
    Kepler.Text.LP.GeoCore.HeadSupply.contravening_tame9a V hlpfan.1 hc
  have hadm1 := MQMSMAB_adm1 V hlpfan hmain h9a
  rintro f ⟨d, hd, rfl⟩
  have hdt := hadm1 d hd
  have hd0 : 0 ≤ dTame ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d).ncard := by
    unfold dTame; split <;> try norm_num
    split <;> try norm_num
    split <;> try norm_num
    split <;> try norm_num
    unfold tgt; norm_num
  exact le_trans hd0 hdt

/-! ## §4 Axiom probes -/


end Kepler.Text.LP.GeoCore.OrbitSums
