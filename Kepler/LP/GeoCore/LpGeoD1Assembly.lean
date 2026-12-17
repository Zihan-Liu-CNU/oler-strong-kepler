/-
  Kepler.Text.LP.GeoCore.LpGeoD1Assembly - S4b of the split-face cure:
  the D1 assembly (HOL `dart4_azim2_eq_sum` :2079 / `dart4_azim_cross_split`
  :2158 / `dart4_tauVEF_eq_tauq` :1905 / `tauq_cross_split` :2132), which
  discharges the three premises of `Quad.ineq119TauVEF`.

  * §0 private helpers: `dart3_three_azims'` (replica of `YBridge`'s private
    `dart3_three_azims`), `fFanPairExt_apply_invFun` (`hfg` of
    `yk_invFunFFanPairExt_apply`), `dart3_tauVEF_eq_taum` (non-`abs` form of
    `fully_surrounded_tau_eq_taum`: `lptauFan` -> `tauVEF_p2`, no
    nonnegativity premise).
  * §1 `dart4_azim2_eq_sum`, §2 `dart4_azim_cross_split`,
    §3 `dart4_tauVEF_eq_tauq`, §4 `tauq_cross_split` + `ineq119TauVEF_uncond`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoQuadSupply
public import Kepler.LP.GeoCore.LpGeoSplitFanAzim
public import Kepler.LP.GeoCore.LpGeoSplitFanTau

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Text.LP.GeoCore.YBridge Kepler.Text.LP.GeoCore.Quad
open Kepler.Text.LP.GeoCore.Point

/-! ## §0 Private helpers -/

/-- The three `azimDart = dihY` values on a 3-dart face. -/
private theorem dart3_three_azims' {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd3 : (v, w) ∈ dartsK 3 (hypermapOfFanTl V E hfan)) :
    let u := sigmaFan 0 V E v w
    let y1 := y1Fan (v, w); let y2 := y2Fan (v, w); let y3 := y3Fan V E (v, w)
    let y4 := y4Fan V E (v, w); let y5 := y5Fan V E (v, w); let y6 := y6Fan (v, w)
    (hypermapOfFanTl V E hfan).face (v, w) = {(v, w), (w, u), (u, v)} ∧
    (v, w) ≠ (w, u) ∧ (v, w) ≠ (u, v) ∧ (w, u) ≠ (u, v) ∧
    azimDart V E (v, w) = dihY y1 y2 y3 y4 y5 y6 ∧
    azimDart V E (w, u) = dihY y2 y3 y1 y5 y6 y4 ∧
    azimDart V E (u, v) = dihY y3 y1 y2 y6 y4 y5 := by
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hd3.1
  obtain ⟨hfeq, hσw, hσu, hwu, huv⟩ := fan3_cycle hfan hd1 hd3.2
  obtain ⟨h1, h2, h3, h4p, h5, h6⟩ := ys_eq hfan hd1
  have h4 : y4Fan V E (v, w) = dist w (sigmaFan 0 V E v w) := by
    rw [← y4p_eq_y4 hfan hd3, h4p]
  have hne1 : v ≠ w := edge_ne_of_fan hfan hd1
  have hne2 : w ≠ sigmaFan 0 V E v w := edge_ne_of_fan hfan hwu
  have hne3 : sigmaFan 0 V E v w ≠ v := edge_ne_of_fan hfan huv
  refine ⟨hfeq, fun h => hne1 (congrArg Prod.fst h), fun h => hne3 (congrArg Prod.fst h).symm,
    fun h => hne2 (congrArg Prod.fst h), ?_, ?_, ?_⟩
  · rw [azimDart_eq_dihV_clean hfan hfs hd1, dihV_eq_dihY_clean hfan hd1, h1, h2, h3, h4, h5, h6]
  · rw [azimDart_eq_dihV_clean hfan hfs hwu, dihV_eq_dihY_clean hfan hwu, hσw,
        h1, h2, h3, h4, h5, h6, dist_comm (sigmaFan 0 V E v w) v, dist_comm w v]
  · rw [azimDart_eq_dihV_clean hfan hfs huv, dihV_eq_dihY_clean hfan huv, hσu,
        h1, h2, h3, h4, h5, h6, dist_comm (sigmaFan 0 V E v w) w, dist_comm (sigmaFan 0 V E v w) v]

/-- `f (σ_e e.1, e.1) = e` on a dart. -/
private theorem fFanPairExt_apply_invFun {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {e : V3 × V3} (he : e ∈ dart1OfFan V E) :
    fFanPairExt 0 V E (sigmaFan 0 V E e.1 e.2, e.1) = e := by
  have hmemV := FAN_in_setOfEdge 0 V E e.1 e.2 hfan he
  have hsoe : e.2 ∈ setOfEdge e.1 V E := hmemV.2.2.1
  have hs : sigmaFan 0 V E e.1 e.2 ∈ setOfEdge e.1 V E :=
    sigma_fan_in_setOfEdge hfan hsoe
  have hge1 : (sigmaFan 0 V E e.1 e.2, e.1) ∈ dart1OfFan V E := by
    have h := (properties_of_setOfEdge_fan 0 V E e.1
      (sigmaFan 0 V E e.1 e.2) hfan).mpr hs
    rwa [Set.pair_comm] at h
  have hfe : fFanPairExt 0 V E (sigmaFan 0 V E e.1 e.2, e.1)
      = fFanPair 0 V E (sigmaFan 0 V E e.1 e.2, e.1) := by
    simp only [fFanPairExt]
    exact if_pos hge1
  have hinv : inverseSigmaFan 0 V E e.1 (sigmaFan 0 V E e.1 e.2) = e.2 := by
    have hcomp := (inverse_sigma_fan_comp hfan hsoe).1
    have hext : extensionSigmaFan 0 V E e.1 e.2 = sigmaFan 0 V E e.1 e.2 := by
      simp only [extensionSigmaFan, if_neg (not_not.mpr hsoe)]
    rw [← hext]
    exact congrFun hcomp e.2
  show fFanPairExt 0 V E (sigmaFan 0 V E e.1 e.2, e.1) = e
  rw [hfe]
  show (e.1, inverseSigmaFan 0 V E e.1 (sigmaFan 0 V E e.1 e.2)) = e
  rw [hinv]

/-- HOL `fully_surrounded_tau_eq_taum`, non-`abs` form (`tauVEF_p2`). -/
theorem dart3_tauVEF_eq_taum {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus)
    {d : V3 × V3} (hd3 : d ∈ dartsK 3 (hypermapOfFanTl V E hfan)) :
    tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face d) =
      taum (y1Fan d) (y2Fan d) (y3Fan V E d) (y4pFan V E d) (y5Fan V E d) (y6Fan d) := by
  rcases d with ⟨v, w⟩
  rw [y4p_eq_y4 hfan hd3]
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hd3.1
  obtain ⟨hfeq, -, -, hwu, huv⟩ := fan3_cycle hfan hd1 hd3.2
  obtain ⟨-, hne12, hne13, hne23, ha1, ha2, ha3⟩ := dart3_three_azims' hfan hfs hd3
  have hfin : ((hypermapOfFanTl V E hfan).face (v, w)).Finite :=
    (hypermapOfFanTl V E hfan).face_finite _
  have htoF : hfin.toFinset = {(v, w), (w, sigmaFan 0 V E v w), (sigmaFan 0 V E v w, v)} := by
    ext x; rw [hfin.mem_toFinset, hfeq]; simp
  have hv1 := yk_norm_v hsub (yk_in_dart_inV hfan hd1).1
  have hv2 := yk_norm_v hsub (yk_in_dart_inV hfan hwu).1
  have hv3 := yk_norm_v hsub (yk_in_dart_inV hfan huv).1
  obtain ⟨h1, h2, h3, -, -, -⟩ := ys_eq hfan hd1
  unfold tauVEF_p2
  rw [setSum, dif_pos hfin, htoF, hd3.2, Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton, ha1, ha2, ha3]
  unfold hDart_p2
  rw [← ly_eq_lmfun_clean hv1, ← ly_eq_lmfun_clean hv2, ← ly_eq_lmfun_clean hv3,
      ← h1, ← h2, ← h3]
  unfold taum solY lnazim
  rw [const1_eq_lpConst1]; unfold lpConst1
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  push_cast; field_simp [hpi]; ring

/-! ## §1 HOL `dart4_azim2_eq_sum` (lp_ineqs_proofs:2079) -/

/-- HOL `dart4_azim2_eq_sum` (`lp_ineqs_proofs.vhl:2079`). -/
theorem dart4_azim2_eq_sum {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    azimDart V E (fFanPairExt 0 V E (v, w)) =
      dihY (y2Fan (v, w)) (y3Fan V E (v, w)) (y1Fan (v, w)) (y5Fan V E (v, w))
        (y6Fan (v, w)) (y4pFan V E (v, w)) +
      dihY (y2Fan (v, w)) (y7Fan V E (v, w)) (y3Fan V E (v, w)) (y8Fan V E (v, w))
        (y4pFan V E (v, w)) (y9Fan V E (v, w)) := by
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have hcyc := fan4_cycle hfan hd h4
  dsimp only at hcyc
  rw [← hu_def] at hcyc
  obtain ⟨-, hwu1, huw'1, hw'v1, hσvw0, hσw'v0, hx0, -, -, -⟩ := hcyc
  have hσvw : sigmaFan 0 V E v w = w' := by rw [hw'_def]; exact hσvw0
  have hσw'v : sigmaFan 0 V E w' v = u := hσw'v0
  have hdD : (v, w) ∈ dartOfFan V E := Or.inr hd
  have h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard := by omega
  have hsplit := fan_split_fan_face hfan hfs hdD
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := hsplit.1
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
  have hn := n_split_fan_face hfan hfs hdD h3
  dsimp only at hn
  -- `d2 = (w, u)`
  have huinv : inverseSigmaFan 0 V E w v = u := by
    rw [← inverse_sigma_fan_eq_inverse1 (v := w) (w := v) hfan (by rw [Set.pair_comm]; exact hd)]
  have hd2u : fFanPair 0 V E (v, w) = (w, u) := by
    unfold fFanPair
    rw [huinv]
  -- `σ^{E2}` values
  have hσE2_w_w1 : sigmaFan 0 V (splitFanEdge V E v w) w (sigmaFan 0 V E v w) = v := by
    have h := congrArg Prod.snd hn.2.2.2.1
    simp only [nFanPair] at h
    exact h
  have hσE2_w1_w : sigmaFan 0 V (splitFanEdge V E v w) (sigmaFan 0 V E v w) w = u := by
    have h := congrArg Prod.snd hn.1
    simp only [nFanPair] at h
    have h' : sigmaFan 0 V E (sigmaFan 0 V E v w) v = u := by
      rw [hσvw]; exact hσw'v
    rw [h'] at h
    exact h
  have hσE2_w_u : sigmaFan 0 V (splitFanEdge V E v w) w u = sigmaFan 0 V E v w := by
    have h := congrArg Prod.snd hn.2.2.1
    simp only [nFanPair] at h
    rwa [hd2u] at h
  -- dart memberships in the split fan
  have hww1_E1 : (w, sigmaFan 0 V E v w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    show ({w, sigmaFan 0 V E v w} : Set V3) ∈ splitFanEdge V E v w
    unfold splitFanEdge
    exact Set.mem_insert _ _
  have hd2u_E1 : (w, u) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    have h := fFanPair_mem_dart1 hfan hd
    rw [hd2u] at h
    exact dart1_subset_splitFanEdge v w h
  -- the two triangle `azimDart` values
  have hterm1 : azimDart V (splitFanEdge V E v w) (w, sigmaFan 0 V E v w) =
      dihY (y2Fan (v, w)) (y3Fan V E (v, w)) (y1Fan (v, w)) (y5Fan V E (v, w))
        (y6Fan (v, w)) (y4pFan V E (v, w)) := by
    rw [azimDart_eq_dihY_clean hFAN2 hFS2 hww1_E1]
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ys_eq hFAN2 hww1_E1
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ys_eq hfan hd
    rw [g1, g2, g3, g4, g5, g6, k1, k2, k3, k4, k5, k6]
    rw [hσE2_w_w1, dist_comm (sigmaFan 0 V E v w) v, dist_comm w v]
  have hterm2 : azimDart V (splitFanEdge V E v w) (w, u) =
      dihY (y2Fan (v, w)) (y7Fan V E (v, w)) (y3Fan V E (v, w)) (y8Fan V E (v, w))
        (y4pFan V E (v, w)) (y9Fan V E (v, w)) := by
    rw [azimDart_eq_dihY_clean hFAN2 hFS2 hd2u_E1]
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ys_eq hFAN2 hd2u_E1
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ys_eq hfan hd
    obtain ⟨hy8, hy7⟩ := y78_eq hfan hd h4
    obtain hy9 := y9_eq hfan hd h4
    dsimp only at hy8 hy7 hy9
    rw [← hu_def] at hy7
    rw [← hu_def, ← hw'_def] at hy8
    rw [← hσvw] at hy8
    rw [← hu_def] at hy9
    rw [g1, g2, g3, g4, g5, g6, k2, hy7, k3, hy8, k4, hy9]
    rw [hσE2_w_u, dist_comm u (sigmaFan 0 V E v w)]
  have haz := azim_split_fan_face_add hfan hfs hdD h3
  dsimp only at haz
  obtain ⟨haz1, -⟩ := haz
  have hfext : fFanPairExt 0 V E (v, w) = fFanPair 0 V E (v, w) := by
    simp only [fFanPairExt]
    exact if_pos hd
  rw [hfext, haz1, hd2u, hterm1, hterm2]

/-! ## §2 HOL `dart4_azim_cross_split` (lp_ineqs_proofs:2158) -/

/-- HOL `dart4_azim_cross_split` (`lp_ineqs_proofs.vhl:2158`). -/
theorem dart4_azim_cross_split {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    azimDart V E (v, w) =
      dihY (y1Fan (v, w)) (y3Fan V E (v, w)) (y7Fan V E (v, w)) (y8Fan V E (v, w))
        (y4pFan V E (fFanPairExt 0 V E (v, w))) (y5Fan V E (v, w)) +
      dihY (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V E (v, w)) (y9Fan V E (v, w))
        (y4pFan V E (fFanPairExt 0 V E (v, w))) (y6Fan (v, w)) := by
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have hcyc := fan4_cycle hfan hd h4
  dsimp only at hcyc
  rw [← hu_def] at hcyc
  obtain ⟨hfeq, -, -, hw'v1, hσvw0, hσw'v0, -, -, -, -⟩ := hcyc
  have hσvw : sigmaFan 0 V E v w = w' := by rw [hw'_def]; exact hσvw0
  -- `inv f d = (w', v)`, `f (inv f d) = d`, and the face card of `inv f d`
  have hinv : Function.invFun (fFanPairExt 0 V E) (v, w) = (w', v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), if_pos hd, hσvw]
  have hw'vF : (w', v) ∈ (hypermapOfFanTl V E hfan).face (v, w) := by
    rw [hfeq]
    exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr
      (Or.inr (Set.mem_insert_iff.mpr (Or.inr rfl)))))
  have h4' : ((hypermapOfFanTl V E hfan).face (w', v)).ncard = 4 := by
    rw [(Hypermap.face_eq_of_mem (hypermapOfFanTl V E hfan) hw'vF).symm]
    exact h4
  have hsum := dart4_azim2_eq_sum hfan hfs hw'v1 h4'
  -- rewrite `f (inv f d) = d` and the `y`-dictionary of `inv f d`
  have hcancel : fFanPairExt 0 V E (w', v) = (v, w) := by
    rw [← hσvw]
    exact fFanPairExt_apply_invFun hfan hd
  rw [hcancel] at hsum
  rw [← hinv] at hsum
  obtain ⟨k1, k2, k3, k5, k6, k7, k8, k9⟩ := dart4_y_invf_eq hfan hd h4
  rw [k1, k2, k3, k5, k6, k7, k8, k9] at hsum
  rw [← dart4_cross_eq_y4' hfan hd h4] at hsum
  rw [dihY_swap23_p19 (y1Fan (v, w)) (y7Fan V E (v, w)) (y3Fan V E (v, w))
    (y8Fan V E (v, w)) (y5Fan V E (v, w))
    (y4pFan V E (fFanPairExt 0 V E (v, w)))] at hsum
  exact hsum

/-! ## §3 HOL `dart4_tauVEF_eq_tauq` (lp_ineqs_proofs:1905) -/

/-- HOL `dart4_tauVEF_eq_tauq` (`lp_ineqs_proofs.vhl:1905`). -/
theorem dart4_tauVEF_eq_tauq {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face d).ncard = 4) :
    tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face d) =
      tauq (y1Fan d) (y2Fan d) (y3Fan V E d) (y4pFan V E d)
        (y5Fan V E d) (y6Fan d) (y7Fan V E d) (y8Fan V E d) (y9Fan V E d) := by
  obtain ⟨v, w⟩ := d
  set u : V3 := inverse1SigmaFan 0 V E w v with hu_def
  set w' : V3 := inverse1SigmaFan 0 V E u w with hw'_def
  have hcyc := fan4_cycle hfan hd h4
  dsimp only at hcyc
  rw [← hu_def] at hcyc
  obtain ⟨-, -, -, hw'v1, hσvw0, hσw'v0, -, -, -, -⟩ := hcyc
  have hσvw : sigmaFan 0 V E v w = w' := by rw [hw'_def]; exact hσvw0
  have hσw'v : sigmaFan 0 V E w' v = u := hσw'v0
  have hdD : (v, w) ∈ dartOfFan V E := Or.inr hd
  have h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard := by omega
  have hsplit := fan_split_fan_face hfan hfs hdD
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := hsplit.1
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
  have hface := face_split_fan_face_explicit hfan hfs hdD hFAN2 h3
  dsimp only at hface
  obtain ⟨-, -, hcard_a, hcard_b, -, -, -, -, -, -⟩ := hface
  have htau := tau_split_fan_face_add hfan hfs hdD hFAN2 h3
  dsimp only at htau
  -- `n_split` sigma values
  have hn := n_split_fan_face hfan hfs hdD h3
  dsimp only at hn
  have huinv : inverseSigmaFan 0 V E w v = u := by
    rw [← inverse_sigma_fan_eq_inverse1 (v := w) (w := v) hfan (by rw [Set.pair_comm]; exact hd)]
  have hd2u : fFanPair 0 V E (v, w) = (w, u) := by
    unfold fFanPair
    rw [huinv]
  have hσE2_w_w1 : sigmaFan 0 V (splitFanEdge V E v w) w (sigmaFan 0 V E v w) = v := by
    have h := congrArg Prod.snd hn.2.2.2.1
    simp only [nFanPair] at h
    exact h
  have hσE2_w1_w : sigmaFan 0 V (splitFanEdge V E v w) (sigmaFan 0 V E v w) w = u := by
    have h := congrArg Prod.snd hn.1
    simp only [nFanPair] at h
    have h' : sigmaFan 0 V E (sigmaFan 0 V E v w) v = u := by
      rw [hσvw]; exact hσw'v
    rw [h'] at h
    exact h
  have hσE2_w_u : sigmaFan 0 V (splitFanEdge V E v w) w u = sigmaFan 0 V E v w := by
    have h := congrArg Prod.snd hn.2.2.1
    simp only [nFanPair] at h
    rwa [hd2u] at h
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan hd
  have hv_ne_w1 : v ≠ sigmaFan 0 V E v w := by
    rw [hσvw]
    exact (edge_ne_of_fan hfan hw'v1).symm
  have hσE2_v_w : sigmaFan 0 V (splitFanEdge V E v w) v w = sigmaFan 0 V E v w := by
    have hgen := hn.2.2.2.2 (v, w) (Or.inr (dart1_subset_splitFanEdge v w hd))
      (fun h => hv_ne_w1 (congrArg Prod.fst h))
      (fun h => hv_ne_w1 (congrArg Prod.fst h))
      (fun h => hvw_ne (congrArg Prod.fst h))
      (fun h => hvw_ne (congrArg Prod.fst h))
    have h := congrArg Prod.snd hgen
    simpa only [nFanPair] using h
  -- dart memberships in the split fan
  have hvw1 : (v, w) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hd
  have hw1w1 : (sigmaFan 0 V E v w, w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    show ({sigmaFan 0 V E v w, w} : Set V3) ∈ splitFanEdge V E v w
    rw [Set.pair_comm]
    unfold splitFanEdge
    exact Set.mem_insert _ _
  -- triangle 1: `(v,w)`
  have hta : tauVEF_p2 V (splitFanEdge V E v w)
      ((hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).face (v, w)) =
      taum (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) := by
    have h3a : (v, w) ∈ dartsK 3 (hypermapOfFanTl V (splitFanEdge V E v w) hFAN2) :=
      ⟨mem_dartsTl hvw1, hcard_a⟩
    rw [dart3_tauVEF_eq_taum hFAN2 hFS2 hsub h3a]
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ys_eq hFAN2 hvw1
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ys_eq hfan hd
    rw [g1, g2, g3, g4, g5, g6, k3, k4, k5, hσE2_v_w]
  -- triangle 2: `(σ_v w, w)`
  have htb : tauVEF_p2 V (splitFanEdge V E v w)
      ((hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).face
        (sigmaFan 0 V E v w, w)) =
      taum (y3Fan V E (v, w)) (y2Fan (v, w)) (y7Fan V E (v, w)) (y9Fan V E (v, w))
        (y8Fan V E (v, w)) (y4pFan V E (v, w)) := by
    have h3b : (sigmaFan 0 V E v w, w) ∈
        dartsK 3 (hypermapOfFanTl V (splitFanEdge V E v w) hFAN2) :=
      ⟨mem_dartsTl hw1w1, by rw [hcard_b]; omega⟩
    rw [dart3_tauVEF_eq_taum hFAN2 hFS2 hsub h3b]
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ys_eq hFAN2 hw1w1
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ys_eq hfan hd
    obtain ⟨hy8, hy7⟩ := y78_eq hfan hd h4
    obtain hy9 := y9_eq hfan hd h4
    dsimp only at hy8 hy7 hy9
    rw [← hu_def] at hy7
    rw [← hu_def, ← hw'_def] at hy8
    rw [← hσvw] at hy8
    rw [← hu_def] at hy9
    rw [g1, g2, g3, g4, g5, g6, k3, k2, hy7, hy9, hy8, k4]
    rw [hσE2_w1_w, dist_comm (sigmaFan 0 V E v w) w]
  rw [htau, hta, htb]
  unfold tauq taum solY lnazim
  rw [dihY_swap23_p19 (y3Fan V E (v, w)) (y2Fan (v, w)) (y7Fan V E (v, w))
        (y9Fan V E (v, w)) (y8Fan V E (v, w)) (y4pFan V E (v, w)),
      dihY_swap23_p19 (y2Fan (v, w)) (y7Fan V E (v, w)) (y3Fan V E (v, w))
        (y8Fan V E (v, w)) (y4pFan V E (v, w)) (y9Fan V E (v, w)),
      dihY_swap23_p19 (y7Fan V E (v, w)) (y3Fan V E (v, w)) (y2Fan (v, w))
        (y4pFan V E (v, w)) (y9Fan V E (v, w)) (y8Fan V E (v, w))]
  ring

/-! ## §4 Unconditional `tauq_cross_split` and `ineq119TauVEF` -/

/-- HOL `tauq_cross_split` (`lp_ineqs_proofs.vhl:2132`), unconditional. -/
theorem tauq_cross_split {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h4 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 4) :
    tauq (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) (y7Fan V E (v, w)) (y8Fan V E (v, w))
        (y9Fan V E (v, w))
      = taum (y1Fan (v, w)) (y3Fan V E (v, w)) (y7Fan V E (v, w))
          (y8Fan V E (v, w)) (y4pFan V E (fFanPairExt 0 V E (v, w))) (y5Fan V E (v, w))
        + taum (y1Fan (v, w)) (y2Fan (v, w)) (y7Fan V E (v, w))
          (y9Fan V E (v, w)) (y4pFan V E (fFanPairExt 0 V E (v, w))) (y6Fan (v, w)) := by
  have hfd : fFanPairExt 0 V E (v, w) ∈ dart1OfFan V E := yk_fd_in hfan hd
  have hface_eq : (hypermapOfFanTl V E hfan).face (fFanPairExt 0 V E (v, w)) =
      (hypermapOfFanTl V E hfan).face (v, w) := by
    have hmem1 : fFanPairExt 0 V E (v, w) ∈
        orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w) := by
      refine ⟨1, ?_⟩
      rw [pow_one, faceMapTl_apply hd]
      simp only [fFanPairExt, if_pos hd]
    exact orbitMap_eq_of_mem (hypermapOfFanTl V E hfan).faceMap_permutes hmem1
  have h4f : ((hypermapOfFanTl V E hfan).face (fFanPairExt 0 V E (v, w))).ncard = 4 := by
    rw [hface_eq]; exact h4
  have htauq_f : tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face (v, w)) =
      tauq (y1Fan (fFanPairExt 0 V E (v, w))) (y2Fan (fFanPairExt 0 V E (v, w)))
        (y3Fan V E (fFanPairExt 0 V E (v, w))) (y4pFan V E (fFanPairExt 0 V E (v, w)))
        (y5Fan V E (fFanPairExt 0 V E (v, w))) (y6Fan (fFanPairExt 0 V E (v, w)))
        (y7Fan V E (fFanPairExt 0 V E (v, w))) (y8Fan V E (fFanPairExt 0 V E (v, w)))
        (y9Fan V E (fFanPairExt 0 V E (v, w))) := by
    rw [← hface_eq]
    exact dart4_tauVEF_eq_tauq hfan hfs hsub hfd h4f
  exact tauqCrossSplitOf hfan hd h4
    (dart4_tauVEF_eq_tauq hfan hfs hsub hd h4)
    htauq_f

/-- HOL `ineq119_tauVEF` with the D1 debt discharged. -/
theorem ineq119TauVEF_uncond {V : Set V3} (hlpfan : LpFan V (ESTD V))
    (hlpineq : Kepler.Assembly.LpIneqs) (hmain : Kepler.Text.lp_main_estimate)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V (ESTD V))
    (h4 : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)).ncard = 4)
    (hb5 : y5Fan V (ESTD V) (v, w) ≤ 2.52) (hb6 : y6Fan (v, w) ≤ 2.52)
    (hb8 : y8Fan V (ESTD V) (v, w) ≤ 2.52) (hb9 : y9Fan V (ESTD V) (v, w) ≤ 2.52) :
    tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w))
      - 0.453 * azimDart V (ESTD V) (v, w) + 0.777 ≥ 0 := by
  have hfd : fFanPairExt 0 V (ESTD V) (v, w) ∈ dart1OfFan V (ESTD V) :=
    yk_fd_in hlpfan.1 hd
  have hface_eq : (hypermapOfFanTl V (ESTD V) hlpfan.1).face
        (fFanPairExt 0 V (ESTD V) (v, w)) =
      (hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w) := by
    have hmem1 : fFanPairExt 0 V (ESTD V) (v, w) ∈
        orbitMap (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap (v, w) := by
      refine ⟨1, ?_⟩
      rw [pow_one, faceMapTl_apply hd]
      simp only [fFanPairExt, if_pos hd]
    exact orbitMap_eq_of_mem
      (hypermapOfFanTl V (ESTD V) hlpfan.1).faceMap_permutes hmem1
  have h4f : ((hypermapOfFanTl V (ESTD V) hlpfan.1).face
      (fFanPairExt 0 V (ESTD V) (v, w))).ncard = 4 := by
    rw [hface_eq]; exact h4
  have htauq_f : tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face (v, w)) =
      tauq (y1Fan (fFanPairExt 0 V (ESTD V) (v, w)))
        (y2Fan (fFanPairExt 0 V (ESTD V) (v, w)))
        (y3Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y4pFan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y5Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y6Fan (fFanPairExt 0 V (ESTD V) (v, w)))
        (y7Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y8Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w)))
        (y9Fan V (ESTD V) (fFanPairExt 0 V (ESTD V) (v, w))) := by
    rw [← hface_eq]
    exact dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hfd h4f
  exact ineq119TauVEF hlpfan hlpineq hmain hd h4 hb5 hb6 hb8 hb9
    (dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hd h4)
    htauq_f
    (dart4_azim_cross_split hlpfan.1 hlpfan.2.1 hd h4)


end Kepler.Text.LP.GeoCore.SplitFan
