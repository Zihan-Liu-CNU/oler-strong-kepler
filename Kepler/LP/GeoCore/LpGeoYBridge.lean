/-
  Kepler.Text.LP.GeoCore.LpGeoYBridge — Clean, compiled fan↔y-space bridges
  (`azim_dart = dih_y`, `rhazim_fan = rhazim`, `dart3_sol_fan = sol_y`,
  `dart3_tau_fan = taum`) for the unperturbed geometric point `lpGeoPoint`
  (lane `lp-hlp-ck23-modelsat-w1`, 2026-12-08).

  Supersedes the uncompiled `LpDihBridge.lean` (zero edits to tracked files)
  and adds the 3-face `solY` and `taum` bridges (`dart3_solFan_eq_solY`,
  `dart3_tauFan_eq_taum`) plus `const1_eq_lpConst1`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoOrbitSums
public import Kepler.Text.Local.DihedralBridge


@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.YBridge

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Text.LP.GeoCore.Point
open Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums

/-! ## §1 Regular-tetrahedron `const1 = lpConst1` and `ly` bridge -/

theorem dihY_all_two : dihY 2 2 2 2 2 2 = Real.arccos (1 / 3) := by
  have hdx : (deltaX 4 4 4 4 4 4 : ℝ) = 128 := by norm_num [deltaX]
  have hdx4 : (deltaX4 4 4 4 4 4 4 : ℝ) = 16 := by norm_num [deltaX4]
  have hd : dihY 2 2 2 2 2 2 = Real.pi / 2 + atn2 (Real.sqrt 2048) (-16) := by
    simp only [dihY, dihXf]; norm_num [hdx, hdx4]
  have hsqrt2 : Real.sqrt (2048 : ℝ) = 32 * Real.sqrt 2 := by
    rw [show (2048 : ℝ) = 1024 * 2 by norm_num, Real.sqrt_mul (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sin (Real.arctan (1 / (2 * Real.sqrt 2))) = 1 / 3 := by
    rw [Real.sin_arctan]
    have hden : (1 : ℝ) + (1 / (2 * Real.sqrt 2)) ^ 2 = 9 / 8 := by
      rw [one_div_pow, mul_pow, hsq2]; norm_num
    have hr8 : Real.sqrt (9 / 8) = 3 / (2 * Real.sqrt 2) := by
      have hval : (9 / 8 : ℝ) = (3 / (2 * Real.sqrt 2)) ^ 2 := by rw [div_pow, mul_pow, hsq2]; norm_num
      rw [hval, Real.sqrt_sq (by positivity)]
    rw [hden, hr8]; field_simp
  have hθ : Real.arcsin (1 / 3) = Real.arctan (1 / (2 * Real.sqrt 2)) := by
    rw [← hs]; obtain ⟨hm1, hm2⟩ := Real.arctan_mem_Ioo (1 / (2 * Real.sqrt 2))
    exact Real.arcsin_sin' ⟨le_of_lt hm1, le_of_lt hm2⟩
  have hv : atn2 (32 * Real.sqrt 2) (-16) = -(Real.arcsin (1 / 3)) := by
    have h1s : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (x := (1 : ℝ)) (by norm_num)).mpr (by norm_num)
    have hbr : |(-16 : ℝ)| < 32 * Real.sqrt 2 := by
      rw [abs_of_neg (by norm_num : (-16 : ℝ) < 0), neg_neg]; linarith
    have hconv : (-16 : ℝ) / (32 * Real.sqrt 2) = -(1 / (2 * Real.sqrt 2)) := by field_simp; ring
    simp only [atn2, hbr, if_true, hconv, Real.arctan_neg, ← hθ]
  rw [hd, hsqrt2, hv, Real.arccos_eq_pi_div_two_sub_arcsin (1 / 3)]; ring

theorem const1_eq_lpConst1 : const1 = lpConst1 := by
  show (dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 + dihY 2 2 2 2 2 2 - Real.pi) / Real.pi
      = (3 * Real.arccos (1 / 3) - Real.pi) / Real.pi
  rw [dihY_all_two]; ring

theorem ly_eq_lmfun_clean {y : ℝ} (hy : 2 ≤ y ∧ y ≤ 2 * h0) : ly y = lmfun (y / 2) := by
  have hh0 : h0 = 1.26 := rfl
  unfold ly lmfun; rw [if_pos (by rw [hh0]; linarith), hh0]
  have hden : (2.52 : ℝ) - 2 = 0.52 := by norm_num
  rw [hden]; field_simp; ring

/-! ## §2 `azimDart = dihY` and `lprhazimFan = rhazim` -/

theorem sigmaFan_mem_dart1_clean {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    (v, sigmaFan 0 V E v w) ∈ dart1OfFan V E :=
  (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr
    (sigma_fan_in_setOfEdge hfan (FAN_in_setOfEdge 0 V E v w hfan hd).2.2.1)

theorem azimDart_eq_dihV_clean {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    azimDart V E (v, w) = dihV 0 v w (sigmaFan 0 V E v w) := by
  have hπ : azimDart V E (v, w) < Real.pi := hfs (v, w) (Set.mem_union_right _ hd)
  by_cases hnc : (setOfEdge v V E).ncard > 1
  · have hbr : azimDart V E (v, w) = azim 0 v w (sigmaFan 0 V E v w) := by
      show (if (v : V3) = w then 2 * Real.pi else if (setOfEdge v V E).ncard > 1 then
        azim 0 v w (sigmaFan 0 V E v w) else 2 * Real.pi) = _
      rw [if_neg (edge_ne_of_fan hfan hd), if_pos hnc]
    rw [hbr] at hπ
    exact hbr.trans (azim_dihv_same (hfan.2.2.2.2.1 {v, w} hd)
      (hfan.2.2.2.2.1 {v, sigmaFan 0 V E v w} (sigmaFan_mem_dart1_clean hfan hd)) hπ)
  · have h2pi : azimDart V E (v, w) = 2 * Real.pi := by
      show (if (v : V3) = w then 2 * Real.pi else if (setOfEdge v V E).ncard > 1 then
        azim 0 v w (sigmaFan 0 V E v w) else 2 * Real.pi) = _
      rw [if_neg (edge_ne_of_fan hfan hd), if_neg hnc]
    rw [h2pi] at hπ; linarith [Real.pi_pos]

theorem dihV_eq_dihY_clean {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    dihV 0 v w (sigmaFan 0 V E v w) =
      dihY ‖v‖ ‖w‖ ‖sigmaFan 0 V E v w‖ (dist w (sigmaFan 0 V E v w))
        (dist v (sigmaFan 0 V E v w)) (dist v w) := by
  have hm := DIHV_EQ_DIH_Y_4PT_B 0 v w (sigmaFan 0 V E v w)
    (hfan.2.2.2.2.1 {v, w} hd)
    (hfan.2.2.2.2.1 {v, sigmaFan 0 V E v w} (sigmaFan_mem_dart1_clean hfan hd))
  rw [hm]; simp only [dist_zero_left]

theorem azimDart_eq_dihY_clean {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    azimDart V E (v, w) =
      dihY (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) := by
  rw [azimDart_eq_dihV_clean hfan hfs hd, dihV_eq_dihY_clean hfan hd]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ys_eq hfan hd
  rw [h1, h2, h3, h4, h5, h6]

theorem rhazimFan_eq_rhazim_clean {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    lprhazimFan V E (v, w) =
      rhazim (y1Fan (v, w)) (y2Fan (v, w)) (y3Fan V E (v, w)) (y4pFan V E (v, w))
        (y5Fan V E (v, w)) (y6Fan (v, w)) := by
  have hb := yk_norm_v hsub (yk_in_dart_inV hfan hd).1
  have hrho := lprhoFan_eq_exact hb
  show lprhoFan v * azimDart V E (v, w) = _
  rw [hrho, azimDart_eq_dihY_clean hfan hfs hd]
  unfold rhazim rhoICD y1Fan
  rw [const1_eq_lpConst1, ly_eq_lmfun_clean hb]
  unfold lplnFan lpynFan; ring

/-! ## §3 3-face cycle & `solY` / `taum` bridges -/

/-- Self-contained 3-face cycle lemma (public replacement for `TameLp.wk_fan3`). -/
theorem fan3_cycle {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3) :
    let u := sigmaFan 0 V E v w
    (hypermapOfFanTl V E hfan).face (v, w) = {(v, w), (w, u), (u, v)} ∧
    sigmaFan 0 V E w u = v ∧ sigmaFan 0 V E u v = w ∧
    (w, u) ∈ dart1OfFan V E ∧ (u, v) ∈ dart1OfFan V E := by
  set H := hypermapOfFanTl V E hfan
  set u := sigmaFan 0 V E v w
  have huv1 : (u, v) ∈ dart1OfFan V E := by
    have hvu := sigmaFan_mem_dart1_clean hfan hd
    show {u, v} ∈ E; rw [Set.pair_comm]; exact hvu
  have hfu : H.faceMap (u, v) = (v, w) := by
    rw [faceMapTl_apply huv1]; unfold fFanPair
    have hinv := (INVERSE1_SIGMA_FAN hfan).2.2 w hd
    have hedg : {v, u} ∈ E := by rw [Set.pair_comm]; exact huv1
    rw [← inverse_sigma_fan_eq_inverse1 hfan hedg, hinv]
  have hba : {w, v} ∈ E := by rw [Set.pair_comm]; exact hd
  set u' := inverse1SigmaFan 0 V E w v
  have hfw : H.faceMap (v, w) = (w, u') := by
    rw [faceMapTl_apply hd]; unfold fFanPair; dsimp only
    rw [← inverse_sigma_fan_eq_inverse1 hfan hba]
  have hwu' : (w, u') ∈ dart1OfFan V E := (INVERSE1_SIGMA_FAN hfan).1 v hba
  have hσwu' : sigmaFan 0 V E w u' = v := (INVERSE1_SIGMA_FAN hfan).2.1 v hba
  have hu'w : {u', w} ∈ E := by rw [Set.pair_comm]; exact hwu'
  set u'' := inverse1SigmaFan 0 V E u' w
  have hf2 : H.faceMap (w, u') = (u', u'') := by
    rw [faceMapTl_apply hwu']; unfold fFanPair; dsimp only
    rw [← inverse_sigma_fan_eq_inverse1 hfan hu'w]
  have hne01 : (v, w) ≠ (w, u') := fun h => edge_ne_of_fan hfan hd (congrArg Prod.fst h)
  have hne12 : (w, u') ≠ (u', u'') := fun h => edge_ne_of_fan hfan hwu' (congrArg Prod.fst h)
  have hne02 : (v, w) ≠ (u', u'') := by
    intro h
    have hf3 : (H.faceMap ^ 2) (v, w) = (v, w) := by
      simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', hfw, hf2, ← h]
    have hsub : H.face (v, w) ⊆ {(v, w), (w, u')} := by
      rintro x ⟨n, rfl⟩
      have hstep : ∀ k, (H.faceMap ^ (2 * k)) (v, w) = (v, w) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, Equiv.Perm.mul_apply, ih, hf3]
      have hmod : (H.faceMap ^ n) (v, w) = (H.faceMap ^ (n % 2)) (v, w) := by
        conv_lhs => rw [← Nat.div_add_mod n 2, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hstep]
      rw [hmod]
      have hlt2 : n % 2 < 2 := Nat.mod_lt n (by omega)
      interval_cases (n % 2) <;> simp [hfw]
    have hle2 : (H.face (v, w)).ncard ≤ ({(v, w), (w, u')} : Set (V3 × V3)).ncard :=
      Set.ncard_le_ncard hsub (by simp)
    have h2 : ({(v, w), (w, u')} : Set (V3 × V3)).ncard ≤ 2 :=
      le_trans (Set.ncard_insert_le _ _) (by simp)
    omega
  have h3sub : ({(v, w), (w, u'), (u', u'')} : Set (V3 × V3)) ⊆ H.face (v, w) := by
    intro x hx; rcases hx with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simpa using hfw⟩
    · exact ⟨2, by simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', hfw, hf2]⟩
  have hcard3 : ({(v, w), (w, u'), (u', u'')} : Set (V3 × V3)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02]),
        Set.ncard_insert_of_notMem (by simp [hne12]), Set.ncard_singleton]
  have hfeq0 : H.face (v, w) = {(v, w), (w, u'), (u', u'')} :=
    (Set.eq_of_subset_of_ncard_le h3sub (by omega) (H.face_finite _)).symm
  have hu_mem : (u, v) ∈ H.face (v, w) := by
    have hfin := H.face_finite (v, w)
    have hmaps : ∀ x ∈ hfin.toFinset, H.faceMap x ∈ hfin.toFinset := by
      intro x hx
      rcases hfin.mem_toFinset.mp hx with ⟨n, rfl⟩
      exact hfin.mem_toFinset.mpr ⟨n + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (f := fun x _ => H.faceMap x)
      (s := hfin.toFinset) (t := hfin.toFinset)
      hmaps (fun a _ b _ h => H.faceMap.injective h) le_rfl
    obtain ⟨z, hz, hfz⟩ := hsurj (v, w) (hfin.mem_toFinset.mpr ⟨0, rfl⟩)
    have hzu : z = (u, v) := H.faceMap.injective (hfz.symm.trans hfu.symm)
    exact hzu ▸ hfin.mem_toFinset.mp hz
  rw [hfeq0] at hu_mem
  have hu_ne1 : (u, v) ≠ (v, w) := fun h => edge_ne_of_fan hfan huv1 (congrArg Prod.fst h)
  have hu_ne2 : (u, v) ≠ (w, u') := fun h => hne02 (by have := congrArg H.faceMap h; rwa [hfu, hf2] at this)
  have hu_eq : (u, v) = (u', u'') := by
    rcases hu_mem with h | h | h
    · exact absurd h hu_ne1
    · exact absurd h hu_ne2
    · exact h
  have hu'u : u' = u := (congrArg Prod.fst hu_eq).symm
  have hu''v : u'' = v := (congrArg Prod.snd hu_eq).symm
  have hσuv : sigmaFan 0 V E u v = w := by
    have h1 := (INVERSE1_SIGMA_FAN hfan).2.1 w hu'w
    change sigmaFan 0 V E u' u'' = w at h1
    rwa [hu'u, hu''v] at h1
  exact ⟨by rw [hfeq0, hu'u, hu''v], hu'u ▸ hσwu', hσuv, hu'u ▸ hwu', huv1⟩

private theorem dart3_three_azims {V : Set V3} {E : Set (Set V3)}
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

/-- HOL `dart3_sol_fan_eq_sol`: on a 3-face, `lpsolFan = solY (y1..y6)`. -/
theorem dart3_solFan_eq_solY {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {d : V3 × V3} (hd3 : d ∈ dartsK 3 (hypermapOfFanTl V E hfan)) :
    lpsolFan V E ((hypermapOfFanTl V E hfan).face d) =
      solY (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d) (y5Fan V E d) (y6Fan d) := by
  rcases d with ⟨v, w⟩
  obtain ⟨hfin, hsol, _⟩ := lpsolFan_face_spec hfan hfs ⟨(v, w), hd3.1, rfl⟩
  obtain ⟨hfeq, hne12, hne13, hne23, ha1, ha2, ha3⟩ := dart3_three_azims hfan hfs hd3
  have htoF : hfin.toFinset = {(v, w), (w, sigmaFan 0 V E v w), (sigmaFan 0 V E v w, v)} := by
    ext x; rw [hfin.mem_toFinset]; change x ∈ (hypermapOfFanTl V E hfan).face (v, w) ↔ _; rw [hfeq]; simp
  change lpsolFan V E (orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w)) = _
  rw [hsol, htoF]
  have hnc : (orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w)).ncard = 3 := hd3.2
  rw [hnc, Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton, ha1, ha2, ha3]
  unfold solY; push_cast; ring

/-- HOL `dart3_tau_fan_eq_taum`: on a 3-face with `0 ≤ tauVEF_p2`,
`lptauFan = taum (y1..y6)`. -/
theorem dart3_tauFan_eq_taum {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus)
    {d : V3 × V3} (hd3 : d ∈ dartsK 3 (hypermapOfFanTl V E hfan))
    (htau_nn : 0 ≤ tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face d)) :
    lptauFan V E ((hypermapOfFanTl V E hfan).face d) =
      taum (y1Fan d) (y2Fan d) (y3Fan V E d) (y4Fan V E d) (y5Fan V E d) (y6Fan d) := by
  rcases d with ⟨v, w⟩
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hd3.1
  obtain ⟨hfeq, -, -, hwu, huv⟩ := fan3_cycle hfan hd1 hd3.2
  obtain ⟨-, hne12, hne13, hne23, ha1, ha2, ha3⟩ := dart3_three_azims hfan hfs hd3
  have hfin : ((hypermapOfFanTl V E hfan).face (v, w)).Finite :=
    (hypermapOfFanTl V E hfan).face_finite _
  have htoF : hfin.toFinset = {(v, w), (w, sigmaFan 0 V E v w), (sigmaFan 0 V E v w, v)} := by
    ext x; rw [hfin.mem_toFinset, hfeq]; simp
  have hv1 := yk_norm_v hsub (yk_in_dart_inV hfan hd1).1
  have hv2 := yk_norm_v hsub (yk_in_dart_inV hfan hwu).1
  have hv3 := yk_norm_v hsub (yk_in_dart_inV hfan huv).1
  obtain ⟨h1, h2, h3, -, -, -⟩ := ys_eq hfan hd1
  unfold lptauFan; rw [abs_of_nonneg htau_nn]; unfold tauVEF_p2
  rw [setSum, dif_pos hfin, htoF, hd3.2, Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton, ha1, ha2, ha3]
  unfold hDart_p2
  rw [← ly_eq_lmfun_clean hv1, ← ly_eq_lmfun_clean hv2, ← ly_eq_lmfun_clean hv3,
      ← h1, ← h2, ← h3]
  unfold taum solY lnazim
  rw [const1_eq_lpConst1]; unfold lpConst1
  have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  push_cast; field_simp [hpi]; ring


end Kepler.Text.LP.GeoCore.YBridge
