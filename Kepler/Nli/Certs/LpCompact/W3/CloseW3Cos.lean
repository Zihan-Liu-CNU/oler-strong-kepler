/-
Kepler.Nli.LpCompact.W3.CloseW3Cos — Wave W3 CosElim LP NLI Closures (all 21 theorems).

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/
module

public import Kepler.LP.StaticBridge.LpIneqProps
public import Kepler.Nli.Certs.LpCompact.CloseW1Helpers
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_4047599236_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_4047599236_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_4047599236_cos_elim_S2
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_4047599236_cos_elim_S3
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_4047599236_cos_elim_S4
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_4047599236_cos_elim_S5
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_6725783616_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_6725783616_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_6725783616_cos_elim_S2
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_5000076558_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_5000076558_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_5000076558_cos_elim_S2
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_5000076558_cos_elim_S3
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_5000076558_cos_elim_S4
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_9414951439_cos_elim
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7718591733_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7718591733_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7718591733_cos_elim_S2
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_3526497018_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_3526497018_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_3526497018_cos_elim_S2
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_3425739813_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_3425739813_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_5760733457_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_5760733457_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7743522046_cos_elim_S0
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7743522046_cos_elim_S1
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_9185711902_cos_elim
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_4041673283_cos_elim
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_3566713650_cos_elim
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_9641946727_cos_elim
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_1284543870_cos_elim
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_3137600529_cos_elim
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_6836427086_cos_elim
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_3872614111_cos_elim
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_1894886027_cos_elim
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7316455966_cos_elim
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_6284721194_cos_elim

@[expose] public section

namespace Kepler.Nli.LpCompact.W3

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_082 lpIneqStatement_008 lpIneqStatement_072 lpIneqStatement_078 lpIneqStatement_057 lpIneqStatement_081 lpIneqStatement_017 lpIneqStatement_068 lpIneqStatement_039 lpIneqStatement_007 lpIneqStatement_035 lpIneqStatement_056 lpIneqStatement_020 lpIneqStatement_036 lpIneqStatement_005 lpIneqStatement_042 lpIneqStatement_034 lpIneqStatement_027 lpIneqStatement_031 lpIneqStatement_016 lpIneqStatement_006)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.CloseW1
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

theorem lpW3_4047599236 : lpIneqStatement_082 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → (1151 / 500 : ℝ) + (y1 * (47 / 200 : ℝ) + y2 * -(3639 / 10000 : ℝ) + y3 * -(3639 / 10000 : ℝ) + y4 * (137 / 200 : ℝ) + y5 * -(3639 / 10000 : ℝ) + y6 * -(3639 / 10000 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.235 : ℝ) = (47 / 200 : ℝ) := (by norm_num); have hfl2 : (0.3639 : ℝ) = (3639 / 10000 : ℝ) := (by norm_num); have hfl3 : (0.685 : ℝ) = (137 / 200 : ℝ) := (by norm_num); have hfl4 : (1.2308 : ℝ) = (3077 / 2500 : ℝ) := (by norm_num); have hfl5 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl6 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl7 : (8.0 : ℝ) = (8 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : (1151 / 500 : ℝ) + (y1 * (47 / 200 : ℝ) + y2 * -(3639 / 10000 : ℝ) + y3 * -(3639 / 10000 : ℝ) + y4 * (137 / 200 : ℝ) + y5 * -(3639 / 10000 : ℝ) + y6 * -(3639 / 10000 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a4 ∧ a4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → (1151 / 500 : ℝ) + (a1 * (47 / 200 : ℝ) + a2 * -(3639 / 10000 : ℝ) + a3 * -(3639 / 10000 : ℝ) + a4 * (137 / 200 : ℝ) + a5 * -(3639 / 10000 : ℝ) + a6 * -(3639 / 10000 : ℝ)) < dihY a1 a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h3 h2 h4 h6 h5; rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h6 h5 h4 h3 h2; rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(1151 : Int), 499⟩ : ℝ) = (1151 / 500 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(67 : Int), 124999999999⟩ : ℝ) = (67 / 125000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(47 : Int), 199⟩ ⟨(-3639 : Int), 9999⟩ ⟨(-3639 : Int), 9999⟩ ⟨(137 : Int), 199⟩ ⟨(-3639 : Int), 9999⟩ ⟨(-3639 : Int), 9999⟩ i) : ℝ)) = vec6 ((47 / 200 : ℝ)) (-(3639 / 10000 : ℝ)) (-(3639 / 10000 : ℝ)) ((137 / 200 : ℝ)) (-(3639 / 10000 : ℝ)) (-(3639 / 10000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 0 false ⟨(1151 : Int), 499⟩ (vec6 ⟨(47 : Int), 199⟩ ⟨(-3639 : Int), 9999⟩ ⟨(-3639 : Int), 9999⟩ ⟨(137 : Int), 199⟩ ⟨(-3639 : Int), 9999⟩ ⟨(-3639 : Int), 9999⟩) ⟨(67 : Int), 124999999999⟩] none [(1, 2), (1, 4), (1, 5)] b t → (tBox b).mem x → 0 < cosElimTarget 0 false (1151 / 500 : ℝ) (vec6 ((47 / 200 : ℝ)) (-(3639 / 10000 : ℝ)) (-(3639 / 10000 : ℝ)) ((137 / 200 : ℝ)) (-(3639 / 10000 : ℝ)) (-(3639 / 10000 : ℝ))) (67 / 125000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 0 false ⟨(1151 : Int), 499⟩ (vec6 ⟨(47 : Int), 199⟩ ⟨(-3639 : Int), 9999⟩ ⟨(-3639 : Int), 9999⟩ ⟨(137 : Int), 199⟩ ⟨(-3639 : Int), 9999⟩ ⟨(-3639 : Int), 9999⟩) ⟨(67 : Int), 124999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl; exact hsp0; exact hsp1; exact hsp2) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 false (1151 / 500 : ℝ) (vec6 ((47 / 200 : ℝ)) (-(3639 / 10000 : ℝ)) (-(3639 / 10000 : ℝ)) ((137 / 200 : ℝ)) (-(3639 / 10000 : ℝ)) (-(3639 / 10000 : ℝ))) (67 / 125000000000 : ℝ) x := by
    by_cases hc_0_2244 : y1 ≤ (113 / 50 : ℝ)
    · by_cases hc_1_5619 : y2 ≤ (113 / 50 : ℝ)
      · by_cases hc_4_1691 : y5 ≤ (113 / 50 : ℝ)
        · by_cases hc_2_522 : y3 ≤ (113 / 50 : ℝ)
          · exact hrun box_nliLp_4047599236_cos_elim_s0 tree_nliLp_4047599236_cos_elim_s0 (lpCert cert_nliLp_4047599236_cos_elim_s0) fun i => by
              fin_cases i <;> (dsimp [x, box_nliLp_4047599236_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_2244⟩; exact ⟨hb2.1, hc_1_5619⟩; exact ⟨hb3.1, hc_2_522⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hc_4_1691⟩; exact ⟨hb6.1, hb6.2⟩
          · exact hrun box_nliLp_4047599236_cos_elim_s1 tree_nliLp_4047599236_cos_elim_s1 (lpCert cert_nliLp_4047599236_cos_elim_s1) fun i => by
              fin_cases i <;> (dsimp [x, box_nliLp_4047599236_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_2244⟩; exact ⟨hb2.1, hc_1_5619⟩; exact ⟨le_of_not_ge hc_2_522, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hc_4_1691⟩; exact ⟨hb6.1, hb6.2⟩
        · exact hrun box_nliLp_4047599236_cos_elim_s2 tree_nliLp_4047599236_cos_elim_s2 (lpCert cert_nliLp_4047599236_cos_elim_s2) fun i => by
            fin_cases i <;> (dsimp [x, box_nliLp_4047599236_cos_elim_s2, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_2244⟩; exact ⟨hb2.1, hc_1_5619⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨le_of_not_ge hc_4_1691, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_4047599236_cos_elim_s3 tree_nliLp_4047599236_cos_elim_s3 (lpCert cert_nliLp_4047599236_cos_elim_s3) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_4047599236_cos_elim_s3, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_2244⟩; exact ⟨le_of_not_ge hc_1_5619, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · by_cases hc_1_5619 : y2 ≤ (113 / 50 : ℝ)
      · exact hrun box_nliLp_4047599236_cos_elim_s4 tree_nliLp_4047599236_cos_elim_s4 (lpCert cert_nliLp_4047599236_cos_elim_s4) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_4047599236_cos_elim_s4, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_2244, hb1.2⟩; exact ⟨hb2.1, hc_1_5619⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_4047599236_cos_elim_s5 tree_nliLp_4047599236_cos_elim_s5 (lpCert cert_nliLp_4047599236_cos_elim_s5) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_4047599236_cos_elim_s5, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_2244, hb1.2⟩; exact ⟨le_of_not_ge hc_1_5619, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (1097 / 1000 : ℝ)) 0 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_6725783616 : lpIneqStatement_008 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0046 : ℝ) = (23 / 5000 : ℝ) := (by norm_num); have hfl1 : (0.127198 : ℝ) = (63599 / 500000 : ℝ) := (by norm_num); have hfl2 : (0.205592 : ℝ) = (25699 / 125000 : ℝ) := (by norm_num); have hfl3 : (0.244711 : ℝ) = (244711 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.443946 : ℝ) = (221973 / 500000 : ℝ) := (by norm_num); have hfl5 : (0.61582 : ℝ) = (30791 / 50000 : ℝ) := (by norm_num); have hfl6 : (0.739126 : ℝ) = (369563 / 500000 : ℝ) := (by norm_num); have hfl7 : (0.88473 : ℝ) = (88473 / 100000 : ℝ) := (by norm_num); have hfl8 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl9 : (2.1 : ℝ) = (21 / 10 : ℝ) := (by norm_num); have hfl10 : (2.36 : ℝ) = (59 / 25 : ℝ) := (by norm_num); have hfl11 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl12 : (2.55 : ℝ) = (51 / 20 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11, hfl12] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(73255989 : Int), 24999999⟩ : ℝ) = (73255989 / 25000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(927 : Int), 999999999999⟩ : ℝ) = (927 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-221973 : Int), 499999⟩ ⟨(-244711 : Int), 999999⟩ ⟨(25699 : Int), 124999⟩ ⟨(-369563 : Int), 499999⟩ ⟨(-63599 : Int), 499999⟩ ⟨(30791 : Int), 49999⟩ i) : ℝ)) = vec6 (-(221973 / 500000 : ℝ)) (-(244711 / 1000000 : ℝ)) ((25699 / 125000 : ℝ)) (-(369563 / 500000 : ℝ)) (-(63599 / 500000 : ℝ)) ((30791 / 50000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 2 false ⟨(73255989 : Int), 24999999⟩ (vec6 ⟨(-221973 : Int), 499999⟩ ⟨(-244711 : Int), 999999⟩ ⟨(25699 : Int), 124999⟩ ⟨(-369563 : Int), 499999⟩ ⟨(-63599 : Int), 499999⟩ ⟨(30791 : Int), 49999⟩) ⟨(927 : Int), 999999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 2 false (73255989 / 25000000 : ℝ) (vec6 (-(221973 / 500000 : ℝ)) (-(244711 / 1000000 : ℝ)) ((25699 / 125000 : ℝ)) (-(369563 / 500000 : ℝ)) (-(63599 / 500000 : ℝ)) ((30791 / 50000 : ℝ))) (927 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 2 false ⟨(73255989 : Int), 24999999⟩ (vec6 ⟨(-221973 : Int), 499999⟩ ⟨(-244711 : Int), 999999⟩ ⟨(25699 : Int), 124999⟩ ⟨(-369563 : Int), 499999⟩ ⟨(-63599 : Int), 499999⟩ ⟨(30791 : Int), 49999⟩) ⟨(927 : Int), 999999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 2 false (73255989 / 25000000 : ℝ) (vec6 (-(221973 / 500000 : ℝ)) (-(244711 / 1000000 : ℝ)) ((25699 / 125000 : ℝ)) (-(369563 / 500000 : ℝ)) (-(63599 / 500000 : ℝ)) ((30791 / 50000 : ℝ))) (927 / 1000000000000 : ℝ) x := by
    by_cases hc_2_7849 : y3 ≤ (113 / 50 : ℝ)
    · by_cases hc_0_4361 : y1 ≤ (113 / 50 : ℝ)
      · exact hrun box_nliLp_6725783616_cos_elim_s0 tree_nliLp_6725783616_cos_elim_s0 (lpCert cert_nliLp_6725783616_cos_elim_s0) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_6725783616_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_4361⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hc_2_7849⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_6725783616_cos_elim_s1 tree_nliLp_6725783616_cos_elim_s1 (lpCert cert_nliLp_6725783616_cos_elim_s1) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_6725783616_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_4361, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hc_2_7849⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_6725783616_cos_elim_s2 tree_nliLp_6725783616_cos_elim_s2 (lpCert cert_nliLp_6725783616_cos_elim_s2) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_6725783616_cos_elim_s2, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨le_of_not_ge hc_2_7849, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (11443 / 10000 : ℝ)) 2 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_5000076558 : lpIneqStatement_072 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.071 : ℝ) = (71 / 1000 : ℝ) := (by norm_num); have hfl2 : (0.198 : ℝ) = (99 / 500 : ℝ) := (by norm_num); have hfl3 : (0.352 : ℝ) = (44 / 125 : ℝ) := (by norm_num); have hfl4 : (0.416 : ℝ) = (52 / 125 : ℝ) := (by norm_num); have hfl5 : (0.6365 : ℝ) = (1273 / 2000 : ℝ) := (by norm_num); have hfl6 : (0.66 : ℝ) = (33 / 50 : ℝ) := (by norm_num); have hfl7 : (1.083 : ℝ) = (1083 / 1000 : ℝ) := (by norm_num); have hfl8 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl9 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(31679 : Int), 12499⟩ : ℝ) = (31679 / 12500 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(599 : Int), 499999999999⟩ : ℝ) = (599 / 500000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-1273 : Int), 1999⟩ ⟨(99 : Int), 499⟩ ⟨(-44 : Int), 124⟩ ⟨(-52 : Int), 124⟩ ⟨(33 : Int), 49⟩ ⟨(-71 : Int), 999⟩ i) : ℝ)) = vec6 (-(1273 / 2000 : ℝ)) ((99 / 500 : ℝ)) (-(44 / 125 : ℝ)) (-(52 / 125 : ℝ)) ((33 / 50 : ℝ)) (-(71 / 1000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 1 false ⟨(31679 : Int), 12499⟩ (vec6 ⟨(-1273 : Int), 1999⟩ ⟨(99 : Int), 499⟩ ⟨(-44 : Int), 124⟩ ⟨(-52 : Int), 124⟩ ⟨(33 : Int), 49⟩ ⟨(-71 : Int), 999⟩) ⟨(599 : Int), 499999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 1 false (31679 / 12500 : ℝ) (vec6 (-(1273 / 2000 : ℝ)) ((99 / 500 : ℝ)) (-(44 / 125 : ℝ)) (-(52 / 125 : ℝ)) ((33 / 50 : ℝ)) (-(71 / 1000 : ℝ))) (599 / 500000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 1 false ⟨(31679 : Int), 12499⟩ (vec6 ⟨(-1273 : Int), 1999⟩ ⟨(99 : Int), 499⟩ ⟨(-44 : Int), 124⟩ ⟨(-52 : Int), 124⟩ ⟨(33 : Int), 49⟩ ⟨(-71 : Int), 999⟩) ⟨(599 : Int), 499999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (31679 / 12500 : ℝ) (vec6 (-(1273 / 2000 : ℝ)) ((99 / 500 : ℝ)) (-(44 / 125 : ℝ)) (-(52 / 125 : ℝ)) ((33 / 50 : ℝ)) (-(71 / 1000 : ℝ))) (599 / 500000000000 : ℝ) x := by
    by_cases hc_1_7665 : y2 ≤ (113 / 50 : ℝ)
    · by_cases hc_0_4463 : y1 ≤ (113 / 50 : ℝ)
      · by_cases hc_2_4044 : y3 ≤ (113 / 50 : ℝ)
        · exact hrun box_nliLp_5000076558_cos_elim_s0 tree_nliLp_5000076558_cos_elim_s0 (lpCert cert_nliLp_5000076558_cos_elim_s0) fun i => by
            fin_cases i <;> (dsimp [x, box_nliLp_5000076558_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_4463⟩; exact ⟨hb2.1, hc_1_7665⟩; exact ⟨hb3.1, hc_2_4044⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
        · exact hrun box_nliLp_5000076558_cos_elim_s1 tree_nliLp_5000076558_cos_elim_s1 (lpCert cert_nliLp_5000076558_cos_elim_s1) fun i => by
            fin_cases i <;> (dsimp [x, box_nliLp_5000076558_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_4463⟩; exact ⟨hb2.1, hc_1_7665⟩; exact ⟨le_of_not_ge hc_2_4044, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_5000076558_cos_elim_s2 tree_nliLp_5000076558_cos_elim_s2 (lpCert cert_nliLp_5000076558_cos_elim_s2) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_5000076558_cos_elim_s2, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_4463, hb1.2⟩; exact ⟨hb2.1, hc_1_7665⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · by_cases hc_0_4463 : y1 ≤ (113 / 50 : ℝ)
      · exact hrun box_nliLp_5000076558_cos_elim_s3 tree_nliLp_5000076558_cos_elim_s3 (lpCert cert_nliLp_5000076558_cos_elim_s3) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_5000076558_cos_elim_s3, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_4463⟩; exact ⟨le_of_not_ge hc_1_7665, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_5000076558_cos_elim_s4 tree_nliLp_5000076558_cos_elim_s4 (lpCert cert_nliLp_5000076558_cos_elim_s4) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_5000076558_cos_elim_s4, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_4463, hb1.2⟩; exact ⟨le_of_not_ge hc_1_7665, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (11671 / 10000 : ℝ)) 1 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_9414951439 : lpIneqStatement_078 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → (489 / 100 : ℝ) + (y1 * (171 / 500 : ℝ) + y2 * -(229 / 500 : ℝ) + y3 * -(229 / 500 : ℝ) + y4 * (0 : ℝ) + y5 * -(229 / 500 : ℝ) + y6 * -(229 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.342 : ℝ) = (171 / 500 : ℝ) := (by norm_num); have hfl2 : (0.458 : ℝ) = (229 / 500 : ℝ) := (by norm_num); have hfl3 : (1.91 : ℝ) = (191 / 100 : ℝ) := (by norm_num); have hfl4 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl5 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl6 : (8.0 : ℝ) = (8 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨le_trans lo5_le_sqrt8 hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : (489 / 100 : ℝ) + (y1 * (171 / 500 : ℝ) + y2 * -(229 / 500 : ℝ) + y3 * -(229 / 500 : ℝ) + y4 * (0 : ℝ) + y5 * -(229 / 500 : ℝ) + y6 * -(229 / 500 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((1414213562373 / 500000000000 : ℝ) ≤ a4 ∧ a4 ≤ (2828427124747 / 1000000000000 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → (489 / 100 : ℝ) + (a1 * (171 / 500 : ℝ) + a2 * -(229 / 500 : ℝ) + a3 * -(229 / 500 : ℝ) + a4 * (0 : ℝ) + a5 * -(229 / 500 : ℝ) + a6 * -(229 / 500 : ℝ)) < dihY a1 a2 a3 a4 a5 a6)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h3 h2 h4 h6 h5; rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h6 h5 h4 h3 h2; rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(489 : Int), 99⟩ : ℝ) = (489 / 100 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(171 : Int), 499⟩ ⟨(-229 : Int), 499⟩ ⟨(-229 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-229 : Int), 499⟩ ⟨(-229 : Int), 499⟩ i) : ℝ)) = vec6 ((171 / 500 : ℝ)) (-(229 / 500 : ℝ)) (-(229 / 500 : ℝ)) ((0 : ℝ)) (-(229 / 500 : ℝ)) (-(229 / 500 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 0 false ⟨(489 : Int), 99⟩ (vec6 ⟨(171 : Int), 499⟩ ⟨(-229 : Int), 499⟩ ⟨(-229 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-229 : Int), 499⟩ ⟨(-229 : Int), 499⟩) ⟨(1 : Int), 999999999999⟩] none [(1, 2), (1, 4), (1, 5)] b t → (tBox b).mem x → 0 < cosElimTarget 0 false (489 / 100 : ℝ) (vec6 ((171 / 500 : ℝ)) (-(229 / 500 : ℝ)) (-(229 / 500 : ℝ)) ((0 : ℝ)) (-(229 / 500 : ℝ)) (-(229 / 500 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 0 false ⟨(489 : Int), 99⟩ (vec6 ⟨(171 : Int), 499⟩ ⟨(-229 : Int), 499⟩ ⟨(-229 : Int), 499⟩ ⟨(0 : Int), 0⟩ ⟨(-229 : Int), 499⟩ ⟨(-229 : Int), 499⟩) ⟨(1 : Int), 999999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl; exact hsp0; exact hsp1; exact hsp2) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 false (489 / 100 : ℝ) (vec6 ((171 / 500 : ℝ)) (-(229 / 500 : ℝ)) (-(229 / 500 : ℝ)) ((0 : ℝ)) (-(229 / 500 : ℝ)) (-(229 / 500 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_9414951439_cos_elim tree_nliLp_9414951439_cos_elim (lpCert cert_nliLp_9414951439_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_9414951439_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (1227 / 2000 : ℝ)) 0 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_7718591733 : lpIneqStatement_057 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0844 : ℝ) = (211 / 2500 : ℝ) := (by norm_num); have hfl1 : (0.2356 : ℝ) = (589 / 2500 : ℝ) := (by norm_num); have hfl2 : (0.32 : ℝ) = (8 / 25 : ℝ) := (by norm_num); have hfl3 : (0.707 : ℝ) = (707 / 1000 : ℝ) := (by norm_num); have hfl4 : (0.792 : ℝ) = (99 / 125 : ℝ) := (by norm_num); have hfl5 : (0.821 : ℝ) = (821 / 1000 : ℝ) := (by norm_num); have hfl6 : (0.955 : ℝ) = (191 / 200 : ℝ) := (by norm_num); have hfl7 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl8 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl9 : (3.0 : ℝ) = (3 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ) := ⟨le_trans lo5_le_sqrt8 hy4.1, hy4.2⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(3784738669417287 : Int), 999999999999999⟩ : ℝ) = (3784738669417287 / 1000000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(5231 : Int), 499999999999⟩ : ℝ) = (5231 / 500000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-99 : Int), 124⟩ ⟨(589 : Int), 2499⟩ ⟨(-8 : Int), 24⟩ ⟨(-821 : Int), 999⟩ ⟨(707 : Int), 999⟩ ⟨(-211 : Int), 2499⟩ i) : ℝ)) = vec6 (-(99 / 125 : ℝ)) ((589 / 2500 : ℝ)) (-(8 / 25 : ℝ)) (-(821 / 1000 : ℝ)) ((707 / 1000 : ℝ)) (-(211 / 2500 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 1 false ⟨(3784738669417287 : Int), 999999999999999⟩ (vec6 ⟨(-99 : Int), 124⟩ ⟨(589 : Int), 2499⟩ ⟨(-8 : Int), 24⟩ ⟨(-821 : Int), 999⟩ ⟨(707 : Int), 999⟩ ⟨(-211 : Int), 2499⟩) ⟨(5231 : Int), 499999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 1 false (3784738669417287 / 1000000000000000 : ℝ) (vec6 (-(99 / 125 : ℝ)) ((589 / 2500 : ℝ)) (-(8 / 25 : ℝ)) (-(821 / 1000 : ℝ)) ((707 / 1000 : ℝ)) (-(211 / 2500 : ℝ))) (5231 / 500000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 1 false ⟨(3784738669417287 : Int), 999999999999999⟩ (vec6 ⟨(-99 : Int), 124⟩ ⟨(589 : Int), 2499⟩ ⟨(-8 : Int), 24⟩ ⟨(-821 : Int), 999⟩ ⟨(707 : Int), 999⟩ ⟨(-211 : Int), 2499⟩) ⟨(5231 : Int), 499999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (3784738669417287 / 1000000000000000 : ℝ) (vec6 (-(99 / 125 : ℝ)) ((589 / 2500 : ℝ)) (-(8 / 25 : ℝ)) (-(821 / 1000 : ℝ)) ((707 / 1000 : ℝ)) (-(211 / 2500 : ℝ))) (5231 / 500000000000 : ℝ) x := by
    by_cases hc_0_8270 : y1 ≤ (113 / 50 : ℝ)
    · by_cases hc_1_1734 : y2 ≤ (113 / 50 : ℝ)
      · exact hrun box_nliLp_7718591733_cos_elim_s0 tree_nliLp_7718591733_cos_elim_s0 (lpCert cert_nliLp_7718591733_cos_elim_s0) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_7718591733_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_8270⟩; exact ⟨hb2.1, hc_1_1734⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_7718591733_cos_elim_s1 tree_nliLp_7718591733_cos_elim_s1 (lpCert cert_nliLp_7718591733_cos_elim_s1) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_7718591733_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_8270⟩; exact ⟨le_of_not_ge hc_1_1734, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_7718591733_cos_elim_s2 tree_nliLp_7718591733_cos_elim_s2 (lpCert cert_nliLp_7718591733_cos_elim_s2) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_7718591733_cos_elim_s2, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_8270, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (3447 / 2500 : ℝ)) 1 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  have hs8l := lo5_le_sqrt8; have hs8h := sqrt8_le_hi; simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_3526497018 : lpIneqStatement_081 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → dihY y1 y2 y3 y4 y5 y6 < -(99 / 1000 : ℝ) + (y1 * (1 / 2 : ℝ) + y2 * -(19 / 125 : ℝ) + y3 * -(19 / 125 : ℝ) + y4 * (773 / 1000 : ℝ) + y5 * -(19 / 125 : ℝ) + y6 * -(19 / 125 : ℝ)) by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.152 : ℝ) = (19 / 125 : ℝ) := (by norm_num); have hfl2 : (0.5 : ℝ) = (1 / 2 : ℝ) := (by norm_num); have hfl3 : (0.773 : ℝ) = (773 / 1000 : ℝ) := (by norm_num); have hfl4 : (1.231 : ℝ) = (1231 / 1000 : ℝ) := (by norm_num); have hfl5 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl6 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl7 : (8.0 : ℝ) = (8 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : dihY y1 y2 y3 y4 y5 y6 < -(99 / 1000 : ℝ) + (y1 * (1 / 2 : ℝ) + y2 * -(19 / 125 : ℝ) + y3 * -(19 / 125 : ℝ) + y4 * (773 / 1000 : ℝ) + y5 * -(19 / 125 : ℝ) + y6 * -(19 / 125 : ℝ)) := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a4 ∧ a4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → dihY a1 a2 a3 a4 a5 a6 < -(99 / 1000 : ℝ) + (a1 * (1 / 2 : ℝ) + a2 * -(19 / 125 : ℝ) + a3 * -(19 / 125 : ℝ) + a4 * (773 / 1000 : ℝ) + a5 * -(19 / 125 : ℝ) + a6 * -(19 / 125 : ℝ)))
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h3 h2 h4 h6 h5; rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h6 h5 h4 h3 h2; rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(-99 : Int), 999⟩ : ℝ) = -(99 / 1000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(1 : Int), 1⟩ ⟨(-19 : Int), 124⟩ ⟨(-19 : Int), 124⟩ ⟨(773 : Int), 999⟩ ⟨(-19 : Int), 124⟩ ⟨(-19 : Int), 124⟩ i) : ℝ)) = vec6 ((1 / 2 : ℝ)) (-(19 / 125 : ℝ)) (-(19 / 125 : ℝ)) ((773 / 1000 : ℝ)) (-(19 / 125 : ℝ)) (-(19 / 125 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 0 true ⟨(-99 : Int), 999⟩ (vec6 ⟨(1 : Int), 1⟩ ⟨(-19 : Int), 124⟩ ⟨(-19 : Int), 124⟩ ⟨(773 : Int), 999⟩ ⟨(-19 : Int), 124⟩ ⟨(-19 : Int), 124⟩) ⟨(1 : Int), 999999999999⟩] none [(1, 2), (1, 4), (1, 5)] b t → (tBox b).mem x → 0 < cosElimTarget 0 true (-(99 / 1000 : ℝ)) (vec6 ((1 / 2 : ℝ)) (-(19 / 125 : ℝ)) (-(19 / 125 : ℝ)) ((773 / 1000 : ℝ)) (-(19 / 125 : ℝ)) (-(19 / 125 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 0 true ⟨(-99 : Int), 999⟩ (vec6 ⟨(1 : Int), 1⟩ ⟨(-19 : Int), 124⟩ ⟨(-19 : Int), 124⟩ ⟨(773 : Int), 999⟩ ⟨(-19 : Int), 124⟩ ⟨(-19 : Int), 124⟩) ⟨(1 : Int), 999999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl; exact hsp0; exact hsp1; exact hsp2) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 true (-(99 / 1000 : ℝ)) (vec6 ((1 / 2 : ℝ)) (-(19 / 125 : ℝ)) (-(19 / 125 : ℝ)) ((773 / 1000 : ℝ)) (-(19 / 125 : ℝ)) (-(19 / 125 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    by_cases hc_0_4193 : y1 ≤ (113 / 50 : ℝ)
    · by_cases hc_3_3578 : y4 ≤ (113 / 50 : ℝ)
      · exact hrun box_nliLp_3526497018_cos_elim_s0 tree_nliLp_3526497018_cos_elim_s0 (lpCert cert_nliLp_3526497018_cos_elim_s0) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_3526497018_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_4193⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hc_3_3578⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_3526497018_cos_elim_s1 tree_nliLp_3526497018_cos_elim_s1 (lpCert cert_nliLp_3526497018_cos_elim_s1) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_3526497018_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_4193⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨le_of_not_ge hc_3_3578, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_3526497018_cos_elim_s2 tree_nliLp_3526497018_cos_elim_s2 (lpCert cert_nliLp_3526497018_cos_elim_s2) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_3526497018_cos_elim_s2, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_4193, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (82 / 125 : ℝ)) 0 true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_3425739813 : lpIneqStatement_017 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0011 : ℝ) = (11 / 10000 : ℝ) := (by norm_num); have hfl1 : (0.193545 : ℝ) = (38709 / 200000 : ℝ) := (by norm_num); have hfl2 : (0.212075 : ℝ) = (8483 / 40000 : ℝ) := (by norm_num); have hfl3 : (0.230669 : ℝ) = (230669 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.249199 : ℝ) = (249199 / 1000000 : ℝ) := (by norm_num); have hfl5 : (0.506322 : ℝ) = (253161 / 500000 : ℝ) := (by norm_num); have hfl6 : (1.28579 : ℝ) = (128579 / 100000 : ℝ) := (by norm_num); have hfl7 : (1.67609 : ℝ) = (167609 / 100000 : ℝ) := (by norm_num); have hfl8 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl9 : (2.1 : ℝ) = (21 / 10 : ℝ) := (by norm_num); have hfl10 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl11 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(-21288309 : Int), 24999999⟩ : ℝ) = -(21288309 / 25000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(3 : Int), 999999999999⟩ : ℝ) = (3 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(253161 : Int), 499999⟩ ⟨(-8483 : Int), 39999⟩ ⟨(-230669 : Int), 999999⟩ ⟨(128579 : Int), 99999⟩ ⟨(-249199 : Int), 999999⟩ ⟨(-38709 : Int), 199999⟩ i) : ℝ)) = vec6 ((253161 / 500000 : ℝ)) (-(8483 / 40000 : ℝ)) (-(230669 / 1000000 : ℝ)) ((128579 / 100000 : ℝ)) (-(249199 / 1000000 : ℝ)) (-(38709 / 200000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 0 true ⟨(-21288309 : Int), 24999999⟩ (vec6 ⟨(253161 : Int), 499999⟩ ⟨(-8483 : Int), 39999⟩ ⟨(-230669 : Int), 999999⟩ ⟨(128579 : Int), 99999⟩ ⟨(-249199 : Int), 999999⟩ ⟨(-38709 : Int), 199999⟩) ⟨(3 : Int), 999999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 0 true (-(21288309 / 25000000 : ℝ)) (vec6 ((253161 / 500000 : ℝ)) (-(8483 / 40000 : ℝ)) (-(230669 / 1000000 : ℝ)) ((128579 / 100000 : ℝ)) (-(249199 / 1000000 : ℝ)) (-(38709 / 200000 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 0 true ⟨(-21288309 : Int), 24999999⟩ (vec6 ⟨(253161 : Int), 499999⟩ ⟨(-8483 : Int), 39999⟩ ⟨(-230669 : Int), 999999⟩ ⟨(128579 : Int), 99999⟩ ⟨(-249199 : Int), 999999⟩ ⟨(-38709 : Int), 199999⟩) ⟨(3 : Int), 999999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 true (-(21288309 / 25000000 : ℝ)) (vec6 ((253161 / 500000 : ℝ)) (-(8483 / 40000 : ℝ)) (-(230669 / 1000000 : ℝ)) ((128579 / 100000 : ℝ)) (-(249199 / 1000000 : ℝ)) (-(38709 / 200000 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    by_cases hc_0_290 : y1 ≤ (113 / 50 : ℝ)
    · exact hrun box_nliLp_3425739813_cos_elim_s0 tree_nliLp_3425739813_cos_elim_s0 (lpCert cert_nliLp_3425739813_cos_elim_s0) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_3425739813_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_290⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_3425739813_cos_elim_s1 tree_nliLp_3425739813_cos_elim_s1 (lpCert cert_nliLp_3425739813_cos_elim_s1) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_3425739813_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_290, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (3597 / 5000 : ℝ)) 0 true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith


private theorem dihSlot_of_cosElim_box_s8_56 {y1 y2 y3 y4 y5 y6 Lc0 rem M_up : ℝ} {Ly : Fin 6 → ℝ}
    (slot : Fin 3) (neg : Bool)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000) (h6 : 2 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000)
    (hL_lo : 0 < Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5))
    (hL_hi : Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) < 3141592 / 1000000)
    (hM_lo : 3141593 / 2000000 - M_up ≤ Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5))
    (hM_hi : Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) ≤ 3141592 / 2000000 + M_up)
    (hrem : M_up ^ 13 / 6227020800 ≤ rem)
    (hpos : 0 < cosElimTarget slot neg Lc0 Ly rem (vec6 y1 y2 y3 y4 y5 y6)) :
    if neg then
      (match slot.val with | 0 => dihY y1 y2 y3 y4 y5 y6 | 1 => dih2Y y1 y2 y3 y4 y5 y6 | _ => dih3Y y1 y2 y3 y4 y5 y6) <
        Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5)
    else
      Lc0 + (y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5) <
        (match slot.val with | 0 => dihY y1 y2 y3 y4 y5 y6 | 1 => dih2Y y1 y2 y3 y4 y5 y6 | _ => dih3Y y1 y2 y3 y4 y5 y6) := by
  have hsum : ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i =
      y1 * Ly 0 + y2 * Ly 1 + y3 * Ly 2 + y4 * Ly 3 + y5 * Ly 4 + y6 * Ly 5 := by
    simp [Fin.sum_univ_six, vec6]
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  have habs : |Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i - Real.pi / 2| ≤ M_up := by
    rw [hsum, abs_le]; constructor <;> linarith
  have hpow : |Lc0 + ∑ i : Fin 6, vec6 y1 y2 y3 y4 y5 y6 i * Ly i - Real.pi / 2| ^ 13 ≤ M_up ^ 13 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 13
  have hres := dihSlot_of_cosElim slot neg (by linarith) (by linarith) (by linarith)
    (deltaY_pos_252_s8_56 h1 h2 h3 h4 h5 h6)
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (by rw [hsum]; exact hL_lo) (by rw [hsum]; linarith) (by linarith) hpos
  cases neg <;> fin_cases slot <;> simpa only [hsum] using hres

theorem lpW3_5760733457 : lpIneqStatement_068 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ)) → ((63 / 25 : ℝ) ≤ y5 ∧ y5 ≤ (2828427124747 / 1000000000000 : ℝ)) → ((63 / 25 : ℝ) ≤ y6 ∧ y6 ≤ (2828427124747 / 1000000000000 : ℝ)) → y2 ≤ y3 → (100173 / 50000 : ℝ) + (y1 * (1 / 10 : ℝ) + y2 * -(53 / 125 : ℝ) + y3 * -(53 / 125 : ℝ) + y4 * (297 / 500 : ℝ) + y5 * -(31 / 250 : ℝ) + y6 * -(31 / 250 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.0 : ℝ) = (0 : ℝ) := (by norm_num); have hfl1 : (0.1 : ℝ) = (1 / 10 : ℝ) := (by norm_num); have hfl2 : (0.124 : ℝ) = (31 / 250 : ℝ) := (by norm_num); have hfl3 : (0.424 : ℝ) = (53 / 125 : ℝ) := (by norm_num); have hfl4 : (0.594 : ℝ) = (297 / 500 : ℝ) := (by norm_num); have hfl5 : (1.0705 : ℝ) = (2141 / 2000 : ℝ) := (by norm_num); have hfl6 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl7 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (63 / 25 : ℝ) ≤ y5 ∧ y5 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy5.1, le_trans hy5.2 sqrt8_le_hi⟩; have hb6 : (63 / 25 : ℝ) ≤ y6 ∧ y6 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy6.1, le_trans hy6.2 sqrt8_le_hi⟩
    have hcmp : (100173 / 50000 : ℝ) + (y1 * (1 / 10 : ℝ) + y2 * -(53 / 125 : ℝ) + y3 * -(53 / 125 : ℝ) + y4 * (297 / 500 : ℝ) + y5 * -(31 / 250 : ℝ) + y6 * -(31 / 250 : ℝ)) < dihY y1 y2 y3 y4 y5 y6 := by
      by_cases h23 : y2 ≤ y3
      · exact hcore y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 h23
      · have h := hcore y1 y3 y2 y4 y6 y5 hb1 hb3 hb2 hb4 hb6 hb5 (le_of_not_ge h23); rw [← dihY_sym_wing y1 y2 y3 y4 y5 y6] at h; linarith
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(100173 : Int), 49999⟩ : ℝ) = (100173 / 50000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(203 : Int), 999999999999⟩ : ℝ) = (203 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(1 : Int), 9⟩ ⟨(-53 : Int), 124⟩ ⟨(-53 : Int), 124⟩ ⟨(297 : Int), 499⟩ ⟨(-31 : Int), 249⟩ ⟨(-31 : Int), 249⟩ i) : ℝ)) = vec6 ((1 / 10 : ℝ)) (-(53 / 125 : ℝ)) (-(53 / 125 : ℝ)) ((297 / 500 : ℝ)) (-(31 / 250 : ℝ)) (-(31 / 250 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 0 false ⟨(100173 : Int), 49999⟩ (vec6 ⟨(1 : Int), 9⟩ ⟨(-53 : Int), 124⟩ ⟨(-53 : Int), 124⟩ ⟨(297 : Int), 499⟩ ⟨(-31 : Int), 249⟩ ⟨(-31 : Int), 249⟩) ⟨(203 : Int), 999999999999⟩] none [(1, 2)] b t → (tBox b).mem x → 0 < cosElimTarget 0 false (100173 / 50000 : ℝ) (vec6 ((1 / 10 : ℝ)) (-(53 / 125 : ℝ)) (-(53 / 125 : ℝ)) ((297 / 500 : ℝ)) (-(31 / 250 : ℝ)) (-(31 / 250 : ℝ))) (203 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 0 false ⟨(100173 : Int), 49999⟩ (vec6 ⟨(1 : Int), 9⟩ ⟨(-53 : Int), 124⟩ ⟨(-53 : Int), 124⟩ ⟨(297 : Int), 499⟩ ⟨(-31 : Int), 249⟩ ⟨(-31 : Int), 249⟩) ⟨(203 : Int), 999999999999⟩ none b [(1, 2)] t hchk x hmem (fun p hp => by simp at hp; subst hp; exact hsp0) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 false (100173 / 50000 : ℝ) (vec6 ((1 / 10 : ℝ)) (-(53 / 125 : ℝ)) (-(53 / 125 : ℝ)) ((297 / 500 : ℝ)) (-(31 / 250 : ℝ)) (-(31 / 250 : ℝ))) (203 / 1000000000000 : ℝ) x := by
    by_cases hc_0_9487 : y1 ≤ (113 / 50 : ℝ)
    · exact hrun box_nliLp_5760733457_cos_elim_s0 tree_nliLp_5760733457_cos_elim_s0 (lpCert cert_nliLp_5760733457_cos_elim_s0) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_5760733457_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_9487⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_5760733457_cos_elim_s1 tree_nliLp_5760733457_cos_elim_s1 (lpCert cert_nliLp_5760733457_cos_elim_s1) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_5760733457_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_9487, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box_s8_56 (M_up := (5089 / 5000 : ℝ)) 0 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_7743522046 : lpIneqStatement_039 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0457292 : ℝ) = (114323 / 2500000 : ℝ) := (by norm_num); have hfl1 : (0.14172 : ℝ) = (3543 / 25000 : ℝ) := (by norm_num); have hfl2 : (0.20758 : ℝ) = (10379 / 50000 : ℝ) := (by norm_num); have hfl3 : (0.236153 : ℝ) = (236153 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.263834 : ℝ) = (131917 / 500000 : ℝ) := (by norm_num); have hfl5 : (0.771203 : ℝ) = (771203 / 1000000 : ℝ) := (by norm_num); have hfl6 : (1.1865 : ℝ) = (2373 / 2000 : ℝ) := (by norm_num); have hfl7 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl8 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (109 / 50 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(1317197 : Int), 2499999⟩ : ℝ) = (1317197 / 2500000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-10379 : Int), 49999⟩ ⟨(236153 : Int), 999999⟩ ⟨(-3543 : Int), 24999⟩ ⟨(-131917 : Int), 499999⟩ ⟨(771203 : Int), 999999⟩ ⟨(-114323 : Int), 2499999⟩ i) : ℝ)) = vec6 (-(10379 / 50000 : ℝ)) ((236153 / 1000000 : ℝ)) (-(3543 / 25000 : ℝ)) (-(131917 / 500000 : ℝ)) ((771203 / 1000000 : ℝ)) (-(114323 / 2500000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 1 true ⟨(1317197 : Int), 2499999⟩ (vec6 ⟨(-10379 : Int), 49999⟩ ⟨(236153 : Int), 999999⟩ ⟨(-3543 : Int), 24999⟩ ⟨(-131917 : Int), 499999⟩ ⟨(771203 : Int), 999999⟩ ⟨(-114323 : Int), 2499999⟩) ⟨(1 : Int), 999999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 1 true (1317197 / 2500000 : ℝ) (vec6 (-(10379 / 50000 : ℝ)) ((236153 / 1000000 : ℝ)) (-(3543 / 25000 : ℝ)) (-(131917 / 500000 : ℝ)) ((771203 / 1000000 : ℝ)) (-(114323 / 2500000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 1 true ⟨(1317197 : Int), 2499999⟩ (vec6 ⟨(-10379 : Int), 49999⟩ ⟨(236153 : Int), 999999⟩ ⟨(-3543 : Int), 24999⟩ ⟨(-131917 : Int), 499999⟩ ⟨(771203 : Int), 999999⟩ ⟨(-114323 : Int), 2499999⟩) ⟨(1 : Int), 999999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 true (1317197 / 2500000 : ℝ) (vec6 (-(10379 / 50000 : ℝ)) ((236153 / 1000000 : ℝ)) (-(3543 / 25000 : ℝ)) (-(131917 / 500000 : ℝ)) ((771203 / 1000000 : ℝ)) (-(114323 / 2500000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    by_cases hc_5_3711 : y6 ≤ (113 / 50 : ℝ)
    · exact hrun box_nliLp_7743522046_cos_elim_s0 tree_nliLp_7743522046_cos_elim_s0 (lpCert cert_nliLp_7743522046_cos_elim_s0) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_7743522046_cos_elim_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hc_5_3711⟩
    · exact hrun box_nliLp_7743522046_cos_elim_s1 tree_nliLp_7743522046_cos_elim_s1 (lpCert cert_nliLp_7743522046_cos_elim_s1) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_7743522046_cos_elim_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨le_of_not_ge hc_5_3711, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (3207 / 5000 : ℝ)) 1 true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_9185711902 : lpIneqStatement_007 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0116 : ℝ) = (29 / 2500 : ℝ) := (by norm_num); have hfl1 : (0.0606764 : ℝ) = (151691 / 2500000 : ℝ) := (by norm_num); have hfl2 : (0.142563 : ℝ) = (142563 / 1000000 : ℝ) := (by norm_num); have hfl3 : (0.258747 : ℝ) = (258747 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.392915 : ℝ) = (78583 / 200000 : ℝ) := (by norm_num); have hfl5 : (0.417088 : ℝ) = (6517 / 15625 : ℝ) := (by norm_num); have hfl6 : (0.637966 : ℝ) = (318983 / 500000 : ℝ) := (by norm_num); have hfl7 : (1.30119 : ℝ) = (130119 / 100000 : ℝ) := (by norm_num); have hfl8 : (2.1 : ℝ) = (21 / 10 : ℝ) := (by norm_num); have hfl9 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl10 : (2.36 : ℝ) = (59 / 25 : ℝ) := (by norm_num); have hfl11 : (2.45 : ℝ) = (49 / 20 : ℝ) := (by norm_num); have hfl12 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11, hfl12] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (109 / 50 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(13335791 : Int), 9999999⟩ : ℝ) = (13335791 / 10000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-78583 : Int), 199999⟩ ⟨(-142563 : Int), 999999⟩ ⟨(258747 : Int), 999999⟩ ⟨(-6517 : Int), 15624⟩ ⟨(151691 : Int), 2499999⟩ ⟨(318983 : Int), 499999⟩ i) : ℝ)) = vec6 (-(78583 / 200000 : ℝ)) (-(142563 / 1000000 : ℝ)) ((258747 / 1000000 : ℝ)) (-(6517 / 15625 : ℝ)) ((151691 / 2500000 : ℝ)) ((318983 / 500000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 2 true ⟨(13335791 : Int), 9999999⟩ (vec6 ⟨(-78583 : Int), 199999⟩ ⟨(-142563 : Int), 999999⟩ ⟨(258747 : Int), 999999⟩ ⟨(-6517 : Int), 15624⟩ ⟨(151691 : Int), 2499999⟩ ⟨(318983 : Int), 499999⟩) ⟨(1 : Int), 999999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 2 true (13335791 / 10000000 : ℝ) (vec6 (-(78583 / 200000 : ℝ)) (-(142563 / 1000000 : ℝ)) ((258747 / 1000000 : ℝ)) (-(6517 / 15625 : ℝ)) ((151691 / 2500000 : ℝ)) ((318983 / 500000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 2 true ⟨(13335791 : Int), 9999999⟩ (vec6 ⟨(-78583 : Int), 199999⟩ ⟨(-142563 : Int), 999999⟩ ⟨(258747 : Int), 999999⟩ ⟨(-6517 : Int), 15624⟩ ⟨(151691 : Int), 2499999⟩ ⟨(318983 : Int), 499999⟩) ⟨(1 : Int), 999999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 2 true (13335791 / 10000000 : ℝ) (vec6 (-(78583 / 200000 : ℝ)) (-(142563 / 1000000 : ℝ)) ((258747 / 1000000 : ℝ)) (-(6517 / 15625 : ℝ)) ((151691 / 2500000 : ℝ)) ((318983 / 500000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_9185711902_cos_elim tree_nliLp_9185711902_cos_elim (lpCert cert_nliLp_9185711902_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_9185711902_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (1349 / 2000 : ℝ)) 2 true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_4041673283 : lpIneqStatement_035 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.12047 : ℝ) = (12047 / 100000 : ℝ) := (by norm_num); have hfl1 : (0.14172 : ℝ) = (3543 / 25000 : ℝ) := (by norm_num); have hfl2 : (0.20758 : ℝ) = (10379 / 50000 : ℝ) := (by norm_num); have hfl3 : (0.236153 : ℝ) = (236153 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.263109 : ℝ) = (263109 / 1000000 : ℝ) := (by norm_num); have hfl5 : (0.737003 : ℝ) = (737003 / 1000000 : ℝ) := (by norm_num); have hfl6 : (1.1864 : ℝ) = (1483 / 1250 : ℝ) := (by norm_num); have hfl7 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl8 : (2.25 : ℝ) = (9 / 4 : ℝ) := (by norm_num); have hfl9 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (109 / 50 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ (9 / 4 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (9 / 4 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (9 / 4 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(929013 : Int), 1249999⟩ : ℝ) = (929013 / 1250000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-10379 : Int), 49999⟩ ⟨(236153 : Int), 999999⟩ ⟨(-3543 : Int), 24999⟩ ⟨(-263109 : Int), 999999⟩ ⟨(737003 : Int), 999999⟩ ⟨(-12047 : Int), 99999⟩ i) : ℝ)) = vec6 (-(10379 / 50000 : ℝ)) ((236153 / 1000000 : ℝ)) (-(3543 / 25000 : ℝ)) (-(263109 / 1000000 : ℝ)) ((737003 / 1000000 : ℝ)) (-(12047 / 100000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 1 true ⟨(929013 : Int), 1249999⟩ (vec6 ⟨(-10379 : Int), 49999⟩ ⟨(236153 : Int), 999999⟩ ⟨(-3543 : Int), 24999⟩ ⟨(-263109 : Int), 999999⟩ ⟨(737003 : Int), 999999⟩ ⟨(-12047 : Int), 99999⟩) ⟨(1 : Int), 999999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 1 true (929013 / 1250000 : ℝ) (vec6 (-(10379 / 50000 : ℝ)) ((236153 / 1000000 : ℝ)) (-(3543 / 25000 : ℝ)) (-(263109 / 1000000 : ℝ)) ((737003 / 1000000 : ℝ)) (-(12047 / 100000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 1 true ⟨(929013 : Int), 1249999⟩ (vec6 ⟨(-10379 : Int), 49999⟩ ⟨(236153 : Int), 999999⟩ ⟨(-3543 : Int), 24999⟩ ⟨(-263109 : Int), 999999⟩ ⟨(737003 : Int), 999999⟩ ⟨(-12047 : Int), 99999⟩) ⟨(1 : Int), 999999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 true (929013 / 1250000 : ℝ) (vec6 (-(10379 / 50000 : ℝ)) ((236153 / 1000000 : ℝ)) (-(3543 / 25000 : ℝ)) (-(263109 / 1000000 : ℝ)) ((737003 / 1000000 : ℝ)) (-(12047 / 100000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_4041673283_cos_elim tree_nliLp_4041673283_cos_elim (lpCert cert_nliLp_4041673283_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_4041673283_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (1441 / 2500 : ℝ)) 1 true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_3566713650 : lpIneqStatement_056 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) → ((1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 → dihY y1 y2 y3 y4 y5 y6 < -(86341702347929 / 100000000000000 : ℝ) + (y1 * (101 / 100 : ℝ) + y2 * -(71 / 250 : ℝ) + y3 * -(71 / 250 : ℝ) + y4 * (107 / 100 : ℝ) + y5 * -(71 / 250 : ℝ) + y6 * -(71 / 250 : ℝ)) by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.284 : ℝ) = (71 / 250 : ℝ) := (by norm_num); have hfl1 : (1.01 : ℝ) = (101 / 100 : ℝ) := (by norm_num); have hfl2 : (1.07 : ℝ) = (107 / 100 : ℝ) := (by norm_num); have hfl3 : (1.911 : ℝ) = (1911 / 1000 : ℝ) := (by norm_num); have hfl4 : (2.0 : ℝ) = (2 : ℝ) := (by norm_num); have hfl5 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl6 : (3.0 : ℝ) = (3 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (1414213562373 / 500000000000 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ) := ⟨le_trans lo5_le_sqrt8 hy4.1, hy4.2⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : dihY y1 y2 y3 y4 y5 y6 < -(86341702347929 / 100000000000000 : ℝ) + (y1 * (101 / 100 : ℝ) + y2 * -(71 / 250 : ℝ) + y3 * -(71 / 250 : ℝ) + y4 * (107 / 100 : ℝ) + y5 * -(71 / 250 : ℝ) + y6 * -(71 / 250 : ℝ)) := v4_min_dihY (P := fun a1 a2 a3 a4 a5 a6 => ((2 : ℝ) ≤ a1 ∧ a1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a2 ∧ a2 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a3 ∧ a3 ≤ (63 / 25 : ℝ)) → ((1414213562373 / 500000000000 : ℝ) ≤ a4 ∧ a4 ≤ (3 : ℝ)) → ((2 : ℝ) ≤ a5 ∧ a5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ a6 ∧ a6 ≤ (63 / 25 : ℝ)) → dihY a1 a2 a3 a4 a5 a6 < -(86341702347929 / 100000000000000 : ℝ) + (a1 * (101 / 100 : ℝ) + a2 * -(71 / 250 : ℝ) + a3 * -(71 / 250 : ℝ) + a4 * (107 / 100 : ℝ) + a5 * -(71 / 250 : ℝ) + a6 * -(71 / 250 : ℝ)))
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h3 h2 h4 h6 h5; rw [← dihY_sym_wing a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h h1 h2 h3 h4 h5 h6 => by have := h h1 h6 h5 h4 h3 h2; rw [← dihY_sym_fb a1 a2 a3 a4 a5 a6] at this; linarith)
      (fun a1 a2 a3 a4 a5 a6 h23 h25 h26 h1 h2 h3 h4 h5 h6 => hcore a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 h23 h25 h26)
      y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6
    have hs8l := lo5_le_sqrt8; have hs8h := sqrt8_le_hi; linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0 hsp1 hsp2
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(-86341702347929 : Int), 99999999999999⟩ : ℝ) = -(86341702347929 / 100000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(3 : Int), 9999999999⟩ : ℝ) = (3 / 10000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(101 : Int), 99⟩ ⟨(-71 : Int), 249⟩ ⟨(-71 : Int), 249⟩ ⟨(107 : Int), 99⟩ ⟨(-71 : Int), 249⟩ ⟨(-71 : Int), 249⟩ i) : ℝ)) = vec6 ((101 / 100 : ℝ)) (-(71 / 250 : ℝ)) (-(71 / 250 : ℝ)) ((107 / 100 : ℝ)) (-(71 / 250 : ℝ)) (-(71 / 250 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 0 true ⟨(-86341702347929 : Int), 99999999999999⟩ (vec6 ⟨(101 : Int), 99⟩ ⟨(-71 : Int), 249⟩ ⟨(-71 : Int), 249⟩ ⟨(107 : Int), 99⟩ ⟨(-71 : Int), 249⟩ ⟨(-71 : Int), 249⟩) ⟨(3 : Int), 9999999999⟩] none [(1, 2), (1, 4), (1, 5)] b t → (tBox b).mem x → 0 < cosElimTarget 0 true (-(86341702347929 / 100000000000000 : ℝ)) (vec6 ((101 / 100 : ℝ)) (-(71 / 250 : ℝ)) (-(71 / 250 : ℝ)) ((107 / 100 : ℝ)) (-(71 / 250 : ℝ)) (-(71 / 250 : ℝ))) (3 / 10000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 0 true ⟨(-86341702347929 : Int), 99999999999999⟩ (vec6 ⟨(101 : Int), 99⟩ ⟨(-71 : Int), 249⟩ ⟨(-71 : Int), 249⟩ ⟨(107 : Int), 99⟩ ⟨(-71 : Int), 249⟩ ⟨(-71 : Int), 249⟩) ⟨(3 : Int), 9999999999⟩ none b [(1, 2), (1, 4), (1, 5)] t hchk x hmem (fun p hp => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl; exact hsp0; exact hsp1; exact hsp2) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 true (-(86341702347929 / 100000000000000 : ℝ)) (vec6 ((101 / 100 : ℝ)) (-(71 / 250 : ℝ)) (-(71 / 250 : ℝ)) ((107 / 100 : ℝ)) (-(71 / 250 : ℝ)) (-(71 / 250 : ℝ))) (3 / 10000000000 : ℝ) x := by
    exact hrun box_nliLp_3566713650_cos_elim tree_nliLp_3566713650_cos_elim (lpCert cert_nliLp_3566713650_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_3566713650_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (1049 / 1000 : ℝ)) 0 true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_9641946727 : lpIneqStatement_020 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0071 : ℝ) = (71 / 10000 : ℝ) := (by norm_num); have hfl1 : (0.143669 : ℝ) = (143669 / 1000000 : ℝ) := (by norm_num); have hfl2 : (0.149308 : ℝ) = (37327 / 250000 : ℝ) := (by norm_num); have hfl3 : (0.264094 : ℝ) = (132047 / 500000 : ℝ) := (by norm_num); have hfl4 : (0.282792 : ℝ) = (35349 / 125000 : ℝ) := (by norm_num); have hfl5 : (0.312683 : ℝ) = (312683 / 1000000 : ℝ) := (by norm_num); have hfl6 : (0.581552 : ℝ) = (36347 / 62500 : ℝ) := (by norm_num); have hfl7 : (0.98362 : ℝ) = (49181 / 50000 : ℝ) := (by norm_num); have hfl8 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl9 : (2.3 : ℝ) = (23 / 10 : ℝ) := (by norm_num); have hfl10 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl11 : (2.65 : ℝ) = (53 / 20 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (109 / 50 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(55398779 : Int), 49999999⟩ : ℝ) = (55398779 / 50000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(3 : Int), 99999999999⟩ : ℝ) = (3 / 100000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-132047 : Int), 499999⟩ ⟨(37327 : Int), 249999⟩ ⟨(-312683 : Int), 999999⟩ ⟨(-35349 : Int), 124999⟩ ⟨(36347 : Int), 62499⟩ ⟨(143669 : Int), 999999⟩ i) : ℝ)) = vec6 (-(132047 / 500000 : ℝ)) ((37327 / 250000 : ℝ)) (-(312683 / 1000000 : ℝ)) (-(35349 / 125000 : ℝ)) ((36347 / 62500 : ℝ)) ((143669 / 1000000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 1 false ⟨(55398779 : Int), 49999999⟩ (vec6 ⟨(-132047 : Int), 499999⟩ ⟨(37327 : Int), 249999⟩ ⟨(-312683 : Int), 999999⟩ ⟨(-35349 : Int), 124999⟩ ⟨(36347 : Int), 62499⟩ ⟨(143669 : Int), 999999⟩) ⟨(3 : Int), 99999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 1 false (55398779 / 50000000 : ℝ) (vec6 (-(132047 / 500000 : ℝ)) ((37327 / 250000 : ℝ)) (-(312683 / 1000000 : ℝ)) (-(35349 / 125000 : ℝ)) ((36347 / 62500 : ℝ)) ((143669 / 1000000 : ℝ))) (3 / 100000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 1 false ⟨(55398779 : Int), 49999999⟩ (vec6 ⟨(-132047 : Int), 499999⟩ ⟨(37327 : Int), 249999⟩ ⟨(-312683 : Int), 999999⟩ ⟨(-35349 : Int), 124999⟩ ⟨(36347 : Int), 62499⟩ ⟨(143669 : Int), 999999⟩) ⟨(3 : Int), 99999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (55398779 / 50000000 : ℝ) (vec6 (-(132047 / 500000 : ℝ)) ((37327 / 250000 : ℝ)) (-(312683 / 1000000 : ℝ)) (-(35349 / 125000 : ℝ)) ((36347 / 62500 : ℝ)) ((143669 / 1000000 : ℝ))) (3 / 100000000000 : ℝ) x := by
    exact hrun box_nliLp_9641946727_cos_elim tree_nliLp_9641946727_cos_elim (lpCert cert_nliLp_9641946727_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_9641946727_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (4387 / 5000 : ℝ)) 1 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_1284543870 : lpIneqStatement_036 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.163775 : ℝ) = (6551 / 40000 : ℝ) := (by norm_num); have hfl1 : (0.214849 : ℝ) = (214849 / 1000000 : ℝ) := (by norm_num); have hfl2 : (0.267157 : ℝ) = (267157 / 1000000 : ℝ) := (by norm_num); have hfl3 : (0.293508 : ℝ) = (73377 / 250000 : ℝ) := (by norm_num); have hfl4 : (0.372262 : ℝ) = (186131 / 500000 : ℝ) := (by norm_num); have hfl5 : (0.656172 : ℝ) = (164043 / 250000 : ℝ) := (by norm_num); have hfl6 : (1.185 : ℝ) = (237 / 200 : ℝ) := (by norm_num); have hfl7 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl8 : (2.25 : ℝ) = (9 / 4 : ℝ) := (by norm_num); have hfl9 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (109 / 50 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ (9 / 4 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (9 / 4 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (9 / 4 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(42584229 : Int), 24999999⟩ : ℝ) = (42584229 / 25000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 499999999999⟩ : ℝ) = (1 / 500000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-186131 : Int), 499999⟩ ⟨(214849 : Int), 999999⟩ ⟨(-6551 : Int), 39999⟩ ⟨(-73377 : Int), 249999⟩ ⟨(164043 : Int), 249999⟩ ⟨(-267157 : Int), 999999⟩ i) : ℝ)) = vec6 (-(186131 / 500000 : ℝ)) ((214849 / 1000000 : ℝ)) (-(6551 / 40000 : ℝ)) (-(73377 / 250000 : ℝ)) ((164043 / 250000 : ℝ)) (-(267157 / 1000000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 1 false ⟨(42584229 : Int), 24999999⟩ (vec6 ⟨(-186131 : Int), 499999⟩ ⟨(214849 : Int), 999999⟩ ⟨(-6551 : Int), 39999⟩ ⟨(-73377 : Int), 249999⟩ ⟨(164043 : Int), 249999⟩ ⟨(-267157 : Int), 999999⟩) ⟨(1 : Int), 499999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 1 false (42584229 / 25000000 : ℝ) (vec6 (-(186131 / 500000 : ℝ)) ((214849 / 1000000 : ℝ)) (-(6551 / 40000 : ℝ)) (-(73377 / 250000 : ℝ)) ((164043 / 250000 : ℝ)) (-(267157 / 1000000 : ℝ))) (1 / 500000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 1 false ⟨(42584229 : Int), 24999999⟩ (vec6 ⟨(-186131 : Int), 499999⟩ ⟨(214849 : Int), 999999⟩ ⟨(-6551 : Int), 39999⟩ ⟨(-73377 : Int), 249999⟩ ⟨(164043 : Int), 249999⟩ ⟨(-267157 : Int), 999999⟩) ⟨(1 : Int), 499999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (42584229 / 25000000 : ℝ) (vec6 (-(186131 / 500000 : ℝ)) ((214849 / 1000000 : ℝ)) (-(6551 / 40000 : ℝ)) (-(73377 / 250000 : ℝ)) ((164043 / 250000 : ℝ)) (-(267157 / 1000000 : ℝ))) (1 / 500000000000 : ℝ) x := by
    exact hrun box_nliLp_1284543870_cos_elim tree_nliLp_1284543870_cos_elim (lpCert cert_nliLp_1284543870_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_1284543870_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (6821 / 10000 : ℝ)) 1 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_3137600529 : lpIneqStatement_005 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0042 : ℝ) = (21 / 5000 : ℝ) := (by norm_num); have hfl1 : (0.0187672 : ℝ) = (23459 / 1250000 : ℝ) := (by norm_num); have hfl2 : (0.136514 : ℝ) = (68257 / 500000 : ℝ) := (by norm_num); have hfl3 : (0.209239 : ℝ) = (209239 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.493373 : ℝ) = (493373 / 1000000 : ℝ) := (by norm_num); have hfl5 : (0.537385 : ℝ) = (107477 / 200000 : ℝ) := (by norm_num); have hfl6 : (0.701906 : ℝ) = (350953 / 500000 : ℝ) := (by norm_num); have hfl7 : (0.868174 : ℝ) = (434087 / 500000 : ℝ) := (by norm_num); have hfl8 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl9 : (2.2 : ℝ) = (11 / 5 : ℝ) := (by norm_num); have hfl10 : (2.25 : ℝ) = (9 / 4 : ℝ) := (by norm_num); have hfl11 : (2.52 : ℝ) = (63 / 25 : ℝ) := (by norm_num); have hfl12 : (2.65 : ℝ) = (53 / 20 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11, hfl12] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (109 / 50 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ) := hy3; have hb4 : (63 / 25 : ℝ) ≤ y4 ∧ y4 ≤ (2828427124747 / 1000000000000 : ℝ) := ⟨hy4.1, le_trans hy4.2 sqrt8_le_hi⟩; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(281775613 : Int), 99999999⟩ : ℝ) = (281775613 / 100000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(17 : Int), 49999999999⟩ : ℝ) = (17 / 50000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-350953 : Int), 499999⟩ ⟨(68257 : Int), 499999⟩ ⟨(-209239 : Int), 999999⟩ ⟨(-493373 : Int), 999999⟩ ⟨(107477 : Int), 199999⟩ ⟨(23459 : Int), 1249999⟩ i) : ℝ)) = vec6 (-(350953 / 500000 : ℝ)) ((68257 / 500000 : ℝ)) (-(209239 / 1000000 : ℝ)) (-(493373 / 1000000 : ℝ)) ((107477 / 200000 : ℝ)) ((23459 / 1250000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 1 false ⟨(281775613 : Int), 99999999⟩ (vec6 ⟨(-350953 : Int), 499999⟩ ⟨(68257 : Int), 499999⟩ ⟨(-209239 : Int), 999999⟩ ⟨(-493373 : Int), 999999⟩ ⟨(107477 : Int), 199999⟩ ⟨(23459 : Int), 1249999⟩) ⟨(17 : Int), 49999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 1 false (281775613 / 100000000 : ℝ) (vec6 (-(350953 / 500000 : ℝ)) ((68257 / 500000 : ℝ)) (-(209239 / 1000000 : ℝ)) (-(493373 / 1000000 : ℝ)) ((107477 / 200000 : ℝ)) ((23459 / 1250000 : ℝ))) (17 / 50000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 1 false ⟨(281775613 : Int), 99999999⟩ (vec6 ⟨(-350953 : Int), 499999⟩ ⟨(68257 : Int), 499999⟩ ⟨(-209239 : Int), 999999⟩ ⟨(-493373 : Int), 999999⟩ ⟨(107477 : Int), 199999⟩ ⟨(23459 : Int), 1249999⟩) ⟨(17 : Int), 49999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (281775613 / 100000000 : ℝ) (vec6 (-(350953 / 500000 : ℝ)) ((68257 / 500000 : ℝ)) (-(209239 / 1000000 : ℝ)) (-(493373 / 1000000 : ℝ)) ((107477 / 200000 : ℝ)) ((23459 / 1250000 : ℝ))) (17 / 50000000000 : ℝ) x := by
    exact hrun box_nliLp_3137600529_cos_elim tree_nliLp_3137600529_cos_elim (lpCert cert_nliLp_3137600529_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_3137600529_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (10593 / 10000 : ℝ)) 1 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_6836427086 : lpIneqStatement_042 := by
  suffices hcore : ∀ y1 y2 y3 y4 y5 y6 : ℝ, ((109 / 50 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ)) → ((2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) → ((2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) → y2 ≤ y3 → dihY y1 y2 y3 y4 y5 y6 < (10603547 / 50000000 : ℝ) + (y1 * (356217 / 1000000 : ℝ) + y2 * -(114733 / 500000 : ℝ) + y3 * -(114733 / 500000 : ℝ) + y4 * (949067 / 1000000 : ℝ) + y5 * -(86363 / 500000 : ℝ) + y6 * -(86363 / 500000 : ℝ)) by
    intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
    have hfl0 : (0.172726 : ℝ) = (86363 / 500000 : ℝ) := (by norm_num); have hfl1 : (0.229466 : ℝ) = (114733 / 500000 : ℝ) := (by norm_num); have hfl2 : (0.356217 : ℝ) = (356217 / 1000000 : ℝ) := (by norm_num); have hfl3 : (0.949067 : ℝ) = (949067 / 1000000 : ℝ) := (by norm_num); have hfl4 : (1.27799 : ℝ) = (127799 / 100000 : ℝ) := (by norm_num); have hfl5 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl6 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
    simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
    have hb1 : (109 / 50 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
    have hcmp : dihY y1 y2 y3 y4 y5 y6 < (10603547 / 50000000 : ℝ) + (y1 * (356217 / 1000000 : ℝ) + y2 * -(114733 / 500000 : ℝ) + y3 * -(114733 / 500000 : ℝ) + y4 * (949067 / 1000000 : ℝ) + y5 * -(86363 / 500000 : ℝ) + y6 * -(86363 / 500000 : ℝ)) := by
      by_cases h23 : y2 ≤ y3
      · exact hcore y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 h23
      · have h := hcore y1 y3 y2 y4 y6 y5 hb1 hb3 hb2 hb4 hb6 hb5 (le_of_not_ge h23); rw [← dihY_sym_wing y1 y2 y3 y4 y5 y6] at h; linarith
    linarith
  intro y1 y2 y3 y4 y5 y6 hb1 hb2 hb3 hb4 hb5 hb6 hsp0
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(10603547 : Int), 49999999⟩ : ℝ) = (10603547 / 50000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(356217 : Int), 999999⟩ ⟨(-114733 : Int), 499999⟩ ⟨(-114733 : Int), 499999⟩ ⟨(949067 : Int), 999999⟩ ⟨(-86363 : Int), 499999⟩ ⟨(-86363 : Int), 499999⟩ i) : ℝ)) = vec6 ((356217 / 1000000 : ℝ)) (-(114733 / 500000 : ℝ)) (-(114733 / 500000 : ℝ)) ((949067 / 1000000 : ℝ)) (-(86363 / 500000 : ℝ)) (-(86363 / 500000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 0 true ⟨(10603547 : Int), 49999999⟩ (vec6 ⟨(356217 : Int), 999999⟩ ⟨(-114733 : Int), 499999⟩ ⟨(-114733 : Int), 499999⟩ ⟨(949067 : Int), 999999⟩ ⟨(-86363 : Int), 499999⟩ ⟨(-86363 : Int), 499999⟩) ⟨(1 : Int), 999999999999⟩] none [(1, 2)] b t → (tBox b).mem x → 0 < cosElimTarget 0 true (10603547 / 50000000 : ℝ) (vec6 ((356217 / 1000000 : ℝ)) (-(114733 / 500000 : ℝ)) (-(114733 / 500000 : ℝ)) ((949067 / 1000000 : ℝ)) (-(86363 / 500000 : ℝ)) (-(86363 / 500000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 0 true ⟨(10603547 : Int), 49999999⟩ (vec6 ⟨(356217 : Int), 999999⟩ ⟨(-114733 : Int), 499999⟩ ⟨(-114733 : Int), 499999⟩ ⟨(949067 : Int), 999999⟩ ⟨(-86363 : Int), 499999⟩ ⟨(-86363 : Int), 499999⟩) ⟨(1 : Int), 999999999999⟩ none b [(1, 2)] t hchk x hmem (fun p hp => by simp at hp; subst hp; exact hsp0) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 true (10603547 / 50000000 : ℝ) (vec6 ((356217 / 1000000 : ℝ)) (-(114733 / 500000 : ℝ)) (-(114733 / 500000 : ℝ)) ((949067 / 1000000 : ℝ)) (-(86363 / 500000 : ℝ)) (-(86363 / 500000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_6836427086_cos_elim tree_nliLp_6836427086_cos_elim (lpCert cert_nliLp_6836427086_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_6836427086_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (5551 / 10000 : ℝ)) 0 true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_3872614111 : lpIneqStatement_034 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.190917 : ℝ) = (190917 / 1000000 : ℝ) := (by norm_num); have hfl1 : (0.219132 : ℝ) = (54783 / 250000 : ℝ) := (by norm_num); have hfl2 : (0.287065 : ℝ) = (57413 / 200000 : ℝ) := (by norm_num); have hfl3 : (0.298691 : ℝ) = (298691 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.362519 : ℝ) = (362519 / 1000000 : ℝ) := (by norm_num); have hfl5 : (0.920785 : ℝ) = (184157 / 200000 : ℝ) := (by norm_num); have hfl6 : (1.542 : ℝ) = (771 / 500 : ℝ) := (by norm_num); have hfl7 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl8 : (2.25 : ℝ) = (9 / 4 : ℝ) := (by norm_num); have hfl9 : (2.36 : ℝ) = (59 / 25 : ℝ) := (by norm_num); have hfl10 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (109 / 50 : ℝ) ≤ y1 ∧ y1 ≤ (59 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (9 / 4 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(60629891 : Int), 99999999⟩ : ℝ) = (60629891 / 100000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(362519 : Int), 999999⟩ ⟨(-298691 : Int), 999999⟩ ⟨(-57413 : Int), 199999⟩ ⟨(184157 : Int), 199999⟩ ⟨(-190917 : Int), 999999⟩ ⟨(-54783 : Int), 249999⟩ i) : ℝ)) = vec6 ((362519 / 1000000 : ℝ)) (-(298691 / 1000000 : ℝ)) (-(57413 / 200000 : ℝ)) ((184157 / 200000 : ℝ)) (-(190917 / 1000000 : ℝ)) (-(54783 / 250000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 0 true ⟨(60629891 : Int), 99999999⟩ (vec6 ⟨(362519 : Int), 999999⟩ ⟨(-298691 : Int), 999999⟩ ⟨(-57413 : Int), 199999⟩ ⟨(184157 : Int), 199999⟩ ⟨(-190917 : Int), 999999⟩ ⟨(-54783 : Int), 249999⟩) ⟨(1 : Int), 999999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 0 true (60629891 / 100000000 : ℝ) (vec6 ((362519 / 1000000 : ℝ)) (-(298691 / 1000000 : ℝ)) (-(57413 / 200000 : ℝ)) ((184157 / 200000 : ℝ)) (-(190917 / 1000000 : ℝ)) (-(54783 / 250000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 0 true ⟨(60629891 : Int), 99999999⟩ (vec6 ⟨(362519 : Int), 999999⟩ ⟨(-298691 : Int), 999999⟩ ⟨(-57413 : Int), 199999⟩ ⟨(184157 : Int), 199999⟩ ⟨(-190917 : Int), 999999⟩ ⟨(-54783 : Int), 249999⟩) ⟨(1 : Int), 999999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 0 true (60629891 / 100000000 : ℝ) (vec6 ((362519 / 1000000 : ℝ)) (-(298691 / 1000000 : ℝ)) (-(57413 / 200000 : ℝ)) ((184157 / 200000 : ℝ)) (-(190917 / 1000000 : ℝ)) (-(54783 / 250000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_3872614111_cos_elim tree_nliLp_3872614111_cos_elim (lpCert cert_nliLp_3872614111_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_3872614111_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (258 / 625 : ℝ)) 0 true ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_1894886027 : lpIneqStatement_027 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0294227 : ℝ) = (294227 / 10000000 : ℝ) := (by norm_num); have hfl1 : (0.156385 : ℝ) = (31277 / 200000 : ℝ) := (by norm_num); have hfl2 : (0.207551 : ℝ) = (207551 / 1000000 : ℝ) := (by norm_num); have hfl3 : (0.401543 : ℝ) = (401543 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.494954 : ℝ) = (247477 / 500000 : ℝ) := (by norm_num); have hfl5 : (0.605453 : ℝ) = (605453 / 1000000 : ℝ) := (by norm_num); have hfl6 : (1.0494 : ℝ) = (5247 / 5000 : ℝ) := (by norm_num); have hfl7 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl8 : (2.25 : ℝ) = (9 / 4 : ℝ) := (by norm_num); have hfl9 : (2.36 : ℝ) = (59 / 25 : ℝ) := (by norm_num); have hfl10 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (59 / 25 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (9 / 4 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(92814769 : Int), 49999999⟩ : ℝ) = (92814769 / 50000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 99999999999⟩ : ℝ) = (1 / 100000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-401543 : Int), 999999⟩ ⟨(207551 : Int), 999999⟩ ⟨(-294227 : Int), 9999999⟩ ⟨(-247477 : Int), 499999⟩ ⟨(605453 : Int), 999999⟩ ⟨(-31277 : Int), 199999⟩ i) : ℝ)) = vec6 (-(401543 / 1000000 : ℝ)) ((207551 / 1000000 : ℝ)) (-(294227 / 10000000 : ℝ)) (-(247477 / 500000 : ℝ)) ((605453 / 1000000 : ℝ)) (-(31277 / 200000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 1 false ⟨(92814769 : Int), 49999999⟩ (vec6 ⟨(-401543 : Int), 999999⟩ ⟨(207551 : Int), 999999⟩ ⟨(-294227 : Int), 9999999⟩ ⟨(-247477 : Int), 499999⟩ ⟨(605453 : Int), 999999⟩ ⟨(-31277 : Int), 199999⟩) ⟨(1 : Int), 99999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 1 false (92814769 / 50000000 : ℝ) (vec6 (-(401543 / 1000000 : ℝ)) ((207551 / 1000000 : ℝ)) (-(294227 / 10000000 : ℝ)) (-(247477 / 500000 : ℝ)) ((605453 / 1000000 : ℝ)) (-(31277 / 200000 : ℝ))) (1 / 100000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 1 false ⟨(92814769 : Int), 49999999⟩ (vec6 ⟨(-401543 : Int), 999999⟩ ⟨(207551 : Int), 999999⟩ ⟨(-294227 : Int), 9999999⟩ ⟨(-247477 : Int), 499999⟩ ⟨(605453 : Int), 999999⟩ ⟨(-31277 : Int), 199999⟩) ⟨(1 : Int), 99999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (92814769 / 50000000 : ℝ) (vec6 (-(401543 / 1000000 : ℝ)) ((207551 / 1000000 : ℝ)) (-(294227 / 10000000 : ℝ)) (-(247477 / 500000 : ℝ)) ((605453 / 1000000 : ℝ)) (-(31277 / 200000 : ℝ))) (1 / 100000000000 : ℝ) x := by
    exact hrun box_nliLp_1894886027_cos_elim tree_nliLp_1894886027_cos_elim (lpCert cert_nliLp_1894886027_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_1894886027_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (8059 / 10000 : ℝ)) 1 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_7316455966 : lpIneqStatement_016 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0050 : ℝ) = (1 / 200 : ℝ) := (by norm_num); have hfl1 : (0.0116869 : ℝ) = (116869 / 10000000 : ℝ) := (by norm_num); have hfl2 : (0.0187672 : ℝ) = (23459 / 1250000 : ℝ) := (by norm_num); have hfl3 : (0.121497 : ℝ) = (121497 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.256494 : ℝ) = (128247 / 500000 : ℝ) := (by norm_num); have hfl5 : (0.598233 : ℝ) = (598233 / 1000000 : ℝ) := (by norm_num); have hfl6 : (1.02005 : ℝ) = (20401 / 20000 : ℝ) := (by norm_num); have hfl7 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl8 : (2.25 : ℝ) = (9 / 4 : ℝ) := (by norm_num); have hfl9 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (109 / 50 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (9 / 4 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(158739927 : Int), 249999999⟩ : ℝ) = (158739927 / 250000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = (1 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-128247 : Int), 499999⟩ ⟨(121497 : Int), 999999⟩ ⟨(-128247 : Int), 499999⟩ ⟨(-116869 : Int), 9999999⟩ ⟨(598233 : Int), 999999⟩ ⟨(23459 : Int), 1249999⟩ i) : ℝ)) = vec6 (-(128247 / 500000 : ℝ)) ((121497 / 1000000 : ℝ)) (-(128247 / 500000 : ℝ)) (-(116869 / 10000000 : ℝ)) ((598233 / 1000000 : ℝ)) ((23459 / 1250000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 1 false ⟨(158739927 : Int), 249999999⟩ (vec6 ⟨(-128247 : Int), 499999⟩ ⟨(121497 : Int), 999999⟩ ⟨(-128247 : Int), 499999⟩ ⟨(-116869 : Int), 9999999⟩ ⟨(598233 : Int), 999999⟩ ⟨(23459 : Int), 1249999⟩) ⟨(1 : Int), 999999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 1 false (158739927 / 250000000 : ℝ) (vec6 (-(128247 / 500000 : ℝ)) ((121497 / 1000000 : ℝ)) (-(128247 / 500000 : ℝ)) (-(116869 / 10000000 : ℝ)) ((598233 / 1000000 : ℝ)) ((23459 / 1250000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 1 false ⟨(158739927 : Int), 249999999⟩ (vec6 ⟨(-128247 : Int), 499999⟩ ⟨(121497 : Int), 999999⟩ ⟨(-128247 : Int), 499999⟩ ⟨(-116869 : Int), 9999999⟩ ⟨(598233 : Int), 999999⟩ ⟨(23459 : Int), 1249999⟩) ⟨(1 : Int), 999999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (158739927 / 250000000 : ℝ) (vec6 (-(128247 / 500000 : ℝ)) ((121497 / 1000000 : ℝ)) (-(128247 / 500000 : ℝ)) (-(116869 / 10000000 : ℝ)) ((598233 / 1000000 : ℝ)) ((23459 / 1250000 : ℝ))) (1 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_7316455966_cos_elim tree_nliLp_7316455966_cos_elim (lpCert cert_nliLp_7316455966_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_7316455966_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (6067 / 10000 : ℝ)) 1 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

theorem lpW3_6284721194 : lpIneqStatement_006 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (0.0011 : ℝ) = (11 / 10000 : ℝ) := (by norm_num); have hfl1 : (0.0384445 : ℝ) = (76889 / 2000000 : ℝ) := (by norm_num); have hfl2 : (0.0549376 : ℝ) = (4292 / 78125 : ℝ) := (by norm_num); have hfl3 : (0.118819 : ℝ) = (118819 / 1000000 : ℝ) := (by norm_num); have hfl4 : (0.145114 : ℝ) = (72557 / 500000 : ℝ) := (by norm_num); have hfl5 : (0.250506 : ℝ) = (125253 / 500000 : ℝ) := (by norm_num); have hfl6 : (0.5275 : ℝ) = (211 / 400 : ℝ) := (by norm_num); have hfl7 : (0.957661 : ℝ) = (957661 / 1000000 : ℝ) := (by norm_num); have hfl8 : (2.1 : ℝ) = (21 / 10 : ℝ) := (by norm_num); have hfl9 : (2.18 : ℝ) = (109 / 50 : ℝ) := (by norm_num); have hfl10 : (2.36 : ℝ) = (59 / 25 : ℝ) := (by norm_num); have hfl11 : (2.45 : ℝ) = (49 / 20 : ℝ) := (by norm_num); have hfl12 : (2.52 : ℝ) = (63 / 25 : ℝ) := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11, hfl12] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hb1 : (109 / 50 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ) := hy1; have hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (109 / 50 : ℝ) := hy2; have hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (109 / 50 : ℝ) := hy3; have hb4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ (63 / 25 : ℝ) := hy4; have hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ) := hy5; have hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ) := hy6
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hLc_c : (qrToQ ⟨(21293439 : Int), 199999999⟩ : ℝ) = (21293439 / 200000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hRm_c : (qrToQ ⟨(3 : Int), 999999999999⟩ : ℝ) = (3 / 1000000000000 : ℝ) := by simp only [qrToQ_def]; norm_num
  have hLy_c : (fun i : Fin 6 => (qrToQ (vec6 ⟨(-125253 : Int), 499999⟩ ⟨(72557 : Int), 499999⟩ ⟨(-4292 : Int), 78124⟩ ⟨(-76889 : Int), 1999999⟩ ⟨(211 : Int), 399⟩ ⟨(118819 : Int), 999999⟩ i) : ℝ)) = vec6 (-(125253 / 500000 : ℝ)) ((72557 / 500000 : ℝ)) (-(4292 / 78125 : ℝ)) (-(76889 / 2000000 : ℝ)) ((211 / 400 : ℝ)) ((118819 / 1000000 : ℝ)) := by funext i; fin_cases i <;> (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), CheckLpTreeOK [mkCosElimAdapter 1 false ⟨(21293439 : Int), 199999999⟩ (vec6 ⟨(-125253 : Int), 499999⟩ ⟨(72557 : Int), 499999⟩ ⟨(-4292 : Int), 78124⟩ ⟨(-76889 : Int), 1999999⟩ ⟨(211 : Int), 399⟩ ⟨(118819 : Int), 999999⟩) ⟨(3 : Int), 999999999999⟩] none [] b t → (tBox b).mem x → 0 < cosElimTarget 1 false (21293439 / 200000000 : ℝ) (vec6 (-(125253 / 500000 : ℝ)) ((72557 / 500000 : ℝ)) (-(4292 / 78125 : ℝ)) (-(76889 / 2000000 : ℝ)) ((211 / 400 : ℝ)) ((118819 / 1000000 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    intro b t hchk hmem; have hp := cosElim_pos_of_treeOK 1 false ⟨(21293439 : Int), 199999999⟩ (vec6 ⟨(-125253 : Int), 499999⟩ ⟨(72557 : Int), 499999⟩ ⟨(-4292 : Int), 78124⟩ ⟨(-76889 : Int), 1999999⟩ ⟨(211 : Int), 399⟩ ⟨(118819 : Int), 999999⟩) ⟨(3 : Int), 999999999999⟩ none b [] t hchk x hmem (fun _ h => by cases h) trivial; rwa [hLc_c, hLy_c, hRm_c] at hp
  have hpos : 0 < cosElimTarget 1 false (21293439 / 200000000 : ℝ) (vec6 (-(125253 / 500000 : ℝ)) ((72557 / 500000 : ℝ)) (-(4292 / 78125 : ℝ)) (-(76889 / 2000000 : ℝ)) ((211 / 400 : ℝ)) ((118819 / 1000000 : ℝ))) (3 / 1000000000000 : ℝ) x := by
    exact hrun box_nliLp_6284721194_cos_elim tree_nliLp_6284721194_cos_elim (lpCert cert_nliLp_6284721194_cos_elim) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_6284721194_cos_elim, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  have hres := dihSlot_of_cosElim_box (M_up := (3647 / 5000 : ℝ)) 1 false ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by dsimp [vec6]; linarith) (by norm_num) hpos
  simp only [Bool.false_eq_true, ↓reduceIte, vec6, Fin.val_zero, Fin.val_one, Fin.val_two] at hres; linarith

end Kepler.Nli.LpCompact.W3
