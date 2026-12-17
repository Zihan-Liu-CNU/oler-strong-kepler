/-
  Kepler.Text.Local.PentHexDirect.PentContracts

  Complete, Zero-`sorry` Proofs of ALL THREE 5-gon `JEJTVGB` Contracts:
  1. `JEJTVGB_std5_concl_proved`      (`V.ncard = 5`, `dTame 5 = 0.4819`)
  2. `JEJTVGB_pent_diag_concl_proved` (`V.ncard = 5`, non-edges `≥ √8`, `0.616 ≤ tauFun`)
  3. `JEJTVGB_pent_pro_concl_proved`  (`V.ncard = 5`, one prolonged edge `∈ [2*h0, √8]`, `0.616 ≤ tauFun`)

  Also exports `poly5Pro_ext_ge_0616` (`v ∈ Poly5Pro → 2.52 ≤ dist (v 0) (v 1) → 0.616 ≤ tau5 v`),
  which is reused verbatim by `HexContract.lean` for the `std6` short-diagonal drop!

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`,
  zero direct imports of `LocalAuto2..38`, `LocalConcl`, `ScsV39`.
-/
module

public import Kepler.Text.Local.PentHexDirect.Analytic1A
public import Kepler.Text.Local.PentHexDirect.Analytic1B
public import Kepler.Text.Local.PentHexDirect.Analytic5T1
public import Kepler.Text.Local.PentHexDirect.VarPoly5
public import Kepler.Text.Local.PentHexDirect.TaumMono5

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Geom (V3)
open Kepler.Text

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000

/-! ## 1. Shared Triangle / Lagrange Helpers -/

lemma lagrangeQ_eq_lagrangeF56 (a b c : V3) :
    (1 / 2 : ℝ) * tauTri a b c +
    (11 / 80 : ℝ) * (dihTri a b c - dihTri b c a - dihTri c a b) +
    (-(2 / 25) : ℝ) * (2 * ‖a‖ - ‖b‖ - ‖c‖) =
    lagrangeF56 ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b) := by
  unfold lagrangeF56 lagrangeFGen5 tauTri dihTri
  rw [dist_comm c a, dist_comm c b, dist_comm b a]
  ring

private lemma tauTri_cyc (a b c : V3) : tauTri a b c = tauTri b c a := by
  rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum]; ring

private lemma tauTri_swap23 (a b c : V3) : tauTri a b c = tauTri a c b := by
  rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum, dihTri_sym a b c, dihTri_sym b c a, dihTri_sym c a b]; ring

private lemma f5_11 (k : Fin 5) : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
private lemma f5_21 (k : Fin 5) : k + 2 + 1 = k + 3 := by fin_cases k <;> decide
private lemma f5_22 (k : Fin 5) : k + 2 + 2 = k + 4 := by fin_cases k <;> decide
private lemma f5_23 (k : Fin 5) : k + 2 + 3 = k := by fin_cases k <;> decide
private lemma f5_24 (k : Fin 5) : k + 2 + 4 = k + 1 := by fin_cases k <;> decide
private lemma f5_31 (k : Fin 5) : k + 3 + 1 = k + 4 := by fin_cases k <;> decide
private lemma f5_32 (k : Fin 5) : k + 3 + 2 = k := by fin_cases k <;> decide
private lemma f5_41 (k : Fin 5) : k + 4 + 1 = k := by fin_cases k <;> decide

private lemma poly5G_norm_bound {e0_hi d_min : ℝ} {v : Fin 5 → V3}
    (hv : v ∈ Poly5G e0_hi d_min) (k : Fin 5) : 2 ≤ ‖v k‖ ∧ ‖v k‖ ≤ 63 / 25 :=
  ⟨(hv.1 k).1, by linarith [(hv.1 k).2]⟩

private lemma poly5_edge_bound {d_min : ℝ} {v : Fin 5 → V3}
    (hv : v ∈ Poly5 d_min) (k : Fin 5) : 2 ≤ dist (v k) (v (k + 1)) ∧ dist (v k) (v (k + 1)) ≤ 63 / 25 := by
  have h := hv.2.1 k; rw [edgeHi5_252] at h; exact ⟨h.1, by linarith [h.2]⟩

/-! ## 2. Contract 1: `std5` (`0.4819 ≤ tau5 v`) -/

private lemma poly5_std5_of_diag_le_301 {v : Fin 5 → V3} (hv : v ∈ Poly5 2.52)
    (i : Fin 5) (hdi : dist (v i) (v (i + 2)) ≤ 3.01) :
    (4819 / 10000 : ℝ) ≤ tau5 v := by
  have hn := poly5G_norm_bound hv
  have he := poly5_edge_bound hv
  have hd_lo : ∀ k : Fin 5, 63 / 25 ≤ dist (v k) (v (k + 2)) := fun k => by linarith [hv.2.2.1 k]
  have hd_i : 63 / 25 ≤ dist (v i) (v (i + 2)) ∧ dist (v i) (v (i + 2)) ≤ 301 / 100 := ⟨hd_lo i, by linarith⟩
  have he01 := he i
  have he12 : 2 ≤ dist (v (i + 1)) (v (i + 2)) ∧ dist (v (i + 1)) (v (i + 2)) ≤ 63 / 25 := by
    have := he (i + 1); rwa [f5_11] at this
  have he23 : 2 ≤ dist (v (i + 2)) (v (i + 3)) ∧ dist (v (i + 2)) (v (i + 3)) ≤ 63 / 25 := by
    have := he (i + 2); rwa [f5_21] at this
  have he34 : 2 ≤ dist (v (i + 3)) (v (i + 4)) ∧ dist (v (i + 3)) (v (i + 4)) ≤ 63 / 25 := by
    have := he (i + 3); rwa [f5_31] at this
  have he40 : 2 ≤ dist (v (i + 4)) (v i) ∧ dist (v (i + 4)) (v i) ≤ 63 / 25 := by
    have := he (i + 4); rwa [f5_41] at this
  -- Ear `(i+1, i, i+2)` ≥ `0.1030`
  have hEar1 : (103 / 1000 : ℝ) ≤ tauTri (v (i + 1)) (v i) (v (i + 2)) := by
    unfold tauTri
    exact ph_1AEar_ge (hn (i + 1)) (hn i) (hn (i + 2)) hd_i he12 (by rw [dist_comm]; exact he01)
  by_cases hd03 : dist (v i) (v (i + 3)) ≤ 3.01
  · -- Case 1A at `j = i`
    have hd03' : 63 / 25 ≤ dist (v i) (v (i + 3)) ∧ dist (v i) (v (i + 3)) ≤ 301 / 100 := by
      have := hd_lo (i + 3); rw [f5_32, dist_comm] at this; exact ⟨this, by linarith⟩
    have hEar2 : (103 / 1000 : ℝ) ≤ tauTri (v (i + 4)) (v i) (v (i + 3)) := by
      unfold tauTri
      exact ph_1AEar_ge (hn (i + 4)) (hn i) (hn (i + 3)) hd03' (by rw [dist_comm]; exact he34) he40
    have hMid : (2759 / 10000 : ℝ) ≤ tauTri (v i) (v (i + 2)) (v (i + 3)) := by
      unfold tauTri
      exact ph_1AMid_ge (hn i) (hn (i + 2)) (hn (i + 3)) he23 hd03' hd_i
    rw [poly5_fan_split (by norm_num) hv i]; linarith
  · push Not at hd03
    by_cases hd24 : dist (v (i + 2)) (v (i + 4)) ≤ 3.01
    · -- Case 1A at `j = i + 2`
      have hd24' : 63 / 25 ≤ dist (v (i + 2)) (v (i + 4)) ∧ dist (v (i + 2)) (v (i + 4)) ≤ 301 / 100 :=
        ⟨by have := hd_lo (i + 2); rwa [f5_22] at this, by linarith⟩
      have hfan := poly5_fan_split (by norm_num) hv (i + 2)
      rw [f5_21, f5_22, f5_23, f5_24] at hfan
      have hE2 : (103 / 1000 : ℝ) ≤ tauTri (v (i + 3)) (v (i + 2)) (v (i + 4)) := by
        unfold tauTri
        exact ph_1AEar_ge (hn (i + 3)) (hn (i + 2)) (hn (i + 4)) hd24' he34 (by rw [dist_comm]; exact he23)
      have hMid : (2759 / 10000 : ℝ) ≤ tauTri (v (i + 2)) (v (i + 4)) (v i) := by
        unfold tauTri
        exact ph_1AMid_ge (hn (i + 2)) (hn (i + 4)) (hn i) he40 (by rw [dist_comm]; exact hd_i) hd24'
      have hE1' : tauTri (v (i + 1)) (v (i + 2)) (v i) = tauTri (v (i + 1)) (v i) (v (i + 2)) := tauTri_swap23 _ _ _
      linarith
    · push Not at hd24
      -- Case 1B: 4-triangle Lagrange split
      have hlag := poly5_ear_quad_lagrange (by norm_num) hv i (11 / 80) (-(2 / 25))
      dsimp only at hlag
      rw [lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56] at hlag
      have hQ1 : (105 / 1000 : ℝ) ≤ lagrangeF56 ‖v (i + 3)‖ ‖v (i + 4)‖ ‖v (i + 2)‖
          (dist (v (i + 4)) (v (i + 2))) (dist (v (i + 3)) (v (i + 2))) (dist (v (i + 3)) (v (i + 4))) :=
        ph_1BQStd_ge (hn (i + 3)) (hn (i + 4)) (hn (i + 2)) (by rw [dist_comm]; linarith)
          (by rw [dist_comm]; exact he23) he34 (deltaY_nonneg_of_v3 _ _ _)
      have hQ2 : (1285 / 10000 : ℝ) ≤ lagrangeF56 ‖v i‖ ‖v (i + 2)‖ ‖v (i + 4)‖
          (dist (v (i + 2)) (v (i + 4))) (dist (v i) (v (i + 4))) (dist (v i) (v (i + 2))) :=
        ph_1BQCut_ge (hn i) (hn (i + 2)) (hn (i + 4)) (by linarith)
          (by rw [dist_comm]; exact he40) hd_i (deltaY_nonneg_of_v3 _ _ _)
      have hQ3 : (105 / 1000 : ℝ) ≤ lagrangeF56 ‖v (i + 4)‖ ‖v i‖ ‖v (i + 3)‖
          (dist (v i) (v (i + 3))) (dist (v (i + 4)) (v (i + 3))) (dist (v (i + 4)) (v i)) :=
        ph_1BQStd_ge (hn (i + 4)) (hn i) (hn (i + 3)) (by linarith)
          (by rw [dist_comm]; exact he34) he40 (deltaY_nonneg_of_v3 _ _ _)
      have hQ4 : (1285 / 10000 : ℝ) ≤ lagrangeF56 ‖v (i + 2)‖ ‖v (i + 3)‖ ‖v i‖
          (dist (v (i + 3)) (v i)) (dist (v (i + 2)) (v i)) (dist (v (i + 2)) (v (i + 3))) :=
        ph_1BQCut_sym_ge (hn (i + 2)) (hn (i + 3)) (hn i) (by rw [dist_comm]; linarith)
          (by rw [dist_comm]; exact hd_i) he23 (deltaY_nonneg_of_v3 _ _ _)
      linarith

theorem poly5_std5_ge_04819 {v : Fin 5 → V3} (hv : v ∈ Poly5 2.52) :
    (0.4819 : ℝ) ≤ tau5 v := by
  obtain ⟨v0, hv0, hmin, hlex⟩ := exists_lexMin_Poly5 (d_min := 2.52) (by norm_num) ⟨v, hv⟩
  suffices h0 : (4819 / 10000 : ℝ) ≤ tau5 v0 by linarith [hmin v hv]
  by_contra hlt; push Not at hlt
  rcases poly5_lexMin_dichotomy (by norm_num) (by norm_num) taumMonoY5_proved hv0 hmin hlex (by linarith) with
    ⟨i, hdi⟩ | hall
  · linarith [poly5_std5_of_diag_le_301 hv0 i hdi]
  · linarith [poly5G_5T1_ge_0616 (by norm_num) (by norm_num) hv0 (fun i => (hall i).1) (fun i => (hall i).2.le)]

/-- **Contract 1 (`std5`)**: exact type match to `LocalAuto1.JEJTVGB_std_concl` at `V.ncard = 5`. -/
theorem JEJTVGB_std5_concl_proved :
    ∀ (V : Set V3) (E : Set (Set V3)) (FF : Set (V3 × V3)),
      ConvexLocalFan V E FF → Kepler.Packing V → V ⊆ ballAnnulus →
      V.ncard = 5 →
      (∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w) →
      (∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) →
      dTame V.ncard ≤ tauFun V E FF := by
  intro V E FF hclf _hpack hball hcard hdiag hedge
  have h52 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  obtain ⟨v, hv, htau⟩ := convexLocalFan_card5_to_Poly5 (le_refl 2.52) hclf hball hcard
    (fun a b hab ha hb hne => by linarith [hdiag a b hab ha hb hne]) hedge
  rw [hcard, htau]; unfold dTame; norm_num; linarith [poly5_std5_ge_04819 hv]

/-! ## 3. Contract 2: `pent_diag` (`0.616 ≤ tau5 v`) -/

private lemma poly5_diag_of_diag_le_301 {v : Fin 5 → V3} (hv : v ∈ Poly5 (7071 / 2500))
    (i : Fin 5) (hdi : dist (v i) (v (i + 2)) ≤ 3.01) :
    (616 / 1000 : ℝ) ≤ tau5 v := by
  have hn := poly5G_norm_bound hv
  have he := poly5_edge_bound hv
  have hd_lo : ∀ k : Fin 5, 7071 / 2500 ≤ dist (v k) (v (k + 2)) := fun k => hv.2.2.1 k
  have hd_i : 7071 / 2500 ≤ dist (v i) (v (i + 2)) ∧ dist (v i) (v (i + 2)) ≤ 301 / 100 := ⟨hd_lo i, by linarith⟩
  have he01 := he i
  have he12 : 2 ≤ dist (v (i + 1)) (v (i + 2)) ∧ dist (v (i + 1)) (v (i + 2)) ≤ 63 / 25 := by
    have := he (i + 1); rwa [f5_11] at this
  have he23 : 2 ≤ dist (v (i + 2)) (v (i + 3)) ∧ dist (v (i + 2)) (v (i + 3)) ≤ 63 / 25 := by
    have := he (i + 2); rwa [f5_21] at this
  have he34 : 2 ≤ dist (v (i + 3)) (v (i + 4)) ∧ dist (v (i + 3)) (v (i + 4)) ≤ 63 / 25 := by
    have := he (i + 3); rwa [f5_31] at this
  have he40 : 2 ≤ dist (v (i + 4)) (v i) ∧ dist (v (i + 4)) (v i) ≤ 63 / 25 := by
    have := he (i + 4); rwa [f5_41] at this
  have hEar1 : (1135 / 10000 : ℝ) ≤ tauTri (v (i + 1)) (v i) (v (i + 2)) := by
    unfold tauTri
    exact ph_1AEarDiag_ge (hn (i + 1)) (hn i) (hn (i + 2)) hd_i he12 (by rw [dist_comm]; exact he01)
  by_cases hd03 : dist (v i) (v (i + 3)) ≤ 3.01
  · have hd03' : 7071 / 2500 ≤ dist (v i) (v (i + 3)) ∧ dist (v i) (v (i + 3)) ≤ 301 / 100 := by
      have := hd_lo (i + 3); rw [f5_32, dist_comm] at this; exact ⟨this, by linarith⟩
    have hEar2 : (1135 / 10000 : ℝ) ≤ tauTri (v (i + 4)) (v i) (v (i + 3)) := by
      unfold tauTri
      exact ph_1AEarDiag_ge (hn (i + 4)) (hn i) (hn (i + 3)) hd03' (by rw [dist_comm]; exact he34) he40
    have hMid : (43 / 100 : ℝ) ≤ tauTri (v i) (v (i + 2)) (v (i + 3)) := by
      unfold tauTri
      exact ph_1AMidDiag_ge (hn i) (hn (i + 2)) (hn (i + 3)) he23 hd03' hd_i
    rw [poly5_fan_split (by norm_num) hv i]; linarith
  · push Not at hd03
    by_cases hd24 : dist (v (i + 2)) (v (i + 4)) ≤ 3.01
    · have hd24' : 7071 / 2500 ≤ dist (v (i + 2)) (v (i + 4)) ∧ dist (v (i + 2)) (v (i + 4)) ≤ 301 / 100 :=
        ⟨by have := hd_lo (i + 2); rwa [f5_22] at this, by linarith⟩
      have hfan := poly5_fan_split (by norm_num) hv (i + 2)
      rw [f5_21, f5_22, f5_23, f5_24] at hfan
      have hE2 : (1135 / 10000 : ℝ) ≤ tauTri (v (i + 3)) (v (i + 2)) (v (i + 4)) := by
        unfold tauTri
        exact ph_1AEarDiag_ge (hn (i + 3)) (hn (i + 2)) (hn (i + 4)) hd24' he34 (by rw [dist_comm]; exact he23)
      have hMid : (43 / 100 : ℝ) ≤ tauTri (v (i + 2)) (v (i + 4)) (v i) := by
        unfold tauTri
        exact ph_1AMidDiag_ge (hn (i + 2)) (hn (i + 4)) (hn i) he40 (by rw [dist_comm]; exact hd_i) hd24'
      have hE1' : tauTri (v (i + 1)) (v (i + 2)) (v i) = tauTri (v (i + 1)) (v i) (v (i + 2)) := tauTri_swap23 _ _ _
      linarith
    · push Not at hd24
      have hlag := poly5_ear_quad_lagrange (by norm_num) hv i (11 / 80) (-(2 / 25))
      dsimp only at hlag
      rw [lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56] at hlag
      have hQ1 : (105 / 1000 : ℝ) ≤ lagrangeF56 ‖v (i + 3)‖ ‖v (i + 4)‖ ‖v (i + 2)‖
          (dist (v (i + 4)) (v (i + 2))) (dist (v (i + 3)) (v (i + 2))) (dist (v (i + 3)) (v (i + 4))) :=
        ph_1BQStd_ge (hn (i + 3)) (hn (i + 4)) (hn (i + 2)) (by rw [dist_comm]; linarith)
          (by rw [dist_comm]; exact he23) he34 (deltaY_nonneg_of_v3 _ _ _)
      have hQ2 : (1465 / 10000 : ℝ) ≤ lagrangeF56 ‖v i‖ ‖v (i + 2)‖ ‖v (i + 4)‖
          (dist (v (i + 2)) (v (i + 4))) (dist (v i) (v (i + 4))) (dist (v i) (v (i + 2))) :=
        ph_1BQCutDiag_ge (hn i) (hn (i + 2)) (hn (i + 4)) (by linarith)
          (by rw [dist_comm]; exact he40) hd_i (deltaY_nonneg_of_v3 _ _ _)
      have hQ3 : (105 / 1000 : ℝ) ≤ lagrangeF56 ‖v (i + 4)‖ ‖v i‖ ‖v (i + 3)‖
          (dist (v i) (v (i + 3))) (dist (v (i + 4)) (v (i + 3))) (dist (v (i + 4)) (v i)) :=
        ph_1BQStd_ge (hn (i + 4)) (hn i) (hn (i + 3)) (by linarith)
          (by rw [dist_comm]; exact he34) he40 (deltaY_nonneg_of_v3 _ _ _)
      have hQ4 : (1465 / 10000 : ℝ) ≤ lagrangeF56 ‖v (i + 2)‖ ‖v (i + 3)‖ ‖v i‖
          (dist (v (i + 3)) (v i)) (dist (v (i + 2)) (v i)) (dist (v (i + 2)) (v (i + 3))) :=
        ph_1BQCutDiag_sym_ge (hn (i + 2)) (hn (i + 3)) (hn i) (by rw [dist_comm]; linarith)
          (by rw [dist_comm]; exact hd_i) he23 (deltaY_nonneg_of_v3 _ _ _)
      linarith

theorem poly5_diag_ge_0616 {v : Fin 5 → V3} (hv : v ∈ Poly5 (7071 / 2500)) :
    (0.616 : ℝ) ≤ tau5 v := by
  obtain ⟨v0, hv0, hmin, hlex⟩ := exists_lexMin_Poly5 (d_min := 7071 / 2500) (by norm_num) ⟨v, hv⟩
  suffices h0 : (616 / 1000 : ℝ) ≤ tau5 v0 by linarith [hmin v hv]
  by_contra hlt; push Not at hlt
  rcases poly5_lexMin_dichotomy (by norm_num) (by norm_num) taumMonoY5_proved hv0 hmin hlex (by linarith) with
    ⟨i, hdi⟩ | hall
  · linarith [poly5_diag_of_diag_le_301 hv0 i hdi]
  · linarith [poly5G_5T1_ge_0616 (by norm_num) (by norm_num) hv0 (fun i => (hall i).1) (fun i => (hall i).2.le)]

/-- **Contract 2 (`pent_diag`)**: exact type identity with `LocalAuto1.JEJTVGB_pent_diag_concl`! -/
theorem JEJTVGB_pent_diag_concl_proved : JEJTVGB_pent_diag_concl := by
  intro V E FF hclf _hpack hball hcard hdiag hedge
  have hsq : (7071 / 2500 : ℝ) ≤ Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7071 / 2500)]
    exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨v, hv, htau⟩ := convexLocalFan_card5_to_Poly5 (d_min := 7071 / 2500) (by norm_num) hclf hball hcard
    (fun a b hab ha hb hne => le_trans hsq (hdiag a b hab ha hb hne)) hedge
  rw [htau]; exact poly5_diag_ge_0616 hv

/-! ## 4. Contract 3: `pent_pro` (Generalized to `Poly5Pro` for `std6` Reuse!) -/

/-- Case `i = 0` (`dist (v 0) (v 2) ≤ 3.01`) on `Poly5Pro` with `2.52 ≤ dist (v 0) (v 1)`. -/
private lemma poly5Pro_of_d02_le_301 {v : Fin 5 → V3} (hv : v ∈ Poly5Pro)
    (he0_lo : 2.52 ≤ dist (v 0) (v 1)) (hd02 : dist (v 0) (v 2) ≤ 3.01) :
    (616 / 1000 : ℝ) ≤ tau5 v := by
  have hn := poly5G_norm_bound hv
  have he0 : 63 / 25 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 301 / 100 := by
    have h := hv.2.1 0; simp only [zero_add, edgeHi5, ↓reduceIte] at h; exact ⟨by linarith, by linarith [h.2]⟩
  have he1 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 63 / 25 := by
    have h := hv.2.1 1; simp only [edgeHi5, show (1 : Fin 5) ≠ 0 by decide, ↓reduceIte, Fin.reduceAdd] at h; exact ⟨h.1, by linarith [h.2]⟩
  have he2 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 63 / 25 := by
    have h := hv.2.1 2; simp only [edgeHi5, show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, Fin.reduceAdd] at h; exact ⟨h.1, by linarith [h.2]⟩
  have he3 : 2 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ 63 / 25 := by
    have h := hv.2.1 3; simp only [edgeHi5, show (3 : Fin 5) ≠ 0 by decide, ↓reduceIte, Fin.reduceAdd] at h; exact ⟨h.1, by linarith [h.2]⟩
  have he4 : 2 ≤ dist (v 4) (v 0) ∧ dist (v 4) (v 0) ≤ 63 / 25 := by
    have h := hv.2.1 4; simp only [edgeHi5, show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte, show (4 : Fin 5) + 1 = 0 by decide] at h
    exact ⟨h.1, by linarith [h.2]⟩
  have hd02' : 63 / 25 ≤ dist (v 0) (v 2) ∧ dist (v 0) (v 2) ≤ 301 / 100 :=
    ⟨by have := hv.2.2.1 0; simp only [zero_add] at this; linarith, by linarith⟩
  -- Ear `(v 1, v 0, v 2)` has TWO long sides `e0, d02 ∈ [2.52, 3.01]` → `1AMid ≥ 0.2759`!
  have hEar0 : (2759 / 10000 : ℝ) ≤ tauTri (v 1) (v 0) (v 2) := by
    rw [tauTri_cyc, tauTri_swap23]; unfold tauTri
    exact ph_1AMid_ge (hn 0) (hn 1) (hn 2) he1 hd02' he0
  by_cases hd03 : dist (v 0) (v 3) ≤ 3.01
  · have hd03' : 63 / 25 ≤ dist (v 0) (v 3) ∧ dist (v 0) (v 3) ≤ 301 / 100 := by
      have := hv.2.2.1 3; rw [show (3 : Fin 5) + 2 = 0 by decide, dist_comm] at this; exact ⟨by linarith, by linarith⟩
    have hMid : (2759 / 10000 : ℝ) ≤ tauTri (v 0) (v 2) (v 3) := by
      unfold tauTri; exact ph_1AMid_ge (hn 0) (hn 2) (hn 3) he2 hd03' hd02'
    have hEar4 : (103 / 1000 : ℝ) ≤ tauTri (v 4) (v 0) (v 3) := by
      unfold tauTri; exact ph_1AEar_ge (hn 4) (hn 0) (hn 3) hd03' (by rw [dist_comm]; exact he3) he4
    have hfan := poly5G_fan_split (le_refl 3.01) (by norm_num) hv 0
    simp only [zero_add] at hfan; linarith
  · push Not at hd03
    by_cases hd24 : dist (v 2) (v 4) ≤ 3.01
    · have hd24' : 63 / 25 ≤ dist (v 2) (v 4) ∧ dist (v 2) (v 4) ≤ 301 / 100 :=
        ⟨by have := hv.2.2.1 2; simp only [Fin.reduceAdd] at this; linarith, by linarith⟩
      have hfan := poly5G_fan_split (le_refl 3.01) (by norm_num) hv 2
      simp only [Fin.reduceAdd] at hfan
      have hEar3 : (103 / 1000 : ℝ) ≤ tauTri (v 3) (v 2) (v 4) := by
        unfold tauTri; exact ph_1AEar_ge (hn 3) (hn 2) (hn 4) hd24' he3 (by rw [dist_comm]; exact he2)
      have hMid : (2759 / 10000 : ℝ) ≤ tauTri (v 2) (v 4) (v 0) := by
        unfold tauTri; exact ph_1AMid_ge (hn 2) (hn 4) (hn 0) he4 (by rw [dist_comm]; exact hd02') hd24'
      have hE0' : tauTri (v 1) (v 2) (v 0) = tauTri (v 1) (v 0) (v 2) := tauTri_swap23 _ _ _
      linarith
    · push Not at hd24
      have hlag := poly5G_ear_quad_lagrange (le_refl 3.01) (by norm_num) hv 0 (11 / 80) (-(2 / 25))
      dsimp only at hlag; simp only [zero_add] at hlag
      rw [lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56] at hlag
      have hQ1 : (105 / 1000 : ℝ) ≤ lagrangeF56 ‖v 3‖ ‖v 4‖ ‖v 2‖ (dist (v 4) (v 2)) (dist (v 3) (v 2)) (dist (v 3) (v 4)) :=
        ph_1BQStd_ge (hn 3) (hn 4) (hn 2) (by rw [dist_comm]; linarith) (by rw [dist_comm]; exact he2) he3 (deltaY_nonneg_of_v3 _ _ _)
      have hQ2 : (1285 / 10000 : ℝ) ≤ lagrangeF56 ‖v 0‖ ‖v 2‖ ‖v 4‖ (dist (v 2) (v 4)) (dist (v 0) (v 4)) (dist (v 0) (v 2)) :=
        ph_1BQCut_ge (hn 0) (hn 2) (hn 4) (by linarith) (by rw [dist_comm]; exact he4) hd02' (deltaY_nonneg_of_v3 _ _ _)
      have hQ3 : (105 / 1000 : ℝ) ≤ lagrangeF56 ‖v 4‖ ‖v 0‖ ‖v 3‖ (dist (v 0) (v 3)) (dist (v 4) (v 3)) (dist (v 4) (v 0)) :=
        ph_1BQStd_ge (hn 4) (hn 0) (hn 3) (by linarith) (by rw [dist_comm]; exact he3) he4 (deltaY_nonneg_of_v3 _ _ _)
      have hQ4 : (1285 / 10000 : ℝ) ≤ lagrangeF56 ‖v 2‖ ‖v 3‖ ‖v 0‖ (dist (v 3) (v 0)) (dist (v 2) (v 0)) (dist (v 2) (v 3)) :=
        ph_1BQCut_sym_ge (hn 2) (hn 3) (hn 0) (by rw [dist_comm]; linarith) (by rw [dist_comm]; exact hd02') he2 (deltaY_nonneg_of_v3 _ _ _)
      linarith

/-- Case `i = 1` (`dist (v 1) (v 3) ≤ 3.01`) on `Poly5Pro` with `2.52 ≤ dist (v 0) (v 1)`. -/
private lemma poly5Pro_of_d13_le_301 {v : Fin 5 → V3} (hv : v ∈ Poly5Pro)
    (he0_lo : 2.52 ≤ dist (v 0) (v 1)) (hd13 : dist (v 1) (v 3) ≤ 3.01) :
    (616 / 1000 : ℝ) ≤ tau5 v := by
  by_cases hd41 : dist (v 4) (v 1) ≤ 3.01
  · -- Reduce via `revPoly5` to `poly5Pro_of_d02_le_301`!
    rw [← revPoly5_tau5 v]
    apply poly5Pro_of_d02_le_301 (revPoly5_mem hv)
    · unfold revPoly5; simp only [sub_zero, sub_self, dist_reflectZ, dist_comm]; exact he0_lo
    · unfold revPoly5; simp only [sub_zero, show (1 : Fin 5) - 2 = 4 by decide, dist_reflectZ]; rw [dist_comm]; exact hd41
  · push Not at hd41
    have hn := poly5G_norm_bound hv
    have he0 : 63 / 25 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 301 / 100 := by
      have h := hv.2.1 0; simp only [zero_add, edgeHi5, ↓reduceIte] at h; exact ⟨by linarith, by linarith [h.2]⟩
    have he1 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 63 / 25 := by
      have h := hv.2.1 1; simp only [edgeHi5, show (1 : Fin 5) ≠ 0 by decide, ↓reduceIte, Fin.reduceAdd] at h; exact ⟨h.1, by linarith [h.2]⟩
    have he2 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 63 / 25 := by
      have h := hv.2.1 2; simp only [edgeHi5, show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, Fin.reduceAdd] at h; exact ⟨h.1, by linarith [h.2]⟩
    have he3 : 2 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ 63 / 25 := by
      have h := hv.2.1 3; simp only [edgeHi5, show (3 : Fin 5) ≠ 0 by decide, ↓reduceIte, Fin.reduceAdd] at h; exact ⟨h.1, by linarith [h.2]⟩
    have he4 : 2 ≤ dist (v 4) (v 0) ∧ dist (v 4) (v 0) ≤ 63 / 25 := by
      have h := hv.2.1 4; simp only [edgeHi5, show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte, show (4 : Fin 5) + 1 = 0 by decide] at h
      exact ⟨h.1, by linarith [h.2]⟩
    have hd13' : 63 / 25 ≤ dist (v 1) (v 3) ∧ dist (v 1) (v 3) ≤ 301 / 100 :=
      ⟨by have := hv.2.2.1 1; simp only [Fin.reduceAdd] at this; linarith, by linarith⟩
    by_cases hd03 : dist (v 0) (v 3) ≤ 3.01
    · -- Case 1A at `j = 3`: middle triangle `(v 3, v 0, v 1)` has ALL 3 edges `∈ [2.52, 3.01]` (`1AMidPro ≥ 0.440`)!
      have hd03' : 63 / 25 ≤ dist (v 0) (v 3) ∧ dist (v 0) (v 3) ≤ 301 / 100 := by
        have := hv.2.2.1 3; rw [show (3 : Fin 5) + 2 = 0 by decide, dist_comm] at this; exact ⟨by linarith, by linarith⟩
      have hfan := poly5G_fan_split (le_refl 3.01) (by norm_num) hv 3
      simp only [Fin.reduceAdd] at hfan
      have hE1 : (103 / 1000 : ℝ) ≤ tauTri (v 4) (v 3) (v 0) := by
        unfold tauTri; exact ph_1AEar_ge (hn 4) (hn 3) (hn 0) (by rw [dist_comm]; exact hd03') he4 (by rw [dist_comm]; exact he3)
      have hMid : (44 / 100 : ℝ) ≤ tauTri (v 3) (v 0) (v 1) := by
        unfold tauTri; exact ph_1AMidPro_ge (hn 3) (hn 0) (hn 1) he0 (by rw [dist_comm]; exact hd13') (by rw [dist_comm]; exact hd03')
      have hE2 : (103 / 1000 : ℝ) ≤ tauTri (v 2) (v 3) (v 1) := by
        unfold tauTri; exact ph_1AEar_ge (hn 2) (hn 3) (hn 1) (by rw [dist_comm]; exact hd13') (by rw [dist_comm]; exact he1) he2
      linarith
    · push Not at hd03
      -- Case 1B at `i = 1`: `1AEar + 1BQStd + 1BQProCut + 1BQCut + 1BQCut_sym ≥ 0.6170`!
      have hlag := poly5G_ear_quad_lagrange (le_refl 3.01) (by norm_num) hv 1 (11 / 80) (-(2 / 25))
      dsimp only at hlag; simp only [Fin.reduceAdd] at hlag
      rw [lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56] at hlag
      have hEar : (103 / 1000 : ℝ) ≤ tauTri (v 2) (v 1) (v 3) := by
        unfold tauTri; exact ph_1AEar_ge (hn 2) (hn 1) (hn 3) hd13' he2 (by rw [dist_comm]; exact he1)
      have hQ1 : (105 / 1000 : ℝ) ≤ lagrangeF56 ‖v 4‖ ‖v 0‖ ‖v 3‖ (dist (v 0) (v 3)) (dist (v 4) (v 3)) (dist (v 4) (v 0)) :=
        ph_1BQStd_ge (hn 4) (hn 0) (hn 3) (by linarith) (by rw [dist_comm]; exact he3) he4 (deltaY_nonneg_of_v3 _ _ _)
      have hQ2 : (152 / 1000 : ℝ) ≤ lagrangeF56 ‖v 1‖ ‖v 3‖ ‖v 0‖ (dist (v 3) (v 0)) (dist (v 1) (v 0)) (dist (v 1) (v 3)) :=
        ph_1BQProCut_ge (hn 1) (hn 3) (hn 0) (by rw [dist_comm]; linarith) (by rw [dist_comm]; exact he0) hd13' (deltaY_nonneg_of_v3 _ _ _)
      have hQ3 : (1285 / 10000 : ℝ) ≤ lagrangeF56 ‖v 0‖ ‖v 1‖ ‖v 4‖ (dist (v 1) (v 4)) (dist (v 0) (v 4)) (dist (v 0) (v 1)) :=
        ph_1BQCut_ge (hn 0) (hn 1) (hn 4) (by rw [dist_comm]; linarith) (by rw [dist_comm]; exact he4) he0 (deltaY_nonneg_of_v3 _ _ _)
      have hQ4 : (1285 / 10000 : ℝ) ≤ lagrangeF56 ‖v 3‖ ‖v 4‖ ‖v 1‖ (dist (v 4) (v 1)) (dist (v 3) (v 1)) (dist (v 3) (v 4)) :=
        ph_1BQCut_sym_ge (hn 3) (hn 4) (hn 1) (by linarith) (by rw [dist_comm]; exact hd13') he3 (deltaY_nonneg_of_v3 _ _ _)
      linarith

/-- Any diagonal `≤ 3.01` on `Poly5Pro` with `2.52 ≤ dist (v 0) (v 1)` gives `0.616 ≤ tau5 v`. -/
private lemma poly5Pro_of_diag_le_301 {v : Fin 5 → V3} (hv : v ∈ Poly5Pro)
    (he0_lo : 2.52 ≤ dist (v 0) (v 1)) (i : Fin 5) (hdi : dist (v i) (v (i + 2)) ≤ 3.01) :
    (616 / 1000 : ℝ) ≤ tau5 v := by
  fin_cases i
  · exact poly5Pro_of_d02_le_301 hv he0_lo hdi
  · exact poly5Pro_of_d13_le_301 hv he0_lo hdi
  · -- `i = 2` (`dist (v 2) (v 4) ≤ 3.01`): reduce if `d02` or `d41 ≤ 3.01`, else 1B (`0.1030 + 4*0.1285 = 0.6170`)!
    by_cases hd02 : dist (v 0) (v 2) ≤ 3.01
    · exact poly5Pro_of_d02_le_301 hv he0_lo hd02
    · by_cases hd41 : dist (v 4) (v 1) ≤ 3.01
      · rw [← revPoly5_tau5 v]
        apply poly5Pro_of_d02_le_301 (revPoly5_mem hv)
        · unfold revPoly5; simp only [sub_zero, sub_self, dist_reflectZ, dist_comm]; exact he0_lo
        · unfold revPoly5; simp only [sub_zero, show (1 : Fin 5) - 2 = 4 by decide, dist_reflectZ]; rw [dist_comm]; exact hd41
      · push Not at hd02 hd41
        have hn := poly5G_norm_bound hv
        have he0 : 63 / 25 ≤ dist (v 0) (v 1) ∧ dist (v 0) (v 1) ≤ 301 / 100 := by
          have h := hv.2.1 0; simp only [zero_add, edgeHi5, ↓reduceIte] at h; exact ⟨by linarith, by linarith [h.2]⟩
        have he1 : 2 ≤ dist (v 1) (v 2) ∧ dist (v 1) (v 2) ≤ 63 / 25 := by
          have h := hv.2.1 1; simp only [edgeHi5, show (1 : Fin 5) ≠ 0 by decide, ↓reduceIte, Fin.reduceAdd] at h; exact ⟨h.1, by linarith [h.2]⟩
        have he2 : 2 ≤ dist (v 2) (v 3) ∧ dist (v 2) (v 3) ≤ 63 / 25 := by
          have h := hv.2.1 2; simp only [edgeHi5, show (2 : Fin 5) ≠ 0 by decide, ↓reduceIte, Fin.reduceAdd] at h; exact ⟨h.1, by linarith [h.2]⟩
        have he3 : 2 ≤ dist (v 3) (v 4) ∧ dist (v 3) (v 4) ≤ 63 / 25 := by
          have h := hv.2.1 3; simp only [edgeHi5, show (3 : Fin 5) ≠ 0 by decide, ↓reduceIte, Fin.reduceAdd] at h; exact ⟨h.1, by linarith [h.2]⟩
        have he4 : 2 ≤ dist (v 4) (v 0) ∧ dist (v 4) (v 0) ≤ 63 / 25 := by
          have h := hv.2.1 4; simp only [edgeHi5, show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte, show (4 : Fin 5) + 1 = 0 by decide] at h
          exact ⟨h.1, by linarith [h.2]⟩
        have hd24' : 63 / 25 ≤ dist (v 2) (v 4) ∧ dist (v 2) (v 4) ≤ 301 / 100 := by
          change dist (v 2) (v 4) ≤ 3.01 at hdi
          exact ⟨by have := hv.2.2.1 2; simp only [Fin.reduceAdd] at this; linarith, by linarith⟩
        have hlag := poly5G_ear_quad_lagrange (le_refl 3.01) (by norm_num) hv 2 (11 / 80) (-(2 / 25))
        dsimp only at hlag; simp only [Fin.reduceAdd] at hlag
        rw [lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56, lagrangeQ_eq_lagrangeF56] at hlag
        have hEar : (103 / 1000 : ℝ) ≤ tauTri (v 3) (v 2) (v 4) := by
          unfold tauTri; exact ph_1AEar_ge (hn 3) (hn 2) (hn 4) hd24' he3 (by rw [dist_comm]; exact he2)
        have hQ1 : (1285 / 10000 : ℝ) ≤ lagrangeF56 ‖v 0‖ ‖v 1‖ ‖v 4‖ (dist (v 1) (v 4)) (dist (v 0) (v 4)) (dist (v 0) (v 1)) :=
          ph_1BQCut_ge (hn 0) (hn 1) (hn 4) (by rw [dist_comm]; linarith) (by rw [dist_comm]; exact he4) he0 (deltaY_nonneg_of_v3 _ _ _)
        have hQ2 : (1285 / 10000 : ℝ) ≤ lagrangeF56 ‖v 2‖ ‖v 4‖ ‖v 1‖ (dist (v 4) (v 1)) (dist (v 2) (v 1)) (dist (v 2) (v 4)) :=
          ph_1BQCut_ge (hn 2) (hn 4) (hn 1) (by linarith) (by rw [dist_comm]; exact he1) hd24' (deltaY_nonneg_of_v3 _ _ _)
        have hQ3 : (1285 / 10000 : ℝ) ≤ lagrangeF56 ‖v 1‖ ‖v 2‖ ‖v 0‖ (dist (v 2) (v 0)) (dist (v 1) (v 0)) (dist (v 1) (v 2)) :=
          ph_1BQCut_sym_ge (hn 1) (hn 2) (hn 0) (by rw [dist_comm]; linarith) (by rw [dist_comm]; exact he0) he1 (deltaY_nonneg_of_v3 _ _ _)
        have hQ4 : (1285 / 10000 : ℝ) ≤ lagrangeF56 ‖v 4‖ ‖v 0‖ ‖v 2‖ (dist (v 0) (v 2)) (dist (v 4) (v 2)) (dist (v 4) (v 0)) :=
          ph_1BQCut_sym_ge (hn 4) (hn 0) (hn 2) (by linarith) (by rw [dist_comm]; exact hd24') he4 (deltaY_nonneg_of_v3 _ _ _)
        linarith
  · -- `i = 3` (`dist (v 3) (v 0) ≤ 3.01`): reduce via `revPoly5` to `i = 1`!
    change dist (v 3) (v 0) ≤ 3.01 at hdi
    rw [← revPoly5_tau5 v]
    apply poly5Pro_of_d13_le_301 (revPoly5_mem hv)
    · unfold revPoly5; simp only [sub_zero, sub_self, dist_reflectZ, dist_comm]; exact he0_lo
    · unfold revPoly5; simp only [sub_self, show (1 : Fin 5) - 3 = 3 by decide, dist_reflectZ]; rw [dist_comm]; exact hdi
  · -- `i = 4` (`dist (v 4) (v 1) ≤ 3.01`): reduce via `revPoly5` to `i = 0`!
    change dist (v 4) (v 1) ≤ 3.01 at hdi
    rw [← revPoly5_tau5 v]
    apply poly5Pro_of_d02_le_301 (revPoly5_mem hv)
    · unfold revPoly5; simp only [sub_zero, sub_self, dist_reflectZ, dist_comm]; exact he0_lo
    · unfold revPoly5; simp only [sub_zero, show (1 : Fin 5) - 2 = 4 by decide, dist_reflectZ]; rw [dist_comm]; exact hdi

/-- **Extended Prolonged 5-gon Theorem (`Poly5Pro`)**: proves `0.616 ≤ tau5 v` for ANY `v ∈ Poly5Pro`
with `2.52 ≤ dist (v 0) (v 1)` (covers BOTH `pent_pro` and the `std6` short-diagonal drop!). -/
theorem poly5Pro_ext_ge_0616 {v : Fin 5 → V3} (hv : v ∈ Poly5Pro)
    (he0_lo : 2.52 ≤ dist (v 0) (v 1)) :
    (0.616 : ℝ) ≤ tau5 v := by
  by_cases hex : ∃ i : Fin 5, dist (v i) (v (i + 2)) ≤ 3.01
  · obtain ⟨i, hdi⟩ := hex; linarith [poly5Pro_of_diag_le_301 hv he0_lo i hdi]
  · -- All 5 diagonals `> 3.01`: `v ∈ Poly5G 3.01 3.01` → lex-min!
    have hv301 : v ∈ Poly5G 3.01 3.01 :=
      ⟨hv.1, hv.2.1, fun i => le_of_lt (lt_of_not_ge (fun h => hex ⟨i, h⟩)), hv.2.2.2.1, hv.2.2.2.2⟩
    obtain ⟨v0, hv0, hmin, hlex⟩ := exists_lexMin_Poly5G (e0_hi := 3.01) (d_min := 3.01) (le_refl 3.01) (by norm_num) ⟨v, hv301⟩
    suffices h0 : (616 / 1000 : ℝ) ≤ tau5 v0 by linarith [hmin v hv301]
    by_contra hlt; push Not at hlt
    rcases poly5G_lexMin_dichotomy (by norm_num) (le_refl 3.01) (by norm_num) (le_refl 3.01)
        taumMonoY5_proved hv0 hmin hlex (by linarith) with ⟨i, hdi⟩ | hall
    · by_cases he0' : 2.52 ≤ dist (v0 0) (v0 1)
      · have hv0_pro : v0 ∈ Poly5Pro :=
          ⟨hv0.1, hv0.2.1, fun k => by linarith [hv0.2.2.1 k], hv0.2.2.2.1, hv0.2.2.2.2⟩
        linarith [poly5Pro_of_diag_le_301 hv0_pro he0' i hdi]
      · push Not at he0'
        have hv0_diag : v0 ∈ Poly5 (7071 / 2500) := by
          refine ⟨hv0.1, fun k => ⟨(hv0.2.1 k).1, ?_⟩, fun k => by linarith [hv0.2.2.1 k], hv0.2.2.2.1, hv0.2.2.2.2⟩
          rw [edgeHi5_252]
          by_cases hk : k = 0
          · subst hk; simp only [zero_add]; exact he0'.le
          · have h := (hv0.2.1 k).2; simp only [edgeHi5, hk, ↓reduceIte] at h; exact h
        linarith [poly5_diag_of_diag_le_301 hv0_diag i hdi]
    · linarith [poly5G_5T1_ge_0616 (le_refl 3.01) (by norm_num) hv0 (fun k => (hall k).1) (fun k => (hall k).2.le)]

/-- **Contract 3 (`pent_pro`)**: exact type identity with `LocalAuto1.JEJTVGB_pent_pro_concl`! -/
theorem JEJTVGB_pent_pro_concl_proved : JEJTVGB_pent_pro_concl := by
  intro V E FF hclf _hpack hball hcard hdiag ⟨v0, w0, hother, hpro_mem, hpro_lo, hpro_hi⟩
  obtain ⟨v, hv, he0_lo, htau⟩ := convexLocalFan_card5_pro_to_Poly5Pro hclf hball hcard hdiag
    v0 w0 hpro_mem hpro_lo hpro_hi hother
  rw [htau]; exact poly5Pro_ext_ge_0616 hv he0_lo

end Kepler.Text.Local.PentHexDirect
