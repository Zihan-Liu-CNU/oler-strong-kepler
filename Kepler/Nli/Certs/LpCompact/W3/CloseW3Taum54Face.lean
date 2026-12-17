/-
Wave W3 Taum `y4 = 3` face closure (`F54_pos_at_3`) for `lpW3_7863247282`.
Replaces all 21 legacy `Cert_nliLp_5451229371_*` shards (3,079 L) with 2 zero-Mathlib
`FermatPoly` shards (119 L) + 5 compact `Flat56` slices (567 L total).
-/
module

public import Kepler.Nli.Certs.LpCompact.W3.CloseW3TaumBase
public import Kepler.Nli.Engines.FermatPoly.Sound
public import Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_y4_3_5d_y6le235
public import Kepler.Nli.Certs.LpCompact.W3.Cert_R3_7863_y4_3_5d_y2ge222_y6ge235
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7863_y4_3_corner5d
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7863_y4_3_y5hi4d
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7863_y4_3_face3d_LL
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7863_y4_3_face3d_LH
public import Kepler.Nli.Certs.LpCompact.W3.Cert_nliLp_7863_y4_3_face3d_HH

@[expose] public section

namespace Kepler.Nli.LpCompact.W3

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.FermatPoly
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W2
open Filter
open scoped Topology BigOperators

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

private theorem uy2_54_slot1_y6le235 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ))
    (hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ))
    (hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) (hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (47 / 20 : ℝ)) :
    0 < uy2Core (-(19 / 50 : ℝ)) y2 y3 y1 y5 y6 y4 := by
  have hcl : (qrToQ cLin_R3_7863_y4_3_5d_y6le235 : ℝ) = -(19 / 50 : ℝ) := by
    dsimp [cLin_R3_7863_y4_3_5d_y6le235]; simp only [qrToQ_def]; norm_num
  have hmem : (tBox box_R3_7863_y4_3_5d_y6le235).mem (vec6 y1 y2 y3 y4 y5 y6) := fun i => by
    fin_cases i <;> (dsimp [box_R3_7863_y4_3_5d_y6le235, tBox, vec6]; simp only [qrToQ_def]; norm_num)
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hb6
  have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    deltaY_pos_252_30_4 hb1 hb2 hb3 ⟨by linarith [hb4.1], hb4.2⟩ hb5 ⟨hb6.1, by linarith [hb6.2]⟩
  have hp := checkFermatTree_sound 1 cLin_R3_7863_y4_3_5d_y6le235 sym_R3_7863_y4_3_5d_y6le235
    box_R3_7863_y4_3_5d_y6le235 tree_R3_7863_y4_3_5d_y6le235 cert_R3_7863_y4_3_5d_y6le235
    (vec6 y1 y2 y3 y4 y5 y6) hmem (fun _ h => by cases h) (by simpa [vec6] using hD)
  simpa [uy2Target, vec6, hcl] using hp

private theorem uy2_54_slot1_y2ge222_y6ge235 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (111 / 50 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ))
    (hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ))
    (hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) (hb6 : (47 / 20 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) :
    0 < uy2Core (-(19 / 50 : ℝ)) y2 y3 y1 y5 y6 y4 := by
  have hcl : (qrToQ cLin_R3_7863_y4_3_5d_y2ge222_y6ge235 : ℝ) = -(19 / 50 : ℝ) := by
    dsimp [cLin_R3_7863_y4_3_5d_y2ge222_y6ge235]; simp only [qrToQ_def]; norm_num
  have hmem : (tBox box_R3_7863_y4_3_5d_y2ge222_y6ge235).mem (vec6 y1 y2 y3 y4 y5 y6) := fun i => by
    fin_cases i <;> (dsimp [box_R3_7863_y4_3_5d_y2ge222_y6ge235, tBox, vec6]; simp only [qrToQ_def]; norm_num)
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
    · exact hb6
  have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    deltaY_pos_252_30_4 hb1 ⟨by linarith [hb2.1], hb2.2⟩ hb3 ⟨by linarith [hb4.1], hb4.2⟩ hb5 ⟨by linarith [hb6.1], hb6.2⟩
  have hp := checkFermatTree_sound 1 cLin_R3_7863_y4_3_5d_y2ge222_y6ge235 sym_R3_7863_y4_3_5d_y2ge222_y6ge235
    box_R3_7863_y4_3_5d_y2ge222_y6ge235 tree_R3_7863_y4_3_5d_y2ge222_y6ge235 cert_R3_7863_y4_3_5d_y2ge222_y6ge235
    (vec6 y1 y2 y3 y4 y5 y6) hmem (fun _ h => by cases h) (by simpa [vec6] using hD)
  simpa [uy2Target, vec6, hcl] using hp

private theorem f54_pos_of_lo12_tree {b : CBox6} {sp : List (Fin 6 × Fin 6)} {t : LpTreeL2Plus}
    (hok : (boxW3_lo12_ok b && treeTagsOkAt 0 okW3_lo12 t) = true)
    (hchk : CheckLpTreeOK
      [mkEulerTaumAdapter ⟨0, 0⟩ ⟨(24691 : Int), 12499⟩
        (vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(-3533 : Int), 49999⟩
              ⟨(0 : Int), 0⟩ ⟨(-19 : Int), 49⟩ ⟨(-19 : Int), 49⟩)] none sp b t)
    {y1 y2 y3 y4 y5 y6 : ℝ} (hmem : (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6))
    (hsp : ∀ p ∈ sp, vec6 y1 y2 y3 y4 y5 y6 p.1 ≤ vec6 y1 y2 y3 y4 y5 y6 p.2) :
    0 < F54 y1 y2 y3 y4 y5 y6 := by
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hc, hu1, hu2, hu3, hea⟩ := condW3_lo12_of_box b hok.1
  have hp := eulerTaum_pos_of_treeL2Plus_tagged ⟨0, 0⟩ ⟨(24691 : Int), 12499⟩
    (vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(-3533 : Int), 49999⟩
          ⟨(0 : Int), 0⟩ ⟨(-19 : Int), 49⟩ ⟨(-19 : Int), 49⟩)
    okW3_lo12 (fun k => k.val = 1 ∨ k.val = 2) (fun _ => False) none b sp t
    hc hokW3_lo12 hu1 hu2 hu3 hea hok.2 hchk (vec6 y1 y2 y3 y4 y5 y6) hmem hsp trivial
  unfold eulerTaumTarget at hp
  simp only [Fin.sum_univ_six, vec6, qrToQ_def] at hp
  unfold F54; norm_num at hp ⊢; linarith

private theorem s_54_corner5d {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (111 / 50 : ℝ))
    (hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (111 / 50 : ℝ)) (hb4 : (3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ))
    (hb5 : (47 / 20 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) (hb6 : (47 / 20 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ))
    (h23 : y2 ≤ y3) : 0 < F54 y1 y2 y3 y4 y5 y6 := by
  refine f54_pos_of_lo12_tree (b := box_7863_y4_3_corner5d) (sp := [(1, 2)]) (t := tree_7863_y4_3_corner5d)
    (by decide +kernel) (lpCert cert_7863_y4_3_corner5d) ?_ (fun p hp => by simp at hp; subst hp; exact h23)
  intro i
  fin_cases i <;> (dsimp [box_7863_y4_3_corner5d, tBox, vec6]; simp only [qrToQ_def]; norm_num)
  · exact hb1
  · exact hb2
  · exact hb3
  · exact hb4
  · exact hb5
  · exact hb6

private theorem s_54_y5hi4d {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ))
    (hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (111 / 50 : ℝ)) (hb4 : (3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ))
    (hb5 : (63 / 25 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) (hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) :
    0 < F54 y1 y2 y3 y4 y5 y6 := by
  refine f54_pos_of_lo12_tree (b := box_7863_y4_3_y5hi4d) (sp := []) (t := tree_7863_y4_3_y5hi4d)
    (by decide +kernel) (lpCert cert_7863_y4_3_y5hi4d) ?_ (fun _ h => by cases h)
  intro i
  fin_cases i <;> (dsimp [box_7863_y4_3_y5hi4d, tBox, vec6]; simp only [qrToQ_def]; norm_num)
  · exact hb1
  · exact hb2
  · exact hb3
  · exact hb4
  · exact hb5
  · exact hb6

private theorem s_54_fermat_5d_y56 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ))
    (hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ))
    (hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) (hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ))
    (h23 : y2 ≤ y3) :
    (0 < cleanDerivLinCore (-(19 / 50 : ℝ)) (rho y2) (rho y3) (rho y1) y2 y3 y1 y5 y6 y4 ∨
     0 < -cleanDerivLinCore (-(19 / 50 : ℝ)) (rho y2) (rho y3) (rho y1) y2 y3 y1 y5 y6 y4 ∨
     0 < muCore (-(19 / 50 : ℝ)) y2 y3 y1 y5 y6 y4 ∨
     0 < uy2Core (-(19 / 50 : ℝ)) y2 y3 y1 y5 y6 y4) ∨
    (0 < cleanDerivLinCore (-(19 / 50 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4 y5 ∨
     0 < -cleanDerivLinCore (-(19 / 50 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4 y5 ∨
     0 < muCore (-(19 / 50 : ℝ)) y3 y1 y2 y6 y4 y5 ∨
     0 < uy2Core (-(19 / 50 : ℝ)) y3 y1 y2 y6 y4 y5) ∨
    0 < F54 y1 y2 y3 y4 y5 y6 := by
  by_cases h6le : y6 ≤ (47 / 20 : ℝ)
  · left; right; right; right
    exact uy2_54_slot1_y6le235 hb1 hb2 hb3 hb4 hb5 ⟨hb6.1, h6le⟩
  · by_cases h5le : y5 ≤ (47 / 20 : ℝ)
    · right; left; right; right; right
      rw [← uy2Core_swap2356]
      exact uy2_54_slot1_y6le235 hb1 hb3 hb2 hb4 hb6 ⟨hb5.1, h5le⟩
    · by_cases h2le : y2 ≤ (111 / 50 : ℝ)
      · by_cases h3le : y3 ≤ (111 / 50 : ℝ)
        · right; right
          exact s_54_corner5d hb1 ⟨hb2.1, h2le⟩ ⟨hb3.1, h3le⟩ hb4
            ⟨le_of_not_ge h5le, hb5.2⟩ ⟨le_of_not_ge h6le, hb6.2⟩ h23
        · right; left; right; right; right
          rw [← uy2Core_swap2356]
          exact uy2_54_slot1_y2ge222_y6ge235 hb1 ⟨le_of_not_ge h3le, hb3.2⟩ hb2 hb4 hb6 ⟨le_of_not_ge h5le, hb5.2⟩
      · left; right; right; right
        exact uy2_54_slot1_y2ge222_y6ge235 hb1 ⟨le_of_not_ge h2le, hb2.2⟩ hb3 hb4 hb5 ⟨le_of_not_ge h6le, hb6.2⟩

private theorem s_54_fermat_4d_y5lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ))
    (hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ))
    (hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (2 : ℝ)) (hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) :
    0 < cleanDerivLinCore (-(19 / 50 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4 y5 ∨
    0 < -cleanDerivLinCore (-(19 / 50 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4 y5 ∨
    0 < muCore (-(19 / 50 : ℝ)) y3 y1 y2 y6 y4 y5 ∨
    0 < uy2Core (-(19 / 50 : ℝ)) y3 y1 y2 y6 y4 y5 ∨
    0 < F54 y1 y2 y3 y4 y5 y6 := by
  right; right; right; left
  rw [← uy2Core_swap2356]
  exact uy2_54_slot1_y6le235 hb1 hb3 hb2 hb4 hb6 ⟨hb5.1, by linarith [hb5.2]⟩

private theorem s_54_fermat_4d_y5hi {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ))
    (hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ))
    (hb5 : (63 / 25 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) (hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) :
    0 < cleanDerivLinCore (-(19 / 50 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4 y5 ∨
    0 < -cleanDerivLinCore (-(19 / 50 : ℝ)) (rho y3) (rho y1) (rho y2) y3 y1 y2 y6 y4 y5 ∨
    0 < muCore (-(19 / 50 : ℝ)) y3 y1 y2 y6 y4 y5 ∨
    0 < uy2Core (-(19 / 50 : ℝ)) y3 y1 y2 y6 y4 y5 ∨
    0 < F54 y1 y2 y3 y4 y5 y6 := by
  by_cases h3le : y3 ≤ (111 / 50 : ℝ)
  · right; right; right; right
    exact s_54_y5hi4d hb1 hb2 ⟨hb3.1, h3le⟩ hb4 hb5 hb6
  · right; right; right; left
    rw [← uy2Core_swap2356]
    exact uy2_54_slot1_y2ge222_y6ge235 hb1 ⟨le_of_not_ge h3le, hb3.2⟩ hb2 hb4 hb6 ⟨by linarith [hb5.1], hb5.2⟩

private theorem s_54_face_3d_LL {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ))
    (hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ))
    (hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (2 : ℝ)) (hb6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ (2 : ℝ)) (h23 : y2 ≤ y3) :
    0 < F54 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hok : (boxW3_5451_LL_ok box_7863_y4_3_face3d_LL && treeTagsOkAt 0 okW3_hi0 tree_7863_y4_3_face3d_LL) = true := by
    decide +kernel
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hc, hu1, hu2, hu3, hea⟩ := condW3_hi0_of_box box_7863_y4_3_face3d_LL hok.1
  have hp := eulerTaum_pos_of_treeL2Plus_tagged ⟨0, 0⟩ ⟨(24691 : Int), 12499⟩
    (vec6 ⟨(-3533 : Int), 24999⟩ ⟨(-3533 : Int), 49999⟩ ⟨(-3533 : Int), 49999⟩
          ⟨(0 : Int), 0⟩ ⟨(-19 : Int), 49⟩ ⟨(-19 : Int), 49⟩)
    okW3_hi0 (fun k => k.val = 1 ∨ k.val = 2) (fun k => k.val = 0) none
    box_7863_y4_3_face3d_LL [(1, 2)] tree_7863_y4_3_face3d_LL
    hc hokW3_hi0 hu1 hu2 hu3 hea hok.2 (lpCert cert_7863_y4_3_face3d_LL) x
    (fun i => by
      fin_cases i <;> (dsimp [x, box_7863_y4_3_face3d_LL, tBox, vec6]; simp only [qrToQ_def]; norm_num)
      · exact hb1
      · exact hb2
      · exact hb3
      · exact hb4
      · exact hb5
      · exact hb6)
    (fun p hp => by simp at hp; subst hp; exact h23) trivial
  unfold eulerTaumTarget at hp
  simp only [Fin.sum_univ_six, vec6, x, qrToQ_def] at hp
  unfold F54; norm_num at hp ⊢; linarith

private theorem s_54_face_3d_LH {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ))
    (hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ))
    (hb5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ (2 : ℝ)) (hb6 : (63 / 25 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ)) :
    0 < F54 y1 y2 y3 y4 y5 y6 := by
  refine f54_pos_of_lo12_tree (b := box_7863_y4_3_face3d_LH) (sp := []) (t := tree_7863_y4_3_face3d_LH)
    (by decide +kernel) (lpCert cert_7863_y4_3_face3d_LH) ?_ (fun _ h => by cases h)
  intro i
  fin_cases i <;> (dsimp [box_7863_y4_3_face3d_LH, tBox, vec6]; simp only [qrToQ_def]; norm_num)
  · exact hb1
  · exact hb2
  · exact hb3
  · exact hb4
  · exact hb5
  · exact hb6

private theorem s_54_face_3d_HH {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ (63 / 25 : ℝ)) (hb2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ (63 / 25 : ℝ))
    (hb3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ (63 / 25 : ℝ)) (hb4 : (3 : ℝ) ≤ y4 ∧ y4 ≤ (3 : ℝ))
    (hb5 : (63 / 25 : ℝ) ≤ y5 ∧ y5 ≤ (63 / 25 : ℝ)) (hb6 : (63 / 25 : ℝ) ≤ y6 ∧ y6 ≤ (63 / 25 : ℝ))
    (h23 : y2 ≤ y3) : 0 < F54 y1 y2 y3 y4 y5 y6 := by
  refine f54_pos_of_lo12_tree (b := box_7863_y4_3_face3d_HH) (sp := [(1, 2)]) (t := tree_7863_y4_3_face3d_HH)
    (by decide +kernel) (lpCert cert_7863_y4_3_face3d_HH) ?_ (fun p hp => by simp at hp; subst hp; exact h23)
  intro i
  fin_cases i <;> (dsimp [box_7863_y4_3_face3d_HH, tBox, vec6]; simp only [qrToQ_def]; norm_num)
  · exact hb1
  · exact hb2
  · exact hb3
  · exact hb4
  · exact hb5
  · exact hb6

theorem F54_pos_at_3 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < F54 y1 y2 y3 3 y5 y6 := by
  have h4b : (2 : ℝ) ≤ 3 ∧ (3 : ℝ) ≤ 3 := ⟨by norm_num, le_rfl⟩
  have h_LL : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → 0 < F54 y1 a2 a3 3 2 2 := fun a2 a3 ha2 ha3 => by
    by_cases h23 : a2 ≤ a3
    · exact s_54_face_3d_LL h1 ha2 ha3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ h23
    · rw [← F54_sym]; exact s_54_face_3d_LL h1 ha3 ha2 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ (le_of_not_ge h23)
  have h_LH : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → 0 < F54 y1 a2 a3 3 2 (63 / 25) := fun a2 a3 ha2 ha3 =>
    s_54_face_3d_LH h1 ha2 ha3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  have h_HH : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → 0 < F54 y1 a2 a3 3 (63 / 25) (63 / 25) := fun a2 a3 ha2 ha3 => by
    by_cases h23 : a2 ≤ a3
    · exact s_54_face_3d_HH h1 ha2 ha3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ h23
    · rw [← F54_sym]; exact s_54_face_3d_HH h1 ha3 ha2 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ (le_of_not_ge h23)
  have h_edge_lo : ∀ a2 a3 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      0 < F54 y1 a2 a3 3 2 a6 := fun a2 a3 a6 ha2 ha3 ha6 =>
    face_pos_y6_edge (F := F54) (cLin := (-(19 / 50 : ℝ)))
      (C := (24691 / 12500 : ℝ) + (-(3533 / 25000 : ℝ)) * y1 + (-(3533 / 50000 : ℝ)) * a2 + (-(3533 / 50000 : ℝ)) * a3 + (-(19 / 50 : ℝ)) * 2)
      (by norm_num) (fun t6 => by unfold F54; ring) h1 ha2 ha3 h4b ⟨le_rfl, by norm_num⟩
      (h_LL a2 a3 ha2 ha3) (h_LH a2 a3 ha2 ha3)
      (fun t6 ht6 => s_54_fermat_4d_y5lo h1 ha2 ha3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ (Set.Ioo_subset_Icc_self ht6)) a6 ha6
  have h_edge_hi : ∀ a2 a3 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      0 < F54 y1 a2 a3 3 (63 / 25) a6 := fun a2 a3 a6 ha2 ha3 ha6 =>
    face_pos_y6_edge (F := F54) (cLin := (-(19 / 50 : ℝ)))
      (C := (24691 / 12500 : ℝ) + (-(3533 / 25000 : ℝ)) * y1 + (-(3533 / 50000 : ℝ)) * a2 + (-(3533 / 50000 : ℝ)) * a3 + (-(19 / 50 : ℝ)) * (63 / 25))
      (by norm_num) (fun t6 => by unfold F54; ring) h1 ha2 ha3 h4b ⟨by norm_num, le_rfl⟩
      (by rw [← F54_sym]; exact h_LH a3 a2 ha3 ha2) (h_HH a2 a3 ha2 ha3)
      (fun t6 ht6 => s_54_fermat_4d_y5hi h1 ha2 ha3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ (Set.Ioo_subset_Icc_self ht6)) a6 ha6
  refine face_pos_y56_square (F := F54) (cLin := (-(19 / 50 : ℝ)))
    (C := (24691 / 12500 : ℝ) + (-(3533 / 25000 : ℝ)) * y1 + (-(3533 / 50000 : ℝ)) * y2 + (-(3533 / 50000 : ℝ)) * y3)
    (by norm_num) (fun t5 t6 => by unfold F54; ring) h1 h2 h3 h4b ?_ ?_ y5 h5 y6 h6
  · intro t5 ht5 t6 ht6 hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact h_edge_lo y2 y3 t6 h2 h3 ht6
    · exact h_edge_hi y2 y3 t6 h2 h3 ht6
    · rw [← F54_sym]; exact h_edge_lo y3 y2 t5 h3 h2 ht5
    · rw [← F54_sym]; exact h_edge_hi y3 y2 t5 h3 h2 ht5
  · intro t5 ht5 t6 ht6
    by_cases h23 : y2 ≤ y3
    · exact s_54_fermat_5d_y56 h1 h2 h3 ⟨le_rfl, le_rfl⟩ (Set.Ioo_subset_Icc_self ht5) (Set.Ioo_subset_Icc_self ht6) h23
    · have hsw := s_54_fermat_5d_y56 h1 h3 h2 ⟨le_rfl, le_rfl⟩ (Set.Ioo_subset_Icc_self ht6) (Set.Ioo_subset_Icc_self ht5) (le_of_not_ge h23)
      rcases hsw with hd1 | hd2 | hF
      · right; left
        rcases hd1 with h | h | h | h
        · left; convert h using 1; unfold cleanDerivLinCore mPolyCore deltaY deltaX deltaX4 upsX; simp only [show (-(19 / 50 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]; ring
        · right; left; convert h using 1; unfold cleanDerivLinCore mPolyCore deltaY deltaX deltaX4 upsX; simp only [show (-(19 / 50 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]; ring
        · right; right; left; convert h using 1; unfold muCore mPolyCore mpPolyCore deltaY deltaX deltaX4; simp only [show (-(19 / 50 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]; ring
        · right; right; right; convert h using 1; unfold uy2Core mPolyCore mpPolyCore deltaY deltaX deltaX4; simp only [show (-(19 / 50 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]; ring
      · left
        rcases hd2 with h | h | h | h
        · left; convert h using 1; unfold cleanDerivLinCore mPolyCore deltaY deltaX deltaX4 upsX; simp only [show (-(19 / 50 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]; ring
        · right; left; convert h using 1; unfold cleanDerivLinCore mPolyCore deltaY deltaX deltaX4 upsX; simp only [show (-(19 / 50 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]; ring
        · right; right; left; convert h using 1; unfold muCore mPolyCore mpPolyCore deltaY deltaX deltaX4; simp only [show (-(19 / 50 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]; ring
        · right; right; right; convert h using 1; unfold uy2Core mPolyCore mpPolyCore deltaY deltaX deltaX4; simp only [show (-(19 / 50 : ℝ)) ≠ 0 by norm_num, ↓reduceIte]; ring
      · right; right; rwa [F54_sym] at hF

end Kepler.Nli.LpCompact.W3
