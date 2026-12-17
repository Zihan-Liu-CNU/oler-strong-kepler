/-
Wave W1 Taum Closure Part B: `6944699408_a_reduced`, `4240815464_a_reduced`, `3862621143_front`, `8082208587`.
-/
module

public import Kepler.Nli.Certs.LpCompact.CloseW1TaumBase
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_8082208587_s1_clean_y4
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_8082208587_s2_clean_y5
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_8082208587_s3_dirty_y2
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_8082208587_s4_euler_1d

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Assembly (lpIneqStatement_051 lpIneqStatement_117 lpIneqStatement_059
  lpIneqStatement_116 lpIneqStatement_107 lpIneqStatement_097 lpIneqStatement_069)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open Kepler.Nli.LpCompact.W1
open Filter
open scoped BigOperators Topology

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ## 4. Shared 7-Stage Pipeline (`6944699408_a_reduced` & `4240815464_a_reduced`) -/

/-! ## 6. `nliLp_8082208587` (`lpIneqStatement_069`) -/

private theorem tags_8082_s3 : treeTagsOk (fun s => decide (s = 0)) tree_nliLp_8082208587_s3_dirty_y2 = true := by decide +kernel

theorem lpW1_8082208587 : lpIneqStatement_069 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hf1 : (2.0 : ℝ) = 2 := (by norm_num); have hf2 : (2.52 : ℝ) = 63 / 25 := (by norm_num); have hf3 : (0.2759 : ℝ) = 2759 / 10000 := by norm_num
  simp only [hf1, hf2, hf3] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hy5' : 63 / 25 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000 := ⟨hy5.1, le_trans hy5.2 sqrt8_le_hi⟩
  have hy6' : 63 / 25 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000 := ⟨hy6.1, le_trans hy6.2 sqrt8_le_hi⟩
  have hs1 : taum y1 y2 y3 2 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 := by
    have hm : ∀ a2 a3 a5 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 →
        (63 / 25 ≤ a5 ∧ a5 ≤ 2828427124747 / 1000000000000) → (63 / 25 ≤ a6 ∧ a6 ≤ 2828427124747 / 1000000000000) →
        taum y1 a2 a3 2 a5 a6 ≤ taum y1 a2 a3 y4 a5 a6 := fun a2 a3 a5 a6 b2 b3 h23 b5 b6 => by
      simpa [taumCombo] using tc_mono_y4 0 y1 a2 a3 2 y4 a5 a6 (by linarith) (by linarith) (by linarith) (by norm_num) hy4.1
        (fun q hq => deltaY_pos_252_s8_56 hy1 b2 b3 ⟨hq.1, le_trans hq.2 hy4.2⟩ ⟨by linarith [b5.1], b5.2⟩ ⟨by linarith [b6.1], b6.2⟩)
        (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, hy4.2, b2.1, b3.1]) (by linarith [hq.1, b2.1, b3.2]) (by linarith [hq.1, b2.2, b3.1]))
        (fun q hq => by
          have hp := cleanDeriv_pos_of_treeOK 0 false ⟨0, 0⟩ none _ [(1, 2)] _ (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_8082208587_s1_clean_y4, tBox, vec6] at hi; simp only [qrToQ_def] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1])) (lpCert cert_nliLp_8082208587_s1_clean_y4)
            (vec6 y1 a2 a3 q a5 a6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8082208587_s1_clean_y4, tBox, vec6]; simp only [qrToQ_def]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, b2.1, b2.2, b3.1, b3.2, hq.1, hq.2, hy4.2, b5.1, b5.2, b6.1, b6.2])) (fun p hp => by simp at hp; subst hp; exact h23) trivial
          simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, vec6, qrToQ_def] at hp; norm_num at hp; simpa using hp)
    by_cases h23 : y2 ≤ y3
    · exact hm y2 y3 y5 y6 hy2 hy3 h23 hy5' hy6'
    · rw [taum_swap23 y1 y2 y3 2 y5 y6, taum_swap23 y1 y2 y3 y4 y5 y6]; exact hm y3 y2 y6 y5 hy3 hy2 (le_of_not_ge h23) hy6' hy5'
  have hs2 : taum y1 y2 y3 2 (63 / 25) (63 / 25) ≤ taum y1 y2 y3 2 y5 y6 := by
    have hstep : ∀ a2 a3 a5 a6, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
        (63 / 25 ≤ a5 ∧ a5 ≤ 2828427124747 / 1000000000000) → (63 / 25 ≤ a6 ∧ a6 ≤ 2828427124747 / 1000000000000) →
        taum y1 a2 a3 2 (63 / 25) a6 ≤ taum y1 a2 a3 2 a5 a6 := fun a2 a3 a5 a6 b2 b3 b5 b6 => by
      simpa [taumCombo] using tc_mono_y5 0 y1 a2 a3 2 (63 / 25) a5 a6 (by linarith) (by linarith) (by linarith) (by norm_num) b5.1
        (fun q hq => deltaY_pos_252_s8_56 hy1 b2 b3 (by norm_num) ⟨by linarith [hq.1], le_trans hq.2 b5.2⟩ ⟨by linarith [b6.1], b6.2⟩)
        (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, b5.2, hy1.1, b3.1]) (by linarith [hq.1, hy1.1, b3.2]) (by linarith [hq.1, hy1.2, b3.1]))
        (fun q hq => by
          have hp := cleanDeriv_pos_of_treeOK 1 false ⟨0, 0⟩ none _ [] _ (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_8082208587_s2_clean_y5, tBox, vec6] at hi; simp only [qrToQ_def] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1])) (lpCert cert_nliLp_8082208587_s2_clean_y5)
            (vec6 y1 a2 a3 2 q a6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8082208587_s2_clean_y5, tBox, vec6]; simp only [qrToQ_def]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, b2.1, b2.2, b3.1, b3.2, hq.1, hq.2, b5.2, b6.1, b6.2])) (fun _ h => by cases h) trivial
          simp only [cleanDerivTarget, Bool.false_eq_true, ↓reduceIte, Fin.val_one, vec6, qrToQ_def] at hp; norm_num at hp; simpa using hp)
    have := hstep y2 y3 y5 y6 hy2 hy3 hy5' hy6'
    have : taum y1 y2 y3 2 (63 / 25) (63 / 25) ≤ taum y1 y2 y3 2 (63 / 25) y6 := by rw [taum_swap23 y1 y2 y3 2 (63 / 25) (63 / 25), taum_swap23 y1 y2 y3 2 (63 / 25) y6]; exact hstep y3 y2 y6 (63 / 25) hy3 hy2 hy6' (by norm_num)
    linarith
  have hs3 : taum y1 2 2 2 (63 / 25) (63 / 25) ≤ taum y1 y2 y3 2 (63 / 25) (63 / 25) := by
    have hcnd : LpDeltaTagCond box_nliLp_8082208587_s3_dirty_y2 (fun _ => False) (fun _ => False) :=
      ⟨fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_8082208587_s3_dirty_y2, tBox, vec6] at hi; simp only [qrToQ_def] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1]),
       fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_8082208587_s3_dirty_y2, tBox, vec6] at h0 h1' h2' h3' h4' h5'; simp only [qrToQ_def] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact deltaY_pos_252_30_4 h0 h1' h2' ⟨by linarith [h3'.1], by linarith [h3'.2]⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩,
       fun _ h => False.elim h, fun _ h => False.elim h⟩
    have hev := dirtyDeriv_pos_of_treeL2Plus_tagged 1 false ⟨0, 0⟩ _ (fun _ => False) (fun _ => False) none _ [] _ hcnd
      (fun t ht => by simp only [decide_eq_true_eq] at ht; subst ht; decide) tags_8082_s3 (lpCert cert_nliLp_8082208587_s3_dirty_y2)
    have hstep : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → taum y1 2 a3 2 (63 / 25) (63 / 25) ≤ taum y1 a2 a3 2 (63 / 25) (63 / 25) := fun a2 a3 b2 b3 => by
      simpa [taumCombo] using tc_mono_y2 0 y1 2 a2 a3 2 (63 / 25) (63 / 25) (by linarith) (by norm_num) (by linarith) b2.1
        (fun q hq => deltaY_pos_252_30_4 hy1 ⟨hq.1, le_trans hq.2 b2.2⟩ b3 (by norm_num) (by norm_num) (by norm_num))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith [hq.1, b3.1]) (by linarith [hq.2, b2.2, b3.1]) (by linarith [hq.1, b3.2]))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith [hq.1, hy1.1]) (by linarith [hq.2, b2.2, hy1.1]) (by linarith [hq.1, hy1.2]))
        (fun q hq => by
          have hp := hev (vec6 y1 q a3 2 (63 / 25) (63 / 25)) (fun i => by fin_cases i <;> (dsimp [box_nliLp_8082208587_s3_dirty_y2, tBox, vec6]; simp only [qrToQ_def]; norm_num <;> constructor <;> linarith [hy1.1, hy1.2, hq.1, hq.2, b2.2, b3.1, b3.2])) (fun _ h => by cases h) trivial
          simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, vec6, qrToQ_def] at hp; norm_num at hp; exact hp)
    have := hstep y2 y3 hy2 hy3
    have : taum y1 2 2 2 (63 / 25) (63 / 25) ≤ taum y1 2 y3 2 (63 / 25) (63 / 25) := by rw [taum_swap23 y1 2 2 2 (63 / 25) (63 / 25), taum_swap23 y1 2 y3 2 (63 / 25) (63 / 25)]; exact hstep y3 2 hy3 (by norm_num)
    linarith
  have hs4 : 0 < taum y1 2 2 2 (63 / 25) (63 / 25) - 2759 / 10000 := by
    have hp := eulerTaum_pos_on_sub252
      (fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_8082208587_s4_euler_1d, tBox, vec6] at hi ⊢; simp only [qrToQ_def] at hi ⊢; norm_num at hi; exact ⟨by linarith [hi.1], by linarith [hi.2]⟩))
      (lpCert cert_nliLp_8082208587_s4_euler_1d) (x := vec6 y1 2 2 2 (63 / 25) (63 / 25))
      (fun i => by fin_cases i <;> (dsimp [box_nliLp_8082208587_s4_euler_1d, tBox, vec6]; simp only [qrToQ_def]; norm_num <;> exact hy1)) (fun _ h => by cases h)
    simp only [Fin.sum_univ_six, vec6, qrToQ_def] at hp; norm_num at hp; linarith
  linarith

end Kepler.Nli.LpCompact.CloseW1
