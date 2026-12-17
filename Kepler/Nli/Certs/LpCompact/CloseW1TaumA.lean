/-
Wave W1 Taum Closure Part A: `8282573160`, `7043724150_a_reduced_v2`, `1642527039`.
-/
module

public import Kepler.Nli.Certs.LpCompact.CloseW1TaumBase
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_1642527039_s1_clean_y5
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_1642527039_s2_dirty_y1
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_1642527039_s3_dirty_y2
public import Kepler.Nli.Certs.LpCompact.W1.Cert_nliLp_1642527039_s4_euler_1d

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

/-! ## 1. Fermat 4-Disjunction Elimination & `nliLp_8282573160` (`lpIneqStatement_051`) -/

private def fermatSlotCond (s : Fin 3) (c : ℝ) (x : Fin 6 → ℝ) : Prop :=
  0 < cleanDerivLinTarget s false c 0 x ∨ 0 < cleanDerivLinTarget s true c 0 x ∨
  0 < muTarget s c x ∨ 0 < uy2Target s c x

/-! ## 3. `nliLp_1642527039` (`lpIneqStatement_059`) -/

private theorem tags_1642_s2 : treeTagsOk (fun s => decide (s = 0 ∨ s = 2)) tree_nliLp_1642527039_s2_dirty_y1 = true := by decide +kernel
private theorem tags_1642_s3 : treeTagsOk (fun s => decide (s = 0 ∨ s = 1)) tree_nliLp_1642527039_s3_dirty_y2 = true := by decide +kernel
private theorem tags_1642_s4 : treeTagsOk (fun s => decide (s = 20)) tree_nliLp_1642527039_s4_euler_1d = true := by decide +kernel

theorem lpW1_1642527039 : lpIneqStatement_059 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hf1 : (2.0 : ℝ) = 2 := (by norm_num); have hf2 : (2.52 : ℝ) = 63 / 25 := (by norm_num); have hf3 : (3.0 : ℝ) = 3 := by norm_num
  have hf4 : (0.128 : ℝ) = 16 / 125 := (by norm_num); have hf5 : (0.053 : ℝ) = 53 / 1000 := (by norm_num); have hf6 : (2.75 : ℝ) / (2 : ℝ) = 11 / 8 := by norm_num
  simp only [hf1, hf2, hf3, hf4, hf5, hf6] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  have hy4' : 1414213562373 / 500000000000 ≤ y4 ∧ y4 ≤ 3 := ⟨le_trans lo5_le_sqrt8 hy4.1, hy4.2⟩
  have hy4_23 : 2 ≤ y4 ∧ y4 ≤ 3 := ⟨by linarith [hy4'.1], hy4.2⟩
  have hclean5 : ∀ a1 a2 a3 a5 a6 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) →
      (2 ≤ a5 ∧ a5 ≤ 63 / 25) → (2 ≤ a6 ∧ a6 ≤ 63 / 25) →
      taum a1 a2 a3 y4 2 a6 - 53 / 1000 * 2 ≤ taum a1 a2 a3 y4 a5 a6 - 53 / 1000 * a5 := by
    intro a1 a2 a3 a5 a6 b1 b2 b3 b5 b6
    have := tl_mono_y5 (-(53 / 1000 : ℝ)) a1 a2 a3 y4 2 a5 a6 (by linarith) (by linarith) (by linarith) (by norm_num) b5.1
      (fun q hq => deltaY_pos_252_30_4 b1 b2 b3 hy4_23 ⟨hq.1, le_trans hq.2 b5.2⟩ b6)
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, b5.2, b1.1, b3.1]) (by linarith [hq.1, b1.1, b3.2]) (by linarith [hq.1, b1.2, b3.1]))
      (fun q hq => by
        have hp := cleanDerivLin_pos_of_treeOK 1 false ⟨-53, 999⟩ ⟨0, 0⟩ (by decide) none _ [] _ (lpCert cert_nliLp_1642527039_s1_clean_y5)
          (vec6 a1 a2 a3 y4 q a6) (fun i => by fin_cases i <;> (dsimp [box_nliLp_1642527039_s1_clean_y5, tBox, vec6]; simp only [qrToQ_def]; norm_num <;> constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, hy4'.1, hy4'.2, hq.1, hq.2, b5.2, b6.1, b6.2])) (fun _ h => by cases h) trivial
        simp only [qrToQ_def] at hp; norm_num at hp; exact le_of_lt hp)
    linarith
  have hs1a := hclean5 y1 y2 y3 y5 y6 hy1 hy2 hy3 hy5 hy6
  have hs1b : taum y1 y2 y3 y4 2 2 - 53 / 1000 * 2 ≤ taum y1 y2 y3 y4 2 y6 - 53 / 1000 * y6 := by
    rw [taum_swap23 y1 y2 y3 y4 2 2, taum_swap23 y1 y2 y3 y4 2 y6]; exact hclean5 y1 y3 y2 y6 2 hy1 hy3 hy2 hy6 (by norm_num)
  have hs2 : taum 2 y2 y3 y4 2 2 ≤ taum y1 y2 y3 y4 2 2 := by
    have hcnd : LpDeltaTagCond box_nliLp_1642527039_s2_dirty_y1 (fun _ => False) (fun k => k = 0) :=
      ⟨fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_1642527039_s2_dirty_y1, tBox, vec6] at hi; simp only [qrToQ_def] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1]),
       fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_1642527039_s2_dirty_y1, tBox, vec6] at h0 h1' h2' h3' h4' h5'; simp only [qrToQ_def] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact deltaY_pos_252_30_4 h0 h1' h2' ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩,
       fun _ h => False.elim h,
       fun k hk x hx => by
         subst hk; have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
         dsimp [box_nliLp_1642527039_s2_dirty_y1, tBox, vec6] at h0 h1' h2' h3' h4' h5'; simp only [qrToQ_def] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
         dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine neg_one_lt_t_of_d4_neg (by first | linarith [h0.1] | linarith [h1'.1] | linarith [h2'.1] | linarith [h0] | linarith [h1'] | linarith [h2']) (deltaY_pos_252_30_4 h0 h1' h2' ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩) ?_
         exact deltaX4_lt_of_corners (S := 10000) (by norm_num) (cI := 0) (m := 51752) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 63504) (a4 := 79999) (b4 := 90000) (a5 := 40000) (b5 := 40000) (a6 := 40000) (b6 := 40000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2])⟩
    have hev := dirtyDeriv_pos_of_treeL2Plus_tagged 0 false ⟨0, 0⟩ _ (fun _ => False) (fun k => k = 0) none _ [(1, 2)] _ hcnd
      (fun t ht => by simp only [decide_eq_true_eq] at ht; rcases ht with rfl | rfl <;> decide) tags_1642_s2 (lpCert cert_nliLp_1642527039_s2_dirty_y1)
    have hm : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → a2 ≤ a3 → taumCombo 0 2 a2 a3 y4 2 2 ≤ taumCombo 0 y1 a2 a3 y4 2 2 := fun a2 a3 b2 b3 h23 =>
      tc_mono_y1 0 2 y1 a2 a3 y4 2 2 (by norm_num) (by linarith) (by linarith) hy1.1
        (fun q hq => deltaY_pos_252_30_4 ⟨hq.1, le_trans hq.2 hy1.2⟩ b2 b3 hy4_23 (by norm_num) (by norm_num))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith [hq.1, b2.1]) (by linarith [hq.2, hy1.2, b2.1]) (by linarith [hq.1, b2.2]))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by norm_num) (by linarith [hq.1, b3.1]) (by linarith [hq.2, hy1.2, b3.1]) (by linarith [hq.1, b3.2]))
        (fun q hq => by
          have hp := hev (vec6 q a2 a3 y4 2 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_1642527039_s2_dirty_y1, tBox, vec6]; simp only [qrToQ_def]; norm_num <;> constructor <;> linarith [hq.1, hq.2, hy1.2, b2.1, b2.2, b3.1, b3.2, hy4'.1, hy4'.2])) (fun p hp => by simp at hp; subst hp; exact h23) trivial
          simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, vec6, qrToQ_def] at hp; norm_num at hp; exact hp)
    by_cases h23 : y2 ≤ y3
    · simpa [taumCombo] using hm y2 y3 hy2 hy3 h23
    · rw [taum_swap23 2 y2 y3 y4 2 2, taum_swap23 y1 y2 y3 y4 2 2]; simpa [taumCombo] using hm y3 y2 hy3 hy2 (le_of_not_ge h23)
  have hs3 : taum 2 2 2 y4 2 2 ≤ taum 2 y2 y3 y4 2 2 := by
    have hcnd : LpDeltaTagCond box_nliLp_1642527039_s3_dirty_y2 (fun k => k = 1) (fun _ => False) :=
      ⟨fun x hx i => by have hi := hx i; fin_cases i <;> (dsimp [box_nliLp_1642527039_s3_dirty_y2, tBox, vec6] at hi; simp only [qrToQ_def] at hi; norm_num at hi; dsimp only; simp only [fin6_val]; linarith [hi.1]),
       fun x hx => by have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5; dsimp [box_nliLp_1642527039_s3_dirty_y2, tBox, vec6] at h0 h1' h2' h3' h4' h5'; simp only [qrToQ_def] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'; exact deltaY_pos_252_30_4 ⟨by linarith [h0.1], by linarith [h0.2]⟩ h1' h2' ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩,
       fun k hk x hx => by
         subst hk; have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
         dsimp [box_nliLp_1642527039_s3_dirty_y2, tBox, vec6] at h0 h1' h2' h3' h4' h5'; simp only [qrToQ_def] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
         dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; refine t_lt_one_of_d4_pos (by first | linarith [h0.1] | linarith [h1'.1] | linarith [h2'.1] | linarith [h0] | linarith [h1'] | linarith [h2']) (deltaY_pos_252_30_4 ⟨by linarith [h0.1], by linarith [h0.2]⟩ h1' h2' ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'.1], by linarith [h4'.2]⟩ ⟨by linarith [h5'.1], by linarith [h5'.2]⟩) ?_
         exact deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 63504) (a2 := 40000) (b2 := 63504) (a3 := 40000) (b3 := 40000) (a4 := 40000) (b4 := 40000) (a5 := 40000) (b5 := 40000) (a6 := 79999) (b6 := 90000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h1'.1, h1'.2]) (by push_cast; constructor <;> nlinarith [h2'.1, h2'.2]) (by push_cast; constructor <;> nlinarith [h0.1, h0.2]) (by push_cast; constructor <;> nlinarith [h4'.1, h4'.2]) (by push_cast; constructor <;> nlinarith [h5'.1, h5'.2]) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]),
       fun _ h => False.elim h⟩
    have hev := dirtyDeriv_pos_of_treeL2Plus_tagged 1 false ⟨0, 0⟩ _ (fun k => k = 1) (fun _ => False) none _ [] _ hcnd
      (fun t ht => by simp only [decide_eq_true_eq] at ht; rcases ht with rfl | rfl <;> decide) tags_1642_s3 (lpCert cert_nliLp_1642527039_s3_dirty_y2)
    have hstep : ∀ a2 a3, (2 ≤ a2 ∧ a2 ≤ 63 / 25) → (2 ≤ a3 ∧ a3 ≤ 63 / 25) → taum 2 2 a3 y4 2 2 ≤ taum 2 a2 a3 y4 2 2 := fun a2 a3 b2 b3 => by
      simpa [taumCombo] using tc_mono_y2 0 2 2 a2 a3 y4 2 2 (by norm_num) (by norm_num) (by linarith) b2.1
        (fun q hq => deltaY_pos_252_30_4 (by norm_num) ⟨hq.1, le_trans hq.2 b2.2⟩ b3 hy4_23 (by norm_num) (by norm_num))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by linarith) (by linarith [hy4_23.1]) (by linarith [hq.1, b3.1, hy4_23.2]) (by linarith [hq.2, b2.2, b3.1, hy4_23.1]) (by linarith [hq.1, b3.2, hy4_23.1]))
        (fun q hq => upsX_pos_tri (by linarith [hq.1]) (by norm_num) (by norm_num) (by linarith [hq.1]) (by linarith [hq.2, b2.2]) (by linarith [hq.1]))
        (fun q hq => by
          have hp := hev (vec6 2 q a3 y4 2 2) (fun i => by fin_cases i <;> (dsimp [box_nliLp_1642527039_s3_dirty_y2, tBox, vec6]; simp only [qrToQ_def]; norm_num <;> constructor <;> linarith [hq.1, hq.2, b2.2, b3.1, b3.2, hy4'.1, hy4'.2])) (fun _ h => by cases h) trivial
          simp only [dirtyDerivTarget, Bool.false_eq_true, ↓reduceIte, vec6, qrToQ_def] at hp; norm_num at hp; exact hp)
    have := hstep y2 y3 hy2 hy3
    have : taum 2 2 2 y4 2 2 ≤ taum 2 2 y3 y4 2 2 := by rw [taum_swap23 2 2 2 y4 2 2, taum_swap23 2 2 y3 y4 2 2]; exact hstep y3 2 hy3 (by norm_num)
    linarith
  have hs4 : 0 < taum 2 2 2 y4 2 2 + 583 / 8000 * y4 - 53 / 1000 * 2 - 53 / 1000 * 2 - 976973013727501 / 8000000000000000 := by
    have hmem : ∀ x, (tBox box_nliLp_1642527039_s4_euler_1d).mem x → x 0 = 2 ∧ x 1 = 2 ∧ x 2 = 2 ∧ (1414213562373 / 500000000000 ≤ x 3 ∧ x 3 ≤ 3) ∧ x 4 = 2 ∧ x 5 = 2 := fun x hx => by
      have h0 := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3; have h4' := hx 4; have h5' := hx 5
      dsimp [box_nliLp_1642527039_s4_euler_1d, tBox, vec6] at h0 h1' h2' h3' h4' h5'; simp only [qrToQ_def] at h0 h1' h2' h3' h4' h5'; norm_num at h0 h1' h2' h3' h4' h5'
      exact ⟨by linarith [h0.1, h0.2], by linarith [h1'.1, h1'.2], by linarith [h2'.1, h2'.2], h3', by linarith [h4'.1, h4'.2], by linarith [h5'.1, h5'.2]⟩
    have hcnd : LpDeltaTagCond box_nliLp_1642527039_s4_euler_1d (fun k => k = 1 ∨ k = 2) (fun _ => False) :=
      ⟨fun x hx i => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; fin_cases i <;> (dsimp only; simp only [fin6_val]; first | linarith [h0] | linarith [h1'] | linarith [h2'] | linarith [h3'.1] | linarith [h4'] | linarith [h5']),
       fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact deltaY_pos_252_30_4 ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩,
       fun k hk x hx => by
         have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx
         have hD : 0 < deltaXY x := deltaY_pos_252_30_4 ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩
         rcases hk with rfl | rfl
         · dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; exact t_lt_one_of_d4_pos (by linarith [h1']) hD (deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 40000) (a2 := 40000) (b2 := 40000) (a3 := 40000) (b3 := 40000) (a4 := 40000) (b4 := 40000) (a5 := 40000) (b5 := 40000) (a6 := 79999) (b6 := 90000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h1']) (by push_cast; constructor <;> nlinarith [h2']) (by push_cast; constructor <;> nlinarith [h0]) (by push_cast; constructor <;> nlinarith [h4']) (by push_cast; constructor <;> nlinarith [h5']) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]))
         · dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]; exact t_lt_one_of_d4_pos (by linarith [h2']) hD (deltaX4_gt_of_corners (S := 10000) (by norm_num) (cI := 0) (a1 := 40000) (b1 := 40000) (a2 := 40000) (b2 := 40000) (a3 := 40000) (b3 := 40000) (a4 := 40000) (b4 := 40000) (a5 := 79999) (b5 := 90000) (a6 := 40000) (b6 := 40000) (by norm_num) (by decide +kernel) (by push_cast; constructor <;> nlinarith [h2']) (by push_cast; constructor <;> nlinarith [h0]) (by push_cast; constructor <;> nlinarith [h1']) (by push_cast; constructor <;> nlinarith [h5']) (by push_cast; constructor <;> nlinarith [h3'.1, h3'.2]) (by push_cast; constructor <;> nlinarith [h4'])),
       fun _ h => False.elim h⟩
    have hp := eulerTaum_pos_of_treeL2Plus_tagged ⟨0, 0⟩ ⟨-976973013727501, 7999999999999999⟩
      (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨583, 7999⟩ ⟨-53, 999⟩ ⟨-53, 999⟩) (fun s => decide (s = 20))
      (fun k => k = 1 ∨ k = 2) (fun _ => False) none _ [] _ hcnd (fun s hs => by simp only [decide_eq_true_eq] at hs; subst hs; decide)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩).1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩).2.1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩).2.2.1)
      (fun x hx => by have ⟨h0,h1',h2',h3',h4',h5'⟩ := hmem x hx; exact (eulerAux_y4_wide ⟨by linarith [h0], by linarith [h0]⟩ ⟨by linarith [h1'], by linarith [h1']⟩ ⟨by linarith [h2'], by linarith [h2']⟩ ⟨by linarith [h3'.1], h3'.2⟩ ⟨by linarith [h4'], by linarith [h4']⟩ ⟨by linarith [h5'], by linarith [h5']⟩).2.2.2)
      tags_1642_s4 (lpCert cert_nliLp_1642527039_s4_euler_1d) (vec6 2 2 2 y4 2 2)
      (fun i => by fin_cases i <;> (dsimp [box_nliLp_1642527039_s4_euler_1d, tBox, vec6]; simp only [qrToQ_def]; norm_num <;> exact hy4')) (fun _ h => by cases h) trivial
    simp only [eulerTaumTarget, Fin.sum_univ_six, vec6, qrToQ_def] at hp; norm_num at hp; linarith
  have hs8 := sqrt8_le_hi; linarith

end Kepler.Nli.LpCompact.CloseW1
