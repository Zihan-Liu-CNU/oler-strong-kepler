/-
Wave W2 Taum closure for `nliLp_7931207804` (`lpIneqStatement_066`).
-/
module

public import Kepler.Nli.Certs.LpCompact.W2.CloseW2TaumBase
public import Kepler.Nli.Engines.FermatPoly.Sound
public import Kepler.Nli.Certs.LpCompact.W2.Cert_R3_7931_uy2_6d_y5
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_fermat_4d_252_252_S0
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_fermat_4d_252_252_S1
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_fermat_4d_252_252_S2
public import Kepler.Nli.Certs.LpCompact.W2.Cert_R3_7931_4d_252_252_y1ge226
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_face_3d_252_252_lo
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_face_3d_252_252_hi_S0
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_face_3d_252_252_hi_S1
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_fermat_4d_252_s8_S0
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_fermat_4d_252_s8_S1
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_fermat_4d_252_s8_S2
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_fermat_4d_252_s8_S3
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_fermat_4d_252_s8_S4
public import Kepler.Nli.Certs.LpCompact.W2.Cert_R3_7931_4d_252_s8_y1ge226
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_face_3d_252_s8_lo_S0
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_face_3d_252_s8_lo_S1
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_face_3d_252_s8_lo_S2
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_face_3d_252_s8_hi
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_fermat_4d_s8_s8_S0
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_fermat_4d_s8_s8_S1
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_face_3d_s8_s8_lo
public import Kepler.Nli.Certs.LpCompact.W2.Cert_nliLp_7931207804_face_3d_s8_s8_hi

@[expose] public section

namespace Kepler.Nli.LpCompact.W2

open OxI
open Kepler.Text
open Kepler.Assembly (lpIneqStatement_066 lpIneqStatement_075)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 deltaXY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.FermatPoly
open Kepler.Nli.LpCompact
open Filter
open scoped Topology BigOperators

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

private noncomputable def F79 (y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  taum y1 y2 y3 y4 y5 y6 + (2083 / 1000 : ℝ) +
    ((59 / 2000 : ℝ) * y1 + (-(389 / 5000 : ℝ)) * y2 + (-(389 / 5000 : ℝ)) * y3 +
     (-(37 / 100 : ℝ)) * y4 + (-(27 / 100 : ℝ)) * y5 + (-(27 / 100 : ℝ)) * y6)

private theorem F79_sym (y1 y2 y3 y4 y5 y6 : ℝ) :
    F79 y1 y3 y2 y4 y6 y5 = F79 y1 y2 y3 y4 y5 y6 := by
  unfold F79; rw [taum_swap23]; ring

private def ok79 (sig : Nat) : Bool :=
  (sig % 4 ≤ 1) && ((sig / 4) % 4 == 0) && ((sig / 16) % 4 == 0)

private def boxIn79B (b : CBox6) : Bool :=
  qrLeB qr2 (b.lo 0) && qrLeB (b.hi 0) qr252 &&
  qrLeB qr2 (b.lo 1) && qrLeB (b.hi 1) qr252 &&
  qrLeB qr2 (b.lo 2) && qrLeB (b.hi 2) qr252 &&
  qrLeB qr2 (b.lo 3) && qrLeB (b.hi 3) qr252 &&
  qrLeB qr252 (b.lo 4) && qrLeB (b.hi 4) qrS8Hi &&
  qrLeB qr252 (b.lo 5) && qrLeB (b.hi 5) qrS8Hi

private theorem boxIn79B_sound (b : CBox6) (hb : boxIn79B b = true) :
    ∀ x, (tBox b).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      (2 ≤ x 3 ∧ x 3 ≤ 63 / 25) ∧
      (63 / 25 ≤ x 4 ∧ x 4 ≤ 2828427124747 / 1000000000000) ∧
      (63 / 25 ≤ x 5 ∧ x 5 ≤ 2828427124747 / 1000000000000) := by
  unfold boxIn79B at hb
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l0, u0⟩, l1⟩, u1⟩, l2⟩, u2⟩, l3⟩, u3⟩, l4⟩, u4⟩, l5⟩, u5⟩ := hb
  have hl0 := qrLeB_sound _ _ l0; rw [qr2_val] at hl0
  have hu0 := qrLeB_sound _ _ u0; rw [qr252_val] at hu0
  have hl1 := qrLeB_sound _ _ l1; rw [qr2_val] at hl1
  have hu1 := qrLeB_sound _ _ u1; rw [qr252_val] at hu1
  have hl2 := qrLeB_sound _ _ l2; rw [qr2_val] at hl2
  have hu2 := qrLeB_sound _ _ u2; rw [qr252_val] at hu2
  have hl3 := qrLeB_sound _ _ l3; rw [qr2_val] at hl3
  have hu3 := qrLeB_sound _ _ u3; rw [qr252_val] at hu3
  have hl4 := qrLeB_sound _ _ l4; rw [qr252_val] at hl4
  have hu4 := qrLeB_sound _ _ u4; rw [qrS8Hi_val] at hu4
  have hl5 := qrLeB_sound _ _ l5; rw [qr252_val] at hl5
  have hu5 := qrLeB_sound _ _ u5; rw [qrS8Hi_val] at hu5
  intro x hx
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
  dsimp [tBox] at h0 h1 h2 h3 h4 h5 hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 hl5 hu5; simp only [qrToQ_def] at h0 h1 h2 h3 h4 h5 hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3 hl4 hu4 hl5 hu5
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem hok79 : ∀ sig, ok79 sig = true →
    (sig % 4 = 1 → (0 : Fin 3).val = 0) ∧ (sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → False) ∧
    ((sig / 4) % 4 = 1 → (1 : Fin 3).val = 0) ∧ ((sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → False) ∧
    ((sig / 16) % 4 = 1 → (2 : Fin 3).val = 0) ∧ ((sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 → False) := by
  intro sig h
  simp only [ok79, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

private theorem cond79_of_box (b : CBox6) (hbok : boxIn79B b = true) :
    LpDeltaTagCond b (fun k => k.val = 0) (fun _ => False) ∧
    (∀ x, (tBox b).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) ∧
    (∀ x, (tBox b).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)) ∧
    (∀ x, (tBox b).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)) ∧
    (∀ x, (tBox b).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
  have hb := boxIn79B_sound b hbok
  have hD : ∀ x, (tBox b).mem x → 0 < deltaXY x := fun x hx => by
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb x hx
    exact deltaY_pos_252_s8_56 h0 h1 h2 h3 ⟨by linarith, h4.2⟩ ⟨by linarith, h5.2⟩
  refine ⟨⟨?_, hD, ?_, fun _ hf => False.elim hf⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx i; obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb x hx; fin_cases i <;> (dsimp only; simp only [fin6_val]; linarith)
  · intro k hk x hx
    have hk0 : k = 0 := Fin.ext hk; subst hk0
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb x hx
    dsimp only [cycPerm, Fin.val_zero, Fin.val_one, Fin.val_two]; simp only [show (0 : Nat) < 6 by decide, show (1 : Nat) < 6 by decide, show (2 : Nat) < 6 by decide, show (3 : Nat) < 6 by decide, show (4 : Nat) < 6 by decide, show (5 : Nat) < 6 by decide, ↓reduceDIte, fin6_val]
    exact t_lt_one_of_d4_pos (by linarith) (hD x hx) (deltaX4_pos_7931_k0 h0 h1 h2 h3 h4 h5)
  · intro x hx; obtain ⟨h0, h1, _, _, _, h5⟩ := hb x hx; exact upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · intro x hx; obtain ⟨_, h1, h2, h3, _, _⟩ := hb x hx; exact upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · intro x hx; obtain ⟨h0, _, h2, _, h4, _⟩ := hb x hx; exact upsX_pos_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · intro x hx; obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hb x hx
    exact twoEulerAY_pos_wide h0 h1 h2 ⟨h3.1, by linarith⟩ ⟨by linarith, h4.2⟩ ⟨by linarith, h5.2⟩

private theorem euler79_of_box (b : CBox6) (sp : List (Fin 6 × Fin 6)) (t : LpTreeL2Plus)
    (hok : (boxIn79B b && treeTagsOkAt 0 ok79 t) = true)
    (hchk : CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩)] none sp b t)
    {y1 y2 y3 y4 y5 y6 : ℝ} (hmem : (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6))
    (hsym : ∀ p ∈ sp, vec6 y1 y2 y3 y4 y5 y6 p.1 ≤ vec6 y1 y2 y3 y4 y5 y6 p.2) :
    0 < F79 y1 y2 y3 y4 y5 y6 := by
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hc, hu1, hu2, hu3, hea⟩ := cond79_of_box b hok.1
  have hp := eulerTaum_pos_of_treeL2Plus_tagged ⟨0, 0⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩)
    ok79 (fun k => k.val = 0) (fun _ => False) none b sp t hc hok79 hu1 hu2 hu3 hea hok.2 hchk _ hmem hsym trivial
  unfold eulerTaumTarget at hp
  simp only [Fin.sum_univ_six, vec6, qrToQ_def] at hp
  norm_num at hp
  unfold F79; linarith

private theorem fermat79_of_box (b : CBox6) (sp : List (Fin 6 × Fin 6)) (t : LpTreeL2Plus)
    (hok : (boxIn79B b && treeTagsOkAt 4 ok79 t) = true)
    (hchk : CheckLpTreeOK
      [mkCleanDerivLinAdapter 0 false ⟨(-37 : Int), 99⟩ ⟨0, 0⟩,
       mkCleanDerivLinAdapter 0 true ⟨(-37 : Int), 99⟩ ⟨0, 0⟩,
       mkMuAdapter 0 ⟨(-37 : Int), 99⟩,
       mkUy2Adapter 0 ⟨(-37 : Int), 99⟩,
       mkEulerTaumAdapter ⟨0, 0⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩)] none sp b t)
    {y1 y2 y3 y4 y5 y6 : ℝ} (hmem : (tBox b).mem (vec6 y1 y2 y3 y4 y5 y6))
    (hsym : ∀ p ∈ sp, vec6 y1 y2 y3 y4 y5 y6 p.1 ≤ vec6 y1 y2 y3 y4 y5 y6 p.2) :
    0 < cleanDerivLinCore (-(37 / 100 : ℝ)) (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 ∨
    0 < -cleanDerivLinCore (-(37 / 100 : ℝ)) (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 ∨
    0 < muCore (-(37 / 100 : ℝ)) y1 y2 y3 y4 y5 y6 ∨
    0 < uy2Core (-(37 / 100 : ℝ)) y1 y2 y3 y4 y5 y6 ∨
    0 < F79 y1 y2 y3 y4 y5 y6 := by
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hc, hu1, hu2, hu3, hea⟩ := cond79_of_box b hok.1
  have hcl : (qrToQ ⟨(-37 : Int), 99⟩ : ℝ) = -(37 / 100 : ℝ) := by
    simp only [qrToQ_def]; norm_num
  have hp := fermat5_slot0_disj_of_tree ⟨(-37 : Int), 99⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩) (by decide)
    ok79 (fun k => k.val = 0) (fun _ => False) b sp t hc hok79 hu1 hu2 hu3 hea hok.2 hchk _ hmem hsym
  rcases hp with h | h | h | h | h
  · left; simpa [cleanDerivLinTarget, vec6, hcl] using h
  · right; left; simpa [cleanDerivLinTarget, vec6, hcl] using h
  · right; right; left; simpa [muTarget, vec6, hcl] using h
  · right; right; right; left; simpa [uy2Target, vec6, hcl] using h
  · right; right; right; right
    unfold eulerTaumTarget at h
    simp only [Fin.sum_univ_six, vec6, qrToQ_def] at h
    norm_num at h
    unfold F79; linarith

private theorem s0_79_uy2 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 63 / 25 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (hb6 : 63 / 25 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) :
    0 < uy2Core (-(27 / 100 : ℝ)) y2 y3 y1 y5 y6 y4 := by
  have hcl : (qrToQ cLin_R3_7931_uy2_6d_y5 : ℝ) = -(27 / 100 : ℝ) := by
    dsimp [cLin_R3_7931_uy2_6d_y5]; simp only [qrToQ_def]; norm_num
  have hmem : (tBox box_R3_7931_uy2_6d_y5).mem (vec6 y1 y2 y3 y4 y5 y6) := fun i => by
    fin_cases i <;> (dsimp [box_R3_7931_uy2_6d_y5, tBox, vec6]; simp only [qrToQ_def]; norm_num)
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact ⟨hb5.1, by linarith [hb5.2]⟩
    · exact ⟨hb6.1, by linarith [hb6.2]⟩
  have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
    deltaY_pos_252_s8_56 hb1 hb2 hb3 hb4 ⟨by linarith [hb5.1], hb5.2⟩ ⟨by linarith [hb6.1], hb6.2⟩
  have hp := checkFermatTree_sound 1 cLin_R3_7931_uy2_6d_y5 sym_R3_7931_uy2_6d_y5
    box_R3_7931_uy2_6d_y5 tree_R3_7931_uy2_6d_y5 cert_R3_7931_uy2_6d_y5
    (vec6 y1 y2 y3 y4 y5 y6) hmem (fun _ h => by cases h) (by simpa [vec6] using hD)
  simpa [uy2Target, vec6, hcl] using hp

private theorem s1_79_fermat_252_252 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 63 / 25 ≤ y5 ∧ y5 ≤ 63 / 25) (hb6 : 63 / 25 ≤ y6 ∧ y6 ≤ 63 / 25) (h23 : y2 ≤ y3) :
    0 < cleanDerivLinCore (-(37 / 100 : ℝ)) (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 ∨
    0 < -cleanDerivLinCore (-(37 / 100 : ℝ)) (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 ∨
    0 < muCore (-(37 / 100 : ℝ)) y1 y2 y3 y4 y5 y6 ∨
    0 < uy2Core (-(37 / 100 : ℝ)) y1 y2 y3 y4 y5 y6 ∨
    0 < F79 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), (boxIn79B b && treeTagsOkAt 4 ok79 t) = true →
      CheckLpTreeOK [mkCleanDerivLinAdapter 0 false ⟨(-37 : Int), 99⟩ ⟨0, 0⟩, mkCleanDerivLinAdapter 0 true ⟨(-37 : Int), 99⟩ ⟨0, 0⟩, mkMuAdapter 0 ⟨(-37 : Int), 99⟩, mkUy2Adapter 0 ⟨(-37 : Int), 99⟩, mkEulerTaumAdapter ⟨0, 0⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩)] none [(1, 2)] b t →
      (tBox b).mem x → _ := fun b t hok hchk hmem => fermat79_of_box b [(1, 2)] t hok hchk hmem (fun p hp => by simp at hp; subst hp; exact h23)
  by_cases hc_0_3136 : y1 ≤ (113 / 50 : ℝ)
  · by_cases hc_1_1565 : y2 ≤ (113 / 50 : ℝ)
    · by_cases hc_2_3849 : y3 ≤ (113 / 50 : ℝ)
      · exact hrun box_nliLp_7931207804_fermat_4d_252_252_s0 tree_nliLp_7931207804_fermat_4d_252_252_s0 (by decide) (lpCert cert_nliLp_7931207804_fermat_4d_252_252_s0) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_7931207804_fermat_4d_252_252_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_3136⟩; exact ⟨hb2.1, hc_1_1565⟩; exact ⟨hb3.1, hc_2_3849⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_7931207804_fermat_4d_252_252_s1 tree_nliLp_7931207804_fermat_4d_252_252_s1 (by decide) (lpCert cert_nliLp_7931207804_fermat_4d_252_252_s1) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_7931207804_fermat_4d_252_252_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_3136⟩; exact ⟨hb2.1, hc_1_1565⟩; exact ⟨le_of_not_ge hc_2_3849, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_7931207804_fermat_4d_252_252_s2 tree_nliLp_7931207804_fermat_4d_252_252_s2 (by decide) (lpCert cert_nliLp_7931207804_fermat_4d_252_252_s2) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_7931207804_fermat_4d_252_252_s2, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_3136⟩; exact ⟨le_of_not_ge hc_1_1565, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  · right; right; right; left
    have hcl : (qrToQ cLin_R3_7931_4d_252_252_y1ge226 : ℝ) = -(37 / 100 : ℝ) := by
      dsimp [cLin_R3_7931_4d_252_252_y1ge226]; simp only [qrToQ_def]; norm_num
    have hmem : (tBox box_R3_7931_4d_252_252_y1ge226).mem x := fun i => by
      fin_cases i <;> (dsimp [x, box_R3_7931_4d_252_252_y1ge226, tBox, vec6]; simp only [qrToQ_def]; norm_num)
      · exact ⟨le_of_not_ge hc_0_3136, hb1.2⟩
      · exact hb2
      · exact hb3
      · exact hb4
      · exact hb5
      · exact hb6
    have hsym : ∀ p ∈ sym_R3_7931_4d_252_252_y1ge226, x p.1 ≤ x p.2 := by
      intro p hp; simp only [sym_R3_7931_4d_252_252_y1ge226, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; exact h23
    have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
      deltaY_pos_252_s8_56 hb1 hb2 hb3 hb4 ⟨by linarith [hb5.1], by linarith [hb5.2]⟩ ⟨by linarith [hb6.1], by linarith [hb6.2]⟩
    have hp := checkFermatTree_sound 0 cLin_R3_7931_4d_252_252_y1ge226 sym_R3_7931_4d_252_252_y1ge226
      box_R3_7931_4d_252_252_y1ge226 tree_R3_7931_4d_252_252_y1ge226 cert_R3_7931_4d_252_252_y1ge226
      x hmem hsym (by simpa [x, vec6] using hD)
    simpa [uy2Target, x, vec6, hcl] using hp

private theorem s2_79_face_252_252_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 2 ≤ y4 ∧ y4 ≤ 2)
    (hb5 : 63 / 25 ≤ y5 ∧ y5 ≤ 63 / 25) (hb6 : 63 / 25 ≤ y6 ∧ y6 ≤ 63 / 25) (h23 : y2 ≤ y3) :
    0 < F79 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), (boxIn79B b && treeTagsOkAt 0 ok79 t) = true →
      CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩)] none [(1, 2)] b t →
      (tBox b).mem x → 0 < F79 y1 y2 y3 y4 y5 y6 := fun b t hok hchk hmem => euler79_of_box b [(1, 2)] t hok hchk hmem (fun p hp => by simp at hp; subst hp; exact h23)
  exact hrun box_nliLp_7931207804_face_3d_252_252_lo tree_nliLp_7931207804_face_3d_252_252_lo (by decide) (lpCert cert_nliLp_7931207804_face_3d_252_252_lo) fun i => by
    fin_cases i <;> (dsimp [x, box_nliLp_7931207804_face_3d_252_252_lo, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩

private theorem s3_79_face_252_252_hi {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 63 / 25 ≤ y5 ∧ y5 ≤ 63 / 25) (hb6 : 63 / 25 ≤ y6 ∧ y6 ≤ 63 / 25) (h23 : y2 ≤ y3) :
    0 < F79 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), (boxIn79B b && treeTagsOkAt 0 ok79 t) = true →
      CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩)] none [(1, 2)] b t →
      (tBox b).mem x → 0 < F79 y1 y2 y3 y4 y5 y6 := fun b t hok hchk hmem => euler79_of_box b [(1, 2)] t hok hchk hmem (fun p hp => by simp at hp; subst hp; exact h23)
  by_cases hc_0_2830 : y1 ≤ (113 / 50 : ℝ)
  · exact hrun box_nliLp_7931207804_face_3d_252_252_hi_s0 tree_nliLp_7931207804_face_3d_252_252_hi_s0 (by decide) (lpCert cert_nliLp_7931207804_face_3d_252_252_hi_s0) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_7931207804_face_3d_252_252_hi_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_2830⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  · exact hrun box_nliLp_7931207804_face_3d_252_252_hi_s1 tree_nliLp_7931207804_face_3d_252_252_hi_s1 (by decide) (lpCert cert_nliLp_7931207804_face_3d_252_252_hi_s1) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_7931207804_face_3d_252_252_hi_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_2830, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩

private theorem s4_79_fermat_252_s8 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 63 / 25 ≤ y5 ∧ y5 ≤ 63 / 25)
    (hb6 : 1414213562373 / 500000000000 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) :
    0 < cleanDerivLinCore (-(37 / 100 : ℝ)) (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 ∨
    0 < -cleanDerivLinCore (-(37 / 100 : ℝ)) (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 ∨
    0 < muCore (-(37 / 100 : ℝ)) y1 y2 y3 y4 y5 y6 ∨
    0 < uy2Core (-(37 / 100 : ℝ)) y1 y2 y3 y4 y5 y6 ∨
    0 < F79 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), (boxIn79B b && treeTagsOkAt 4 ok79 t) = true →
      CheckLpTreeOK [mkCleanDerivLinAdapter 0 false ⟨(-37 : Int), 99⟩ ⟨0, 0⟩, mkCleanDerivLinAdapter 0 true ⟨(-37 : Int), 99⟩ ⟨0, 0⟩, mkMuAdapter 0 ⟨(-37 : Int), 99⟩, mkUy2Adapter 0 ⟨(-37 : Int), 99⟩, mkEulerTaumAdapter ⟨0, 0⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩)] none [] b t →
      (tBox b).mem x → _ := fun b t hok hchk hmem => fermat79_of_box b [] t hok hchk hmem (fun _ h => by cases h)
  by_cases hc_0_5799 : y1 ≤ (113 / 50 : ℝ)
  · by_cases hc_1_1385 : y2 ≤ (113 / 50 : ℝ)
    · by_cases hc_2_1855 : y3 ≤ (113 / 50 : ℝ)
      · exact hrun box_nliLp_7931207804_fermat_4d_252_s8_s0 tree_nliLp_7931207804_fermat_4d_252_s8_s0 (by decide) (lpCert cert_nliLp_7931207804_fermat_4d_252_s8_s0) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_7931207804_fermat_4d_252_s8_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_5799⟩; exact ⟨hb2.1, hc_1_1385⟩; exact ⟨hb3.1, hc_2_1855⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_7931207804_fermat_4d_252_s8_s1 tree_nliLp_7931207804_fermat_4d_252_s8_s1 (by decide) (lpCert cert_nliLp_7931207804_fermat_4d_252_s8_s1) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_7931207804_fermat_4d_252_s8_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_5799⟩; exact ⟨hb2.1, hc_1_1385⟩; exact ⟨le_of_not_ge hc_2_1855, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · by_cases hc_2_1855 : y3 ≤ (113 / 50 : ℝ)
      · by_cases hc_3_1134 : y4 ≤ (113 / 50 : ℝ)
        · exact hrun box_nliLp_7931207804_fermat_4d_252_s8_s2 tree_nliLp_7931207804_fermat_4d_252_s8_s2 (by decide) (lpCert cert_nliLp_7931207804_fermat_4d_252_s8_s2) fun i => by
            fin_cases i <;> (dsimp [x, box_nliLp_7931207804_fermat_4d_252_s8_s2, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_5799⟩; exact ⟨le_of_not_ge hc_1_1385, hb2.2⟩; exact ⟨hb3.1, hc_2_1855⟩; exact ⟨hb4.1, hc_3_1134⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
        · exact hrun box_nliLp_7931207804_fermat_4d_252_s8_s3 tree_nliLp_7931207804_fermat_4d_252_s8_s3 (by decide) (lpCert cert_nliLp_7931207804_fermat_4d_252_s8_s3) fun i => by
            fin_cases i <;> (dsimp [x, box_nliLp_7931207804_fermat_4d_252_s8_s3, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_5799⟩; exact ⟨le_of_not_ge hc_1_1385, hb2.2⟩; exact ⟨hb3.1, hc_2_1855⟩; exact ⟨le_of_not_ge hc_3_1134, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
      · exact hrun box_nliLp_7931207804_fermat_4d_252_s8_s4 tree_nliLp_7931207804_fermat_4d_252_s8_s4 (by decide) (lpCert cert_nliLp_7931207804_fermat_4d_252_s8_s4) fun i => by
          fin_cases i <;> (dsimp [x, box_nliLp_7931207804_fermat_4d_252_s8_s4, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_5799⟩; exact ⟨le_of_not_ge hc_1_1385, hb2.2⟩; exact ⟨le_of_not_ge hc_2_1855, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  · right; right; right; left
    have hcl : (qrToQ cLin_R3_7931_4d_252_s8_y1ge226 : ℝ) = -(37 / 100 : ℝ) := by
      dsimp [cLin_R3_7931_4d_252_s8_y1ge226]; simp only [qrToQ_def]; norm_num
    have hmem : (tBox box_R3_7931_4d_252_s8_y1ge226).mem x := fun i => by
      fin_cases i <;> (dsimp [x, box_R3_7931_4d_252_s8_y1ge226, tBox, vec6]; simp only [qrToQ_def]; norm_num)
      · exact ⟨le_of_not_ge hc_0_5799, hb1.2⟩
      · exact hb2
      · exact hb3
      · exact hb4
      · exact hb5
      · exact ⟨by linarith [hb6.1], by linarith [hb6.2]⟩
    have hD : 0 < deltaY y1 y2 y3 y4 y5 y6 :=
      deltaY_pos_252_s8_56 hb1 hb2 hb3 hb4 ⟨by linarith [hb5.1], by linarith [hb5.2]⟩ ⟨by linarith [hb6.1], hb6.2⟩
    have hp := checkFermatTree_sound 0 cLin_R3_7931_4d_252_s8_y1ge226 sym_R3_7931_4d_252_s8_y1ge226
      box_R3_7931_4d_252_s8_y1ge226 tree_R3_7931_4d_252_s8_y1ge226 cert_R3_7931_4d_252_s8_y1ge226
      x hmem (fun _ h => by cases h) (by simpa [x, vec6] using hD)
    simpa [uy2Target, x, vec6, hcl] using hp

private theorem s5_79_face_252_s8_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 2 ≤ y4 ∧ y4 ≤ 2)
    (hb5 : 63 / 25 ≤ y5 ∧ y5 ≤ 63 / 25)
    (hb6 : 1414213562373 / 500000000000 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) :
    0 < F79 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), (boxIn79B b && treeTagsOkAt 0 ok79 t) = true →
      CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩)] none [] b t →
      (tBox b).mem x → 0 < F79 y1 y2 y3 y4 y5 y6 := fun b t hok hchk hmem => euler79_of_box b [] t hok hchk hmem (fun _ h => by cases h)
  by_cases hc_0_2121 : y1 ≤ (113 / 50 : ℝ)
  · by_cases hc_1_69 : y2 ≤ (113 / 50 : ℝ)
    · exact hrun box_nliLp_7931207804_face_3d_252_s8_lo_s0 tree_nliLp_7931207804_face_3d_252_s8_lo_s0 (by decide) (lpCert cert_nliLp_7931207804_face_3d_252_s8_lo_s0) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_7931207804_face_3d_252_s8_lo_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_2121⟩; exact ⟨hb2.1, hc_1_69⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
    · exact hrun box_nliLp_7931207804_face_3d_252_s8_lo_s1 tree_nliLp_7931207804_face_3d_252_s8_lo_s1 (by decide) (lpCert cert_nliLp_7931207804_face_3d_252_s8_lo_s1) fun i => by
        fin_cases i <;> (dsimp [x, box_nliLp_7931207804_face_3d_252_s8_lo_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_2121⟩; exact ⟨le_of_not_ge hc_1_69, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  · exact hrun box_nliLp_7931207804_face_3d_252_s8_lo_s2 tree_nliLp_7931207804_face_3d_252_s8_lo_s2 (by decide) (lpCert cert_nliLp_7931207804_face_3d_252_s8_lo_s2) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_7931207804_face_3d_252_s8_lo_s2, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_2121, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩

private theorem s6_79_face_252_s8_hi {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 63 / 25 ≤ y5 ∧ y5 ≤ 63 / 25)
    (hb6 : 1414213562373 / 500000000000 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) :
    0 < F79 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), (boxIn79B b && treeTagsOkAt 0 ok79 t) = true →
      CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩)] none [] b t →
      (tBox b).mem x → 0 < F79 y1 y2 y3 y4 y5 y6 := fun b t hok hchk hmem => euler79_of_box b [] t hok hchk hmem (fun _ h => by cases h)
  exact hrun box_nliLp_7931207804_face_3d_252_s8_hi tree_nliLp_7931207804_face_3d_252_s8_hi (by decide) (lpCert cert_nliLp_7931207804_face_3d_252_s8_hi) fun i => by
    fin_cases i <;> (dsimp [x, box_nliLp_7931207804_face_3d_252_s8_hi, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩

private theorem s7_79_fermat_s8_s8 {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 1414213562373 / 500000000000 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (hb6 : 1414213562373 / 500000000000 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) (h23 : y2 ≤ y3) :
    0 < cleanDerivLinCore (-(37 / 100 : ℝ)) (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 ∨
    0 < -cleanDerivLinCore (-(37 / 100 : ℝ)) (rho y1) (rho y2) (rho y3) y1 y2 y3 y4 y5 y6 ∨
    0 < muCore (-(37 / 100 : ℝ)) y1 y2 y3 y4 y5 y6 ∨
    0 < uy2Core (-(37 / 100 : ℝ)) y1 y2 y3 y4 y5 y6 ∨
    0 < F79 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), (boxIn79B b && treeTagsOkAt 4 ok79 t) = true →
      CheckLpTreeOK [mkCleanDerivLinAdapter 0 false ⟨(-37 : Int), 99⟩ ⟨0, 0⟩, mkCleanDerivLinAdapter 0 true ⟨(-37 : Int), 99⟩ ⟨0, 0⟩, mkMuAdapter 0 ⟨(-37 : Int), 99⟩, mkUy2Adapter 0 ⟨(-37 : Int), 99⟩, mkEulerTaumAdapter ⟨0, 0⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩)] none [(1, 2)] b t →
      (tBox b).mem x → _ := fun b t hok hchk hmem => fermat79_of_box b [(1, 2)] t hok hchk hmem (fun p hp => by simp at hp; subst hp; exact h23)
  by_cases hc_0_3091 : y1 ≤ (113 / 50 : ℝ)
  · exact hrun box_nliLp_7931207804_fermat_4d_s8_s8_s0 tree_nliLp_7931207804_fermat_4d_s8_s8_s0 (by decide) (lpCert cert_nliLp_7931207804_fermat_4d_s8_s8_s0) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_7931207804_fermat_4d_s8_s8_s0, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hc_0_3091⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩
  · exact hrun box_nliLp_7931207804_fermat_4d_s8_s8_s1 tree_nliLp_7931207804_fermat_4d_s8_s8_s1 (by decide) (lpCert cert_nliLp_7931207804_fermat_4d_s8_s8_s1) fun i => by
      fin_cases i <;> (dsimp [x, box_nliLp_7931207804_fermat_4d_s8_s8_s1, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨le_of_not_ge hc_0_3091, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩

private theorem s8_79_face_s8_s8_lo {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 2 ≤ y4 ∧ y4 ≤ 2)
    (hb5 : 1414213562373 / 500000000000 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (hb6 : 1414213562373 / 500000000000 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) (h23 : y2 ≤ y3) :
    0 < F79 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), (boxIn79B b && treeTagsOkAt 0 ok79 t) = true →
      CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩)] none [(1, 2)] b t →
      (tBox b).mem x → 0 < F79 y1 y2 y3 y4 y5 y6 := fun b t hok hchk hmem => euler79_of_box b [(1, 2)] t hok hchk hmem (fun p hp => by simp at hp; subst hp; exact h23)
  exact hrun box_nliLp_7931207804_face_3d_s8_s8_lo tree_nliLp_7931207804_face_3d_s8_s8_lo (by decide) (lpCert cert_nliLp_7931207804_face_3d_s8_s8_lo) fun i => by
    fin_cases i <;> (dsimp [x, box_nliLp_7931207804_face_3d_s8_s8_lo, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩

private theorem s9_79_face_s8_s8_hi {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 1414213562373 / 500000000000 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (hb6 : 1414213562373 / 500000000000 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000) (h23 : y2 ≤ y3) :
    0 < F79 y1 y2 y3 y4 y5 y6 := by
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hrun : ∀ (b : CBox6) (t : LpTreeL2Plus), (boxIn79B b && treeTagsOkAt 0 ok79 t) = true →
      CheckLpTreeOK [mkEulerTaumAdapter ⟨0, 0⟩ ⟨(2083 : Int), 999⟩ (vec6 ⟨(59 : Int), 1999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-389 : Int), 4999⟩ ⟨(-37 : Int), 99⟩ ⟨(-27 : Int), 99⟩ ⟨(-27 : Int), 99⟩)] none [(1, 2)] b t →
      (tBox b).mem x → 0 < F79 y1 y2 y3 y4 y5 y6 := fun b t hok hchk hmem => euler79_of_box b [(1, 2)] t hok hchk hmem (fun p hp => by simp at hp; subst hp; exact h23)
  exact hrun box_nliLp_7931207804_face_3d_s8_s8_hi tree_nliLp_7931207804_face_3d_s8_s8_hi (by decide) (lpCert cert_nliLp_7931207804_face_3d_s8_s8_hi) fun i => by
    fin_cases i <;> (dsimp [x, box_nliLp_7931207804_face_3d_s8_s8_hi, tBox, vec6]; simp only [qrToQ_def]; norm_num); exact ⟨hb1.1, hb1.2⟩; exact ⟨hb2.1, hb2.2⟩; exact ⟨hb3.1, hb3.2⟩; exact ⟨hb4.1, hb4.2⟩; exact ⟨hb5.1, hb5.2⟩; exact ⟨hb6.1, hb6.2⟩

private theorem F79_pos_of_fermat4d {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (h5 : 63 / 25 ≤ y5 ∧ y5 ≤ 2828427124747 / 1000000000000)
    (h6 : 63 / 25 ≤ y6 ∧ y6 ≤ 2828427124747 / 1000000000000)
    (hlo : 0 < F79 y1 y2 y3 2 y5 y6) (hhi : 0 < F79 y1 y2 y3 (63 / 25) y5 y6)
    (hdisj : ∀ q ∈ Set.Ioo (2 : ℝ) (63 / 25),
      0 < cleanDerivLinCore (-(37 / 100 : ℝ)) (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 ∨
      0 < -cleanDerivLinCore (-(37 / 100 : ℝ)) (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 ∨
      0 < muCore (-(37 / 100 : ℝ)) y1 y2 y3 q y5 y6 ∨
      0 < uy2Core (-(37 / 100 : ℝ)) y1 y2 y3 q y5 y6 ∨
      0 < F79 y1 y2 y3 q y5 y6) :
    ∀ y4 ∈ Set.Icc (2 : ℝ) (63 / 25), 0 < F79 y1 y2 y3 y4 y5 y6 := by
  set C : ℝ := (2083 / 1000 : ℝ) + ((59 / 2000 : ℝ) * y1 + (-(389 / 5000 : ℝ)) * y2 +
      (-(389 / 5000 : ℝ)) * y3 + (-(27 / 100 : ℝ)) * y5 + (-(27 / 100 : ℝ)) * y6)
  have hFeq : ∀ q, F79 y1 y2 y3 q y5 y6 = taum y1 y2 y3 q y5 y6 + (-(37 / 100 : ℝ)) * q + C := fun q => by
    unfold F79; dsimp only [C]; ring
  set g' : ℝ → ℝ := fun q => q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
      (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + (-(37 / 100 : ℝ))
  refine pos_of_fermat_disj_1D (F := fun q => F79 y1 y2 y3 q y5 y6) (F' := g') (by norm_num) hlo hhi ?_ ?_
  · intro q hq
    have hD : 0 < deltaY y1 y2 y3 q y5 y6 := deltaY_pos_252_s8_56 h1 h2 h3 hq ⟨by linarith, h5.2⟩ ⟨by linarith, h6.2⟩
    have hu : 0 < upsX (y2 * y2) (y3 * y3) (q * q) := upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2]) (by linarith [hq.1]) (by linarith [hq.1])
    have ht : HasDerivAt (fun s => taum y1 y2 y3 s y5 y6)
        (q * mPolyCore (rho y1) (rho y2) (rho y3) y1 y2 y3 q y5 y6 /
          (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6))) q := by
      simpa using taumCombo_hasDerivAt_y4_M 0 y1 y2 y3 q y5 y6 (by linarith) (by linarith) (by linarith) (by linarith [hq.1]) hD hu
    have hl : HasDerivAt (fun s => (-(37 / 100 : ℝ)) * s + C) (-(37 / 100 : ℝ)) q := by
      have h1' : HasDerivAt (fun s => (-(37 / 100 : ℝ)) * s + C) ((-(37 / 100 : ℝ)) * 1 + 0) q := ((hasDerivAt_id q).const_mul (-(37 / 100 : ℝ))).add (hasDerivAt_const q C); rwa [mul_one, add_zero] at h1'
    have htot := ht.add hl
    refine htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by dsimp only [Pi.add_apply]; rw [hFeq]; ring)
  · intro q hq
    have hD : 0 < deltaY y1 y2 y3 q y5 y6 := deltaY_pos_252_s8_56 h1 h2 h3 (Set.Ioo_subset_Icc_self hq) ⟨by linarith, h5.2⟩ ⟨by linarith, h6.2⟩
    have hu : 0 < upsX (y2 * y2) (y3 * y3) (q * q) := upsX_pos_tri (by linarith [hq.1]) (by linarith) (by linarith [hq.1]) (by linarith [hq.2]) (by linarith [hq.1]) (by linarith [hq.1])
    rcases hdisj q hq with h1' | h2' | h3' | h4' | h5'
    · right; exact fermat_slot_branch (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith [hq.1]) hD hu (Or.inl h1')
    · right; exact fermat_slot_branch (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith [hq.1]) hD hu (Or.inr (Or.inl h2'))
    · right; exact fermat_slot_branch (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith [hq.1]) hD hu (Or.inr (Or.inr (Or.inl h3')))
    · right; exact fermat_slot_branch (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith [hq.1]) hD hu (Or.inr (Or.inr (Or.inr h4')))
    · left; exact h5'

theorem lpW2_7931207804 : lpIneqStatement_066 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have hfl0 : (2.0 : ℝ) = 2 := by norm_num
  have hfl1 : (2.52 : ℝ) = 63 / 25 := by norm_num
  have hfl2 : (0.27 : ℝ) = 27 / 100 := by norm_num
  have hfl3 : (0.0295 : ℝ) = 59 / 2000 := by norm_num
  have hfl4 : (0.0778 : ℝ) = 389 / 5000 := by norm_num
  have hfl5 : (0.37 : ℝ) = 37 / 100 := by norm_num
  have hfl6 : (0.0 : ℝ) = 0 := by norm_num
  simp only [hfl0, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6] at hy1 hy2 hy3 hy4 hy5 hy6 ⊢
  suffices hF : 0 < F79 y1 y2 y3 y4 y5 y6 by unfold F79 at hF; linarith
  have hs8_b : 1414213562373 / 500000000000 ≤ sqrt8 ∧ sqrt8 ≤ 2828427124747 / 1000000000000 := ⟨lo5_le_sqrt8, sqrt8_le_hi⟩
  -- 3 corner 4D faces: (2.52, 2.52), (2.52, sqrt8), (sqrt8, sqrt8)
  have h_252_252 : ∀ a1 a2 a3 a4 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a4 ∧ a4 ≤ 63 / 25) → 0 < F79 a1 a2 a3 a4 (63 / 25) (63 / 25) := by
    intro a1 a2 a3 a4 ha1 ha2 ha3 ha4
    suffices hord : ∀ b2 b3 : ℝ, (2 ≤ b2 ∧ b2 ≤ 63 / 25) → (2 ≤ b3 ∧ b3 ≤ 63 / 25) → b2 ≤ b3 →
        0 < F79 a1 b2 b3 a4 (63 / 25) (63 / 25) by
      by_cases h23 : a2 ≤ a3
      · exact hord a2 a3 ha2 ha3 h23
      · rw [← F79_sym]; exact hord a3 a2 ha3 ha2 (le_of_not_ge h23)
    intro b2 b3 hb2 hb3 h23
    exact F79_pos_of_fermat4d ha1 hb2 hb3 ⟨le_rfl, by norm_num⟩ ⟨le_rfl, by norm_num⟩
      (s2_79_face_252_252_lo ha1 hb2 hb3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ h23)
      (s3_79_face_252_252_hi ha1 hb2 hb3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ h23)
      (fun q hq => s1_79_fermat_252_252 ha1 hb2 hb3 (Set.Ioo_subset_Icc_self hq) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ h23)
      a4 ha4
  have h_252_s8 : ∀ a1 a2 a3 a4 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a4 ∧ a4 ≤ 63 / 25) → 0 < F79 a1 a2 a3 a4 (63 / 25) sqrt8 := by
    intro a1 a2 a3 a4 ha1 ha2 ha3 ha4
    exact F79_pos_of_fermat4d ha1 ha2 ha3 ⟨le_rfl, by norm_num⟩ ⟨by linarith [hs8_b.1], hs8_b.2⟩
      (s5_79_face_252_s8_lo ha1 ha2 ha3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hs8_b)
      (s6_79_face_252_s8_hi ha1 ha2 ha3 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ hs8_b)
      (fun q hq => s4_79_fermat_252_s8 ha1 ha2 ha3 (Set.Ioo_subset_Icc_self hq) ⟨le_rfl, le_rfl⟩ hs8_b)
      a4 ha4
  have h_s8_s8 : ∀ a1 a2 a3 a4 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a4 ∧ a4 ≤ 63 / 25) → 0 < F79 a1 a2 a3 a4 sqrt8 sqrt8 := by
    intro a1 a2 a3 a4 ha1 ha2 ha3 ha4
    suffices hord : ∀ b2 b3 : ℝ, (2 ≤ b2 ∧ b2 ≤ 63 / 25) → (2 ≤ b3 ∧ b3 ≤ 63 / 25) → b2 ≤ b3 →
        0 < F79 a1 b2 b3 a4 sqrt8 sqrt8 by
      by_cases h23 : a2 ≤ a3
      · exact hord a2 a3 ha2 ha3 h23
      · rw [← F79_sym]; exact hord a3 a2 ha3 ha2 (le_of_not_ge h23)
    intro b2 b3 hb2 hb3 h23
    exact F79_pos_of_fermat4d ha1 hb2 hb3 ⟨by linarith [hs8_b.1], hs8_b.2⟩ ⟨by linarith [hs8_b.1], hs8_b.2⟩
      (s8_79_face_s8_s8_lo ha1 hb2 hb3 ⟨le_rfl, le_rfl⟩ hs8_b hs8_b h23)
      (s9_79_face_s8_s8_hi ha1 hb2 hb3 ⟨le_rfl, le_rfl⟩ hs8_b hs8_b h23)
      (fun q hq => s7_79_fermat_s8_s8 ha1 hb2 hb3 (Set.Ioo_subset_Icc_self hq) hs8_b hs8_b h23)
      a4 ha4
  have h_s8_252 : ∀ a1 a2 a3 a4 : ℝ, (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a4 ∧ a4 ≤ 63 / 25) → 0 < F79 a1 a2 a3 a4 sqrt8 (63 / 25) :=
    fun a1 a2 a3 a4 ha1 ha2 ha3 ha4 => by rw [← F79_sym]; exact h_252_s8 a1 a3 a2 a4 ha1 ha3 ha2 ha4
  -- Helper: reduce y5 ∈ [2.52, sqrt8] to endpoints using `s0_79_uy2`
  have hred_y5 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
      (2 ≤ a1 ∧ a1 ≤ 63 / 25) → (2 ≤ a2 ∧ a2 ≤ 63 / 25) →
      (2 ≤ a3 ∧ a3 ≤ 63 / 25) → (2 ≤ a4 ∧ a4 ≤ 63 / 25) →
      (63 / 25 ≤ a5 ∧ a5 ≤ sqrt8) → (63 / 25 ≤ a6 ∧ a6 ≤ sqrt8) →
      0 < F79 a1 a2 a3 a4 (63 / 25) a6 → 0 < F79 a1 a2 a3 a4 sqrt8 a6 →
      0 < F79 a1 a2 a3 a4 a5 a6 := by
    intro a1 a2 a3 a4 a5 a6 ha1 ha2 ha3 ha4 ha5 ha6 hlo hhi
    have hmin := taum_min_at_endpoints_of_uy2 (cLin := -(27 / 100 : ℝ))
      (y1 := a2) (y2 := a3) (y3 := a1) (y5 := a6) (y6 := a4) (a := 63 / 25) (b := sqrt8) (y4 := a5)
      (by linarith) (by linarith) (by linarith) (by norm_num)
      (fun q hq => by
        have : deltaY a2 a3 a1 q a6 a4 = deltaY a1 a2 a3 a4 q a6 := by unfold deltaY deltaX; ring
        rw [this]
        exact deltaY_pos_252_s8_56 ha1 ha2 ha3 ha4 ⟨by linarith [hq.1], le_trans hq.2 hs8_b.2⟩ ⟨by linarith [ha6.1], le_trans ha6.2 hs8_b.2⟩)
      (fun q hq => upsX_pos_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2, hs8_b.2]) (by linarith [hq.1]) (by linarith [hq.1]))
      (fun q hq => le_of_lt (s0_79_uy2 ha1 ha2 ha3 ha4 ⟨le_of_lt hq.1, le_trans (le_of_lt hq.2) hs8_b.2⟩ ⟨ha6.1, le_trans ha6.2 hs8_b.2⟩))
      ha5
    rw [← taum_cyc a1 a2 a3 a4 (63 / 25) a6, ← taum_cyc a1 a2 a3 a4 sqrt8 a6, ← taum_cyc a1 a2 a3 a4 a5 a6] at hmin
    have hmn : min (F79 a1 a2 a3 a4 (63 / 25) a6) (F79 a1 a2 a3 a4 sqrt8 a6) ≤ F79 a1 a2 a3 a4 a5 a6 := by
      unfold F79
      rcases min_le_iff.mp hmin with h | h
      · exact le_trans (min_le_left _ _) (by linarith)
      · exact le_trans (min_le_right _ _) (by linarith)
    exact lt_of_lt_of_le (lt_min hlo hhi) hmn
  -- First reduce y5, then reduce y6 (by swapping (y2↔y3, y5↔y6))!
  refine hred_y5 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6 ?_ ?_
  · rw [← F79_sym]
    exact hred_y5 y1 y3 y2 y4 y6 (63 / 25) hy1 hy3 hy2 hy4 hy6 ⟨le_rfl, by linarith [hs8_b.1]⟩
      (h_252_252 y1 y3 y2 y4 hy1 hy3 hy2 hy4) (h_s8_252 y1 y3 y2 y4 hy1 hy3 hy2 hy4)
  · rw [← F79_sym]
    exact hred_y5 y1 y3 y2 y4 y6 sqrt8 hy1 hy3 hy2 hy4 hy6 ⟨by linarith [hs8_b.1], le_rfl⟩
      (h_252_s8 y1 y3 y2 y4 hy1 hy3 hy2 hy4) (h_s8_s8 y1 y3 y2 y4 hy1 hy3 hy2 hy4)

-- =========================================================================
-- WHALE 2: `nliLp_8248508703` (`lpIneqStatement_075`, 13 stages)
-- =========================================================================

end Kepler.Nli.LpCompact.W2
