/-
Kepler.Nli.Engines.RestCompact.Flat56SoundBase — Mathlib-side Soundness for `RestCompact.Flat56Core`.

Pure-additive soundness module (compiled ONCE, ZERO edits to `LpCompact/*` or base `RestCompact/*`).

Proves:
1. `fqiMem` containment for all 6 `fOxLit7_56` tag-7 constants (`pi/2`, `pi/4`, `8*mm1`,
   `4*mm1/pi`, `gchi0R`, `gchi1R`).
2. `pEvalOxRootFlat56_sound`: executing `pEvalOxRootFlat56` on any valid `CBox6` yields BOTH
   `LpCompact.ActiveEncl b ff root` AND unconditional `InvPosCond nodes (ff :: fs) x` (every
   `inv` input strictly positive on `tBox b`).
3. Directly reuses `LpCompact.FlatCoreSound`'s 5 proved `2^56` leaf/step soundness theorems:
   `pSlackOk56_pos`, `pCheckQuadCert56_pos`, `pCheckDualChol56_pos`, `pCheckMonoDir56_sound`,
   `pCheckConcave56_sound`.
4. `checkRestTreeFlat56_sound_goal` & `checkRestTreeFlat56_sound`: exact drop-in sisters of
   `checkRestTree_sound_goal` & `checkRestTree_sound` for all 11 `RestTree` constructors!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.RestCompact.Flat56Core
public import Kepler.Nli.Engines.RestCompact.CoreSound
public import Kepler.Nli.Engines.LpCompact.FlatCoreSoundBase

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI (idxGetG nthOptG)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB boxSplitLeft boxSplitRight
  tBox qrToQ qrToQ_def qrVal qrVal_le qrVal_lt gchi0R gchi1R
  qrMid_toQ qrRad_toQ FoldI evalOxFun evalOxFunI cOxIdx1 cOxIdx2 cOxIdx3
  atanPolyQ atanCoefQ atanPolyQ_cast atanPoly10_le_arctan arctan_le_atanPoly9
  pi_bounds_real mm1_bounds_real mm2_bounds_real)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Filter
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 800000

namespace Flat56SoundAux

/-! ## 1. Elementary `2^56` Arithmetic & `fqiMem` Lemmas -/

private theorem f56_pS_pos_I : (0 : Int) < pS56 := by decide
theorem f56_pS_pos_R : (0 : ℝ) < (pS56 : ℝ) := by norm_num [pS56]
private theorem f56_cholSL_pos_I : (0 : Int) < cholSL56 := by decide
private theorem f56_cholSL_pos_R : (0 : ℝ) < (cholSL56 : ℝ) := by norm_num [cholSL56]
private theorem f56_cholSL_sq : (cholSL56 : ℝ) * (cholSL56 : ℝ) = (pS56 : ℝ) := by
  norm_num [cholSL56, pS56]
private theorem f56_pS56Sq_R : (pS56Sq : ℝ) = (pS56 : ℝ) * (pS56 : ℝ) := by
  norm_num [pS56Sq, pS56]
private theorem f56_pS56Cube_R : (pS56Cube : ℝ) = (pS56 : ℝ) * (pS56 : ℝ) * (pS56 : ℝ) := by
  norm_num [pS56Cube, pS56]
private theorem f56_cholTwoPS2_pos_I : (0 : Int) < cholTwoPS2_56 := by decide
private theorem f56_cholTwoPS2_R : (cholTwoPS2_56 : ℝ) = 2 * (pS56 : ℝ) * (pS56 : ℝ) := by
  norm_num [cholTwoPS2_56, pS56]

private theorem f56_ediv_le (a b : Int) (hb : 0 < b) :
    ((Int.ediv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hmul : b * (a.ediv b) ≤ a := by
    have hrem : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
    have hnn : 0 ≤ a.emod b := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hmulR : (b : ℝ) * (a.ediv b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  linarith

private theorem f56_div_le_neg_ediv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((-Int.ediv (-a) b : Int) : ℝ) := by
  have h := f56_ediv_le (-a) b hb
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

private theorem f56_div_le_fCeilDiv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((fCeilDiv a b : Int) : ℝ) := by
  unfold fCeilDiv
  have hmul : a ≤ b * ((a + b - 1).ediv b) := by
    have hrem : b * ((a + b - 1).ediv b) + (a + b - 1).emod b = a + b - 1 :=
      Int.mul_ediv_add_emod (a + b - 1) b
    have hlt : (a + b - 1).emod b < b := Int.emod_lt_of_pos (a + b - 1) hb
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hmulR : (a : ℝ) ≤ (b : ℝ) * (((a + b - 1).ediv b : Int) : ℝ) := by exact_mod_cast hmul
  linarith

private theorem f56_pFloor56_le (n : Int) :
    ((pFloor56 n : Int) : ℝ) ≤ (n : ℝ) / (pS56 : ℝ) :=
  f56_ediv_le n pS56 f56_pS_pos_I

private theorem f56_div_le_pCeil56 (n : Int) :
    (n : ℝ) / (pS56 : ℝ) ≤ ((pCeil56 n : Int) : ℝ) :=
  f56_div_le_neg_ediv n pS56 f56_pS_pos_I

private theorem fqiMem_lo_le_hi {I : FQI} {v : ℝ} (h : fqiMem I v) : I.lo ≤ I.hi := by
  have hpS := f56_pS_pos_R
  have hR : (I.lo : ℝ) ≤ (I.hi : ℝ) := by
    have h1 : (I.lo : ℝ) / (pS56 : ℝ) ≤ (I.hi : ℝ) / (pS56 : ℝ) := le_trans h.1 h.2
    exact (div_le_div_iff_of_pos_right hpS).mp h1
  exact_mod_cast hR

theorem fqiMem_zero : fqiMem fqiZero 0 := by
  unfold fqiMem fqiZero; simp

theorem fqiMem_one : fqiMem fqiOne 1 := by
  unfold fqiMem fqiOne
  have hne : (pS56 : ℝ) ≠ 0 := ne_of_gt f56_pS_pos_R
  simp [div_self hne]

private theorem fqiMem_eq_zero_of_isZero {I : FQI} {v : ℝ}
    (hz : (I.lo == 0 && I.hi == 0) = true) (hv : fqiMem I v) : v = 0 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨h1, h2⟩ := hz
  unfold fqiMem at hv
  rw [h1, h2] at hv; simp at hv; linarith

theorem fqiMem_packQR56 (q : OxI.QR) : fqiMem (fPackQR56 q) (qrToQ q : ℝ) := by
  have hdenI : (0 : Int) < (q.d : Int) + 1 := by omega
  have hdenR : (0 : ℝ) < ((q.d : ℝ) + 1) := by exact_mod_cast hdenI
  have hpS := f56_pS_pos_R
  have hqR : (qrToQ q : ℝ) = (q.n : ℝ) / ((q.d : ℝ) + 1) := by
    simp only [qrToQ_def]; push_cast; rfl
  have hlo := f56_ediv_le (q.n * pS56) ((q.d : Int) + 1) hdenI
  have hhi := f56_div_le_neg_ediv (q.n * pS56) ((q.d : Int) + 1) hdenI
  push_cast at hlo hhi
  unfold fqiMem fPackQR56
  dsimp only
  rw [hqR]
  constructor
  · have := div_le_div_of_nonneg_right hlo (le_of_lt hpS)
    have hrw : ((q.n : ℝ) * (pS56 : ℝ) / ((q.d : ℝ) + 1)) / (pS56 : ℝ) =
        (q.n : ℝ) / ((q.d : ℝ) + 1) := by field_simp [ne_of_gt hpS, ne_of_gt hdenR]
    linarith
  · have := div_le_div_of_nonneg_right hhi (le_of_lt hpS)
    have hrw : ((q.n : ℝ) * (pS56 : ℝ) / ((q.d : ℝ) + 1)) / (pS56 : ℝ) =
        (q.n : ℝ) / ((q.d : ℝ) + 1) := by field_simp [ne_of_gt hpS, ne_of_gt hdenR]
    push_cast; linarith

private theorem fqiMem_packQI56 {lo hi : OxI.QR} {v : ℝ}
    (hlo : (qrToQ lo : ℝ) ≤ v) (hhi : v ≤ (qrToQ hi : ℝ)) :
    fqiMem (fPackQI56 lo hi) v := by
  have h1 := (fqiMem_packQR56 lo).1
  have h2 := (fqiMem_packQR56 hi).2
  exact ⟨le_trans h1 hlo, le_trans hhi h2⟩

private theorem fPackQRUp56_ge (q : OxI.QR) :
    (qrToQ q : ℝ) ≤ (fPackQRUp56 q : ℝ) / (pS56 : ℝ) :=
  (fqiMem_packQR56 q).2

private theorem fqiMem_add {I J : FQI} {a b : ℝ} (ha : fqiMem I a) (hb : fqiMem J b) :
    fqiMem (fAdd I J) (a + b) := by
  unfold fAdd
  by_cases hI : (I.lo == 0 && I.hi == 0) = true
  · rw [if_pos hI, fqiMem_eq_zero_of_isZero hI ha, zero_add]; exact hb
  · rw [if_neg hI]
    by_cases hJ : (J.lo == 0 && J.hi == 0) = true
    · rw [if_pos hJ, fqiMem_eq_zero_of_isZero hJ hb, add_zero]; exact ha
    · rw [if_neg hJ]
      unfold fqiMem at ha hb ⊢
      push_cast; rw [add_div, add_div]; exact ⟨by linarith, by linarith⟩

theorem fqiMem_neg {I : FQI} {a : ℝ} (ha : fqiMem I a) :
    fqiMem (fNeg I) (-a) := by
  unfold fqiMem at ha ⊢; unfold fNeg
  push_cast; rw [neg_div, neg_div]; exact ⟨by linarith, by linarith⟩

private theorem fqiMem_sub {I J : FQI} {a b : ℝ} (ha : fqiMem I a) (hb : fqiMem J b) :
    fqiMem (fSub I J) (a - b) := by
  unfold fSub
  by_cases hJ : (J.lo == 0 && J.hi == 0) = true
  · rw [if_pos hJ, fqiMem_eq_zero_of_isZero hJ hb, sub_zero]; exact ha
  · rw [if_neg hJ]
    by_cases hI : (I.lo == 0 && I.hi == 0) = true
    · rw [if_pos hI, fqiMem_eq_zero_of_isZero hI ha, zero_sub]
      exact fqiMem_neg hb
    · rw [if_neg hI]
      unfold fqiMem at ha hb ⊢
      push_cast; rw [sub_div, sub_div]; exact ⟨by linarith, by linarith⟩

theorem fqiMem_dbl {I : FQI} {a : ℝ} (ha : fqiMem I a) :
    fqiMem (fDbl I) (a + a) := by
  unfold fqiMem at ha ⊢; unfold fDbl
  push_cast; rw [add_div, add_div]; exact ⟨by linarith, by linarith⟩

private theorem fqiMem_iabs {I : FQI} {v : ℝ} (hv : fqiMem I v) :
    |v| ≤ (fIabs I : ℝ) / (pS56 : ℝ) := by
  have hpS := f56_pS_pos_R
  unfold fIabs
  split
  · rename_i hle
    have hR : (I.hi : ℝ) ≤ -(I.lo : ℝ) := by exact_mod_cast hle
    have h1 : (I.hi : ℝ) / (pS56 : ℝ) ≤ (-(I.lo : ℝ)) / (pS56 : ℝ) :=
      div_le_div_of_nonneg_right hR (le_of_lt hpS)
    rw [Int.cast_neg, neg_div]
    rw [abs_le]
    exact ⟨by linarith [hv.1], by rw [neg_div] at h1; linarith [hv.2]⟩
  · rename_i hgt
    have hR : -(I.lo : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast le_of_not_ge hgt
    have h1 : (-(I.lo : ℝ)) / (pS56 : ℝ) ≤ (I.hi : ℝ) / (pS56 : ℝ) :=
      div_le_div_of_nonneg_right hR (le_of_lt hpS)
    rw [abs_le]
    exact ⟨by rw [neg_div] at h1; linarith [hv.1], hv.2⟩

private theorem fMulUp_ge {w x : Int} (hw : 0 ≤ w) (hx : 0 ≤ x) :
    ((w : ℝ) / (pS56 : ℝ)) * ((x : ℝ) / (pS56 : ℝ)) ≤ (fMulUp w x : ℝ) / (pS56 : ℝ) := by
  have hpS := f56_pS_pos_R
  unfold fMulUp
  by_cases hz : (w == 0 || x == 0) = true
  · rw [if_pos hz]
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with rfl | rfl <;> simp
  · rw [if_neg hz]
    have hc := f56_div_le_pCeil56 (w * x)
    push_cast at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hrw : ((w : ℝ) * (x : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) =
        ((w : ℝ) / (pS56 : ℝ)) * ((x : ℝ) / (pS56 : ℝ)) := by ring
    linarith

private theorem fqiMem_mul_aux {lo hi : Int} {a b : ℝ}
    (hlo : (lo : ℝ) ≤ a * b * ((pS56 : ℝ) * (pS56 : ℝ)))
    (hhi : a * b * ((pS56 : ℝ) * (pS56 : ℝ)) ≤ (hi : ℝ)) :
    fqiMem ⟨pFloor56 lo, pCeil56 hi⟩ (a * b) := by
  have hpS := f56_pS_pos_R
  have hpS2 : (0 : ℝ) < (pS56 : ℝ) * (pS56 : ℝ) := mul_pos hpS hpS
  have hf := f56_pFloor56_le lo
  have hc := f56_div_le_pCeil56 hi
  unfold fqiMem
  constructor
  · have h1 := div_le_div_of_nonneg_right hf (le_of_lt hpS)
    have h2 : (lo : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)) ≤ a * b := (div_le_iff₀ hpS2).mpr hlo
    have hrw : ((lo : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) = (lo : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)) := by ring
    linarith
  · have h1 := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have h2 : a * b ≤ (hi : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)) := (le_div_iff₀ hpS2).mpr hhi
    have hrw : ((hi : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) = (hi : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)) := by ring
    linarith

theorem fqiMem_mul {I J : FQI} {a b : ℝ} (ha : fqiMem I a) (hb : fqiMem J b) :
    fqiMem (fMul I J) (a * b) := by
  have hpS := f56_pS_pos_R
  have haS : (I.lo : ℝ) ≤ a * (pS56 : ℝ) ∧ a * (pS56 : ℝ) ≤ (I.hi : ℝ) :=
    ⟨(div_le_iff₀ hpS).mp ha.1, (le_div_iff₀ hpS).mp ha.2⟩
  have hbS : (J.lo : ℝ) ≤ b * (pS56 : ℝ) ∧ b * (pS56 : ℝ) ≤ (J.hi : ℝ) :=
    ⟨(div_le_iff₀ hpS).mp hb.1, (le_div_iff₀ hpS).mp hb.2⟩
  have hprod : a * b * ((pS56 : ℝ) * (pS56 : ℝ)) = (a * (pS56 : ℝ)) * (b * (pS56 : ℝ)) := by ring
  unfold fMul
  by_cases hz : ((I.lo == 0 && I.hi == 0) || (J.lo == 0 && J.hi == 0)) = true
  · rw [if_pos hz]
    simp only [Bool.or_eq_true] at hz
    rcases hz with hI | hJ
    · rw [fqiMem_eq_zero_of_isZero hI ha, zero_mul]; exact fqiMem_zero
    · rw [fqiMem_eq_zero_of_isZero hJ hb, mul_zero]; exact fqiMem_zero
  · rw [if_neg hz]
    by_cases hj0 : 0 ≤ J.lo
    · rw [if_pos hj0]
      have hj0R : (0 : ℝ) ≤ (J.lo : ℝ) := by exact_mod_cast hj0
      by_cases hi0 : 0 ≤ I.lo
      · rw [if_pos hi0]; have hi0R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hi0
        exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
      · rw [if_neg hi0]
        by_cases hi1 : I.hi ≤ 0
        · rw [if_pos hi1]; have hi1R : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hi1
          exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
        · rw [if_neg hi1]
          have hi0R : (I.lo : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hi0
          have hi1R : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast lt_of_not_ge hi1
          exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
    · rw [if_neg hj0]
      by_cases hj1 : J.hi ≤ 0
      · rw [if_pos hj1]; have hj1R : (J.hi : ℝ) ≤ 0 := by exact_mod_cast hj1
        by_cases hi0 : 0 ≤ I.lo
        · rw [if_pos hi0]; have hi0R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hi0
          exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
        · rw [if_neg hi0]
          by_cases hi1 : I.hi ≤ 0
          · rw [if_pos hi1]; have hi1R : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hi1
            exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
          · rw [if_neg hi1]
            have hi0R : (I.lo : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hi0
            have hi1R : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast lt_of_not_ge hi1
            exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
      · rw [if_neg hj1]
        have hj0R : (J.lo : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hj0
        have hj1R : (0 : ℝ) < (J.hi : ℝ) := by exact_mod_cast lt_of_not_ge hj1
        by_cases hi0 : 0 ≤ I.lo
        · rw [if_pos hi0]; have hi0R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hi0
          exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
        · rw [if_neg hi0]
          by_cases hi1 : I.hi ≤ 0
          · rw [if_pos hi1]; have hi1R : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hi1
            exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
          · rw [if_neg hi1]
            have hi0R : (I.lo : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hi0
            have hi1R : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast lt_of_not_ge hi1
            apply fqiMem_mul_aux
            · rw [Int.cast_min, Int.cast_mul, Int.cast_mul, hprod]
              by_cases hsign : 0 ≤ a * (pS56 : ℝ)
              · exact le_trans (min_le_right _ _) (by nlinarith)
              · exact le_trans (min_le_left _ _) (by nlinarith)
            · rw [Int.cast_max, Int.cast_mul, Int.cast_mul, hprod]
              by_cases hsign : 0 ≤ a * (pS56 : ℝ)
              · exact le_trans (by nlinarith) (le_max_right _ _)
              · exact le_trans (by nlinarith) (le_max_left _ _)

theorem fqiMem_inv {I : FQI} {v : ℝ} (hok : fInvOK I = true) (hv : fqiMem I v) :
    v ≠ 0 ∧ fqiMem (fInv I) v⁻¹ := by
  have hpS := f56_pS_pos_R
  have hle : I.lo ≤ I.hi := fqiMem_lo_le_hi hv
  unfold fInvOK at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
  unfold fInv
  by_cases hpos : 0 < I.lo
  · rw [if_pos hpos]
    have hhiI : 0 < I.hi := lt_of_lt_of_le hpos hle
    have hloR : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hpos
    have hhiR : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast hhiI
    have hv_pos : 0 < v := lt_of_lt_of_le (div_pos hloR hpS) hv.1
    refine ⟨ne_of_gt hv_pos, ?_⟩
    have hf := f56_ediv_le pS56Sq I.hi hhiI
    have hc := f56_div_le_fCeilDiv pS56Sq I.lo hpos
    rw [f56_pS56Sq_R] at hf hc
    unfold fqiMem
    constructor
    · have h1 := div_le_div_of_nonneg_right hf (le_of_lt hpS)
      have h2 : (pS56 : ℝ) / (I.hi : ℝ) ≤ v⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ hhiR hv_pos]
        have := (le_div_iff₀ hpS).mp hv.2; linarith
      have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / (I.hi : ℝ)) / (pS56 : ℝ) = (pS56 : ℝ) / (I.hi : ℝ) := by
        field_simp [ne_of_gt hpS, ne_of_gt hhiR]
      linarith
    · have h1 := div_le_div_of_nonneg_right hc (le_of_lt hpS)
      have h2 : v⁻¹ ≤ (pS56 : ℝ) / (I.lo : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hv_pos hloR]
        have := (div_le_iff₀ hpS).mp hv.1; linarith
      have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / (I.lo : ℝ)) / (pS56 : ℝ) = (pS56 : ℝ) / (I.lo : ℝ) := by
        field_simp [ne_of_gt hpS, ne_of_gt hloR]
      linarith
  · rw [if_neg hpos]
    have hneg : I.hi < 0 := hok.resolve_left hpos
    have hloI : I.lo < 0 := lt_of_le_of_lt hle hneg
    have hnhiI : 0 < -I.hi := by omega
    have hnloI : 0 < -I.lo := by omega
    have hloR : (I.lo : ℝ) < 0 := by exact_mod_cast hloI
    have hhiR : (I.hi : ℝ) < 0 := by exact_mod_cast hneg
    have hv_neg : v < 0 := lt_of_le_of_lt hv.2 (div_neg_of_neg_of_pos hhiR hpS)
    refine ⟨ne_of_lt hv_neg, ?_⟩
    have hf := f56_ediv_le (-pS56Sq) (-I.hi) hnhiI
    have hc := f56_div_le_fCeilDiv (-pS56Sq) (-I.lo) hnloI
    push_cast at hf hc
    rw [f56_pS56Sq_R] at hf hc
    unfold fqiMem
    constructor
    · have h1 := div_le_div_of_nonneg_right hf (le_of_lt hpS)
      have h2 : (pS56 : ℝ) / (I.hi : ℝ) ≤ v⁻¹ := by
        have hmul : v * (pS56 : ℝ) ≤ (I.hi : ℝ) := (le_div_iff₀ hpS).mp hv.2
        have hpos_prod : 0 < (-v) * (-I.hi : ℝ) := by nlinarith
        rw [inv_eq_one_div]
        have : (1 / v - (pS56 : ℝ) / (I.hi : ℝ)) * (v * (I.hi : ℝ)) = (I.hi : ℝ) - v * (pS56 : ℝ) := by
          field_simp [ne_of_lt hv_neg, ne_of_lt hhiR]
        nlinarith
      have hrw : (-((pS56 : ℝ) * (pS56 : ℝ)) / -(I.hi : ℝ)) / (pS56 : ℝ) = (pS56 : ℝ) / (I.hi : ℝ) := by
        field_simp [ne_of_gt hpS, ne_of_lt hhiR]
      linarith
    · have h1 := div_le_div_of_nonneg_right hc (le_of_lt hpS)
      have h2 : v⁻¹ ≤ (pS56 : ℝ) / (I.lo : ℝ) := by
        have hmul : (I.lo : ℝ) ≤ v * (pS56 : ℝ) := (div_le_iff₀ hpS).mp hv.1
        have hpos_prod : 0 < v * (I.lo : ℝ) := mul_pos_of_neg_of_neg hv_neg hloR
        rw [inv_eq_one_div]
        have : ((pS56 : ℝ) / (I.lo : ℝ) - 1 / v) * (v * (I.lo : ℝ)) = v * (pS56 : ℝ) - (I.lo : ℝ) := by
          field_simp [ne_of_lt hv_neg, ne_of_lt hloR]
        nlinarith
      have hrw : (-((pS56 : ℝ) * (pS56 : ℝ)) / -(I.lo : ℝ)) / (pS56 : ℝ) = (pS56 : ℝ) / (I.lo : ℝ) := by
        field_simp [ne_of_gt hpS, ne_of_lt hloR]
      linarith

theorem fSqrtBracket56_sound {I U : FQI} {lo hi : OxI.QR} {v : ℝ}
    (hok : fSqrtBracket56 I lo hi = some U) (hv : fqiMem I v) :
    0 < v ∧ fqiMem U (Real.sqrt v) := by
  have hpS := f56_pS_pos_R
  unfold fSqrtBracket56 at hok
  split at hok
  · rename_i hpre
    dsimp only at hok
    set sLo := if (fPackQI56 lo hi).lo * (fPackQI56 lo hi).lo ≤ I.lo * pS56
               then (fPackQI56 lo hi).lo else (fPackQI56 lo hi).lo - 65536
    set sHi := if I.hi * pS56 ≤ (fPackQI56 lo hi).hi * (fPackQI56 lo hi).hi
               then (fPackQI56 lo hi).hi else (fPackQI56 lo hi).hi + 65536
    split at hok
    · rename_i hpost
      injection hok with hU; subst hU
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre hpost
      obtain ⟨⟨⟨hIpos, _⟩, _⟩, _⟩ := hpre
      obtain ⟨⟨⟨hsLoPos, hsLe⟩, hsLoSq⟩, hsHiSq⟩ := hpost
      have hv_pos : 0 < v := lt_of_lt_of_le (div_pos (by exact_mod_cast hIpos) hpS) hv.1
      have hsHi_nn : (0 : ℝ) ≤ (sHi : ℝ) / (pS56 : ℝ) :=
        div_nonneg (by exact_mod_cast le_of_lt (lt_of_lt_of_le hsLoPos hsLe)) (le_of_lt hpS)
      have hsLoSqR : (sLo : ℝ) * (sLo : ℝ) ≤ (I.lo : ℝ) * (pS56 : ℝ) := by exact_mod_cast hsLoSq
      have hsHiSqR : (I.hi : ℝ) * (pS56 : ℝ) ≤ (sHi : ℝ) * (sHi : ℝ) := by exact_mod_cast hsHiSq
      have h1 : ((sLo : ℝ) / (pS56 : ℝ)) ^ 2 ≤ v := by
        have hsq : ((sLo : ℝ) / (pS56 : ℝ)) ^ 2 ≤ (I.lo : ℝ) / (pS56 : ℝ) := by
          rw [sq, div_mul_div_comm, div_le_div_iff₀ (mul_pos hpS hpS) hpS]; nlinarith
        exact le_trans hsq hv.1
      have h2 : v ≤ ((sHi : ℝ) / (pS56 : ℝ)) ^ 2 := by
        have hsq : (I.hi : ℝ) / (pS56 : ℝ) ≤ ((sHi : ℝ) / (pS56 : ℝ)) ^ 2 := by
          rw [sq, div_mul_div_comm, div_le_div_iff₀ hpS (mul_pos hpS hpS)]; nlinarith
        exact le_trans hv.2 hsq
      exact ⟨hv_pos, Real.le_sqrt_of_sq_le h1, (Real.sqrt_le_left hsHi_nn).mpr h2⟩
    · cases hok
  · cases hok

/-! ### `2^56` `atan` Value & Derivative Soundness -/

private theorem fAtanCoef_mem (k : Nat) (hk : k < 10) :
    fqiMem (fAtanCoef k) ((atanCoefQ k : ℚ) : ℝ) := by
  have hpS := f56_pS_pos_R
  unfold fqiMem fAtanCoef atanCoefQ
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      norm_num [pS56]
  | _ + 10 => omega

private theorem fAtanPoly_mem : ∀ (m k : Nat) (U : FQI) (u : ℚ),
    k + m ≤ 10 → fqiMem U (u : ℝ) → fqiMem (fAtanPoly k m U) ((atanPolyQ k m u : ℚ) : ℝ)
  | 0, _, _, _, _, _ => by simp [fAtanPoly, atanPolyQ, fqiMem_zero]
  | m + 1, k, U, u, hkm, hU => by
      simp only [fAtanPoly, atanPolyQ, Rat.cast_add, Rat.cast_mul, Rat.cast_neg]
      have hc := fAtanCoef_mem k (by omega)
      have ih := fAtanPoly_mem m (k + 1) U u (by omega) hU
      exact fqiMem_add hc (fqiMem_mul (fqiMem_neg hU) ih)

private theorem fAtanLoPoly_le {s : Int} (hs : 0 ≤ s) :
    ((fAtanLoPoly s : Int) : ℝ) / (pS56 : ℝ) ≤ Real.arctan ((s : ℝ) / (pS56 : ℝ)) := by
  set q : ℚ := (s : ℚ) / (pS56 : ℚ)
  have hqR : (q : ℝ) = (s : ℝ) / (pS56 : ℝ) := by simp [q]
  have hS : fqiMem ⟨s, s⟩ (q : ℝ) := by unfold fqiMem; rw [hqR]; exact ⟨le_rfl, le_rfl⟩
  have hU : fqiMem (fMul ⟨s, s⟩ ⟨s, s⟩) ((q * q : ℚ) : ℝ) := by
    rw [Rat.cast_mul]; exact fqiMem_mul hS hS
  have hP := fAtanPoly_mem 10 0 (fMul ⟨s, s⟩ ⟨s, s⟩) (q * q) (by omega) hU
  have hM := fqiMem_mul hS hP
  rw [atanPolyQ_cast, Rat.cast_mul, hqR] at hM
  have hsR : 0 ≤ (s : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hs) (le_of_lt f56_pS_pos_R)
  exact le_trans hM.1 (atanPoly10_le_arctan hsR)

private theorem fAtanHiPoly_ge {s : Int} (hs : 0 ≤ s) :
    Real.arctan ((s : ℝ) / (pS56 : ℝ)) ≤ ((fAtanHiPoly s : Int) : ℝ) / (pS56 : ℝ) := by
  set q : ℚ := (s : ℚ) / (pS56 : ℚ)
  have hqR : (q : ℝ) = (s : ℝ) / (pS56 : ℝ) := by simp [q]
  have hS : fqiMem ⟨s, s⟩ (q : ℝ) := by unfold fqiMem; rw [hqR]; exact ⟨le_rfl, le_rfl⟩
  have hU : fqiMem (fMul ⟨s, s⟩ ⟨s, s⟩) ((q * q : ℚ) : ℝ) := by
    rw [Rat.cast_mul]; exact fqiMem_mul hS hS
  have hP := fAtanPoly_mem 9 0 (fMul ⟨s, s⟩ ⟨s, s⟩) (q * q) (by omega) hU
  have hM := fqiMem_mul hS hP
  rw [atanPolyQ_cast, Rat.cast_mul, hqR] at hM
  have hsR : 0 ≤ (s : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hs) (le_of_lt f56_pS_pos_R)
  exact le_trans (arctan_le_atanPoly9 hsR) hM.2

private theorem fHalfPi_bounds :
    (fHalfPiLo : ℝ) / (pS56 : ℝ) ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ (fHalfPiHi : ℝ) / (pS56 : ℝ) := by
  obtain ⟨h1, h2⟩ := pi_bounds_real
  push_cast at h1 h2
  exact ⟨by norm_num [fHalfPiLo, pS56]; linarith, by norm_num [fHalfPiHi, pS56]; linarith⟩

private theorem fAtanLoPt_le (q : Int) :
    ((fAtanLoPt q : Int) : ℝ) / (pS56 : ℝ) ≤ Real.arctan ((q : ℝ) / (pS56 : ℝ)) := by
  have hpS := f56_pS_pos_R
  obtain ⟨hpiL, hpiH⟩ := fHalfPi_bounds
  unfold fAtanLoPt
  by_cases h1 : pS56 ≤ q
  · rw [if_pos h1]
    have hqI : 0 < q := lt_of_lt_of_le f56_pS_pos_I h1
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqI
    have hc := f56_div_le_fCeilDiv pS56Sq q hqI
    rw [f56_pS56Sq_R] at hc
    have hceil_nn : 0 ≤ fCeilDiv pS56Sq q := by
      have : (0 : ℝ) ≤ (fCeilDiv pS56Sq q : ℝ) := le_trans (by positivity) hc
      exact_mod_cast this
    have hinv_le : ((q : ℝ) / (pS56 : ℝ))⁻¹ ≤ ((fCeilDiv pS56Sq q : Int) : ℝ) / (pS56 : ℝ) := by
      have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
      have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / (q : ℝ)) / (pS56 : ℝ) = ((q : ℝ) / (pS56 : ℝ))⁻¹ := by
        field_simp [ne_of_gt hpS, ne_of_gt hqR]
      linarith
    have hatan_hi := le_trans (Real.arctan_mono hinv_le) (fAtanHiPoly_ge hceil_nn)
    have hinv_eq := Real.arctan_inv_of_pos (div_pos hqR hpS)
    push_cast; rw [sub_div]; linarith
  · rw [if_neg h1]
    by_cases h2 : 0 ≤ q
    · rw [if_pos h2]; exact fAtanLoPoly_le h2
    · rw [if_neg h2]
      by_cases h3 : -pS56 ≤ q
      · rw [if_pos h3]
        have hnq : 0 ≤ -q := by omega
        have hhi := fAtanHiPoly_ge hnq
        push_cast at hhi ⊢
        rw [neg_div] at hhi
        rw [neg_div]
        rw [Real.arctan_neg] at hhi
        linarith
      · rw [if_neg h3]
        have hnqI : 0 < -q := by omega
        have hnqR : (0 : ℝ) < -(q : ℝ) := by exact_mod_cast hnqI
        have hf := f56_ediv_le pS56Sq (-q) hnqI
        push_cast at hf; rw [f56_pS56Sq_R] at hf
        have hfl_nn : 0 ≤ Int.ediv pS56Sq (-q) := Int.ediv_nonneg (by decide) (le_of_lt hnqI)
        have hinv_ge : ((Int.ediv pS56Sq (-q) : Int) : ℝ) / (pS56 : ℝ) ≤ (-(q : ℝ) / (pS56 : ℝ))⁻¹ := by
          have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
          have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / -(q : ℝ)) / (pS56 : ℝ) = (-(q : ℝ) / (pS56 : ℝ))⁻¹ := by
            field_simp [ne_of_gt hpS, ne_of_gt hnqR]
          linarith
        have hatan_lo := le_trans (fAtanLoPoly_le hfl_nn) (Real.arctan_mono hinv_ge)
        have hinv_eq := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos (by linarith : (q : ℝ) < 0) hpS)
        have hneg_inv : (-(q : ℝ) / (pS56 : ℝ))⁻¹ = -((q : ℝ) / (pS56 : ℝ))⁻¹ := by
          rw [neg_div, inv_neg]
        rw [hneg_inv, Real.arctan_neg] at hatan_lo
        push_cast; rw [sub_div]; linarith

private theorem fAtanHiPt_ge (q : Int) :
    Real.arctan ((q : ℝ) / (pS56 : ℝ)) ≤ ((fAtanHiPt q : Int) : ℝ) / (pS56 : ℝ) := by
  have hpS := f56_pS_pos_R
  obtain ⟨hpiL, hpiH⟩ := fHalfPi_bounds
  unfold fAtanHiPt
  by_cases h1 : pS56 ≤ q
  · rw [if_pos h1]
    have hqI : 0 < q := lt_of_lt_of_le f56_pS_pos_I h1
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqI
    have hf := f56_ediv_le pS56Sq q hqI
    rw [f56_pS56Sq_R] at hf
    have hfl_nn : 0 ≤ Int.ediv pS56Sq q := Int.ediv_nonneg (by decide) (le_of_lt hqI)
    have hinv_ge : ((Int.ediv pS56Sq q : Int) : ℝ) / (pS56 : ℝ) ≤ ((q : ℝ) / (pS56 : ℝ))⁻¹ := by
      have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
      have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / (q : ℝ)) / (pS56 : ℝ) = ((q : ℝ) / (pS56 : ℝ))⁻¹ := by
        field_simp [ne_of_gt hpS, ne_of_gt hqR]
      linarith
    have hatan_lo := le_trans (fAtanLoPoly_le hfl_nn) (Real.arctan_mono hinv_ge)
    have hinv_eq := Real.arctan_inv_of_pos (div_pos hqR hpS)
    push_cast; rw [sub_div]; linarith
  · rw [if_neg h1]
    by_cases h2 : 0 ≤ q
    · rw [if_pos h2]; exact fAtanHiPoly_ge h2
    · rw [if_neg h2]
      by_cases h3 : -pS56 ≤ q
      · rw [if_pos h3]
        have hnq : 0 ≤ -q := by omega
        have hlo := fAtanLoPoly_le hnq
        push_cast at hlo ⊢
        rw [neg_div] at hlo
        rw [neg_div]
        rw [Real.arctan_neg] at hlo
        linarith
      · rw [if_neg h3]
        have hnqI : 0 < -q := by omega
        have hnqR : (0 : ℝ) < -(q : ℝ) := by exact_mod_cast hnqI
        have hc := f56_div_le_fCeilDiv pS56Sq (-q) hnqI
        push_cast at hc; rw [f56_pS56Sq_R] at hc
        have hceil_nn : 0 ≤ fCeilDiv pS56Sq (-q) := by
          have : (0 : ℝ) ≤ (fCeilDiv pS56Sq (-q) : ℝ) := le_trans (by positivity) hc
          exact_mod_cast this
        have hinv_le : (-(q : ℝ) / (pS56 : ℝ))⁻¹ ≤ ((fCeilDiv pS56Sq (-q) : Int) : ℝ) / (pS56 : ℝ) := by
          have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
          have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / -(q : ℝ)) / (pS56 : ℝ) = (-(q : ℝ) / (pS56 : ℝ))⁻¹ := by
            field_simp [ne_of_gt hpS, ne_of_gt hnqR]
          linarith
        have hatan_hi := le_trans (Real.arctan_mono hinv_le) (fAtanHiPoly_ge hceil_nn)
        have hinv_eq := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos (by linarith : (q : ℝ) < 0) hpS)
        have hneg_inv : (-(q : ℝ) / (pS56 : ℝ))⁻¹ = -((q : ℝ) / (pS56 : ℝ))⁻¹ := by
          rw [neg_div, inv_neg]
        rw [hneg_inv, Real.arctan_neg] at hatan_hi
        push_cast; rw [sub_div]; linarith

theorem fAtanValuePX_sound {V : FQI} {v : ℝ} (hv : fqiMem V v) :
    fqiMem (fAtanValuePX V) (Real.arctan v) :=
  ⟨le_trans (fAtanLoPt_le V.lo) (Real.arctan_mono hv.1),
   le_trans (Real.arctan_mono hv.2) (fAtanHiPt_ge V.hi)⟩

theorem fAtanFirst_sound {V : FQI} {v : ℝ} (hv : fqiMem V v) :
    fqiMem (fAtanFirst V) ((1 + v ^ 2)⁻¹) := by
  have hpS := f56_pS_pos_R
  have hpS2 : (0 : ℝ) < (pS56 : ℝ) * (pS56 : ℝ) := mul_pos hpS hpS
  set R := fIabs V
  have hR_bd : |v| ≤ (R : ℝ) / (pS56 : ℝ) := fqiMem_iabs hv
  have hR_nn : 0 ≤ (R : ℝ) := by
    have h0 : 0 ≤ (R : ℝ) / (pS56 : ℝ) := le_trans (abs_nonneg _) hR_bd
    have h1 := mul_nonneg h0 (le_of_lt hpS)
    rwa [div_mul_cancel₀ _ (ne_of_gt hpS)] at h1
  have hv2_le : v ^ 2 ≤ ((R : ℝ) / (pS56 : ℝ)) ^ 2 := by
    have : |v| ^ 2 ≤ ((R : ℝ) / (pS56 : ℝ)) ^ 2 := by nlinarith [abs_nonneg v]
    rwa [sq_abs] at this
  set sqMin := if V.lo ≤ 0 && 0 ≤ V.hi then 0 else min (V.lo * V.lo) (V.hi * V.hi)
  have hsqMin_nn : (0 : Int) ≤ sqMin := by
    dsimp only [sqMin]
    split
    · exact le_refl 0
    · exact le_min (mul_self_nonneg _) (mul_self_nonneg _)
  have hsqMin_le : (sqMin : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)) ≤ v ^ 2 := by
    dsimp only [sqMin]
    split
    · simp; positivity
    · rename_i hnot
      have hlo_le : V.lo ≤ V.hi := fqiMem_lo_le_hi hv
      have hcase : 0 < V.lo ∨ V.hi < 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnot; omega
      rw [Int.cast_min, Int.cast_mul, Int.cast_mul]
      rcases hcase with hpos | hneg
      · have h1 : (V.lo : ℝ) / (pS56 : ℝ) ≤ v := hv.1
        have h0 : 0 < (V.lo : ℝ) / (pS56 : ℝ) := div_pos (by exact_mod_cast hpos) hpS
        have hsq : ((V.lo : ℝ) * (V.lo : ℝ)) / ((pS56 : ℝ) * (pS56 : ℝ)) ≤ v ^ 2 := by
          have : ((V.lo : ℝ) / (pS56 : ℝ)) ^ 2 ≤ v ^ 2 := by nlinarith
          have hrw : ((V.lo : ℝ) / (pS56 : ℝ)) ^ 2 = ((V.lo : ℝ) * (V.lo : ℝ)) / ((pS56 : ℝ) * (pS56 : ℝ)) := by ring
          linarith
        exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) (le_of_lt hpS2)) hsq
      · have h2 : v ≤ (V.hi : ℝ) / (pS56 : ℝ) := hv.2
        have h0 : (V.hi : ℝ) / (pS56 : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) hpS
        have hsq : ((V.hi : ℝ) * (V.hi : ℝ)) / ((pS56 : ℝ) * (pS56 : ℝ)) ≤ v ^ 2 := by
          have : ((V.hi : ℝ) / (pS56 : ℝ)) ^ 2 ≤ v ^ 2 := by nlinarith
          have hrw : ((V.hi : ℝ) / (pS56 : ℝ)) ^ 2 = ((V.hi : ℝ) * (V.hi : ℝ)) / ((pS56 : ℝ) * (pS56 : ℝ)) := by ring
          linarith
        exact le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (le_of_lt hpS2)) hsq
  have hden1I : (0 : Int) < pS56Sq + R * R := by
    have : (0 : Int) < pS56Sq := by decide
    have : 0 ≤ R * R := mul_self_nonneg R
    omega
  have hden2I : (0 : Int) < pS56Sq + sqMin := by
    have : (0 : Int) < pS56Sq := by decide
    omega
  unfold fqiMem fAtanFirst
  dsimp only
  constructor
  · have hf := f56_ediv_le pS56Cube (pS56Sq + R * R) hden1I
    push_cast at hf; rw [f56_pS56Cube_R, f56_pS56Sq_R] at hf
    have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
    have hden_pos : 0 < (pS56 : ℝ) * (pS56 : ℝ) + (R : ℝ) * (R : ℝ) := by positivity
    have hrw : ((pS56 : ℝ) * (pS56 : ℝ) * (pS56 : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ) + (R : ℝ) * (R : ℝ))) / (pS56 : ℝ) =
        (1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2)⁻¹ := by
      field_simp [ne_of_gt hpS, ne_of_gt hden_pos]
    have hinv : (1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2)⁻¹ ≤ (1 + v ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    linarith
  · have hc := f56_div_le_fCeilDiv pS56Cube (pS56Sq + sqMin) hden2I
    push_cast at hc; rw [f56_pS56Cube_R, f56_pS56Sq_R] at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hden_pos : 0 < (pS56 : ℝ) * (pS56 : ℝ) + (sqMin : ℝ) := by
      have : (0 : ℝ) ≤ (sqMin : ℝ) := by exact_mod_cast hsqMin_nn
      positivity
    have hrw : ((pS56 : ℝ) * (pS56 : ℝ) * (pS56 : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ) + (sqMin : ℝ))) / (pS56 : ℝ) =
        (1 + (sqMin : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)))⁻¹ := by
      field_simp [ne_of_gt hpS, ne_of_gt hden_pos]
    have hinv : (1 + v ^ 2)⁻¹ ≤ (1 + (sqMin : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)))⁻¹ :=
      inv_anti₀ (by
        have : (0 : ℝ) ≤ (sqMin : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)) :=
          div_nonneg (by exact_mod_cast hsqMin_nn) (le_of_lt hpS2)
        linarith) (by linarith)
    linarith

theorem fCapTight_sound {VB : FQI} {v : ℝ} (hv : fqiMem VB v) :
    fqiMem (fCapTight VB) ((-2 * v) / (1 + v ^ 2) ^ 2) := by
  have hpS := f56_pS_pos_R
  have hpS2 : (0 : ℝ) < (pS56 : ℝ) * (pS56 : ℝ) := mul_pos hpS hpS
  set u : ℝ := |v|
  have hu_nn : 0 ≤ u := abs_nonneg v
  have habs_eq : |(-2 * v) / (1 + v ^ 2) ^ 2| = (2 * u) / (1 + u ^ 2) ^ 2 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : 0 < (1 + v ^ 2) ^ 2), sq_abs]
  have hcap_bound : (2 * u) / (1 + u ^ 2) ^ 2 ≤ (fCap2 : ℝ) / (pS56 : ℝ) := by
    have h13 : (2 * u) / (1 + u ^ 2) ^ 2 ≤ 13 / 20 := by
      rw [div_le_iff₀ (by positivity)]
      have hs1 : 0 ≤ 13 * (u ^ 2 - 1 / 3) ^ 2 := by positivity
      have hs2 : 0 ≤ (104 / 3 : ℝ) * (u - 15 / 26) ^ 2 := by positivity
      linarith
    have hc2 : (13 / 20 : ℝ) ≤ (fCap2 : ℝ) / (pS56 : ℝ) := by norm_num [fCap2, pS56]
    linarith
  set R := fIabs VB
  have hR_bd : u ≤ (R : ℝ) / (pS56 : ℝ) := fqiMem_iabs hv
  have hR_nn_I : (0 : Int) ≤ R := by
    have : (0 : ℝ) ≤ (R : ℝ) := by
      have := mul_nonneg (le_trans hu_nn hR_bd) (le_of_lt hpS)
      rwa [div_mul_cancel₀ _ (ne_of_gt hpS)] at this
    exact_mod_cast this
  set r2 := if VB.lo ≤ 0 && 0 ≤ VB.hi then 0
            else if 0 ≤ VB.lo then pFloor56 (VB.lo * VB.lo)
            else pFloor56 (VB.hi * VB.hi)
  have hr2_nn : (0 : Int) ≤ r2 := by
    dsimp only [r2]
    split
    · exact le_refl 0
    · split
      · exact Int.ediv_nonneg (mul_self_nonneg _) (le_of_lt f56_pS_pos_I)
      · exact Int.ediv_nonneg (mul_self_nonneg _) (le_of_lt f56_pS_pos_I)
  have hr2_le : (r2 : ℝ) / (pS56 : ℝ) ≤ u ^ 2 := by
    rw [show u ^ 2 = v ^ 2 from sq_abs v]
    dsimp only [r2]
    split
    · simp; positivity
    · rename_i hnot
      have hlo_le : VB.lo ≤ VB.hi := fqiMem_lo_le_hi hv
      split
      · rename_i hpos
        have hf := f56_pFloor56_le (VB.lo * VB.lo)
        push_cast at hf
        have h1 := div_le_div_of_nonneg_right hf (le_of_lt hpS)
        have hlo_nn : 0 ≤ (VB.lo : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hpos) (le_of_lt hpS)
        have hsq : ((VB.lo : ℝ) / (pS56 : ℝ)) ^ 2 ≤ v ^ 2 := by nlinarith [hv.1]
        have hrw : ((VB.lo : ℝ) * (VB.lo : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) = ((VB.lo : ℝ) / (pS56 : ℝ)) ^ 2 := by ring
        linarith
      · rename_i hneg_lo
        have hneg_hi : VB.hi < 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hnot; omega
        have hf := f56_pFloor56_le (VB.hi * VB.hi)
        push_cast at hf
        have h1 := div_le_div_of_nonneg_right hf (le_of_lt hpS)
        have hhi_np : (VB.hi : ℝ) / (pS56 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt hneg_hi) (le_of_lt hpS)
        have hsq : ((VB.hi : ℝ) / (pS56 : ℝ)) ^ 2 ≤ v ^ 2 := by nlinarith [hv.2]
        have hrw : ((VB.hi : ℝ) * (VB.hi : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) = ((VB.hi : ℝ) / (pS56 : ℝ)) ^ 2 := by ring
        linarith
  have hmain : ∀ b : Int, (2 * u) / (1 + u ^ 2) ^ 2 ≤ (b : ℝ) / (pS56 : ℝ) →
      fqiMem ⟨-b, b⟩ ((-2 * v) / (1 + v ^ 2) ^ 2) := by
    intro b hb
    have hab : |(-2 * v) / (1 + v ^ 2) ^ 2| ≤ (b : ℝ) / (pS56 : ℝ) := by rw [habs_eq]; exact hb
    obtain ⟨h1, h2⟩ := abs_le.mp hab
    unfold fqiMem; push_cast; rw [neg_div]; exact ⟨h1, h2⟩
  unfold fCapTight
  dsimp only
  apply hmain
  split
  · rename_i hRle1
    rw [Int.cast_min, le_div_iff₀ hpS]
    have hmin_div : ∀ (x y : ℝ), (2 * u) / (1 + u ^ 2) ^ 2 ≤ x / (pS56 : ℝ) →
        (2 * u) / (1 + u ^ 2) ^ 2 ≤ y / (pS56 : ℝ) →
        (2 * u) / (1 + u ^ 2) ^ 2 * (pS56 : ℝ) ≤ min x y := by
      intro x y hx hy
      exact le_min ((le_div_iff₀ hpS).mp hx) ((le_div_iff₀ hpS).mp hy)
    refine hmin_div _ _ ?_ hcap_bound
    set rr := pFloor56 (R * R)
    have hrr_nn : (0 : Int) ≤ rr := Int.ediv_nonneg (mul_self_nonneg _) (le_of_lt f56_pS_pos_I)
    have hrr_le : (rr : ℝ) / (pS56 : ℝ) ≤ ((R : ℝ) / (pS56 : ℝ)) ^ 2 := by
      have hf := f56_pFloor56_le (R * R); push_cast at hf
      have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
      have hrw : ((R : ℝ) * (R : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) = ((R : ℝ) / (pS56 : ℝ)) ^ 2 := by ring
      linarith
    set den := pFloor56 ((pS56 + rr) * (pS56 + r2))
    have hden_pos_I : (0 : Int) < den := by
      have h1 : pS56 ≤ pS56 + rr := by omega
      have h2 : pS56 ≤ pS56 + r2 := by omega
      have hmul : pS56 * pS56 ≤ (pS56 + rr) * (pS56 + r2) := mul_le_mul h1 h2 (by decide) (by omega)
      have hdiv : pS56 ≤ Int.ediv ((pS56 + rr) * (pS56 + r2)) pS56 := by
        change pS56 ≤ ((pS56 + rr) * (pS56 + r2)) / pS56
        have hrem := Int.mul_ediv_add_emod ((pS56 + rr) * (pS56 + r2)) pS56
        have hlt := Int.emod_lt_of_pos ((pS56 + rr) * (pS56 + r2)) f56_pS_pos_I
        have hpos : (0 : Int) < pS56 := f56_pS_pos_I
        nlinarith
      have : (0 : Int) < pS56 := f56_pS_pos_I
      exact lt_of_lt_of_le this hdiv
    have hden_pos_R : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos_I
    have hden_le : (den : ℝ) / (pS56 : ℝ) ≤ (1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2) * (1 + (r2 : ℝ) / (pS56 : ℝ)) := by
      have hf := f56_pFloor56_le ((pS56 + rr) * (pS56 + r2)); push_cast at hf
      have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
      have hrw : (((pS56 : ℝ) + (rr : ℝ)) * ((pS56 : ℝ) + (r2 : ℝ)) / (pS56 : ℝ)) / (pS56 : ℝ) =
          (1 + (rr : ℝ) / (pS56 : ℝ)) * (1 + (r2 : ℝ) / (pS56 : ℝ)) := by
        field_simp [ne_of_gt hpS]
      have hrr_nnR : (0 : ℝ) ≤ (rr : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hrr_nn) (le_of_lt hpS)
      have hr2_nnR : (0 : ℝ) ≤ (r2 : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hr2_nn) (le_of_lt hpS)
      nlinarith
    have hRle1R : (R : ℝ) / (pS56 : ℝ) ≤ 1 := by
      rw [div_le_one hpS]; exact_mod_cast hRle1
    have hmono : (2 * u) / (1 + u ^ 2) ≤ (2 * ((R : ℝ) / (pS56 : ℝ))) / (1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 0 ≤ (R : ℝ) / (pS56 : ℝ) - u := by linarith
      have h2 : 0 ≤ 1 - u * ((R : ℝ) / (pS56 : ℝ)) := by nlinarith
      nlinarith
    have hstep1 : (2 * u) / (1 + u ^ 2) ^ 2 ≤
        (2 * ((R : ℝ) / (pS56 : ℝ))) / ((1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2) * (1 + (r2 : ℝ) / (pS56 : ℝ))) := by
      have hr2_nnR : (0 : ℝ) ≤ (r2 : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hr2_nn) (le_of_lt hpS)
      have h1 : (2 * u) / (1 + u ^ 2) ^ 2 = ((2 * u) / (1 + u ^ 2)) / (1 + u ^ 2) := by
        rw [div_div, sq]
      have h2 : ((2 * u) / (1 + u ^ 2)) / (1 + u ^ 2) ≤
          ((2 * ((R : ℝ) / (pS56 : ℝ))) / (1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2)) / (1 + (r2 : ℝ) / (pS56 : ℝ)) :=
        div_le_div₀ (by positivity) hmono (by linarith) (by linarith)
      rw [h1]; exact le_trans h2 (by rw [div_div])
    have hstep2 : (2 * ((R : ℝ) / (pS56 : ℝ))) / ((1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2) * (1 + (r2 : ℝ) / (pS56 : ℝ))) ≤
        (2 * ((R : ℝ) / (pS56 : ℝ))) / ((den : ℝ) / (pS56 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos hden_pos_R hpS) hden_le
    have hc := f56_div_le_fCeilDiv (2 * R * pS56) den hden_pos_I
    push_cast at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hrw : (2 * (R : ℝ) * (pS56 : ℝ) / (den : ℝ)) / (pS56 : ℝ) =
        (2 * ((R : ℝ) / (pS56 : ℝ))) / ((den : ℝ) / (pS56 : ℝ)) := by
      field_simp [ne_of_gt hpS, ne_of_gt hden_pos_R]
    linarith
  · rw [Int.cast_min, le_div_iff₀ hpS]
    have hmin_div : ∀ (x y : ℝ), (2 * u) / (1 + u ^ 2) ^ 2 ≤ x / (pS56 : ℝ) →
        (2 * u) / (1 + u ^ 2) ^ 2 ≤ y / (pS56 : ℝ) →
        (2 * u) / (1 + u ^ 2) ^ 2 * (pS56 : ℝ) ≤ min x y := by
      intro x y hx hy
      exact le_min ((le_div_iff₀ hpS).mp hx) ((le_div_iff₀ hpS).mp hy)
    refine hmin_div _ _ ?_ hcap_bound
    have hdenI : (0 : Int) < pS56 + r2 := by have := f56_pS_pos_I; omega
    have hdenR : (0 : ℝ) < (pS56 : ℝ) + (r2 : ℝ) := by exact_mod_cast hdenI
    have hr2_nnR : (0 : ℝ) ≤ (r2 : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hr2_nn) (le_of_lt hpS)
    have hstep1 : (2 * u) / (1 + u ^ 2) ^ 2 ≤ 1 / (1 + (r2 : ℝ) / (pS56 : ℝ)) := by
      have h2u : 2 * u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
      have h1 : (2 * u) / (1 + u ^ 2) ^ 2 ≤ 1 / (1 + u ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 : 1 / (1 + u ^ 2) ≤ 1 / (1 + (r2 : ℝ) / (pS56 : ℝ)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    have hc := f56_div_le_fCeilDiv pS56Sq (pS56 + r2) hdenI
    push_cast at hc; rw [f56_pS56Sq_R] at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / ((pS56 : ℝ) + (r2 : ℝ))) / (pS56 : ℝ) =
        1 / (1 + (r2 : ℝ) / (pS56 : ℝ)) := by
      field_simp [ne_of_gt hpS, ne_of_gt hdenR]
    linarith


/-! ### Ox Tag-7 Constant Membership (`fPi2`, `fPi4`, `f8Mm1`, `f4Mm1Pi`, `fGchi0`, `fGchi1`) -/

theorem fPi2_mem : fqiMem fPi2 (Real.pi / 2) := by
  obtain ⟨hm1, hm2⟩ := pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [fPi2, pS56]; linarith, by norm_num [fPi2, pS56]; linarith⟩

theorem fPi4_mem : fqiMem fPi4 (Real.pi / 4) := by
  obtain ⟨hm1, hm2⟩ := pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [fPi4, pS56]; linarith, by norm_num [fPi4, pS56]; linarith⟩

theorem f8Mm1_mem : fqiMem f8Mm1 (8 * mm1) := by
  obtain ⟨hm1, hm2⟩ := mm1_bounds_real
  exact ⟨by norm_num [f8Mm1, pS56]; linarith, by norm_num [f8Mm1, pS56]; linarith⟩

theorem f4Mm1Pi_mem : fqiMem f4Mm1Pi (4 * mm1 / Real.pi) := by
  obtain ⟨h1, h2⟩ := mm1_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · rw [le_div_iff₀ hpi]; norm_num [f4Mm1Pi, pS56]; nlinarith
  · rw [div_le_iff₀ hpi]; norm_num [f4Mm1Pi, pS56]; nlinarith

theorem fGchi0_mem : fqiMem fGchi0 gchi0R := by
  obtain ⟨hm1a, hm1b⟩ := mm1_bounds_real
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h4a : 4 * (2024161663 / 2000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ 4 * mm1 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have h4b : 4 * mm1 / Real.pi ≤ 4 * (5060404461 / 5000000000 : ℝ) / (157079632679489661923 / 50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  have hm2pa : (127072521 / 5000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ mm2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (254145093 / 10000000000 : ℝ) / (157079632679489661923 / 50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  unfold gchi0R
  exact ⟨by norm_num [fGchi0, pS56] at h4a hm2pb ⊢; linarith,
         by norm_num [fGchi0, pS56] at h4b hm2pa ⊢; linarith⟩

theorem fGchi1_mem : fqiMem fGchi1 gchi1R := by
  obtain ⟨hm2a, hm2b⟩ := mm2_bounds_real
  obtain ⟨hp1, hp2⟩ := pi_bounds_real
  push_cast at hp1 hp2
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hm2pa : (127072521 / 5000000000 : ℝ) / (314159265358979323847 / 100000000000000000000) ≤ mm2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; nlinarith
  have hm2pb : mm2 / Real.pi ≤ (254145093 / 10000000000 : ℝ) / (157079632679489661923 / 50000000000000000000) := by
    rw [div_le_div_iff₀ hpi (by norm_num)]; nlinarith
  unfold gchi1R
  exact ⟨by norm_num [fGchi1, pS56] at hm2pa ⊢; linarith,
         by norm_num [fGchi1, pS56] at hm2pb ⊢; linarith⟩

/-! ## 2. Box Geometry & `ActiveEncl` -/

structure RActiveEncl (b : CBox6) (f : (Fin 6 → ℝ) → ℝ) (X : FlatJet6) : Prop where
  diff2 : ∀ x, (tBox b).mem x → ContDiffAt ℝ 2 f x
  v_mem : fqiMem X.v (f (boxMidR b))
  g_mem : ∀ i : Fin 6, (mkFlatBox56 b).getA i = true → fqiMem (X.getG i) (partial1 i f (boxMidR b))
  e_mem : ∀ i j : Fin 6, (mkFlatBox56 b).getA i = true → (mkFlatBox56 b).getA j = true →
    ∀ ξ, (tBox b).mem ξ → fqiMem (X.getE i j) (partial2 j i f ξ)
  const_ok : X.isConst = true → ∃ k : ℝ, ∀ x, f x = k

private theorem RActiveEncl.toLp {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6}
    (h : RActiveEncl b f X) : ActiveEncl b f X :=
  ⟨h.diff2, h.v_mem, h.g_mem, h.e_mem, h.const_ok⟩

private theorem boxValid_le {b : CBox6} (hv : boxValidB b.lo b.hi = true) (i : Fin 6) :
    (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) := by
  exact_mod_cast (qrVal_le _ _).mp (List.all_eq_true.mp hv i (List.mem_finRange i))

private theorem boxMidR_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    (tBox b).mem (boxMidR b) := by
  intro i
  have hle := boxValid_le hv i
  have hmid : boxMidR b i = ((qrToQ (b.lo i) : ℝ) + (qrToQ (b.hi i) : ℝ)) / 2 := by
    change (qrToQ (qrMid (b.lo i) (b.hi i)) : ℝ) = _
    rw [qrMid_toQ]; push_cast; ring
  change (qrToQ (b.lo i) : ℝ) ≤ boxMidR b i ∧ boxMidR b i ≤ (qrToQ (b.hi i) : ℝ)
  rw [hmid]; exact ⟨by linarith, by linarith⟩

private theorem tBox_convex (b : CBox6) (x : Fin 6 → ℝ) (hx : (tBox b).mem x)
    (hv : boxValidB b.lo b.hi = true) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (tBox b).mem (fun i => boxMidR b i + t * (x i - boxMidR b i)) := by
  intro i
  have hcm := boxMidR_mem hv i
  have hxm := hx i
  have ht0 := ht.1; have ht1 := ht.2
  exact ⟨by nlinarith, by nlinarith⟩

private theorem flatBox_getW_eq (b : CBox6) (i : Fin 6) :
    (mkFlatBox56 b).getW i = fPackQRUp56 (qrRad (b.lo i) (b.hi i)) := by
  fin_cases i <;> rfl

private theorem flatBox_getA_eq (b : CBox6) (i : Fin 6) :
    (mkFlatBox56 b).getA i = decide (0 < (mkFlatBox56 b).getW i) := by
  fin_cases i <;> rfl

private theorem flatBox_delta_bound {b : CBox6} (_hv : boxValidB b.lo b.hi = true)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (i : Fin 6) :
    |x i - boxMidR b i| ≤ ((mkFlatBox56 b).getW i : ℝ) / (pS56 : ℝ) := by
  have hmid : boxMidR b i = ((qrToQ (b.lo i) : ℝ) + (qrToQ (b.hi i) : ℝ)) / 2 := by
    change (qrToQ (qrMid (b.lo i) (b.hi i)) : ℝ) = _
    rw [qrMid_toQ]; push_cast; ring
  have hrad : (qrToQ (qrRad (b.lo i) (b.hi i)) : ℝ) =
      ((qrToQ (b.hi i) : ℝ) - (qrToQ (b.lo i) : ℝ)) / 2 := by
    rw [qrRad_toQ]; push_cast; ring
  have hxi : (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ) := hx i
  have habs : |x i - boxMidR b i| ≤ (qrToQ (qrRad (b.lo i) (b.hi i)) : ℝ) := by
    rw [hmid, hrad, abs_le]; exact ⟨by linarith, by linarith⟩
  rw [flatBox_getW_eq]
  exact le_trans habs (fPackQRUp56_ge _)

private theorem flatBox_inactive_delta_zero {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) {i : Fin 6} (hi : (mkFlatBox56 b).getA i = false) :
    x i - boxMidR b i = 0 := by
  rw [flatBox_getA_eq, decide_eq_false_iff_not, not_lt] at hi
  have hbd := flatBox_delta_bound hv hx i
  have h0 : ((mkFlatBox56 b).getW i : ℝ) / (pS56 : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hi) (le_of_lt f56_pS_pos_R)
  exact abs_eq_zero.mp (le_antisymm (le_trans hbd h0) (abs_nonneg _))

private theorem flatJet_getE_comm (X : FlatJet6) (i j : Fin 6) : X.getE j i = X.getE i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem activeEncl_const_partial1 {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6}
    (h : RActiveEncl b f X) (hc : X.isConst = true) (i : Fin 6) (x : Fin 6 → ℝ) :
    partial1 i f x = 0 := by
  obtain ⟨k, hk⟩ := h.const_ok hc
  have hfeq : f = fun _ => k := funext hk
  rw [hfeq]; unfold partial1; simp

private theorem activeEncl_const_partial2 {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6}
    (h : RActiveEncl b f X) (hc : X.isConst = true) (j i : Fin 6) (x : Fin 6 → ℝ) :
    partial2 j i f x = 0 := by
  obtain ⟨k, hk⟩ := h.const_ok hc
  have hfeq : f = fun _ => k := funext hk
  rw [hfeq]; unfold partial2 partial1; simp

/-! ## 3. Box-Inflation Bounds (`fPBCoord56_mem`, `fPB56_mem`, `fVB56_mem`) -/

private theorem fRowSum56_eq (box : FlatBox56) (X : FlatJet6) (i : Fin 6) :
    (match i.val with
     | 0 => fRowSum56 box X.e00 X.e10 X.e20 X.e30 X.e40 X.e50
     | 1 => fRowSum56 box X.e10 X.e11 X.e21 X.e31 X.e41 X.e51
     | 2 => fRowSum56 box X.e20 X.e21 X.e22 X.e32 X.e42 X.e52
     | 3 => fRowSum56 box X.e30 X.e31 X.e32 X.e33 X.e43 X.e53
     | 4 => fRowSum56 box X.e40 X.e41 X.e42 X.e43 X.e44 X.e54
     | _ => fRowSum56 box X.e50 X.e51 X.e52 X.e53 X.e54 X.e55) =
    ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE i k)) else 0 := by
  fin_cases i <;> simp [Fin.sum_univ_six, fRowSum56, FlatBox56.getA, FlatBox56.getW, FlatJet6.getE]

private theorem fPBCoord56_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6} (h : RActiveEncl b f X)
    {i : Fin 6} (hi : (mkFlatBox56 b).getA i = true) {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    fqiMem (fPBCoord56 (mkFlatBox56 b) X i) (partial1 i f x) := by
  set box := mkFlatBox56 b
  set c := boxMidR b
  set δ : Fin 6 → ℝ := fun k => x k - c k
  set γ : ℝ → (Fin 6 → ℝ) := fun t k => c k + t * δ k
  set G : ℝ → ℝ := fun t => partial1 i f (γ t)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (tBox b).mem (γ t) :=
    fun t ht => tBox_convex b x hx hv t ht
  have hγ_deriv : ∀ t, HasDerivAt γ δ t := by
    intro t
    have hγγ : γ = fun s => c + s • δ := by funext s k; simp [γ, Pi.add_apply, Pi.smul_apply]
    rw [hγγ]
    exact ((hasDerivAt_id t).smul_const δ |>.const_add c).congr_deriv (by simp)
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt G (∑ k : Fin 6, δ k * partial2 k i f (γ t)) t := by
    intro t ht
    have hd : DifferentiableAt ℝ (fun y => partial1 i f y) (γ t) :=
      differentiableAt_partial1 (h.diff2 (γ t) (hγ_mem t ht)) i
    have h1 := hd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hexp : fderiv ℝ (fun y => partial1 i f y) (γ t) δ = ∑ k : Fin 6, δ k * partial2 k i f (γ t) :=
      clm_apply_eq_sum_coordN (fderiv ℝ (fun y => partial1 i f y) (γ t)) δ
    rw [hexp] at h1
    exact h1
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt
  have hG_diff : DifferentiableOn ℝ G (Set.Ioo (0 : ℝ) 1) :=
    fun t ht => (hG_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨τ, hτ, hMVT⟩ := exists_deriv_eq_slope G (by norm_num : (0 : ℝ) < 1) hG_cont hG_diff
  have hτ_mem : (tBox b).mem (γ τ) := hγ_mem τ (Set.Ioo_subset_Icc_self hτ)
  have hG0 : G 0 = partial1 i f c := by simp [G, γ]
  have hG1 : G 1 = partial1 i f x := by
    have : γ 1 = x := by funext k; simp [γ, δ]
    simp [G, this]
  have hdiff_eq : partial1 i f x - partial1 i f c = ∑ k : Fin 6, δ k * partial2 k i f (γ τ) := by
    rw [← hG1, ← hG0, ← (hG_deriv τ (Set.Ioo_subset_Icc_self hτ)).deriv, hMVT]; ring
  set s : Int := ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE i k)) else 0
  have habs : |partial1 i f x - partial1 i f c| ≤ (s : ℝ) / (pS56 : ℝ) := by
    rw [hdiff_eq]
    calc |∑ k : Fin 6, δ k * partial2 k i f (γ τ)|
        ≤ ∑ k : Fin 6, |δ k * partial2 k i f (γ τ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 6, ((if box.getA k then fMulUp (box.getW k) (fIabs (X.getE i k)) else 0 : Int) : ℝ) / (pS56 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          cases hk : box.getA k
          · have hz := flatBox_inactive_delta_zero hv hx hk
            simp only [δ, c, hz, abs_zero, zero_mul, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div, le_refl]
          · simp only [↓reduceIte]
            have hw_pos : 0 < box.getW k := by
              rw [flatBox_getA_eq, decide_eq_true_eq] at hk; exact hk
            have he_bd := fqiMem_iabs (h.e_mem i k hi hk (γ τ) hτ_mem)
            have hIabs_nn : 0 ≤ fIabs (X.getE i k) := by
              have : (0 : ℝ) ≤ (fIabs (X.getE i k) : ℝ) / (pS56 : ℝ) := le_trans (abs_nonneg _) he_bd
              have := mul_nonneg this (le_of_lt f56_pS_pos_R)
              rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this
              exact_mod_cast this
            rw [abs_mul]
            exact le_trans (mul_le_mul (flatBox_delta_bound hv hx k) he_bd (abs_nonneg _)
              (div_nonneg (by exact_mod_cast le_of_lt hw_pos) (le_of_lt f56_pS_pos_R)))
              (fMulUp_ge (le_of_lt hw_pos) hIabs_nn)
      _ = (s : ℝ) / (pS56 : ℝ) := by rw [← Finset.sum_div, ← Int.cast_sum]
  have hgc := h.g_mem i hi
  obtain ⟨hl, hr⟩ := abs_le.mp habs
  have hpb : fPBCoord56 box X i = ⟨(X.getG i).lo - s, (X.getG i).hi + s⟩ := by
    have hrow := fRowSum56_eq box X i
    unfold fPBCoord56
    dsimp only
    fin_cases i <;> simp_all [s]
  change fqiMem (fPBCoord56 box X i) (partial1 i f x)
  rw [hpb]
  unfold fqiMem
  dsimp only
  push_cast; rw [sub_div, add_div]
  exact ⟨by linarith [hgc.1], by linarith [hgc.2]⟩

private theorem fPB56_mem_coord {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6} (h : RActiveEncl b f X)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    let P := fPB56 (mkFlatBox56 b) X
    ((mkFlatBox56 b).a0 = true → fqiMem P.p0 (partial1 0 f x)) ∧
    ((mkFlatBox56 b).a1 = true → fqiMem P.p1 (partial1 1 f x)) ∧
    ((mkFlatBox56 b).a2 = true → fqiMem P.p2 (partial1 2 f x)) ∧
    ((mkFlatBox56 b).a3 = true → fqiMem P.p3 (partial1 3 f x)) ∧
    ((mkFlatBox56 b).a4 = true → fqiMem P.p4 (partial1 4 f x)) ∧
    ((mkFlatBox56 b).a5 = true → fqiMem P.p5 (partial1 5 f x)) := by
  dsimp only
  unfold fPB56
  cases hc : X.isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
    · simpa [fPBCoord56, FlatJet6.getG, h0] using fPBCoord56_mem hv h (i := 0) h0 hx
    · simpa [fPBCoord56, FlatJet6.getG, h1] using fPBCoord56_mem hv h (i := 1) h1 hx
    · simpa [fPBCoord56, FlatJet6.getG, h2] using fPBCoord56_mem hv h (i := 2) h2 hx
    · simpa [fPBCoord56, FlatJet6.getG, h3] using fPBCoord56_mem hv h (i := 3) h3 hx
    · simpa [fPBCoord56, FlatJet6.getG, h4] using fPBCoord56_mem hv h (i := 4) h4 hx
    · simpa [fPBCoord56, FlatJet6.getG, h5] using fPBCoord56_mem hv h (i := 5) h5 hx
  · simp only [↓reduceIte]
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
      rw [activeEncl_const_partial1 h hc] <;> exact fqiMem_zero

theorem fVB56_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6} (h : RActiveEncl b f X)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    fqiMem (fVB56 (mkFlatBox56 b) X) (f x) := by
  set box := mkFlatBox56 b
  unfold fVB56
  cases hc : X.isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ξ, hξ, hTay⟩ := taylorN_exact_point (D := {x | (tBox b).mem x}) (boxMidR_mem hv)
      (fun y hy t ht => tBox_convex b y hy hv t ht) h.diff2 hx
    set δ : Fin 6 → ℝ := fun i => x i - boxMidR b i
    have hsum2_eq : fSum256 box X = ∑ i : Fin 6, if box.getA i then fMulUp (box.getW i) (fIabs (X.getG i)) else 0 := by
      unfold fSum256; simp [hc, Fin.sum_univ_six, FlatBox56.getA, FlatBox56.getW, FlatJet6.getG]
      convert rfl <;> exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    have herr_eq : fErr56 box X = ∑ i : Fin 6, if box.getA i then
        fMulUp (box.getW i) (∑ j : Fin 6, if box.getA j then fMulUp (box.getW j) (fIabs (X.getE i j)) else 0) else 0 := by
      unfold fErr56; simp only [hc, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_six, FlatBox56.getA, FlatBox56.getW]
      have r0 : fRowSum56 box X.e00 X.e10 X.e20 X.e30 X.e40 X.e50 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 0 k)) else 0 := fRowSum56_eq box X 0
      have r1 : fRowSum56 box X.e10 X.e11 X.e21 X.e31 X.e41 X.e51 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 1 k)) else 0 := fRowSum56_eq box X 1
      have r2 : fRowSum56 box X.e20 X.e21 X.e22 X.e32 X.e42 X.e52 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 2 k)) else 0 := fRowSum56_eq box X 2
      have r3 : fRowSum56 box X.e30 X.e31 X.e32 X.e33 X.e43 X.e53 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 3 k)) else 0 := fRowSum56_eq box X 3
      have r4 : fRowSum56 box X.e40 X.e41 X.e42 X.e43 X.e44 X.e54 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 4 k)) else 0 := fRowSum56_eq box X 4
      have r5 : fRowSum56 box X.e50 X.e51 X.e52 X.e53 X.e54 X.e55 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 5 k)) else 0 := fRowSum56_eq box X 5
      rw [r0, r1, r2, r3, r4, r5]
      simp only [Fin.sum_univ_six, FlatBox56.getA, FlatBox56.getW]
    have hlin_bd : |∑ i : Fin 6, δ i * partial1 i f (boxMidR b)| ≤ (fSum256 box X : ℝ) / (pS56 : ℝ) := by
      rw [hsum2_eq, Int.cast_sum, Finset.sum_div]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      cases hi : box.getA i
      · simp [δ, flatBox_inactive_delta_zero hv hx hi]
      · simp only [↓reduceIte]
        have hw_pos : 0 < box.getW i := by rw [flatBox_getA_eq, decide_eq_true_eq] at hi; exact hi
        have hg_bd := fqiMem_iabs (h.g_mem i hi)
        have hgi_nn : 0 ≤ fIabs (X.getG i) := by
          have := mul_nonneg (le_trans (abs_nonneg _) hg_bd) (le_of_lt f56_pS_pos_R)
          rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this; exact_mod_cast this
        rw [abs_mul]
        exact le_trans (mul_le_mul (flatBox_delta_bound hv hx i) hg_bd (abs_nonneg _)
          (div_nonneg (by exact_mod_cast le_of_lt hw_pos) (le_of_lt f56_pS_pos_R)))
          (fMulUp_ge (le_of_lt hw_pos) hgi_nn)
    have hquad_bd : |∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * partial2 j i f ξ| ≤ (fErr56 box X : ℝ) / (pS56 : ℝ) := by
      rw [herr_eq, Int.cast_sum, Finset.sum_div]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      cases hi : box.getA i
      · have hz := flatBox_inactive_delta_zero hv hx hi
        simp [δ, hz]
      · simp only [↓reduceIte]
        have hwi_pos : 0 < box.getW i := by rw [flatBox_getA_eq, decide_eq_true_eq] at hi; exact hi
        have hpull : ∑ j : Fin 6, δ i * δ j * partial2 j i f ξ =
            δ i * ∑ j : Fin 6, δ j * partial2 j i f ξ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hpull, abs_mul]
        set rowI : Int := ∑ j : Fin 6, if box.getA j then fMulUp (box.getW j) (fIabs (X.getE i j)) else 0
        have hrow_bd : |∑ j : Fin 6, δ j * partial2 j i f ξ| ≤ (rowI : ℝ) / (pS56 : ℝ) := by
          dsimp only [rowI]; rw [Int.cast_sum, Finset.sum_div]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          cases hj : box.getA j
          · simp [δ, flatBox_inactive_delta_zero hv hx hj]
          · simp only [↓reduceIte]
            have hwj_pos : 0 < box.getW j := by rw [flatBox_getA_eq, decide_eq_true_eq] at hj; exact hj
            have he_bd := fqiMem_iabs (h.e_mem i j hi hj ξ hξ)
            have hei_nn : 0 ≤ fIabs (X.getE i j) := by
              have := mul_nonneg (le_trans (abs_nonneg _) he_bd) (le_of_lt f56_pS_pos_R)
              rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this; exact_mod_cast this
            rw [abs_mul]
            exact le_trans (mul_le_mul (flatBox_delta_bound hv hx j) he_bd (abs_nonneg _)
              (div_nonneg (by exact_mod_cast le_of_lt hwj_pos) (le_of_lt f56_pS_pos_R)))
              (fMulUp_ge (le_of_lt hwj_pos) hei_nn)
        have hrow_nn : 0 ≤ rowI := by
          have := mul_nonneg (le_trans (abs_nonneg _) hrow_bd) (le_of_lt f56_pS_pos_R)
          rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this; exact_mod_cast this
        exact le_trans (mul_le_mul (flatBox_delta_bound hv hx i) hrow_bd (abs_nonneg _)
          (div_nonneg (by exact_mod_cast le_of_lt hwi_pos) (le_of_lt f56_pS_pos_R)))
          (fMulUp_ge (le_of_lt hwi_pos) hrow_nn)
    have hhalf := f56_div_le_fCeilDiv (fErr56 box X) 2 (by decide)
    push_cast at hhalf
    have hhalf_div := div_le_div_of_nonneg_right hhalf (le_of_lt f56_pS_pos_R)
    have hinfl : fInfl56 box X = fSum256 box X + fCeilDiv (fErr56 box X) 2 := by
      unfold fInfl56; simp [hc]
    obtain ⟨hl1, hr1⟩ := abs_le.mp hlin_bd
    obtain ⟨hl2, hr2⟩ := abs_le.mp hquad_bd
    have hvc := h.v_mem
    unfold fqiMem; rw [hinfl]; push_cast; rw [sub_div, add_div, add_div, add_div]
    change f x = f (boxMidR b) + (∑ i, δ i * partial1 i f (boxMidR b)) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, δ i * δ j * partial2 j i f ξ at hTay
    have hrw2 : ((fErr56 box X : ℝ) / 2) / (pS56 : ℝ) = (1 / 2 : ℝ) * ((fErr56 box X : ℝ) / (pS56 : ℝ)) := by ring
    exact ⟨by linarith [hvc.1], by linarith [hvc.2]⟩
  · simp only [↓reduceIte]
    obtain ⟨k, hk⟩ := h.const_ok hc
    have hvc := h.v_mem
    rw [hk (boxMidR b)] at hvc; rw [hk x]; exact hvc

/-! ## 4. Flat Jet Step Soundness (`pRuleFlat56_sound` → `pEvalRootFlat56_sound`) -/

theorem activeEncl_mkConst {b : CBox6} (k : ℝ) (V : FQI) (hV : fqiMem V k) :
    RActiveEncl b (fun _ => k) (mkConstFlat6 V) where
  diff2 := fun _ _ => contDiffAt_const
  v_mem := hV
  g_mem := fun i _ => by
    have : partial1 i (fun _ : Fin 6 → ℝ => k) (boxMidR b) = 0 := by unfold partial1; simp
    rw [this]; fin_cases i <;> exact fqiMem_zero
  e_mem := fun i j _ _ ξ _ => by
    have : partial2 j i (fun _ : Fin 6 → ℝ => k) ξ = 0 := by unfold partial2 partial1; simp
    rw [this]; fin_cases i <;> fin_cases j <;> exact fqiMem_zero
  const_ok := fun _ => ⟨k, fun _ => rfl⟩

theorem activeEncl_add {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {fa fb : (Fin 6 → ℝ) → ℝ} {A B : FlatJet6}
    (hA : RActiveEncl b fa A) (hB : RActiveEncl b fb B) :
    RActiveEncl b (fun x => fa x + fb x) (fAddJet56 (mkFlatBox56 b) A B) := by
  have hdiff : ∀ x, (tBox b).mem x → ContDiffAt ℝ 2 (fun y => fa y + fb y) x :=
    fun x hx => (hA.diff2 x hx).add (hB.diff2 x hx)
  have hcm := boxMidR_mem hv
  unfold fAddJet56
  by_cases hAB : (A.isConst && B.isConst) = true
  · rw [if_pos hAB]
    rw [Bool.and_eq_true] at hAB
    obtain ⟨ka, hka⟩ := hA.const_ok hAB.1; obtain ⟨kb, hkb⟩ := hB.const_ok hAB.2
    have hvm := fqiMem_add hA.v_mem hB.v_mem
    rw [hka, hkb] at hvm
    have heq : (fun x => fa x + fb x) = fun _ => ka + kb := funext fun x => by rw [hka x, hkb x]
    rw [heq]; exact activeEncl_mkConst (ka + kb) (fAdd A.v B.v) hvm
  · rw [if_neg hAB]
    by_cases hBc : B.isConst = true
    · rw [if_pos hBc]
      have hAc : A.isConst = false := by cases hc : A.isConst; rfl; simp [hc, hBc] at hAB
      refine ⟨hdiff, fqiMem_add hA.v_mem hB.v_mem, ?_, ?_, fun hc => by simp [hAc] at hc⟩
      · intro i hi
        rw [partial1_add ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i,
            activeEncl_const_partial1 hB hBc i, add_zero]
        have hg : ({ A with v := fAdd A.v B.v } : FlatJet6).getG i = A.getG i := by fin_cases i <;> rfl
        rw [hg]; exact hA.g_mem i hi
      · intro i j hi hj ξ hξ
        rw [partial2_add (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i,
            activeEncl_const_partial2 hB hBc j i, add_zero]
        have he : ({ A with v := fAdd A.v B.v } : FlatJet6).getE i j = A.getE i j := by
          fin_cases i <;> fin_cases j <;> rfl
        rw [he]; exact hA.e_mem i j hi hj ξ hξ
    · rw [if_neg hBc]
      by_cases hAc : A.isConst = true
      · rw [if_pos hAc]
        have hBcf : B.isConst = false := Bool.eq_false_iff.mpr hBc
        refine ⟨hdiff, fqiMem_add hA.v_mem hB.v_mem, ?_, ?_, fun hc => by simp [hBcf] at hc⟩
        · intro i hi
          rw [partial1_add ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i,
              activeEncl_const_partial1 hA hAc i, zero_add]
          have hg : ({ B with v := fAdd A.v B.v } : FlatJet6).getG i = B.getG i := by fin_cases i <;> rfl
          rw [hg]; exact hB.g_mem i hi
        · intro i j hi hj ξ hξ
          rw [partial2_add (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i,
              activeEncl_const_partial2 hA hAc j i, zero_add]
          have he : ({ B with v := fAdd A.v B.v } : FlatJet6).getE i j = B.getE i j := by
            fin_cases i <;> fin_cases j <;> rfl
          rw [he]; exact hB.e_mem i j hi hj ξ hξ
      · rw [if_neg hAc]
        refine ⟨hdiff, fqiMem_add hA.v_mem hB.v_mem, ?_, ?_, fun hc => by cases hc⟩
        · intro i hi
          rw [partial1_add ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i]
          have h1 := fqiMem_add (hA.g_mem i hi) (hB.g_mem i hi)
          fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG]
        · intro i j hi hj ξ hξ
          rw [partial2_add (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
          have h1 := fqiMem_add (hA.e_mem i j hi hj ξ hξ) (hB.e_mem i j hi hj ξ hξ)
          fin_cases i <;> fin_cases j <;> simp_all [FlatBox56.getA, FlatJet6.getE]

theorem activeEncl_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {fa fb : (Fin 6 → ℝ) → ℝ} {A B : FlatJet6}
    (hA : RActiveEncl b fa A) (hB : RActiveEncl b fb B) :
    RActiveEncl b (fun x => fa x - fb x) (fSubJet56 (mkFlatBox56 b) A B) := by
  have hdiff : ∀ x, (tBox b).mem x → ContDiffAt ℝ 2 (fun y => fa y - fb y) x :=
    fun x hx => (hA.diff2 x hx).sub (hB.diff2 x hx)
  have hcm := boxMidR_mem hv
  unfold fSubJet56
  by_cases hAB : (A.isConst && B.isConst) = true
  · rw [if_pos hAB]
    rw [Bool.and_eq_true] at hAB
    obtain ⟨ka, hka⟩ := hA.const_ok hAB.1; obtain ⟨kb, hkb⟩ := hB.const_ok hAB.2
    have hvm := fqiMem_sub hA.v_mem hB.v_mem
    rw [hka, hkb] at hvm
    have heq : (fun x => fa x - fb x) = fun _ => ka - kb := funext fun x => by rw [hka x, hkb x]
    rw [heq]; exact activeEncl_mkConst (ka - kb) (fSub A.v B.v) hvm
  · rw [if_neg hAB]
    by_cases hBc : B.isConst = true
    · rw [if_pos hBc]
      have hAc : A.isConst = false := by cases hc : A.isConst; rfl; simp [hc, hBc] at hAB
      refine ⟨hdiff, fqiMem_sub hA.v_mem hB.v_mem, ?_, ?_, fun hc => by simp [hAc] at hc⟩
      · intro i hi
        rw [partial1_sub ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i,
            activeEncl_const_partial1 hB hBc i, sub_zero]
        have hg : ({ A with v := fSub A.v B.v } : FlatJet6).getG i = A.getG i := by fin_cases i <;> rfl
        rw [hg]; exact hA.g_mem i hi
      · intro i j hi hj ξ hξ
        rw [partial2_sub (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i,
            activeEncl_const_partial2 hB hBc j i, sub_zero]
        have he : ({ A with v := fSub A.v B.v } : FlatJet6).getE i j = A.getE i j := by
          fin_cases i <;> fin_cases j <;> rfl
        rw [he]; exact hA.e_mem i j hi hj ξ hξ
    · rw [if_neg hBc]
      refine ⟨hdiff, fqiMem_sub hA.v_mem hB.v_mem, ?_, ?_, fun hc => by cases hc⟩
      · intro i hi
        rw [partial1_sub ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i]
        have h1 := fqiMem_sub (hA.g_mem i hi) (hB.g_mem i hi)
        fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG]
      · intro i j hi hj ξ hξ
        rw [partial2_sub (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
        have h1 := fqiMem_sub (hA.e_mem i j hi hj ξ hξ) (hB.e_mem i j hi hj ξ hξ)
        fin_cases i <;> fin_cases j <;> simp_all [FlatBox56.getA, FlatJet6.getE]

theorem activeEncl_mulK {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {fa fb : (Fin 6 → ℝ) → ℝ} {A B : FlatJet6}
    (hA : RActiveEncl b fa A) (hB : RActiveEncl b fb B) (hBc : B.isConst = true) :
    RActiveEncl b (fun x => fa x * fb x) (fMulJetK56 (mkFlatBox56 b) A B.v) := by
  have hdiff : ∀ x, (tBox b).mem x → ContDiffAt ℝ 2 (fun y => fa y * fb y) x :=
    fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  have hcm := boxMidR_mem hv
  obtain ⟨kb, hkb⟩ := hB.const_ok hBc
  have hBv : fqiMem B.v kb := by simpa [hkb] using hB.v_mem
  unfold fMulJetK56
  refine ⟨hdiff, fqiMem_mul hA.v_mem hB.v_mem, ?_, ?_, fun hc => by cases hc⟩
  · intro i hi
    rw [partial1_mul ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i,
        activeEncl_const_partial1 hB hBc i, mul_zero, zero_add, hkb]
    have h1 := fqiMem_mul hBv (hA.g_mem i hi)
    fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG]
  · intro i j hi hj ξ hξ
    rw [partial2_mul (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i,
        activeEncl_const_partial1 hB hBc i, activeEncl_const_partial1 hB hBc j,
        activeEncl_const_partial2 hB hBc j i, hkb]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    have h1 := fqiMem_mul hBv (hA.e_mem i j hi hj ξ hξ)
    fin_cases i <;> fin_cases j <;> simp_all [FlatBox56.getA, FlatJet6.getE]

private def flatVec6GetP (P : FlatVec6) : Fin 6 → FQI
  | ⟨0, _⟩ => P.p0 | ⟨1, _⟩ => P.p1 | ⟨2, _⟩ => P.p2
  | ⟨3, _⟩ => P.p3 | ⟨4, _⟩ => P.p4 | ⟨5, _⟩ => P.p5

private theorem fPB56_getP_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6} (h : RActiveEncl b f X)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (i : Fin 6) (hi : (mkFlatBox56 b).getA i = true) :
    fqiMem (flatVec6GetP (fPB56 (mkFlatBox56 b) X) i) (partial1 i f x) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := fPB56_mem_coord hv h hx
  fin_cases i
  · exact h0 hi
  · exact h1 hi
  · exact h2 hi
  · exact h3 hi
  · exact h4 hi
  · exact h5 hi

private theorem flatJet_getE_mk (box : FlatBox56) (v : FQI)
    (g0 g1 g2 g3 g4 g5 : FQI) (F : Fin 6 → Fin 6 → FQI) (ic : Bool) (i j : Fin 6)
    (hi : box.getA i = true) (hj : box.getA j = true) :
    ({ v := v, g0 := g0, g1 := g1, g2 := g2, g3 := g3, g4 := g4, g5 := g5
       e00 := if box.a0 then F 0 0 else fqiZero
       e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
       e11 := if box.a1 then F 1 1 else fqiZero
       e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
       e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
       e22 := if box.a2 then F 2 2 else fqiZero
       e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
       e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
       e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
       e33 := if box.a3 then F 3 3 else fqiZero
       e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
       e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
       e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
       e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
       e44 := if box.a4 then F 4 4 else fqiZero
       e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
       e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
       e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
       e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
       e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
       e55 := if box.a5 then F 5 5 else fqiZero
       isConst := ic } : FlatJet6).getE i j =
    if j.val ≤ i.val then F i j else F j i := by
  fin_cases i <;> fin_cases j <;> simp [FlatBox56.getA, FlatJet6.getE] at hi hj ⊢ <;> simp [hi, hj]

theorem activeEncl_sqr {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {fa : (Fin 6 → ℝ) → ℝ} {A : FlatJet6} (hA : RActiveEncl b fa A) :
    RActiveEncl b (fun x => fa x * fa x) (fSqrJet56 (mkFlatBox56 b) A) := by
  have hdiff : ∀ x, (tBox b).mem x → ContDiffAt ℝ 2 (fun y => fa y * fa y) x :=
    fun x hx => (hA.diff2 x hx).mul (hA.diff2 x hx)
  have hcm := boxMidR_mem hv
  unfold fSqrJet56
  refine ⟨hdiff, fqiMem_mul hA.v_mem hA.v_mem, ?_, ?_, fun hc => by cases hc⟩
  · intro i hi
    rw [partial1_mul ((hA.diff2 _ hcm).of_le (by norm_num)) ((hA.diff2 _ hcm).of_le (by norm_num)) i]
    have h1 := fqiMem_dbl (fqiMem_mul hA.v_mem (hA.g_mem i hi))
    fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG]
  · intro i j hi hj ξ hξ
    have hVB := fVB56_mem hv hA hξ
    rw [partial2_mul (hA.diff2 ξ hξ) (hA.diff2 ξ hξ) j i]
    set box := mkFlatBox56 b
    set VA := fVB56 box A
    set PA := fPB56 box A
    let F : Fin 6 → Fin 6 → FQI := fun p q =>
      fDbl (fAdd (fMul VA (A.getE p q)) (fMul (flatVec6GetP PA p) (flatVec6GetP PA q)))
    have hgetE : (
      { v := fMul A.v A.v
        g0 := if box.a0 then fDbl (fMul A.v A.g0) else fqiZero
        g1 := if box.a1 then fDbl (fMul A.v A.g1) else fqiZero
        g2 := if box.a2 then fDbl (fMul A.v A.g2) else fqiZero
        g3 := if box.a3 then fDbl (fMul A.v A.g3) else fqiZero
        g4 := if box.a4 then fDbl (fMul A.v A.g4) else fqiZero
        g5 := if box.a5 then fDbl (fMul A.v A.g5) else fqiZero
        e00 := if box.a0 then F 0 0 else fqiZero
        e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
        e11 := if box.a1 then F 1 1 else fqiZero
        e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
        e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
        e22 := if box.a2 then F 2 2 else fqiZero
        e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
        e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
        e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
        e33 := if box.a3 then F 3 3 else fqiZero
        e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
        e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
        e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
        e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
        e44 := if box.a4 then F 4 4 else fqiZero
        e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
        e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
        e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
        e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
        e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
        e55 := if box.a5 then F 5 5 else fqiZero
        isConst := false } : FlatJet6).getE i j = if j.val ≤ i.val then F i j else F j i :=
      flatJet_getE_mk box _ _ _ _ _ _ _ F false i j hi hj
    change fqiMem ((
      { v := fMul A.v A.v
        g0 := if box.a0 then fDbl (fMul A.v A.g0) else fqiZero
        g1 := if box.a1 then fDbl (fMul A.v A.g1) else fqiZero
        g2 := if box.a2 then fDbl (fMul A.v A.g2) else fqiZero
        g3 := if box.a3 then fDbl (fMul A.v A.g3) else fqiZero
        g4 := if box.a4 then fDbl (fMul A.v A.g4) else fqiZero
        g5 := if box.a5 then fDbl (fMul A.v A.g5) else fqiZero
        e00 := if box.a0 then F 0 0 else fqiZero
        e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
        e11 := if box.a1 then F 1 1 else fqiZero
        e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
        e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
        e22 := if box.a2 then F 2 2 else fqiZero
        e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
        e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
        e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
        e33 := if box.a3 then F 3 3 else fqiZero
        e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
        e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
        e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
        e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
        e44 := if box.a4 then F 4 4 else fqiZero
        e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
        e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
        e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
        e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
        e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
        e55 := if box.a5 then F 5 5 else fqiZero
        isConst := false } : FlatJet6).getE i j)
      ((fa ξ * partial2 j i fa ξ + partial1 i fa ξ * partial1 j fa ξ) +
       (fa ξ * partial2 j i fa ξ + partial1 i fa ξ * partial1 j fa ξ))
    rw [hgetE]
    split
    · exact fqiMem_dbl (fqiMem_add (fqiMem_mul hVB (hA.e_mem i j hi hj ξ hξ))
        (fqiMem_mul (fPB56_getP_mem hv hA hξ i hi) (fPB56_getP_mem hv hA hξ j hj)))
    · have hsym : (fa ξ * partial2 j i fa ξ + partial1 i fa ξ * partial1 j fa ξ) +
          (fa ξ * partial2 j i fa ξ + partial1 i fa ξ * partial1 j fa ξ) =
          (fa ξ * partial2 i j fa ξ + partial1 j fa ξ * partial1 i fa ξ) +
          (fa ξ * partial2 i j fa ξ + partial1 j fa ξ * partial1 i fa ξ) := by
        rw [partial2_comm (hA.diff2 ξ hξ) j i]; ring
      rw [hsym]
      exact fqiMem_dbl (fqiMem_add (fqiMem_mul hVB (hA.e_mem j i hj hi ξ hξ))
        (fqiMem_mul (fPB56_getP_mem hv hA hξ j hj) (fPB56_getP_mem hv hA hξ i hi)))

theorem activeEncl_mulS {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {fa fb : (Fin 6 → ℝ) → ℝ} {A B : FlatJet6}
    (hA : RActiveEncl b fa A) (hB : RActiveEncl b fb B) :
    RActiveEncl b (fun x => fa x * fb x) (fMulJetS56 (mkFlatBox56 b) A B) := by
  have hdiff : ∀ x, (tBox b).mem x → ContDiffAt ℝ 2 (fun y => fa y * fb y) x :=
    fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  have hcm := boxMidR_mem hv
  unfold fMulJetS56
  refine ⟨hdiff, fqiMem_mul hA.v_mem hB.v_mem, ?_, ?_, fun hc => by cases hc⟩
  · intro i hi
    rw [partial1_mul ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i]
    have h1 := fqiMem_add (fqiMem_mul hA.v_mem (hB.g_mem i hi)) (fqiMem_mul hB.v_mem (hA.g_mem i hi))
    fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG]
  · intro i j hi hj ξ hξ
    have hVA := fVB56_mem hv hA hξ
    have hVB := fVB56_mem hv hB hξ
    rw [partial2_mul (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    set box := mkFlatBox56 b
    set VA := fVB56 box A
    set VB := fVB56 box B
    set PA := fPB56 box A
    set PB := fPB56 box B
    let F : Fin 6 → Fin 6 → FQI := fun p q =>
      fAdd (fAdd (fMul VA (B.getE p q)) (fMul (flatVec6GetP PB p) (flatVec6GetP PA q)))
           (fAdd (fMul VB (A.getE p q)) (fMul (flatVec6GetP PA p) (flatVec6GetP PB q)))
    have hgetE : (
      { v := fMul A.v B.v
        g0 := if box.a0 then fAdd (fMul A.v B.g0) (fMul B.v A.g0) else fqiZero
        g1 := if box.a1 then fAdd (fMul A.v B.g1) (fMul B.v A.g1) else fqiZero
        g2 := if box.a2 then fAdd (fMul A.v B.g2) (fMul B.v A.g2) else fqiZero
        g3 := if box.a3 then fAdd (fMul A.v B.g3) (fMul B.v A.g3) else fqiZero
        g4 := if box.a4 then fAdd (fMul A.v B.g4) (fMul B.v A.g4) else fqiZero
        g5 := if box.a5 then fAdd (fMul A.v B.g5) (fMul B.v A.g5) else fqiZero
        e00 := if box.a0 then F 0 0 else fqiZero
        e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
        e11 := if box.a1 then F 1 1 else fqiZero
        e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
        e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
        e22 := if box.a2 then F 2 2 else fqiZero
        e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
        e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
        e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
        e33 := if box.a3 then F 3 3 else fqiZero
        e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
        e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
        e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
        e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
        e44 := if box.a4 then F 4 4 else fqiZero
        e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
        e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
        e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
        e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
        e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
        e55 := if box.a5 then F 5 5 else fqiZero
        isConst := false } : FlatJet6).getE i j = if j.val ≤ i.val then F i j else F j i :=
      flatJet_getE_mk box _ _ _ _ _ _ _ F false i j hi hj
    change fqiMem ((
      { v := fMul A.v B.v
        g0 := if box.a0 then fAdd (fMul A.v B.g0) (fMul B.v A.g0) else fqiZero
        g1 := if box.a1 then fAdd (fMul A.v B.g1) (fMul B.v A.g1) else fqiZero
        g2 := if box.a2 then fAdd (fMul A.v B.g2) (fMul B.v A.g2) else fqiZero
        g3 := if box.a3 then fAdd (fMul A.v B.g3) (fMul B.v A.g3) else fqiZero
        g4 := if box.a4 then fAdd (fMul A.v B.g4) (fMul B.v A.g4) else fqiZero
        g5 := if box.a5 then fAdd (fMul A.v B.g5) (fMul B.v A.g5) else fqiZero
        e00 := if box.a0 then F 0 0 else fqiZero
        e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
        e11 := if box.a1 then F 1 1 else fqiZero
        e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
        e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
        e22 := if box.a2 then F 2 2 else fqiZero
        e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
        e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
        e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
        e33 := if box.a3 then F 3 3 else fqiZero
        e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
        e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
        e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
        e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
        e44 := if box.a4 then F 4 4 else fqiZero
        e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
        e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
        e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
        e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
        e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
        e55 := if box.a5 then F 5 5 else fqiZero
        isConst := false } : FlatJet6).getE i j)
      ((fa ξ * partial2 j i fb ξ + partial1 i fb ξ * partial1 j fa ξ) +
       (fb ξ * partial2 j i fa ξ + partial1 i fa ξ * partial1 j fb ξ))
    rw [hgetE]
    split
    · exact fqiMem_add
        (fqiMem_add (fqiMem_mul hVA (hB.e_mem i j hi hj ξ hξ))
          (fqiMem_mul (fPB56_getP_mem hv hB hξ i hi) (fPB56_getP_mem hv hA hξ j hj)))
        (fqiMem_add (fqiMem_mul hVB (hA.e_mem i j hi hj ξ hξ))
          (fqiMem_mul (fPB56_getP_mem hv hA hξ i hi) (fPB56_getP_mem hv hB hξ j hj)))
    · have hsym : (fa ξ * partial2 j i fb ξ + partial1 i fb ξ * partial1 j fa ξ) +
          (fb ξ * partial2 j i fa ξ + partial1 i fa ξ * partial1 j fb ξ) =
          (fa ξ * partial2 i j fb ξ + partial1 j fb ξ * partial1 i fa ξ) +
          (fb ξ * partial2 i j fa ξ + partial1 j fa ξ * partial1 i fb ξ) := by
        rw [partial2_comm (hA.diff2 ξ hξ) j i, partial2_comm (hB.diff2 ξ hξ) j i]; ring
      rw [hsym]
      exact fqiMem_add
        (fqiMem_add (fqiMem_mul hVA (hB.e_mem j i hj hi ξ hξ))
          (fqiMem_mul (fPB56_getP_mem hv hB hξ j hj) (fPB56_getP_mem hv hA hξ i hi)))
        (fqiMem_add (fqiMem_mul hVB (hA.e_mem j i hj hi ξ hξ))
          (fqiMem_mul (fPB56_getP_mem hv hA hξ j hj) (fPB56_getP_mem hv hB hξ i hi)))

theorem activeEncl_unary {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (u : ℝ → ℝ) {fa : (Fin 6 → ℝ) → ℝ} {A : FlatJet6}
    (hA : RActiveEncl b fa A) (uV uFv uFb uSb : FQI)
    (hu_diff : ∀ x, (tBox b).mem x → ContDiffAt ℝ 2 u (fa x))
    (huV : fqiMem uV (u (fa (boxMidR b))))
    (huFv : fqiMem uFv (deriv u (fa (boxMidR b))))
    (huFb : ∀ x, (tBox b).mem x → fqiMem uFb (deriv u (fa x)))
    (huSb : ∀ x, (tBox b).mem x → fqiMem uSb (deriv (deriv u) (fa x))) :
    RActiveEncl b (fun x => u (fa x)) (fUnaryJet56 (mkFlatBox56 b) A uV uFv uFb uSb) := by
  have hdiff : ∀ x, (tBox b).mem x → ContDiffAt ℝ 2 (fun y => u (fa y)) x :=
    fun x hx => (hu_diff x hx).comp x (hA.diff2 x hx)
  have hcm := boxMidR_mem hv
  unfold fUnaryJet56
  cases hc : A.isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hdiff, huV, ?_, ?_, fun h => by cases h⟩
    · intro i hi
      change fqiMem _ (partial1 i (u ∘ fa) (boxMidR b))
      rw [partial1_comp ((hu_diff _ hcm).of_le (by norm_num)) ((hA.diff2 _ hcm).of_le (by norm_num)) i]
      have h1 := fqiMem_mul huFv (hA.g_mem i hi)
      fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG]
    · intro i j hi hj ξ hξ
      change fqiMem _ (partial2 j i (u ∘ fa) ξ)
      rw [partial2_comp (hu_diff ξ hξ) (hA.diff2 ξ hξ) j i]
      set box := mkFlatBox56 b
      set PA := fPB56 box A
      let F : Fin 6 → Fin 6 → FQI := fun p q =>
        fAdd (fMul (fMul uSb (flatVec6GetP PA q)) (flatVec6GetP PA p)) (fMul uFb (A.getE p q))
      have hgetE : (
        { v := uV
          g0 := if box.a0 then fMul uFv A.g0 else fqiZero
          g1 := if box.a1 then fMul uFv A.g1 else fqiZero
          g2 := if box.a2 then fMul uFv A.g2 else fqiZero
          g3 := if box.a3 then fMul uFv A.g3 else fqiZero
          g4 := if box.a4 then fMul uFv A.g4 else fqiZero
          g5 := if box.a5 then fMul uFv A.g5 else fqiZero
          e00 := if box.a0 then F 0 0 else fqiZero
          e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
          e11 := if box.a1 then F 1 1 else fqiZero
          e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
          e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
          e22 := if box.a2 then F 2 2 else fqiZero
          e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
          e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
          e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
          e33 := if box.a3 then F 3 3 else fqiZero
          e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
          e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
          e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
          e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
          e44 := if box.a4 then F 4 4 else fqiZero
          e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
          e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
          e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
          e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
          e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
          e55 := if box.a5 then F 5 5 else fqiZero
          isConst := false } : FlatJet6).getE i j = if j.val ≤ i.val then F i j else F j i :=
        flatJet_getE_mk box _ _ _ _ _ _ _ F false i j hi hj
      change fqiMem ((
        { v := uV
          g0 := if box.a0 then fMul uFv A.g0 else fqiZero
          g1 := if box.a1 then fMul uFv A.g1 else fqiZero
          g2 := if box.a2 then fMul uFv A.g2 else fqiZero
          g3 := if box.a3 then fMul uFv A.g3 else fqiZero
          g4 := if box.a4 then fMul uFv A.g4 else fqiZero
          g5 := if box.a5 then fMul uFv A.g5 else fqiZero
          e00 := if box.a0 then F 0 0 else fqiZero
          e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
          e11 := if box.a1 then F 1 1 else fqiZero
          e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
          e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
          e22 := if box.a2 then F 2 2 else fqiZero
          e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
          e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
          e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
          e33 := if box.a3 then F 3 3 else fqiZero
          e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
          e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
          e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
          e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
          e44 := if box.a4 then F 4 4 else fqiZero
          e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
          e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
          e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
          e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
          e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
          e55 := if box.a5 then F 5 5 else fqiZero
          isConst := false } : FlatJet6).getE i j)
        ((deriv (deriv u) (fa ξ) * partial1 j fa ξ) * partial1 i fa ξ +
         deriv u (fa ξ) * partial2 j i fa ξ)
      rw [hgetE]
      split
      · exact fqiMem_add
          (fqiMem_mul (fqiMem_mul (huSb ξ hξ) (fPB56_getP_mem hv hA hξ j hj)) (fPB56_getP_mem hv hA hξ i hi))
          (fqiMem_mul (huFb ξ hξ) (hA.e_mem i j hi hj ξ hξ))
      · have hsym : (deriv (deriv u) (fa ξ) * partial1 j fa ξ) * partial1 i fa ξ +
            deriv u (fa ξ) * partial2 j i fa ξ =
            (deriv (deriv u) (fa ξ) * partial1 i fa ξ) * partial1 j fa ξ +
            deriv u (fa ξ) * partial2 i j fa ξ := by
          rw [partial2_comm (hA.diff2 ξ hξ) j i]; ring
        rw [hsym]
        exact fqiMem_add
          (fqiMem_mul (fqiMem_mul (huSb ξ hξ) (fPB56_getP_mem hv hA hξ i hi)) (fPB56_getP_mem hv hA hξ j hj))
          (fqiMem_mul (huFb ξ hξ) (hA.e_mem j i hj hi ξ hξ))
  · simp only [↓reduceIte]
    obtain ⟨ka, hka⟩ := hA.const_ok hc
    have heq : (fun x => u (fa x)) = fun _ => u ka := funext fun x => by rw [hka x]
    rw [heq]; rw [hka] at huV
    exact activeEncl_mkConst (u ka) uV huV

theorem deriv_inv_eq {t : ℝ} (ht : t ≠ 0) :
    deriv (fun s : ℝ => s⁻¹) t = -(t⁻¹ * t⁻¹) := by
  rw [(hasDerivAt_inv ht).deriv]; field_simp [ht]

theorem deriv2_inv_eq {t : ℝ} (ht : t ≠ 0) :
    deriv (deriv (fun s : ℝ => s⁻¹)) t = (t⁻¹ * t⁻¹ * t⁻¹) + (t⁻¹ * t⁻¹ * t⁻¹) := by
  have hev : deriv (fun s : ℝ => s⁻¹) =ᶠ[𝓝 t] fun s : ℝ => -(s ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    exact (hasDerivAt_inv hs).deriv
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun s : ℝ => -(s ^ 2)⁻¹) (-(-(2 * t) / (t ^ 2) ^ 2)) t :=
    (h1.inv (pow_ne_zero 2 ht)).neg
  rw [h2.deriv]; field_simp [ht]; ring

theorem deriv_sqrt_eq {t : ℝ} (ht : 0 < t) :
    deriv Real.sqrt t = (2 * Real.sqrt t)⁻¹ := by
  simpa [one_div] using (Real.hasDerivAt_sqrt (ne_of_gt ht)).deriv

theorem deriv2_sqrt_eq {t : ℝ} (ht : 0 < t) :
    deriv (deriv Real.sqrt) t = -((2 * Real.sqrt t)⁻¹ * (2 * t)⁻¹) := by
  have hev : deriv Real.sqrt =ᶠ[𝓝 t] fun s : ℝ => (2 * Real.sqrt s)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact deriv_sqrt_eq hs
  rw [hev.deriv_eq]
  have hsq : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have h1 : HasDerivAt (fun s : ℝ => 2 * Real.sqrt s) (2 * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt (ne_of_gt ht)).const_mul 2
  have h2 : HasDerivAt (fun s : ℝ => (2 * Real.sqrt s)⁻¹) (-(2 * (1 / (2 * Real.sqrt t))) / (2 * Real.sqrt t) ^ 2) t :=
    h1.inv (mul_ne_zero two_ne_zero hsq)
  rw [h2.deriv]
  have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht)
  have hsq3 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  field_simp [ne_of_gt ht, hsq]
  nlinarith

theorem deriv2_arctan_eq (t : ℝ) :
    deriv (deriv Real.arctan) t = (-2 * t) / (1 + t ^ 2) ^ 2 := by
  have hev : deriv Real.arctan =ᶠ[𝓝 t] fun s : ℝ => (1 + s ^ 2)⁻¹ :=
    Filter.Eventually.of_forall fun s => by simp [one_div, (Real.hasDerivAt_arctan s).deriv]
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s ^ 2) (0 + 2 * t ^ (2 - 1)) t :=
    (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
  have h2 : HasDerivAt (fun s : ℝ => ((1 : ℝ) + s ^ 2)⁻¹) (-(0 + 2 * t ^ (2 - 1)) / (1 + t ^ 2) ^ 2) t :=
    h1.inv (by positivity : (1 + t ^ 2) ≠ 0)
  rw [h2.deriv]; ring


end Flat56SoundAux

end Kepler.Nli.Engines.RestCompact
