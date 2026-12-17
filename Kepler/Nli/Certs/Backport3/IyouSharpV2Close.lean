/-
Kepler.Nli.Backport3.IyouSharpV2Close — Zero-Legacy `FlatCore (flat56)` Closure of
`bank_TSKAJXYIYOUOBFsharpv2` (`nliTskIYOUOBFsharpv2`).

Replaces the entire legacy `IysSlotsCond` + `TaylorCert.Hl23*` + 29 `Interval/Cases/Iys*`
+ `CertTM` + `CertTMDiv2` dependency cone (`172.09 MiB`, `73` files, `37,825` LOC) with
ONLY `33` zero-Mathlib `FlatCore (flat56)` leaves + `0`-leaf tetrahedral V4 symmetry!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Banks.Tsk.IyouSharpV2
public import Kepler.Nli.Certs.Backport3.IyouSharpV2Fold

@[expose] public section

namespace Kepler.Nli.Backport3.IyouSharpV2Close

open Kepler.Text
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6)
open Kepler.Nli.Backport3.IyouSharpV2Core
open Kepler.Nli.Backport3.IyouSharpV2Cert
open Kepler.Nli.Backport3.IyouSharpV2Fold

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2400000

/-! ## 1. Elementary Algebraic, Trigonometric & Constant Helpers -/

private theorem sqrt8_eq_two_sqrt2 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  have h : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private theorem c1_iyou_eq : c1_iyou = 2 * mm1 / Real.pi := by
  unfold c1_iyou mm1 tau0
  ring

private theorem c2_iyou_eq : c2_iyou = 8 * mm2 / Real.pi := by
  unfold c2_iyou mm2 tau0
  rw [sqrt8_eq_two_sqrt2]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem tau0_pos : (0 : ℝ) < tau0 := by
  have hpi : (3.14159 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; linarith
  have hsol : sol0 < (0.552 : ℝ) := by
    have hhi := Kepler.Nli.Engines.OxCompact.sol0_bounds_real.2
    push_cast at hhi; linarith
  unfold tau0
  linarith

private theorem mm2_pos : (0 : ℝ) < mm2 := by
  have hpi : Real.pi < (3.1416 : ℝ) := by
    have := Real.pi_lt_d6; linarith
  have hsol : (0.551 : ℝ) < sol0 := by
    have hlo := Kepler.Nli.Engines.OxCompact.sol0_bounds_real.1
    push_cast at hlo; linarith
  unfold mm2
  exact div_pos (mul_pos (by linarith) (Real.sqrt_pos.mpr (by norm_num))) (by linarith [tau0_pos])

private theorem c2_iyou_pos : (0 : ℝ) < c2_iyou := by
  rw [c2_iyou_eq]
  exact div_pos (by linarith [mm2_pos]) Real.pi_pos

private theorem sqrt8_le_hi : Real.sqrt 8 ≤ (2828427124747 : ℝ) / 10 ^ 12 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num

private theorem two_hminus_le_hi : 2 * hminus ≤ (15397 : ℝ) / 6250 := by
  have h := (nb17_two_hminus_bounds).2
  have hq : (2.46352 : ℝ) = (15397 : ℝ) / 6250 := by norm_num
  linarith

private theorem lmfun_eq_zero_of_ge {y : ℝ} (h : 2 * hplus ≤ y) : lmfun (y / 2) = 0 := by
  have hgt := iys_y1_div2_gt_h0 h
  unfold lmfun
  rw [if_neg (not_le.mpr hgt)]

private theorem lmfun_eq_lin_of_le {y : ℝ} (h : y ≤ 2 * hminus) :
    lmfun (y / 2) = (63 / 13 : ℝ) - (25 / 13 : ℝ) * y := by
  have hlt := iys_y4_div2_lt_h0 h
  unfold lmfun
  rw [if_pos hlt.le]
  have hh0 : h0 = (1.26 : ℝ) := rfl
  rw [hh0]
  ring

private theorem lmfun_one_eq : lmfun (2 / 2 : ℝ) = 1 := by
  have h : (2 : ℝ) / 2 = 1 := by norm_num
  rw [h]; unfold lmfun
  have hh0 : h0 = (1.26 : ℝ) := rfl
  rw [hh0, if_pos (by norm_num)]
  norm_num

private theorem atn2_eq_arctan_of_pos {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  by_cases h1 : |B| < A
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : 0 < B
    · rw [if_pos h2]
      have hrec : A / B = (B / A)⁻¹ := by field_simp [ne_of_gt hA, ne_of_gt h2]
      rw [hrec, Real.arctan_inv_of_pos (div_pos h2 hA)]
      ring
    · rw [if_neg h2]
      by_cases h3 : B < 0
      · rw [if_pos h3]
        have hrec : A / B = (B / A)⁻¹ := by field_simp [ne_of_gt hA, ne_of_lt h3]
        rw [hrec, Real.arctan_inv_of_neg (div_neg_of_neg_of_pos h3 hA)]
        ring
      · have hB0 : B = 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h3)
        subst hB0
        exfalso; exact h1 (by simpa using hA)

private theorem half_angle_arctan {u R : ℝ} (hR : 0 < R) (hR2 : R ^ 2 = 1 + u ^ 2) :
    Real.arctan u = 2 * Real.arctan (u * (1 + R)⁻¹) := by
  set v := u * (1 + R)⁻¹
  have h1R : (0 : ℝ) < 1 + R := by linarith
  have hvv : v * v < 1 := by
    have hsq : v * v = (R - 1) / (R + 1) := by
      simp only [v]
      field_simp [ne_of_gt h1R]
      nlinarith [hR2]
    rw [hsq, div_lt_one (by linarith)]
    linarith
  have hadd := Real.arctan_add hvv
  have hfrac : (v + v) / (1 - v * v) = u := by
    have h1mv : 1 - v * v ≠ 0 := by linarith
    simp only [v] at h1mv ⊢
    have hden : (1 + R) ^ 2 - u ^ 2 ≠ 0 := by nlinarith [hR2]
    have hsimp : (u * (1 + R)⁻¹ + u * (1 + R)⁻¹) / (1 - u * (1 + R)⁻¹ * (u * (1 + R)⁻¹)) =
        2 * u * (1 + R) / ((1 + R) ^ 2 - u ^ 2) := by
      field_simp [ne_of_gt h1R, hden]; ring
    rw [hsimp, div_eq_iff hden]
    calc 2 * u * (1 + R) = u * ((1 + R) ^ 2 - (R ^ 2 - 1)) := by ring
      _ = u * ((1 + R) ^ 2 - u ^ 2) := by rw [hR2]; ring
  rw [hfrac] at hadd
  linarith

private theorem arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hsub : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt (fun s => s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t :=
    fun t _ => (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  have hmono : MonotoneOn (fun s => s - Real.arctan s) (Set.Icc (0 : ℝ) x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact (continuous_id.sub Real.continuous_arctan).continuousOn
    · exact fun t ht => (hsub t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hsub t (interior_subset ht)).deriv]
      have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
      have hinv : 1 / (1 + t ^ 2) ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ h1
      linarith
  have h0 : (0 : ℝ) - Real.arctan 0 ≤ x - Real.arctan x :=
    hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp only [Real.arctan_zero, sub_zero] at h0
  linarith

private theorem sqrt_four_sq_mul {y d : ℝ} (hy : 0 < y) (_hd : 0 ≤ d) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  have h1 : 4 * (y * y) * d = (2 * y) ^ 2 * d := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

private theorem box_mem_mk6 {box : CBox6} {y1 y2 y3 y4 y5 y6 : ℝ}
    (h0 : (qrToQ (box.lo 0) : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ (box.hi 0) : ℝ))
    (h1 : (qrToQ (box.lo 1) : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ (box.hi 1) : ℝ))
    (h2 : (qrToQ (box.lo 2) : ℝ) ≤ y3 ∧ y3 ≤ (qrToQ (box.hi 2) : ℝ))
    (h3 : (qrToQ (box.lo 3) : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ (box.hi 3) : ℝ))
    (h4 : (qrToQ (box.lo 4) : ℝ) ≤ y5 ∧ y5 ≤ (qrToQ (box.hi 4) : ℝ))
    (h5 : (qrToQ (box.lo 5) : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ (box.hi 5) : ℝ)) :
    (tBox box).mem ![y1, y2, y3, y4, y5, y6] := by
  intro i
  fin_cases i <;> assumption

/-! ## 2. Slice Identity (`hL1` and `hL23`) -/

private theorem gamma4_slice_eq {y1 y4 : ℝ}
    (h1 : 2 * hplus ≤ y1) (h1' : y1 ≤ Real.sqrt 8) (h4 : (2 : ℝ) ≤ y4) (h4' : y4 ≤ 2 * hminus) :
    gamma4fgcy y1 2 2 y4 2 2 lmfun = target_hSlice ![y1, 2, 2, y4, 2, 2] := by
  have hy1lo : (2.6508 : ℝ) ≤ y1 := iys_y1_ge y1 h1
  have hy1hi : y1 ≤ (2.8285 : ℝ) := le_trans h1' iys_sqrt8_le
  have hy4hi : y4 ≤ (2.464 : ℝ) := iys_y4_le_2464 h4'
  have hx1_le8 : y1 * y1 ≤ 8 := by
    have hsq := mul_self_le_mul_self (by linarith) h1'
    rwa [Real.mul_self_sqrt (by norm_num)] at hsq
  have hx4_le : y4 * y4 ≤ 6.08 := by nlinarith
  have hsq_pos : (0 : ℝ) < 16 - y1 * y1 - y4 * y4 := by linarith
  have hm16x1 : (0 : ℝ) < 16 - y1 * y1 := by linarith
  have hm16x4 : (0 : ℝ) < 16 - y4 * y4 := by linarith
  set x1 := y1 * y1
  set x4 := y4 * y4
  set sq := Real.sqrt (16 - x1 - x4)
  have hsqR_pos : 0 < sq := Real.sqrt_pos.mpr hsq_pos
  have hsq_sq : sq ^ 2 = 16 - x1 - x4 := Real.sq_sqrt hsq_pos.le
  have hdel : deltaY y1 2 2 y4 2 2 = x1 * x4 * (16 - x1 - x4) := by
    unfold deltaY deltaX; ring
  have hsq_del : Real.sqrt (deltaY y1 2 2 y4 2 2) = y1 * y4 * sq := by
    rw [hdel]
    have h : x1 * x4 * (16 - x1 - x4) = (y1 * y4) ^ 2 * (16 - x1 - x4) := by ring
    rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by nlinarith)]
  -- Helper: all 6 dihedral angles on the slice
  have hdih1 : dihY y1 2 2 y4 2 2 =
      Real.pi / 2 - 2 * Real.arctan ((16 - x1 - x4 - x4) * (2 * (y4 * sq) + (16 - x1))⁻¹) := by
    unfold dihY dihXf
    have hd : deltaX x1 4 4 x4 4 4 = x1 * x4 * (16 - x1 - x4) := by unfold deltaX; ring
    have hd4 : deltaX4 x1 4 4 x4 4 4 = x1 * (16 - x1 - 2 * x4) := by unfold deltaX4; ring
    have hA : Real.sqrt (4 * x1 * deltaX x1 4 4 x4 4 4) = 2 * x1 * y4 * sq := by
      rw [hd]
      have h : 4 * x1 * (x1 * x4 * (16 - x1 - x4)) = (2 * x1 * y4) ^ 2 * (16 - x1 - x4) := by ring
      rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hApos : 0 < 2 * x1 * y4 * sq := by positivity
    have h2 : (2 : ℝ) * 2 = 4 := by norm_num
    rw [h2, hA, hd4, atn2_eq_arctan_of_pos hApos]
    have hdiv : -(x1 * (16 - x1 - 2 * x4)) / (2 * x1 * y4 * sq) = -((16 - x1 - 2 * x4) / (2 * y4 * sq)) := by
      have hx1ne : x1 ≠ 0 := by positivity
      field_simp [hx1ne, ne_of_gt hsqR_pos]
    rw [hdiv, Real.arctan_neg]
    have hRpos : 0 < (16 - x1) / (2 * y4 * sq) := div_pos hm16x1 (by positivity)
    have hR2 : ((16 - x1) / (2 * y4 * sq)) ^ 2 = 1 + ((16 - x1 - 2 * x4) / (2 * y4 * sq)) ^ 2 := by
      field_simp [ne_of_gt hsqR_pos]
      nlinarith [hsq_sq]
    rw [half_angle_arctan hRpos hR2]
    have hv : (16 - x1 - 2 * x4) / (2 * y4 * sq) * (1 + (16 - x1) / (2 * y4 * sq))⁻¹ =
        (16 - x1 - x4 - x4) * (2 * (y4 * sq) + (16 - x1))⁻¹ := by
      have hden1 : 2 * y4 * sq ≠ 0 := by positivity
      have hden2 : 2 * (y4 * sq) + (16 - x1) ≠ 0 := by positivity
      field_simp [hden1, hden2]
      ring
    rw [hv]; ring
  have hdih4 : dihY y4 2 2 y1 2 2 =
      Real.pi / 2 - 2 * Real.arctan ((16 - x1 - x4 - x1) * (2 * (y1 * sq) + (16 - x4))⁻¹) := by
    unfold dihY dihXf
    have hd : deltaX x4 4 4 x1 4 4 = x1 * x4 * (16 - x1 - x4) := by unfold deltaX; ring
    have hd4 : deltaX4 x4 4 4 x1 4 4 = x4 * (16 - x4 - 2 * x1) := by unfold deltaX4; ring
    have hA : Real.sqrt (4 * x4 * deltaX x4 4 4 x1 4 4) = 2 * x4 * y1 * sq := by
      rw [hd]
      have h : 4 * x4 * (x1 * x4 * (16 - x1 - x4)) = (2 * x4 * y1) ^ 2 * (16 - x1 - x4) := by ring
      rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hApos : 0 < 2 * x4 * y1 * sq := by positivity
    have h2 : (2 : ℝ) * 2 = 4 := by norm_num
    rw [h2, hA, hd4, atn2_eq_arctan_of_pos hApos]
    have hdiv : -(x4 * (16 - x4 - 2 * x1)) / (2 * x4 * y1 * sq) = -((16 - x4 - 2 * x1) / (2 * y1 * sq)) := by
      have hx4ne : x4 ≠ 0 := by positivity
      field_simp [hx4ne, ne_of_gt hsqR_pos]
    rw [hdiv, Real.arctan_neg]
    have hRpos : 0 < (16 - x4) / (2 * y1 * sq) := div_pos hm16x4 (by positivity)
    have hR2 : ((16 - x4) / (2 * y1 * sq)) ^ 2 = 1 + ((16 - x4 - 2 * x1) / (2 * y1 * sq)) ^ 2 := by
      field_simp [ne_of_gt hsqR_pos]
      nlinarith [hsq_sq]
    rw [half_angle_arctan hRpos hR2]
    have hv : (16 - x4 - 2 * x1) / (2 * y1 * sq) * (1 + (16 - x4) / (2 * y1 * sq))⁻¹ =
        (16 - x1 - x4 - x1) * (2 * (y1 * sq) + (16 - x4))⁻¹ := by
      have hden1 : 2 * y1 * sq ≠ 0 := by positivity
      have hden2 : 2 * (y1 * sq) + (16 - x4) ≠ 0 := by positivity
      field_simp [hden1, hden2]
      ring
    rw [hv]; ring
  have hdih2 : dihY 2 2 y1 2 2 y4 =
      Real.pi / 2 - 2 * Real.arctan (y1 * y4 * (4 * sq + Real.sqrt ((16 - x1) * (16 - x4)))⁻¹) := by
    unfold dihY dihXf
    have hd : deltaX 4 4 x1 4 4 x4 = x1 * x4 * (16 - x1 - x4) := by unfold deltaX; ring
    have hd4 : deltaX4 4 4 x1 4 4 x4 = x1 * x4 := by unfold deltaX4; ring
    have hA : Real.sqrt (4 * 4 * deltaX 4 4 x1 4 4 x4) = 4 * y1 * y4 * sq := by
      rw [hd]
      have h : 4 * 4 * (x1 * x4 * (16 - x1 - x4)) = (4 * y1 * y4) ^ 2 * (16 - x1 - x4) := by ring
      rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hApos : 0 < 4 * y1 * y4 * sq := by positivity
    have h2 : (2 : ℝ) * 2 = 4 := by norm_num
    rw [h2, hA, hd4, atn2_eq_arctan_of_pos hApos]
    have hdiv : -(x1 * x4) / (4 * y1 * y4 * sq) = -(y1 * y4 / (4 * sq)) := by
      have hy1ne : y1 ≠ 0 := by positivity
      have hy4ne : y4 ≠ 0 := by positivity
      field_simp [hy1ne, hy4ne, ne_of_gt hsqR_pos]
      ring
    rw [hdiv, Real.arctan_neg]
    set sq14 := Real.sqrt ((16 - x1) * (16 - x4))
    have hsq14_pos : 0 < sq14 := Real.sqrt_pos.mpr (mul_pos hm16x1 hm16x4)
    have hsq14_sq : sq14 ^ 2 = (16 - x1) * (16 - x4) := Real.sq_sqrt (mul_pos hm16x1 hm16x4).le
    have hRpos : 0 < sq14 / (4 * sq) := div_pos hsq14_pos (by positivity)
    have hR2 : (sq14 / (4 * sq)) ^ 2 = 1 + (y1 * y4 / (4 * sq)) ^ 2 := by
      field_simp [ne_of_gt hsqR_pos]
      nlinarith [hsq_sq, hsq14_sq]
    rw [half_angle_arctan hRpos hR2]
    have hv : y1 * y4 / (4 * sq) * (1 + sq14 / (4 * sq))⁻¹ = y1 * y4 * (4 * sq + sq14)⁻¹ := by
      have hden1 : 4 * sq ≠ 0 := by positivity
      have hden2 : 4 * sq + sq14 ≠ 0 := by positivity
      field_simp [hden1, hden2]
    rw [hv]; ring
  -- Remaining slice dihedral angles are identical by polynomial equality of deltaX & deltaX4
  have hdih_2y1 : dihY 2 y1 2 2 y4 2 = dihY 2 2 y1 2 2 y4 := by
    unfold dihY dihXf
    congr 1; congr 1
    · congr 1; unfold deltaX; ring
    · congr 1; unfold deltaX4; ring
  have hdih_22y4 : dihY 2 2 y4 2 2 y1 = dihY 2 2 y1 2 2 y4 := by
    unfold dihY dihXf
    congr 1; congr 1
    · congr 1; unfold deltaX; ring
    · congr 1; unfold deltaX4; ring
  have hdih_2y4 : dihY 2 y4 2 2 y1 2 = dihY 2 2 y1 2 2 y4 := by
    unfold dihY dihXf
    congr 1; congr 1
    · congr 1; unfold deltaX; ring
    · congr 1; unfold deltaX4; ring
  -- Assemble `gamma4fgcy = target_hSlice`
  have h2sq : (2 : ℝ) * 2 = 4 := by norm_num
  have hsq_delX : Real.sqrt (deltaX x1 4 4 x4 4 4) = y1 * y4 * sq := by
    rw [show deltaX x1 4 4 x4 4 4 = deltaY y1 2 2 y4 2 2 by unfold deltaY; rw [h2sq]]
    exact hsq_del
  unfold gamma4fgcy vol4f volY volXf solY target_hSlice
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h2sq, hsq_delX, lmfun_eq_zero_of_ge h1, lmfun_eq_lin_of_le h4', lmfun_one_eq,
      hdih_2y1, hdih_22y4, hdih_2y4, hdih1, hdih4, hdih2, c1_iyou_eq, c2_iyou_eq]
  ring

private theorem slot_hL1 :
    ∀ y1 y4 : ℝ, 2 * hplus ≤ y1 → y1 ≤ (2.80 : ℝ) → (2 : ℝ) ≤ y4 → y4 ≤ (2.05 : ℝ) →
      0 < gamma4fgcy y1 2 2 y4 2 2 lmfun := by
  intro y1 y4 h1 h1' h4 h4'
  have hy1lo : (2.6508 : ℝ) ≤ y1 := iys_y1_ge y1 h1
  have h4m : y4 ≤ 2 * hminus := by
    have := (nb17_two_hminus_bounds).1; linarith
  have h1s8 : y1 ≤ Real.sqrt 8 := le_trans h1' iys_sqrt8_ge_280
  rw [gamma4_slice_eq h1 h1s8 h4 h4m]
  refine pos_hL1 ![y1, 2, 2, y4, 2, 2] ?_
  refine box_mem_mk6 ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [box_hL1, vec6, qrToQ_def]
  all_goals constructor <;> norm_num <;> linarith

private theorem slot_hL23 :
    ∀ y1 y4 : ℝ, 2 * hplus ≤ y1 → y1 ≤ Real.sqrt 8 → (2.05 : ℝ) ≤ y4 → y4 ≤ 2 * hminus →
      0 < gamma4fgcy y1 2 2 y4 2 2 lmfun := by
  intro y1 y4 h1 h1' h4 h4'
  have hy1lo : (2.6508 : ℝ) ≤ y1 := iys_y1_ge y1 h1
  have hy1hi : y1 ≤ (2828427124747 : ℝ) / 10 ^ 12 := le_trans h1' sqrt8_le_hi
  have hy4hi : y4 ≤ (15397 : ℝ) / 6250 := le_trans h4' two_hminus_le_hi
  rw [gamma4_slice_eq h1 h1' (by linarith) h4']
  refine pos_hL23 ![y1, 2, 2, y4, 2, 2] ?_
  refine box_mem_mk6 ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [box_hL23, vec6, qrToQ_def]
  all_goals constructor <;> norm_num <;> linarith

/-! ## 3. Corner-Zone Derivative Slots (`hS1` and `hS4`) -/

private theorem slot_hS1 :
    ∀ t y4 : ℝ, (2.80 : ℝ) ≤ t → t ≤ Real.sqrt 8 → (2 : ℝ) ≤ y4 → y4 ≤ (2.05 : ℝ) →
      g4dDVolY1 t 2 2 y4 2 2 - g4dDVol4f1 t 2 2 y4 2 2 0 < 0 := by
  intro y1 y4 h1 h1' h4 h4'
  have hy1hi : y1 ≤ (2828427124747 : ℝ) / 10 ^ 12 := le_trans h1' sqrt8_le_hi
  have h1p : 2 * hplus ≤ y1 := by rw [iys_two_hplus]; linarith
  have h4m : y4 ≤ 2 * hminus := by have := (nb17_two_hminus_bounds).1; linarith
  have hx1_le8 : y1 * y1 ≤ 8 := by
    have hsq := mul_self_le_mul_self (by linarith) h1'
    rwa [Real.mul_self_sqrt (by norm_num)] at hsq
  set x1 := y1 * y1
  set x4 := y4 * y4
  have hsq_pos : (0 : ℝ) < 16 - x1 - x4 := by nlinarith
  have hm16x1 : (0 : ℝ) < 16 - x1 := by nlinarith
  set sq := Real.sqrt (16 - x1 - x4)
  have hsqR_pos : 0 < sq := Real.sqrt_pos.mpr hsq_pos
  have hden_pos : (0 : ℝ) < (16 - x1) * sq := mul_pos hm16x1 hsqR_pos
  -- Positivity of `target_hS1` from the 1-leaf FlatCore cert
  have hpos : 0 < target_hS1 ![y1, 2, 2, y4, 2, 2] := by
    refine pos_hS1 ![y1, 2, 2, y4, 2, 2] ?_
    refine box_mem_mk6 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [box_hS1, vec6, qrToQ_def]
    all_goals constructor <;> norm_num <;> linarith
  -- Exact rational identity: `((16 - x1) * sq) * (g4dDVolY1 - g4dDVol4f1) = -target_hS1`
  have hident : (16 - x1) * sq * (g4dDVolY1 y1 2 2 y4 2 2 - g4dDVol4f1 y1 2 2 y4 2 2 0) =
      -target_hS1 ![y1, 2, 2, y4, 2, 2] := by
    have h2 : (2 : ℝ) * 2 = 4 := by norm_num
    have hsq_del : Real.sqrt (deltaY y1 2 2 y4 2 2) = y1 * y4 * sq := by
      have hd : deltaY y1 2 2 y4 2 2 = (y1 * y4) ^ 2 * (16 - x1 - x4) := by unfold deltaY deltaX; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_A1 : Real.sqrt (4 * x1 * deltaX x1 4 4 x4 4 4) = 2 * x1 * y4 * sq := by
      have hd : 4 * x1 * deltaX x1 4 4 x4 4 4 = (2 * x1 * y4) ^ 2 * (16 - x1 - x4) := by unfold deltaX; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_A4 : Real.sqrt (4 * x4 * deltaX x4 4 4 x1 4 4) = 2 * x4 * y1 * sq := by
      have hd : 4 * x4 * deltaX x4 4 4 x1 4 4 = (2 * x4 * y1) ^ 2 * (16 - x1 - x4) := by unfold deltaX; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_A2a : Real.sqrt (4 * 4 * deltaX 4 4 x1 4 4 x4) = 4 * y1 * y4 * sq := by
      have hd : 4 * 4 * deltaX 4 4 x1 4 4 x4 = (4 * y1 * y4) ^ 2 * (16 - x1 - x4) := by unfold deltaX; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_A2b : Real.sqrt (4 * 4 * deltaX 4 x1 4 4 x4 4) = 4 * y1 * y4 * sq := by
      have hd : 4 * 4 * deltaX 4 x1 4 4 x4 4 = (4 * y1 * y4) ^ 2 * (16 - x1 - x4) := by unfold deltaX; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_A2c : Real.sqrt (4 * 4 * deltaX 4 4 x4 4 4 x1) = 4 * y1 * y4 * sq := by
      have hd : 4 * 4 * deltaX 4 4 x4 4 4 x1 = (4 * y1 * y4) ^ 2 * (16 - x1 - x4) := by unfold deltaX; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_A2d : Real.sqrt (4 * 4 * deltaX 4 x4 4 4 x1 4) = 4 * y1 * y4 * sq := by
      have hd : 4 * 4 * deltaX 4 x4 4 4 x1 4 = (4 * y1 * y4) ^ 2 * (16 - x1 - x4) := by unfold deltaX; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hux1a : upsX x1 4 4 = x1 * (16 - x1) := by unfold upsX; ring
    have hux1b : upsX 4 4 x1 = x1 * (16 - x1) := by unfold upsX; ring
    have hux1c : upsX 4 x1 4 = x1 * (16 - x1) := by unfold upsX; ring
    have hux4a : upsX x4 4 4 = x4 * (16 - x4) := by unfold upsX; ring
    have hux4b : upsX 4 4 x4 = x4 * (16 - x4) := by unfold upsX; ring
    have hux4c : upsX 4 x4 4 = x4 * (16 - x4) := by unfold upsX; ring
    unfold g4dDVolY1 g4dDVol4f1 g4dDSolY1 g4dDSolY4 g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4
      g4dDDihY5 g4dDDihY6 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4 g4dDihX5 g4dDihX6 target_hS1
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [show y1 * y1 = x1 from rfl, show y4 * y4 = x4 from rfl, h2,
        hsq_del, hsq_A1, hsq_A4, hsq_A2a, hsq_A2b, hsq_A2c, hsq_A2d,
        hux1a, hux1b, hux1c, hux4a, hux4b, hux4c,
        lmfun_eq_zero_of_ge h1p, lmfun_eq_lin_of_le h4m, lmfun_one_eq, c1_iyou_eq, c2_iyou_eq]
    unfold deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6
    have hy1ne : y1 ≠ 0 := by linarith
    have hy4ne : y4 ≠ 0 := by linarith
    have hx1ne : x1 ≠ 0 := by dsimp only [x1]; positivity
    have hx4ne : x4 ≠ 0 := by dsimp only [x4]; positivity
    have hsqne : sq ≠ 0 := ne_of_gt hsqR_pos
    have hm16ne : 16 - x1 ≠ 0 := ne_of_gt hm16x1
    have hm16x4ne : 16 - x4 ≠ 0 := by dsimp only [x4]; nlinarith
    field_simp [hy1ne, hy4ne, hx1ne, hx4ne, hsqne, hm16ne, hm16x4ne, Real.pi_ne_zero]
    dsimp only [x1, x4]
    ring
  nlinarith

private theorem slot_hS4 :
    ∀ t : ℝ, (2 : ℝ) ≤ t → t ≤ (2.05 : ℝ) →
      0 < g4dDVolY4 (Real.sqrt 8) 2 2 t 2 2 - g4dDVol4f4 (Real.sqrt 8) 2 2 t 2 2 (-1 / (h0 - 1)) := by
  intro y4 h4 h4'
  set y1 := Real.sqrt 8
  have hy1_pos : 0 < y1 := Real.sqrt_pos.mpr (by norm_num)
  have hx1_eq : y1 * y1 = 8 := Real.mul_self_sqrt (by norm_num)
  have h1p : 2 * hplus ≤ y1 := by rw [iys_two_hplus]; exact iys_sqrt8_ge
  have h4m : y4 ≤ 2 * hminus := by have := (nb17_two_hminus_bounds).1; linarith
  set x4 := y4 * y4
  have hsq_pos : (0 : ℝ) < 8 - x4 := by nlinarith
  have hm16x4 : (0 : ℝ) < 16 - x4 := by nlinarith
  set sq := Real.sqrt (8 - x4)
  have hsqR_pos : 0 < sq := Real.sqrt_pos.mpr hsq_pos
  have hden_pos : (0 : ℝ) < (16 - x4) * sq := mul_pos hm16x4 hsqR_pos
  -- Bound `dihY y4 2 2 y1 2 2 < 2`
  have hdih4_lt2 : dihY y4 2 2 y1 2 2 < 2 := by
    unfold dihY dihXf
    have h2 : (2 : ℝ) * 2 = 4 := by norm_num
    rw [h2, hx1_eq]
    have hd : deltaX x4 4 4 8 4 4 = 8 * x4 * (8 - x4) := by unfold deltaX; ring
    have hd4 : deltaX4 x4 4 4 8 4 4 = -x4 * x4 := by unfold deltaX4; ring
    have hA : Real.sqrt (4 * x4 * deltaX x4 4 4 8 4 4) = 2 * x4 * y1 * sq := by
      rw [hd]
      have h : 4 * x4 * (8 * x4 * (8 - x4)) = (2 * x4 * y1) ^ 2 * (8 - x4) := by
        calc 4 * x4 * (8 * x4 * (8 - x4))
            = 4 * x4 * ((y1 * y1) * x4 * (8 - x4)) := by rw [hx1_eq]
          _ = (2 * x4 * y1) ^ 2 * (8 - x4) := by ring
      rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hApos : 0 < 2 * x4 * y1 * sq := by positivity
    rw [hA, hd4, atn2_eq_arctan_of_pos hApos]
    have hx4_le : x4 ≤ (4.21 : ℝ) := by dsimp only [x4]; nlinarith
    have hx4_ge : (4 : ℝ) ≤ x4 := by dsimp only [x4]; nlinarith
    have harg_le : -(-x4 * x4) / (2 * x4 * y1 * sq) ≤ (0.42 : ℝ) := by
      have hsq_ge : (1.9 : ℝ) ≤ sq := by
        rw [Real.le_sqrt (by norm_num) hsq_pos.le]; nlinarith
      have hy1_ge : (2.80 : ℝ) ≤ y1 := iys_sqrt8_ge_280
      have hprod : (2.80 : ℝ) * 1.9 ≤ y1 * sq :=
        mul_le_mul hy1_ge hsq_ge (by norm_num) (by linarith)
      rw [div_le_iff₀ hApos]
      have hmul : 0.42 * (2 * x4 * (2.80 * 1.9)) ≤ 0.42 * (2 * x4 * (y1 * sq)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (by linarith)) (by norm_num)
      nlinarith
    have harg_nn : 0 ≤ -(-x4 * x4) / (2 * x4 * y1 * sq) := by
      rw [neg_mul, neg_neg]; exact div_nonneg (by positivity) hApos.le
    have hatan : Real.arctan (-(-x4 * x4) / (2 * x4 * y1 * sq)) ≤ (0.42 : ℝ) :=
      le_trans (arctan_le_self_of_nonneg harg_nn) harg_le
    have hpi : Real.pi < (3.15 : ℝ) := by have := Real.pi_lt_d6; linarith
    linarith
  -- Positivity of `target_hS4` from the 1-leaf FlatCore cert
  have hpos : 0 < target_hS4 ![2, 2, 2, y4, 2, 2] := by
    refine pos_hS4 ![2, 2, 2, y4, 2, 2] ?_
    refine box_mem_mk6 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [box_hS4, vec6, qrToQ_def]
    all_goals constructor <;> norm_num <;> linarith
  -- Exact rational identity relating `g4dDVolY4 - g4dDVol4f4` to `target_hS4` + `dih4` slack
  have hident : (16 - x4) * sq *
        (g4dDVolY4 y1 2 2 y4 2 2 - g4dDVol4f4 y1 2 2 y4 2 2 (-1 / (h0 - 1))) =
      target_hS4 ![2, 2, 2, y4, 2, 2] +
        c2_iyou * (25 / 13 : ℝ) * ((16 - x4) * sq) * (2 - dihY y4 2 2 y1 2 2) := by
    have h2 : (2 : ℝ) * 2 = 4 := by norm_num
    have hh0 : (-1 / (h0 - 1)) / 2 = -(25 / 13 : ℝ) := by
      have : h0 = (1.26 : ℝ) := rfl; rw [this]; norm_num
    have hsq_del : Real.sqrt (deltaY y1 2 2 y4 2 2) = y1 * y4 * sq := by
      have hd : deltaY y1 2 2 y4 2 2 = (y1 * y4) ^ 2 * (8 - x4) := by
        calc deltaY y1 2 2 y4 2 2
            = 8 * x4 * (8 - x4) := by unfold deltaY deltaX; rw [h2, hx1_eq]; dsimp only [x4]; ring
          _ = (y1 * y1) * x4 * (8 - x4) := by rw [hx1_eq]
          _ = (y1 * y4) ^ 2 * (8 - x4) := by dsimp only [x4]; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_A1 : Real.sqrt (4 * 8 * deltaX 8 4 4 x4 4 4) = 2 * 8 * y4 * sq := by
      have hd : 4 * 8 * deltaX 8 4 4 x4 4 4 = (2 * 8 * y4) ^ 2 * (8 - x4) := by unfold deltaX; dsimp only [x4]; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_A4 : Real.sqrt (4 * x4 * deltaX x4 4 4 8 4 4) = 2 * x4 * y1 * sq := by
      have hd : 4 * x4 * deltaX x4 4 4 8 4 4 = (2 * x4 * y1) ^ 2 * (8 - x4) := by
        calc 4 * x4 * deltaX x4 4 4 8 4 4
            = 4 * x4 * (8 * x4 * (8 - x4)) := by unfold deltaX; ring
          _ = 4 * x4 * ((y1 * y1) * x4 * (8 - x4)) := by rw [hx1_eq]
          _ = (2 * x4 * y1) ^ 2 * (8 - x4) := by ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_A2a : Real.sqrt (4 * 4 * deltaX 4 4 8 4 4 x4) = 4 * y1 * y4 * sq := by
      have hd : 4 * 4 * deltaX 4 4 8 4 4 x4 = (4 * y1 * y4) ^ 2 * (8 - x4) := by
        calc 4 * 4 * deltaX 4 4 8 4 4 x4
            = 16 * (8 * x4 * (8 - x4)) := by unfold deltaX; ring
          _ = 16 * ((y1 * y1) * x4 * (8 - x4)) := by rw [hx1_eq]
          _ = (4 * y1 * y4) ^ 2 * (8 - x4) := by dsimp only [x4]; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_A2b : Real.sqrt (4 * 4 * deltaX 4 8 4 4 x4 4) = 4 * y1 * y4 * sq := by
      have hd : 4 * 4 * deltaX 4 8 4 4 x4 4 = (4 * y1 * y4) ^ 2 * (8 - x4) := by
        calc 4 * 4 * deltaX 4 8 4 4 x4 4
            = 16 * (8 * x4 * (8 - x4)) := by unfold deltaX; ring
          _ = 16 * ((y1 * y1) * x4 * (8 - x4)) := by rw [hx1_eq]
          _ = (4 * y1 * y4) ^ 2 * (8 - x4) := by dsimp only [x4]; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_A2c : Real.sqrt (4 * 4 * deltaX 4 4 x4 4 4 8) = 4 * y1 * y4 * sq := by
      have hd : 4 * 4 * deltaX 4 4 x4 4 4 8 = (4 * y1 * y4) ^ 2 * (8 - x4) := by
        calc 4 * 4 * deltaX 4 4 x4 4 4 8
            = 16 * (8 * x4 * (8 - x4)) := by unfold deltaX; ring
          _ = 16 * ((y1 * y1) * x4 * (8 - x4)) := by rw [hx1_eq]
          _ = (4 * y1 * y4) ^ 2 * (8 - x4) := by dsimp only [x4]; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsq_A2d : Real.sqrt (4 * 4 * deltaX 4 x4 4 4 8 4) = 4 * y1 * y4 * sq := by
      have hd : 4 * 4 * deltaX 4 x4 4 4 8 4 = (4 * y1 * y4) ^ 2 * (8 - x4) := by
        calc 4 * 4 * deltaX 4 x4 4 4 8 4
            = 16 * (8 * x4 * (8 - x4)) := by unfold deltaX; ring
          _ = 16 * ((y1 * y1) * x4 * (8 - x4)) := by rw [hx1_eq]
          _ = (4 * y1 * y4) ^ 2 * (8 - x4) := by dsimp only [x4]; ring
      rw [hd, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hux8a : upsX 8 4 4 = 64 := by unfold upsX; norm_num
    have hux8b : upsX 4 4 8 = 64 := by unfold upsX; norm_num
    have hux8c : upsX 4 8 4 = 64 := by unfold upsX; norm_num
    have hux4a : upsX x4 4 4 = x4 * (16 - x4) := by unfold upsX; ring
    have hux4b : upsX 4 4 x4 = x4 * (16 - x4) := by unfold upsX; ring
    have hux4c : upsX 4 x4 4 = x4 * (16 - x4) := by unfold upsX; ring
    unfold g4dDVolY4 g4dDVol4f4 g4dDSolY1 g4dDSolY4 g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4
      g4dDDihY5 g4dDDihY6 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4 g4dDihX5 g4dDihX6 target_hS4
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [show y4 * y4 = x4 from rfl, show Real.sqrt 8 = y1 from rfl,
        show Real.sqrt (8 - x4) = sq from rfl, hx1_eq, h2,
        hsq_del, hsq_A1, hsq_A4, hsq_A2a, hsq_A2b, hsq_A2c, hsq_A2d,
        hux8a, hux8b, hux8c, hux4a, hux4b, hux4c,
        lmfun_eq_zero_of_ge h1p, lmfun_eq_lin_of_le h4m, lmfun_one_eq, hh0, c1_iyou_eq, c2_iyou_eq]
    unfold deltaX deltaX4 deltaX5 g4dDX1 g4dDX2 g4dDX3 g4dDX6
    have hy1ne : y1 ≠ 0 := ne_of_gt hy1_pos
    have hy4ne : y4 ≠ 0 := by linarith
    have hx4ne : x4 ≠ 0 := by dsimp only [x4]; positivity
    have hsqne : sq ≠ 0 := ne_of_gt hsqR_pos
    have hm16ne : 16 - x4 ≠ 0 := ne_of_gt hm16x4
    field_simp [hy1ne, hy4ne, hx4ne, hsqne, hm16ne, Real.pi_ne_zero]
    have hy1_2 : y1 ^ 2 = 8 := by linarith [hx1_eq]
    have hy1_3 : y1 ^ 3 = 8 * y1 := by nlinarith [hx1_eq]
    dsimp only [x4]
    ring_nf
    simp only [hy1_2, hy1_3]
    ring
  have hslack : 0 < c2_iyou * (25 / 13 : ℝ) * ((16 - x4) * sq) * (2 - dihY y4 2 2 y1 2 2) := by
    have hc2 := c2_iyou_pos
    have h2m : 0 < 2 - dihY y4 2 2 y1 2 2 := by linarith
    positivity
  nlinarith

/-! ## 4. 6D Narrow-Axis Monotonicity (`hS2` via 4 Leaves; `hS3/hS5/hS6` via 0-Leaf V4 Symmetry) -/

private theorem slot_hS2 :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, iysInBox y1 y2 y3 y4 y5 y6 →
      0 < g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := by
  intro y1 y2 y3 y4 y5 y6 hb
  have hd_pos : 0 < deltaY y1 y2 y3 y4 y5 y6 := iys_deltaY_pos hb
  rcases hb with ⟨h1, h1', h2, h2', h3, h3', h4, h4', h5, h5', h6, h6'⟩
  have hy1lo : (2.6508 : ℝ) ≤ y1 := iys_y1_ge y1 h1
  have hy1hi : y1 ≤ (2828427124747 : ℝ) / 10 ^ 12 := le_trans h1' sqrt8_le_hi
  have hy4hi : y4 ≤ (15397 : ℝ) / 6250 := le_trans h4' two_hminus_le_hi
  have h2m : y2 ≤ 2 * hminus := by have := (nb17_two_hminus_bounds).1; linarith
  have h3m : y3 ≤ 2 * hminus := by have := (nb17_two_hminus_bounds).1; linarith
  have h5m : y5 ≤ 2 * hminus := by have := (nb17_two_hminus_bounds).1; linarith
  have h6m : y6 ≤ 2 * hminus := by have := (nb17_two_hminus_bounds).1; linarith
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  set delX := deltaX x1 x2 x3 x4 x5 x6
  have hdel_pos : 0 < delX := hd_pos
  set sqD := Real.sqrt delX
  have hsqD_pos : 0 < sqD := Real.sqrt_pos.mpr hdel_pos
  -- Bound `dihY y2 y3 y1 y5 y6 y4 < pi / 2` from `deltaX4 x2 x3 x1 x5 x6 x4 > 0`
  have hdih2_lt_pi2 : dihY y2 y3 y1 y5 y6 y4 < Real.pi / 2 := by
    unfold dihY dihXf
    have hd_eq : deltaX x2 x3 x1 x5 x6 x4 = delX := by dsimp only [delX]; unfold deltaX; ring
    have hApos : 0 < Real.sqrt (4 * x2 * deltaX x2 x3 x1 x5 x6 x4) := by
      rw [hd_eq]; exact Real.sqrt_pos.mpr (by positivity)
    rw [atn2_eq_arctan_of_pos hApos]
    have hd4_pos : 0 < deltaX4 x2 x3 x1 x5 x6 x4 := by
      unfold deltaX4
      have hx1l : (7 : ℝ) ≤ x1 := by nlinarith
      have hx1h : x1 ≤ 8 := by
        have hsq := mul_self_le_mul_self (by linarith) h1'
        rwa [Real.mul_self_sqrt (by norm_num)] at hsq
      have hx2l : (4 : ℝ) ≤ x2 := by nlinarith
      have hx2h : x2 ≤ 4.01 := by nlinarith
      have hx3l : (4 : ℝ) ≤ x3 := by nlinarith
      have hx3h : x3 ≤ 4.01 := by nlinarith
      have hx4l : (4 : ℝ) ≤ x4 := by nlinarith
      have hx4h : x4 ≤ 6.08 := by nlinarith
      have hx5l : (4 : ℝ) ≤ x5 := by nlinarith
      have hx5h : x5 ≤ 4.01 := by nlinarith
      have hx6l : (4 : ℝ) ≤ x6 := by nlinarith
      have hx6h : x6 ≤ 4.01 := by nlinarith
      nlinarith
    have hneg : -(deltaX4 x2 x3 x1 x5 x6 x4) / Real.sqrt (4 * x2 * deltaX x2 x3 x1 x5 x6 x4) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hApos
    have hatan : Real.arctan (-(deltaX4 x2 x3 x1 x5 x6 x4) / Real.sqrt (4 * x2 * deltaX x2 x3 x1 x5 x6 x4)) < 0 := by
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono hneg
    linarith
  -- Positivity of `target_hS2` from the 4-leaf FlatCore cert
  have hpos : 0 < target_hS2 ![y1, y2, y3, y4, y5, y6] := by
    refine pos_hS2 ![y1, y2, y3, y4, y5, y6] ?_
    refine box_mem_mk6 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [box_hS2, vec6, qrToQ_def]
    all_goals constructor <;> norm_num <;> linarith
  -- Exact identity: `sqD * (g4dDVolY2 - g4dDVol4f2) = target_hS2 + c2*(25/13)*(pi/2 - dihY2)*sqD`
  have hident : sqD * (g4dDVolY2 y1 y2 y3 y4 y5 y6 - g4dDVol4f2 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))) =
      target_hS2 ![y1, y2, y3, y4, y5, y6] +
        c2_iyou * (25 / 13 : ℝ) * (Real.pi / 2 - dihY y2 y3 y1 y5 y6 y4) * sqD := by
    have hh0 : (-1 / (h0 - 1)) / 2 = -(25 / 13 : ℝ) := by
      have : h0 = (1.26 : ℝ) := rfl; rw [this]; norm_num
    have hdel_p : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
        deltaX a1 a2 a3 a4 a5 a6 = delX →
        ∀ y : ℝ, 0 < y → y * y = a1 →
        Real.sqrt (4 * a1 * deltaX a1 a2 a3 a4 a5 a6) = 2 * y * sqD := by
      intro a1 a2 a3 a4 a5 a6 heq y hy hysq
      rw [heq, ← hysq]
      exact sqrt_four_sq_mul hy hdel_pos.le
    have hA1 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) = 2 * y1 * sqD :=
      hdel_p x1 x2 x3 x4 x5 x6 rfl y1 (by linarith) rfl
    have hA1b : Real.sqrt (4 * x1 * deltaX x1 x5 x6 x4 x2 x3) = 2 * y1 * sqD :=
      hdel_p x1 x5 x6 x4 x2 x3 (by dsimp only [delX]; unfold deltaX; ring) y1 (by linarith) rfl
    have hA2 : Real.sqrt (4 * x2 * deltaX x2 x3 x1 x5 x6 x4) = 2 * y2 * sqD :=
      hdel_p x2 x3 x1 x5 x6 x4 (by dsimp only [delX]; unfold deltaX; ring) y2 (by linarith) rfl
    have hA2b : Real.sqrt (4 * x2 * deltaX x2 x6 x4 x5 x3 x1) = 2 * y2 * sqD :=
      hdel_p x2 x6 x4 x5 x3 x1 (by dsimp only [delX]; unfold deltaX; ring) y2 (by linarith) rfl
    have hA3 : Real.sqrt (4 * x3 * deltaX x3 x1 x2 x6 x4 x5) = 2 * y3 * sqD :=
      hdel_p x3 x1 x2 x6 x4 x5 (by dsimp only [delX]; unfold deltaX; ring) y3 (by linarith) rfl
    have hA3b : Real.sqrt (4 * x3 * deltaX x3 x5 x4 x6 x2 x1) = 2 * y3 * sqD :=
      hdel_p x3 x5 x4 x6 x2 x1 (by dsimp only [delX]; unfold deltaX; ring) y3 (by linarith) rfl
    have hA4 : Real.sqrt (4 * x4 * deltaX x4 x3 x5 x1 x6 x2) = 2 * y4 * sqD :=
      hdel_p x4 x3 x5 x1 x6 x2 (by dsimp only [delX]; unfold deltaX; ring) y4 (by linarith) rfl
    have hA4b : Real.sqrt (4 * x4 * deltaX x4 x5 x3 x1 x2 x6) = 2 * y4 * sqD :=
      hdel_p x4 x5 x3 x1 x2 x6 (by dsimp only [delX]; unfold deltaX; ring) y4 (by linarith) rfl
    have hA4c : Real.sqrt (4 * x4 * deltaX x4 x2 x6 x1 x5 x3) = 2 * y4 * sqD :=
      hdel_p x4 x2 x6 x1 x5 x3 (by dsimp only [delX]; unfold deltaX; ring) y4 (by linarith) rfl
    have hA5 : Real.sqrt (4 * x5 * deltaX x5 x1 x6 x2 x4 x3) = 2 * y5 * sqD :=
      hdel_p x5 x1 x6 x2 x4 x3 (by dsimp only [delX]; unfold deltaX; ring) y5 (by linarith) rfl
    have hA5b : Real.sqrt (4 * x5 * deltaX x5 x6 x1 x2 x3 x4) = 2 * y5 * sqD :=
      hdel_p x5 x6 x1 x2 x3 x4 (by dsimp only [delX]; unfold deltaX; ring) y5 (by linarith) rfl
    have hA5c : Real.sqrt (4 * x5 * deltaX x5 x3 x4 x2 x6 x1) = 2 * y5 * sqD :=
      hdel_p x5 x3 x4 x2 x6 x1 (by dsimp only [delX]; unfold deltaX; ring) y5 (by linarith) rfl
    have hA6 : Real.sqrt (4 * x6 * deltaX x6 x1 x5 x3 x4 x2) = 2 * y6 * sqD :=
      hdel_p x6 x1 x5 x3 x4 x2 (by dsimp only [delX]; unfold deltaX; ring) y6 (by linarith) rfl
    have hA6b : Real.sqrt (4 * x6 * deltaX x6 x4 x2 x3 x1 x5) = 2 * y6 * sqD :=
      hdel_p x6 x4 x2 x3 x1 x5 (by dsimp only [delX]; unfold deltaX; ring) y6 (by linarith) rfl
    -- `upsX` symmetries
    have hx1l : (7 : ℝ) ≤ x1 := by dsimp only [x1]; nlinarith
    have hx1h : x1 ≤ 8 := by
      dsimp only [x1]
      have hsq := mul_self_le_mul_self (by linarith) h1'
      rwa [Real.mul_self_sqrt (by norm_num)] at hsq
    have hx2l : (4 : ℝ) ≤ x2 := by dsimp only [x2]; nlinarith
    have hx2h : x2 ≤ 4.01 := by dsimp only [x2]; nlinarith
    have hx3l : (4 : ℝ) ≤ x3 := by dsimp only [x3]; nlinarith
    have hx3h : x3 ≤ 4.01 := by dsimp only [x3]; nlinarith
    have hx4l : (4 : ℝ) ≤ x4 := by dsimp only [x4]; nlinarith
    have hx4h : x4 ≤ 6.08 := by dsimp only [x4]; nlinarith
    have hx6l : (4 : ℝ) ≤ x6 := by dsimp only [x6]; nlinarith
    have hx6h : x6 ≤ 4.01 := by dsimp only [x6]; nlinarith
    have hu126 : upsX x1 x2 x6 ≠ 0 := by
      have : (0 : ℝ) < upsX x1 x2 x6 := by unfold upsX; nlinarith
      exact ne_of_gt this
    have hu234 : upsX x2 x3 x4 ≠ 0 := by
      have : (0 : ℝ) < upsX x2 x3 x4 := by unfold upsX; nlinarith
      exact ne_of_gt this
    have hu126_s1 : upsX x1 x6 x2 = upsX x1 x2 x6 := by unfold upsX; ring
    have hu126_s2 : upsX x2 x1 x6 = upsX x1 x2 x6 := by unfold upsX; ring
    have hu126_s3 : upsX x2 x6 x1 = upsX x1 x2 x6 := by unfold upsX; ring
    have hu126_s4 : upsX x6 x1 x2 = upsX x1 x2 x6 := by unfold upsX; ring
    have hu126_s5 : upsX x6 x2 x1 = upsX x1 x2 x6 := by unfold upsX; ring
    have hu234_s1 : upsX x2 x4 x3 = upsX x2 x3 x4 := by unfold upsX; ring
    have hu234_s2 : upsX x3 x2 x4 = upsX x2 x3 x4 := by unfold upsX; ring
    have hu234_s3 : upsX x3 x4 x2 = upsX x2 x3 x4 := by unfold upsX; ring
    have hu234_s4 : upsX x4 x2 x3 = upsX x2 x3 x4 := by unfold upsX; ring
    have hu234_s5 : upsX x4 x3 x2 = upsX x2 x3 x4 := by unfold upsX; ring
    -- `deltaX` perm equalities needed in `g4dDihX1`
    have hd_231 : deltaX x2 x3 x1 x5 x6 x4 = delX := by dsimp only [delX]; unfold deltaX; ring
    have hd_264 : deltaX x2 x6 x4 x5 x3 x1 = delX := by dsimp only [delX]; unfold deltaX; ring
    -- Polynomial equalities for the 6 edge-derivative blocks
    have hp_dX2 : g4dDX2 x1 x2 x3 x4 x5 x6 = dX1_iyou x2 x1 x3 x5 x4 x6 := by
      unfold g4dDX2 dX1_iyou; ring
    have hp_t1a : g4dDX3 x1 x2 x3 x4 x5 x6 = dX1_iyou x3 x1 x2 x6 x4 x5 := by
      unfold g4dDX3 dX1_iyou; ring
    have hp_t1b : g4dDX6 x1 x5 x6 x4 x2 x3 = dX1_iyou x3 x1 x2 x6 x4 x5 := by
      unfold g4dDX6 dX1_iyou; ring
    have hp_d4p : deltaX4 x2 x3 x1 x5 x6 x4 = dX4_iyou x2 x3 x1 x5 x6 x4 := by
      unfold deltaX4 dX4_iyou; ring
    have hp_d1p : g4dDX1 x2 x3 x1 x5 x6 x4 = dX1_iyou x2 x3 x1 x5 x6 x4 := by
      unfold g4dDX1 dX1_iyou; ring
    have hp_d4pb : deltaX4 x2 x6 x4 x5 x3 x1 = dX4_iyou x2 x3 x1 x5 x6 x4 := by
      unfold deltaX4 dX4_iyou; ring
    have hp_d1pb : g4dDX1 x2 x6 x4 x5 x3 x1 = dX1_iyou x2 x3 x1 x5 x6 x4 := by
      unfold g4dDX1 dX1_iyou; ring
    have hp_t3a : g4dDX2 x3 x1 x2 x6 x4 x5 = dX1_iyou x1 x3 x2 x4 x6 x5 := by
      unfold g4dDX2 dX1_iyou; ring
    have hp_t3b : g4dDX6 x3 x5 x4 x6 x2 x1 = dX1_iyou x1 x3 x2 x4 x6 x5 := by
      unfold g4dDX6 dX1_iyou; ring
    have hp_t4a : deltaX5 x4 x3 x5 x1 x6 x2 = dX4_iyou x3 x4 x5 x6 x1 x2 := by
      unfold deltaX5 dX4_iyou; ring
    have hp_t4b : g4dDX6 x4 x5 x3 x1 x2 x6 = dX4_iyou x3 x4 x5 x6 x1 x2 := by
      unfold g4dDX6 dX4_iyou; ring
    have hp_t4c : g4dDX3 x4 x2 x6 x1 x5 x3 = dX4_iyou x3 x4 x5 x6 x1 x2 := by
      unfold g4dDX3 dX4_iyou; ring
    have hp_t6a : deltaX5 x6 x1 x5 x3 x4 x2 = dX4_iyou x1 x6 x5 x4 x3 x2 := by
      unfold deltaX5 dX4_iyou; ring
    have hp_t6b : g4dDX2 x6 x4 x2 x3 x1 x5 = dX4_iyou x1 x6 x5 x4 x3 x2 := by
      unfold g4dDX2 dX4_iyou; ring
    unfold g4dDVolY2 g4dDVol4f2 g4dDSolY2 g4dDSolY5 g4dDDihY1 g4dDDihY2 g4dDDihY3 g4dDDihY4
      g4dDDihY5 g4dDDihY6 g4dDihX1 g4dDihX2 g4dDihX3 g4dDihX4 g4dDihX5 g4dDihX6 target_hS2
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hA1_del : Real.sqrt (4 * x1 * delX) = 2 * y1 * sqD :=
      sqrt_four_sq_mul (by linarith) hdel_pos.le
    have hA2_del : Real.sqrt (4 * x2 * delX) = 2 * y2 * sqD :=
      sqrt_four_sq_mul (by linarith) hdel_pos.le
    have hA3c : Real.sqrt (4 * x3 * deltaX x3 x4 x5 x6 x1 x2) = 2 * y3 * sqD :=
      hdel_p x3 x4 x5 x6 x1 x2 (by dsimp only [delX]; unfold deltaX; ring) y3 (by linarith) rfl
    have hp_t3c : deltaX5 x3 x4 x5 x6 x1 x2 = dX1_iyou x1 x3 x2 x4 x6 x5 := by
      unfold deltaX5 dX1_iyou; ring
    have hsq_delY : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) = sqD := rfl
    have hdel_eq : deltaX x1 x2 x3 x4 x5 x6 = delX := rfl
    have hsq_eq : Real.sqrt delX = sqD := rfl
    simp only [hsq_delY,
        show y1 * y1 = x1 from rfl, show y2 * y2 = x2 from rfl, show y3 * y3 = x3 from rfl,
        show y4 * y4 = x4 from rfl, show y5 * y5 = x5 from rfl, show y6 * y6 = x6 from rfl,
        hA1, hA1b, hA2, hA3, hA3c, hA4, hA4b, hA4c, hA5, hA5b, hA5c, hA6, hA6b,
        hu126_s1, hu126_s2, hu126_s3, hu126_s4, hu126_s5,
        hu234_s1, hu234_s2, hu234_s3, hu234_s4, hu234_s5,
        hd_231, hd_264, hdel_eq, hA1_del, hA2_del, hsq_eq,
        hp_dX2, hp_t1a, hp_t1b, hp_d4p, hp_d1p, hp_d4pb, hp_d1pb,
        hp_t3a, hp_t3c, hp_t4a, hp_t4b, hp_t4c, hp_t6a, hp_t6b,
        lmfun_eq_zero_of_ge h1, lmfun_eq_lin_of_le h2m, lmfun_eq_lin_of_le h3m,
        lmfun_eq_lin_of_le h4', lmfun_eq_lin_of_le h5m, lmfun_eq_lin_of_le h6m,
        hh0, c1_iyou_eq, c2_iyou_eq]
    have hy1ne : y1 ≠ 0 := by linarith
    have hy2ne : y2 ≠ 0 := by linarith
    have hy3ne : y3 ≠ 0 := by linarith
    have hy4ne : y4 ≠ 0 := by linarith
    have hy5ne : y5 ≠ 0 := by linarith
    have hy6ne : y6 ≠ 0 := by linarith
    have hsqne : sqD ≠ 0 := ne_of_gt hsqD_pos
    field_simp [hy1ne, hy2ne, hy3ne, hy4ne, hy5ne, hy6ne, hsqne, hu126, hu234, Real.pi_ne_zero]
    dsimp only [x1, x2, x3, x4, x5, x6]
    ring
  have hslack : 0 < c2_iyou * (25 / 13 : ℝ) * (Real.pi / 2 - dihY y2 y3 y1 y5 y6 y4) * sqD := by
    have hc2 := c2_iyou_pos
    have hpi2 : 0 < Real.pi / 2 - dihY y2 y3 y1 y5 y6 y4 := by linarith
    positivity
  nlinarith

/-! ### 0-Leaf Tetrahedral V4 Symmetries (`hS3`, `hS5`, `hS6` from `hS2`) -/

private theorem dihY_swap23_56 (a1 a2 a3 a4 a5 a6 : ℝ) :
    dihY a1 a3 a2 a4 a6 a5 = dihY a1 a2 a3 a4 a5 a6 := by
  unfold dihY dihXf
  congr 1; congr 1
  · congr 1; unfold deltaX; ring
  · congr 1; unfold deltaX4; ring

private theorem solY_swap23_56 (a1 a2 a3 a4 a5 a6 : ℝ) :
    solY a1 a3 a2 a4 a6 a5 = solY a1 a2 a3 a4 a5 a6 := by
  unfold solY
  rw [dihY_swap23_56 a1 a2 a3 a4 a5 a6, dihY_swap23_56 a3 a1 a2 a6 a4 a5, dihY_swap23_56 a2 a3 a1 a5 a6 a4]
  ring

private theorem gamma4fgcy_sym_23 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y3 y2 y4 y6 y5 f = gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  unfold gamma4fgcy volY volXf vol4f
  have hdel : deltaX (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) =
      deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by unfold deltaX; ring
  have hd4 : dihY y4 y2 y6 y1 y5 y3 = dihY y4 y3 y5 y1 y6 y2 := by
    unfold dihY dihXf; congr 1; congr 1
    · congr 1; unfold deltaX; ring
    · congr 1; unfold deltaX4; ring
  simp only [hdel, solY_swap23_56 y1 y2 y3 y4 y5 y6, solY_swap23_56 y1 y5 y6 y4 y2 y3,
      solY_swap23_56 y4 y2 y6 y1 y5 y3, solY_swap23_56 y4 y5 y3 y1 y2 y6,
      dihY_swap23_56 y1 y2 y3 y4 y5 y6, dihY_swap23_56 y3 y1 y2 y6 y4 y5,
      dihY_swap23_56 y2 y3 y1 y5 y6 y4, hd4,
      dihY_swap23_56 y6 y1 y5 y3 y4 y2, dihY_swap23_56 y5 y1 y6 y2 y4 y3]
  ring

private theorem gamma4fgcy_sym_25 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcy y1 y5 y6 y4 y2 y3 f = gamma4fgcy y1 y2 y3 y4 y5 y6 f := by
  unfold gamma4fgcy volY volXf vol4f
  have hdel : deltaX (y1 * y1) (y5 * y5) (y6 * y6) (y4 * y4) (y2 * y2) (y3 * y3) =
      deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := by unfold deltaX; ring
  have hd1 : dihY y1 y5 y6 y4 y2 y3 = dihY y1 y2 y3 y4 y5 y6 := by
    unfold dihY dihXf; congr 1; congr 1
    · congr 1; unfold deltaX; ring
    · congr 1; unfold deltaX4; ring
  have hd2 : dihY y5 y6 y1 y2 y3 y4 = dihY y5 y1 y6 y2 y4 y3 := by
    rw [← dihY_swap23_56]
  have hd3 : dihY y6 y1 y5 y3 y4 y2 = dihY y6 y1 y5 y3 y4 y2 := rfl
  have hd4 : dihY y4 y6 y2 y1 y3 y5 = dihY y4 y3 y5 y1 y6 y2 := by
    unfold dihY dihXf; congr 1; congr 1
    · congr 1; unfold deltaX; ring
    · congr 1; unfold deltaX4; ring
  have hd5 : dihY y2 y1 y3 y5 y4 y6 = dihY y2 y3 y1 y5 y6 y4 := by
    rw [← dihY_swap23_56]
  have hd6 : dihY y3 y1 y2 y6 y4 y5 = dihY y3 y1 y2 y6 y4 y5 := rfl
  rw [hdel, hd1, hd2, hd4, hd5]
  ring

private theorem slot_hS3 :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, iysInBox y1 y2 y3 y4 y5 y6 →
      0 < g4dDVolY3 y1 y2 y3 y4 y5 y6 - g4dDVol4f3 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := by
  intro y1 y2 y3 y4 y5 y6 hb
  have hb' : iysInBox y1 y3 y2 y4 y6 y5 := by
    rcases hb with ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩
    exact ⟨a, b, e, f, c, d, g, h, k, l, i, j⟩
  have h1 := gamma4fgcy_hasDerivAt_y3 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))
    (by linarith [iys_y1_ge y1 hb.1]) (by linarith [hb.2.2.1]) (by linarith [hb.2.2.2.2.1])
    (by linarith [hb.2.2.2.2.2.2.1]) (by linarith [hb.2.2.2.2.2.2.2.2.1])
    (by linarith [hb.2.2.2.2.2.2.2.2.2.2.1])
    (iys_deltaY_pos hb) (iys_lmfun_affine_deriv (by linarith [hb.2.2.2.2.2.1]))
  have h2 := gamma4fgcy_hasDerivAt_y2 y1 y3 y2 y4 y6 y5 (-1 / (h0 - 1))
    (by linarith [iys_y1_ge y1 hb'.1]) (by linarith [hb'.2.2.1]) (by linarith [hb'.2.2.2.2.1])
    (by linarith [hb'.2.2.2.2.2.2.1]) (by linarith [hb'.2.2.2.2.2.2.2.2.1])
    (by linarith [hb'.2.2.2.2.2.2.2.2.2.2.1])
    (iys_deltaY_pos hb') (iys_lmfun_affine_deriv (by linarith [hb'.2.2.2.1]))
  have hfun : (fun t => gamma4fgcy y1 y2 t y4 y5 y6 lmfun) =
      (fun t => gamma4fgcy y1 t y2 y4 y6 y5 lmfun) :=
    funext fun t => (gamma4fgcy_sym_23 y1 y2 t y4 y5 y6 lmfun).symm
  rw [hfun] at h1
  rw [h1.unique h2]
  exact slot_hS2 y1 y3 y2 y4 y6 y5 hb'

private theorem slot_hS5 :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, iysInBox y1 y2 y3 y4 y5 y6 →
      0 < g4dDVolY5 y1 y2 y3 y4 y5 y6 - g4dDVol4f5 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := by
  intro y1 y2 y3 y4 y5 y6 hb
  have hb' : iysInBox y1 y5 y6 y4 y2 y3 := by
    rcases hb with ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩
    exact ⟨a, b, i, j, k, l, g, h, c, d, e, f⟩
  have h1 := gamma4fgcy_hasDerivAt_y5 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))
    (by linarith [iys_y1_ge y1 hb.1]) (by linarith [hb.2.2.1]) (by linarith [hb.2.2.2.2.1])
    (by linarith [hb.2.2.2.2.2.2.1]) (by linarith [hb.2.2.2.2.2.2.2.2.1])
    (by linarith [hb.2.2.2.2.2.2.2.2.2.2.1])
    (iys_deltaY_pos hb) (iys_lmfun_affine_deriv (by linarith [hb.2.2.2.2.2.2.2.2.2.1]))
  have h2 := gamma4fgcy_hasDerivAt_y2 y1 y5 y6 y4 y2 y3 (-1 / (h0 - 1))
    (by linarith [iys_y1_ge y1 hb'.1]) (by linarith [hb'.2.2.1]) (by linarith [hb'.2.2.2.2.1])
    (by linarith [hb'.2.2.2.2.2.2.1]) (by linarith [hb'.2.2.2.2.2.2.2.2.1])
    (by linarith [hb'.2.2.2.2.2.2.2.2.2.2.1])
    (iys_deltaY_pos hb') (iys_lmfun_affine_deriv (by linarith [hb'.2.2.2.1]))
  have hfun : (fun t => gamma4fgcy y1 y2 y3 y4 t y6 lmfun) =
      (fun t => gamma4fgcy y1 t y6 y4 y2 y3 lmfun) :=
    funext fun t => (gamma4fgcy_sym_25 y1 y2 y3 y4 t y6 lmfun).symm
  rw [hfun] at h1
  rw [h1.unique h2]
  exact slot_hS2 y1 y5 y6 y4 y2 y3 hb'

private theorem slot_hS6 :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, iysInBox y1 y2 y3 y4 y5 y6 →
      0 < g4dDVolY6 y1 y2 y3 y4 y5 y6 - g4dDVol4f6 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1)) := by
  intro y1 y2 y3 y4 y5 y6 hb
  have hb' : iysInBox y1 y6 y5 y4 y3 y2 := by
    rcases hb with ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩
    exact ⟨a, b, k, l, i, j, g, h, e, f, c, d⟩
  have h1 := gamma4fgcy_hasDerivAt_y6 y1 y2 y3 y4 y5 y6 (-1 / (h0 - 1))
    (by linarith [iys_y1_ge y1 hb.1]) (by linarith [hb.2.2.1]) (by linarith [hb.2.2.2.2.1])
    (by linarith [hb.2.2.2.2.2.2.1]) (by linarith [hb.2.2.2.2.2.2.2.2.1])
    (by linarith [hb.2.2.2.2.2.2.2.2.2.2.1])
    (iys_deltaY_pos hb) (iys_lmfun_affine_deriv (by linarith [hb.2.2.2.2.2.2.2.2.2.2.2]))
  have h2 := gamma4fgcy_hasDerivAt_y2 y1 y6 y5 y4 y3 y2 (-1 / (h0 - 1))
    (by linarith [iys_y1_ge y1 hb'.1]) (by linarith [hb'.2.2.1]) (by linarith [hb'.2.2.2.2.1])
    (by linarith [hb'.2.2.2.2.2.2.1]) (by linarith [hb'.2.2.2.2.2.2.2.2.1])
    (by linarith [hb'.2.2.2.2.2.2.2.2.2.2.1])
    (iys_deltaY_pos hb') (iys_lmfun_affine_deriv (by linarith [hb'.2.2.2.1]))
  have hfun : (fun t => gamma4fgcy y1 y2 y3 y4 y5 t lmfun) =
      (fun t => gamma4fgcy y1 t y5 y4 y3 y2 lmfun) :=
    funext fun t => by
      rw [← gamma4fgcy_sym_25 y1 y2 y3 y4 y5 t lmfun, ← gamma4fgcy_sym_23 y1 y5 t y4 y2 y3 lmfun]
  rw [hfun] at h1
  rw [h1.unique h2]
  exact slot_hS2 y1 y6 y5 y4 y3 y2 hb'

/-! ## 5. Final Bank Closure (`nliTskIYOUOBFsharpv2`) -/

/-- Full zero-legacy `FlatCore (flat56)` proof of `bank_TSKAJXYIYOUOBFsharpv2`. -/
theorem nliTskIYOUOBFsharpv2 : bank_TSKAJXYIYOUOBFsharpv2 :=
  bank_TSKAJXYIYOUOBFsharpv2_of_slots slot_hS2 slot_hS3 slot_hS5 slot_hS6
    slot_hS1 slot_hS4 slot_hL1 slot_hL23

end Kepler.Nli.Backport3.IyouSharpV2Close
