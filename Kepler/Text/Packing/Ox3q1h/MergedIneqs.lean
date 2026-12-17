module

public import Kepler.Text.Packing.Ox3q1h.ZtgSpine

/-!
# Kepler.Text.Packing.Ox3q1h.MergedIneqs

First half of the real cell-cluster model assembly: 2/3-cell `gamma`/`azim`
bounds and `cc_real_model` inequality clauses feeding `Ox3q1h.RealModel`.
-/

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

private theorem p25w6_dihY_swap (y1 y2 y6 : ℝ) :
    dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
      = dihY y1 (Real.sqrt 2) y6 (Real.sqrt 2) y2 (Real.sqrt 2) := by
  rw [p25m_dihY_rev y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6]
  exact p25w4_dihY_sym23 y1 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y2

private theorem p25w6_matan (z : ℝ) (hz : 0 < z) :
    matan z = Real.arctan (Real.sqrt z) / Real.sqrt z := by
  rw [matan, if_neg (ne_of_gt hz), if_pos hz]

private theorem p25w6_dihXf_atn (x1 x2 x3 x4 x5 x6 : ℝ) (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6
      = Real.pi / 2 - Real.arctan (deltaX4 x1 x2 x3 x4 x5 x6
          / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
  have hA : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr (by positivity)
  unfold dihXf
  rw [p25w_atn2_eq_arctan hA]
  rw [show (-deltaX4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      = -(deltaX4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) from
    by ring, Real.arctan_neg]
  ring

private theorem p25w6_dihalg (a d d4 D : ℝ) (ha : 0 < a) (hd : 0 < d) (hd4 : 0 < d4)
    (hD : D = d) :
    Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d))
      = Real.sqrt D * (Real.sqrt (4 * a) / d4 * matan (4 * a * d / d4 ^ 2)) := by
  set z : ℝ := Real.sqrt (4 * a * d) / d4 with hzdef
  have harg : 0 < 4 * a * d / d4 ^ 2 := by positivity
  have hsqd : Real.sqrt (4 * a * d / d4 ^ 2) = z := by
    rw [hzdef, show 4 * a * d / d4 ^ 2 = (Real.sqrt (4 * a * d) / d4) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by positivity)]]
    exact Real.sqrt_sq (le_of_lt (by positivity : 0 < Real.sqrt (4 * a * d) / d4))
  have hmat : matan (4 * a * d / d4 ^ 2) = Real.arctan z / z := by
    rw [p25w6_matan _ harg, hsqd]
  have hcomp : Real.arctan z = Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d)) := by
    have h : Real.arctan ((d4 / Real.sqrt (4 * a * d))⁻¹)
        = Real.pi / 2 - Real.arctan (d4 / Real.sqrt (4 * a * d)) :=
      Real.arctan_inv_of_pos (div_pos hd4 (Real.sqrt_pos.mpr (by positivity)))
    have hinv : (d4 / Real.sqrt (4 * a * d))⁻¹ = z := by
      rw [hzdef]; field_simp
    rw [← h, hinv]
  rw [← hcomp, hmat, hD, hzdef]
  have hsq : Real.sqrt d * Real.sqrt (4 * a) = Real.sqrt (4 * a * d) := by
    rw [mul_comm]
    exact (Real.sqrt_mul (by positivity : (0:ℝ) ≤ 4 * a) d).symm
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hd), ne_of_gt hd4]
  exact hsq.symm

private theorem p25w6_dihXf_bridge (x1 x2 x3 x4 x5 x6 : ℝ) (hx1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) (hd4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6
      = Real.sqrt (deltaX x1 x2 x3 x4 x5 x6)
        * dihXDivSqrtdeltaPosbranch x1 x2 x3 x4 x5 x6 := by
  rw [p25w6_dihXf_atn x1 x2 x3 x4 x5 x6 hx1 hd]
  unfold dihXDivSqrtdeltaPosbranch
  dsimp only
  exact p25w6_dihalg x1 (deltaX x1 x2 x3 x4 x5 x6) (deltaX4 x1 x2 x3 x4 x5 x6)
    (deltaX x1 x2 x3 x4 x5 x6) hx1 hd hd4 rfl

private theorem p25w6_dihY_bridge (y4 y5 y6 : ℝ)
    (h4 : 2 ≤ y4) (h4' : y4 ≤ Real.sqrt 8)
    (h5 : 2 ≤ y5) (h5' : y5 ≤ Real.sqrt 8)
    (h6 : 2 ≤ y6) (h6' : y6 ≤ Real.sqrt 8)
    (het : eta_y y4 y5 y6 < Real.sqrt 2) :
    dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2)
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
            y4 y5 y6 := by
  have hs2 : (Real.sqrt 2 * Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have hd0 : 0 < deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) :=
    (mi_ETA_Y_BOUNDS y4 y5 y6 h4 h4' h5 h5' h6 h6' het).2
  have hd : deltaX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2
      = deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) := by
    simp only [deltaX]; ring
  have hD : 0 < deltaX (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    rw [hd]; exact hd0
  have hd4 : 0 < deltaX4 (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    rw [show deltaX4 (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2
        = y4 * y4 * (y5 * y5 + y6 * y6 - y4 * y4) by simp only [deltaX4]; ring]
    have h5sq : (4:ℝ) ≤ y5 * y5 := by nlinarith
    have h6sq : (4:ℝ) ≤ y6 * y6 := by nlinarith
    have h4lt : y4 * y4 < 8 := by
      have hlt := (mi_ETA_Y_LE_IMP_LT_ALL y4 y5 y6 h4 h4' h5 h5' h6 h6' het).1
      have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    exact mul_pos (by positivity) (by linarith)
  have hX : yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
      y4 y5 y6 = dihXDivSqrtdeltaPosbranch (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    unfold yOfX
    rw [hs2]
    rfl
  have hunf : dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2)
      = dihXf (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2 := by
    unfold dihY
    rw [hs2]
  rw [hX, hunf, ← hd]
  exact p25w6_dihXf_bridge (y4 * y4) 2 (y6 * y6) 2 (y5 * y5) 2
    (by positivity) hD hd4

private theorem p25w6_undiv_gamma3_nn (y4 y5 y6 w w' : ℝ) (hw' : 0 < w')
    (hg : 0 ≤ gamma3f y4 y5 y6 (Real.sqrt 2) lmfun)
    (h4 : 2 ≤ y4) (h5 : 2 ≤ y5) (h6 : 2 ≤ y6)
    (h4' : y4 ≤ 2 * Real.sqrt 2) (h5' : y5 ≤ 2 * Real.sqrt 2)
    (h6' : y6 ≤ 2 * hminus)
    (het : eta_y y4 y5 y6 < Real.sqrt 2)
    (hwle : w' ≤ w)
    (hbank : 0.008 * yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2)
        (Real.sqrt 2) y4 y5 y6
      < yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
          (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 / w) :
    0.008 * dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2)
      < gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w' := by
  have hs2 : (Real.sqrt 2 * Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have h8a : y4 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h4'
  have h8b : y5 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h5'
  have h8c : y6 ≤ Real.sqrt 8 := le_trans h6' mi_two_hminus_le_sqrt8
  have hDpos : 0 < deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6) :=
    (mi_ETA_Y_BOUNDS y4 y5 y6 h4 h8a h5 h8b h6 h8c het).2
  have hcut6 : h0cut y6 = 1 := by
    simp only [h0cut, if_pos (le_trans h6' mi_two_hminus_le_two_h0)]
  have hgamma : gamma3f y4 y5 y6 (Real.sqrt 2) lmfun
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
            (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := by
    have hG := mi_gamma3f_gamma3f_x_div_sqrtdelta (2:ℝ) 2 2 y4 y5 y6 h4 h5 h6 h4' h5'
      (by rw [← mi_sqrt8_eq]; exact h8c) het
    rw [hcut6] at hG
    have hY : yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
        (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6
        = gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1 2 2 2
            (y4 * y4) (y5 * y5) (y6 * y6) := by
      unfold yOfX
      rw [hs2]
    rw [hY, hG]
    ring
  have hdih : 0.008 * dihY y4 (Real.sqrt 2) y6 (Real.sqrt 2) y5 (Real.sqrt 2)
      = Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * (0.008 * yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2) (Real.sqrt 2)
            (Real.sqrt 2) y4 y5 y6) := by
    rw [p25w6_dihY_bridge y4 y5 y6 h4 h8a h5 h8b h6 h8c het]
    ring
  have hsqrt : 0 < Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6)) :=
    Real.sqrt_pos.mpr hDpos
  have hmul := mul_lt_mul_of_pos_left hbank hsqrt
  have hR : Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
        * (yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
            (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 / w)
      = gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w := by
    calc Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
          * (yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
              (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 / w)
        = (Real.sqrt (deltaX 2 2 2 (y4 * y4) (y5 * y5) (y6 * y6))
            * yOfX (gamma3fXDivSqrtdelta (h0cut y4) (h0cut y5) 1)
                (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6) / w := by ring
      _ = gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w := by rw [← hgamma]
  rw [← hdih, hR] at hmul
  have hmono : gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w
      ≤ gamma3f y4 y5 y6 (Real.sqrt 2) lmfun / w' :=
    div_le_div_of_nonneg_left hg hw' hwle
  linarith

private theorem p25w6_cell3_008_aux (hb : cell3_bank) :
    ∀ y1 y2 y6 : ℝ, 2 * hminus ≤ y1 → 2 ≤ y2 → 2 ≤ y6 → y1 ≤ 2 * hplus →
      y2 ≤ 2 * Real.sqrt 2 → y6 ≤ 2 * Real.sqrt 2 →
      eta_y y1 y2 y6 < Real.sqrt 2 →
      0.008 * dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ≤
        gamma3f y1 y2 y6 (Real.sqrt 2) lmfun / (wtcount3Y y1 y2 y6 : ℝ) := by
  have h_wt1 : bank_QZECFICwt1 := hb.2.2.2.1
  have h_wt2 : bank_QZECFICwt2A := hb.2.2.2.2.1
  have h_ciht : bank_CIHTIUM := hb.2.2.2.2.2.1

  have sorted : ∀ y1 y2 y6 : ℝ, 2 * hminus ≤ y1 → 2 ≤ y2 → 2 ≤ y6 →
      y1 ≤ 2 * hplus → y2 ≤ 2 * Real.sqrt 2 → y6 ≤ 2 * Real.sqrt 2 →
      eta_y y1 y2 y6 < Real.sqrt 2 → y6 ≤ y2 →
      0.008 * dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ≤
        gamma3f y1 y2 y6 (Real.sqrt 2) lmfun / (wtcount3Y y1 y2 y6 : ℝ) := by
    intro y1 y2 y6 h1 h2 h6 h1' h2' h6' het hle
    classical
    have hs2 : (Real.sqrt 2 * Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
    have h2le : 2 ≤ y1 := le_trans mi_two_le_two_hminus h1
    have h1_22 : y1 ≤ 2 * Real.sqrt 2 := le_trans h1' mi_two_hplus_le_two_sqrt2
    have h8a : y1 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h1_22
    have h8b : y2 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h2'
    have h8c : y6 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact h6'

    have hups := (mi_ETA_Y_BOUNDS y1 y2 y6 h2le h8a h2 h8b h6 h8c het).1
    have hq0 : 0 ≤ (y1 * y1) * (y2 * y2) * (y6 * y6)
        / upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
      div_nonneg (by positivity) (le_of_lt hups)
    have het2 : eta_y y1 y2 y6 ^ 2 < 2 := by
      have hq2 : (y1 * y1) * (y2 * y2) * (y6 * y6)
          / upsX (y1 * y1) (y2 * y2) (y6 * y6) < 2 :=
        (Real.sqrt_lt_sqrt_iff hq0).mp het
      have hsq : eta_y y1 y2 y6 ^ 2 = (y1 * y1) * (y2 * y2) * (y6 * y6)
          / upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
        show Real.sqrt ((y1 * y1) * (y2 * y2) * (y6 * y6)
          / upsX (y1 * y1) (y2 * y2) (y6 * y6)) ^ 2 = _
        exact Real.sq_sqrt hq0
      rw [hsq]; exact hq2

    have hg : 0 ≤ gamma3f y1 y2 y6 (Real.sqrt 2) lmfun :=
      cell3_from_ineq_thm hb y1 y2 y6 h2le h2 h6 h1_22 h2' h6' het
    rcases lt_or_ge y2 (2 * hminus) with h2lt | h2ge
    ·
      have h6lt : y6 < 2 * hminus := lt_of_le_of_lt hle h2lt
      have hcut2 : h0cut y2 = 1 := by
        simp only [h0cut, if_pos (le_trans (le_of_lt h2lt) mi_two_hminus_le_two_h0)]
      have hw : wtcount3Y y1 y2 y6 = 1 := by
        unfold wtcount3Y
        have hc1 : criticalEdgeY y1 := ⟨h1, h1'⟩
        have hc2 : ¬ criticalEdgeY y2 := fun hc => absurd hc.1 (not_le.mpr h2lt)
        have hc6 : ¬ criticalEdgeY y6 := fun hc => absurd hc.1 (not_le.mpr h6lt)
        rw [if_pos hc1, if_neg hc2, if_neg hc6]
      obtain hbank | heta := h_wt1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
        y1 y2 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h1 h1' h2
        (le_of_lt h2lt) h6 (le_of_lt h6lt)
      · have hbank' : 0.008 * yOfX dih4XDivSqrtdeltaPosbranch (Real.sqrt 2)
            (Real.sqrt 2) (Real.sqrt 2) y1 y2 y6
            < yOfX (gamma3fXDivSqrtdelta (h0cut y1) (h0cut y2) 1)
                (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y1 y2 y6 / 1 := by
          rw [hcut2]
          simpa using hbank
        have h := p25w6_undiv_gamma3_nn y1 y2 y6 1 1 one_pos hg h2le h2 h6
          h1_22 h2' (le_of_lt h6lt) het (le_refl 1) hbank'
        rw [← p25w6_dihY_swap y1 y2 y6] at h
        rw [hw]
        simpa using le_of_lt h
      · linarith [het2]
    ·
      have h6lt : y6 < 2 * hminus := by
        rcases lt_or_ge y6 (2 * hminus) with h | h
        · exact h
        · exfalso
          have hbig := h_ciht 1 1 1 y1 y2 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
            h1 h8a h2ge h8b h h8c
          linarith [het2]
      obtain hbank | heta := h_wt2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
        y1 y2 y6 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl h1 h8a h2ge h8b h6
        (le_of_lt h6lt)
      · by_cases h2c : criticalEdgeY y2
        · have hw : wtcount3Y y1 y2 y6 = 2 := by
            unfold wtcount3Y
            have hc1 : criticalEdgeY y1 := ⟨h1, h1'⟩
            have hc6 : ¬ criticalEdgeY y6 := fun hc => absurd hc.1 (not_le.mpr h6lt)
            rw [if_pos hc1, if_pos h2c, if_neg hc6]
          have h := p25w6_undiv_gamma3_nn y1 y2 y6 2 2 (by norm_num) hg h2le h2 h6
            h1_22 h2' (le_of_lt h6lt) het (le_refl 2) hbank
          rw [← p25w6_dihY_swap y1 y2 y6] at h
          rw [hw]
          simpa using le_of_lt h
        · have hw : wtcount3Y y1 y2 y6 = 1 := by
            unfold wtcount3Y
            have hc1 : criticalEdgeY y1 := ⟨h1, h1'⟩
            have hc6 : ¬ criticalEdgeY y6 := fun hc => absurd hc.1 (not_le.mpr h6lt)
            rw [if_pos hc1, if_neg h2c, if_neg hc6]
          have h := p25w6_undiv_gamma3_nn y1 y2 y6 2 1 one_pos hg h2le h2 h6
            h1_22 h2' (le_of_lt h6lt) het (by norm_num) hbank
          rw [← p25w6_dihY_swap y1 y2 y6] at h
          rw [hw]
          simpa using le_of_lt h
      · linarith [het2]
  intro y1 y2 y6 h1 h2 h6 h1' h2' h6' het
  rcases le_or_gt y6 y2 with hle | hlt
  · exact sorted y1 y2 y6 h1 h2 h6 h1' h2' h6' het hle
  ·
    have het' : eta_y y1 y6 y2 < Real.sqrt 2 := by
      rwa [← (mi_eta_y_sym y1 y2 y6).2]
    have h := sorted y1 y6 y2 h1 h6 h2 h1' h6' h2' het' (le_of_lt hlt)
    rw [show dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
        = dihY y1 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y2 from
      p25m_dihY_rev y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6]
    rw [show gamma3f y1 y2 y6 (Real.sqrt 2) lmfun
        = gamma3f y1 y6 y2 (Real.sqrt 2) lmfun from (mi_gamma3f_sym y1 y2 y6).1]
    rw [show wtcount3Y y1 y2 y6 = wtcount3Y y1 y6 y2 from by
      unfold wtcount3Y; omega]
    exact h

theorem MCELL3_008 (V : Set V3) (X : Set V3) (u0 u1 : V3) (ul : List V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hX : X = mcell3 V ul) (hcey : criticalEdgeY (dist u0 u1))
    (he : {u0, u1} ∈ edgeX V X) (hb : barV V 3 ul) :
    0.008 * dihX V X (u0, u1) ≤
      gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X := by
  subst hX

  have hnu : ¬ nullSet (mcell3 V ul) := by
    intro hnull
    rw [BumpP4.MCELL3] at hnull
    have hempt := BumpP4.RIJRIED V ul 3 hnull
    rw [← BumpP4.MCELL3] at hempt
    rw [hempt] at he
    exact Set.notMem_empty _ he

  obtain ⟨vl, hbvl, hu0, hu1, hcell⟩ :=
    MCELL3_EDGE_FIRST (V := V) (ul := ul) hs hp hb he
  have h4 : vl.length = 4 := hbvl.1
  let v1 := vl.getD 2 0
  let v2 := vl.getD 3 0
  have hvl_eq : vl = [u0, u1, v1, v2] := by
    have hl4 : vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0, vl.getD 3 0] := by
      cases vl with
      | nil => simp at h4
      | cons a t =>
        cases t with
        | nil => simp at h4
        | cons b t =>
          cases t with
          | nil => simp at h4
          | cons c t =>
            cases t with
            | nil => simp at h4
            | cons d t =>
              cases t with
              | nil => rfl
              | cons e t => simp at h4
    rw [hl4, ← hu0, ← hu1]
  have hXeq : mcell3 V ul = mcell3 V [u0, u1, v1, v2] := by rw [hcell, hvl_eq]
  rw [hXeq]
  have hb' : barV V 3 [u0, u1, v1, v2] := by rw [← hvl_eq]; exact hbvl
  have hnu' : ¬ nullSet (mcell3 V [u0, u1, v1, v2]) := by rw [← hXeq]; exact hnu
  have hnu3 : ¬ nullSet (mcell 3 V [u0, u1, v1, v2]) := by
    rw [← BumpP4.MCELL3]; exact hnu'
  have he' : {u0, u1} ∈ edgeX V (mcell3 V [u0, u1, v1, v2]) := by rw [← hXeq]; exact he

  have hres := gammaX_gamma3f (V := V) (X := mcell3 V [u0, u1, v1, v2])
    (ul := [u0, u1, v1, v2]) (u0 := u0) (u1 := u1) (u2 := v1) (u3 := v2)
    (y4 := dist u1 v1) (y5 := dist u0 v1) (y6 := dist u0 u1)
    hs hp hb' (BumpP4.MCELL3 V [u0, u1, v1, v2]) hnu' rfl rfl rfl rfl
  have hgX := hres.2.2.2.2.2.2.2
  have hdX := hres.2.2.2.2.1
  have hcw := MCELL3_CRITICAL_WEIGHT V (mcell3 V [u0, u1, v1, v2]) u0 u1 v1 v2 hnl
    hp hs hcey rfl he' hb'
  have hbb : betaBumpV1 V ({u0, u1} : Set V3) (mcell3 V [u0, u1, v1, v2]) = 0 :=
    BumpP4.MCELL_BUMP_0 V [u0, u1, v1, v2] {u0, u1} 3 (by omega) hp hs hb' hnu3

  have hdom := MCELL3_DOMAIN V [u0, u1, v1, v2] hs hp hb' hnu'
  have h2 : 2 ≤ dist u1 v1 := hdom.2.1
  have h6 : 2 ≤ dist u0 v1 := hdom.2.2.1
  have h2' : dist u1 v1 ≤ 2 * Real.sqrt 2 := le_of_lt hdom.2.2.2.2.1
  have h6' : dist u0 v1 ≤ 2 * Real.sqrt 2 := le_of_lt hdom.2.2.2.2.2.1
  have het : eta_y (dist u0 u1) (dist u1 v1) (dist u0 v1) < Real.sqrt 2 := by
    rw [(mi_eta_y_sym (dist u0 u1) (dist u1 v1) (dist u0 v1)).2]
    exact hdom.2.2.2.2.2.2.2

  have hwtw : wtcount3Y (dist u0 u1) (dist u0 v1) (dist u1 v1) =
      wtcount3Y (dist u0 u1) (dist u1 v1) (dist u0 v1) := by
    unfold wtcount3Y
    omega
  rw [hgX, hdX, hcw, hwtw, hbb, add_zero]
  rw [← (mi_gamma3f_sym (dist u0 u1) (dist u1 v1) (dist u0 v1)).2]
  have h008 := p25w6_cell3_008_aux (proj_cell3_bank hnl) (dist u0 u1) (dist u1 v1)
    (dist u0 v1) hcey.1 h2 h6 hcey.2 h2' h6' het
  simpa [mul_one_div, div_eq_mul_inv] using h008

theorem real_model_008 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i) :
    setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => 0.008 * dihX V X (u0, u1)) ≤
      setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) := by
  have hfinS : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} : Set (Set V3)).Finite :=
    Set.Finite.subset (FINITE_EDGE_X2 V {u0, u1} u0 u1 hp hs rfl)
      (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hfinR : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} :
      Set (Set V3)).Finite :=
    Set.Finite.subset hfinS (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩)
  simp only [setSum, dif_pos hfinR]
  refine Finset.sum_le_sum fun X hX => ?_
  obtain ⟨hm, he, hsub, hXA, hXB⟩ := hfinR.mem_toFinset.mp hX
  have hnn : ¬ nullSet X := by
    intro hnull
    obtain ⟨k, ul, hXeq, hb⟩ := hm
    have hE : edgeX V X = ∅ := by
      rw [hXeq] at hnull
      rw [hXeq]
      exact BumpP4.RIJRIED V ul k hnull
    rw [hE] at he
    exact absurd he (by simp)
  obtain ⟨k, v1, v2, hb, hk, hXeq⟩ :=
    EDGE_IMP_K23 V X u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr
      hm he hsub
  have hk4 : k < 4 := by rcases hk with h | h <;> omega
  have hnm : ¬ nullSet (mcell k V [u0, u1, v1, v2]) := by rw [← hXeq]; exact hnn
  have hbb : betaBumpV1 V ({u0, u1} : Set V3) X = 0 := by
    rw [hXeq]
    exact BumpP4.MCELL_BUMP_0 V [u0, u1, v1, v2] {u0, u1} k hk4 hp hs hb hnm
  rcases hk with hk2 | hk3
  ·
    have hX2 : X = mcell2 V [u0, u1, v1, v2] := by rw [hXeq, hk2, BumpP4.MCELL2]
    have hcw := MCELL2_CRITICAL_WEIGHT1 V X u0 u1 [u0, u1, v1, v2] hnl hp hs hcey
      hX2 he hb
    have h008 := (CC_2_PROPS V X u0 u1 [u0, u1, v1, v2] hnl hp hs hcey hX2 he hb).2.2.2
    rw [hcw, hbb, add_zero, mul_one]
    exact le_of_lt h008
  ·
    have hX3 : X = mcell 3 V [u0, u1, v1, v2] := by rw [hXeq, hk3]
    have he3 : {u0, u1} ∈ edgeX V (mcell 3 V [u0, u1, v1, v2]) := by
      rw [← hX3]; exact he
    have h3 := MCELL3_008 V (mcell 3 V [u0, u1, v1, v2]) u0 u1
      [u0, u1, v1, v2] hnl hp hs (BumpP4.MCELL3 V [u0, u1, v1, v2]).symm hcey he3 hb
    rw [hX3]
    exact h3

theorem real_model_cell23 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      gammaX V (ccCell V [u0, u1, f i]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f i]) +
          gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) ≤
        gg_mcell V f u0 u1 i := by
  intro i hno4

  obtain ⟨-, -, -, hbbA, hbbB, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4

  have hgg : gg_mcell V f u0 u1 i =
      (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
          (ccCell V [u0, u1, f i]) +
      (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
          (ccCell V [u1, u0, f (i + 1)]) +
      setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
          X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
          X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) := by
    unfold gg_mcell
    exact CC_3_SUM_fn V u0 u1 w0 n f i
      (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
      hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr

  have hRnn : 0 ≤
      setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
          X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
          X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) := by
    have hfinS : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} : Set (Set V3)).Finite :=
      Set.Finite.subset (FINITE_EDGE_X2 V {u0, u1} u0 u1 hp hs rfl)
        (fun z hz => ⟨hz.1, hz.2.1⟩)
    have hfinR : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} :
        Set (Set V3)).Finite :=
      Set.Finite.subset hfinS (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩)
    rw [setSum, dif_pos hfinR]
    refine Finset.sum_nonneg fun X hX => ?_
    obtain ⟨hm, he, hsub, hXA, hXB⟩ := hfinR.mem_toFinset.mp hX
    obtain ⟨k, ul, hXeq, hb⟩ := hm
    have hnn : ¬ nullSet X := by
      intro hnull
      have hE : edgeX V X = ∅ := by
        rw [hXeq] at hnull
        rw [hXeq]
        exact BumpP4.RIJRIED V ul k hnull
      rw [hE] at he
      exact absurd he (by simp)
    rcases lt_or_ge k 2 with hk2 | hk2
    ·
      have hk1 : k ≤ 1 := by omega
      have hE := BumpP4.EDGE_IMP_K2 V ul k hs hp hb hk1
      rw [hXeq] at he
      rw [hE] at he
      exact absurd he (by simp)
    · rcases lt_or_ge k 3 with hk3 | hk3
      ·
        have hk2' : k = 2 := by omega
        have hk4 : k < 4 := by omega
        have hX2 : X = mcell2 V ul := by
          rw [hXeq, hk2', BumpP4.MCELL2]
        have hg : gammaX V X lmfun ≥ 0 :=
          TSKAJXY_2 V X ul hnl hs hp hb hX2
        have hcrit : ({u0, u1} : Set V3) ∈ criticalEdgeX V X :=
          (critical_edgeX_critical_edge_y V X u0 u1).2 ⟨he, hcey⟩
        exact GAMMAX_NO_BETA V ul X {u0, u1} k hp hs hb hXeq hnn hk4 hcrit hg
      · rcases lt_or_ge k 4 with hk4 | hk4
        ·
          have hk3' : k = 3 := by omega
          have hX3 : X = mcell 3 V ul := by rw [hXeq, hk3']
          have hg : gammaX V X lmfun ≥ 0 :=
            TSKAJXY034W2.p21h_cell3_branch (V := V) (X := X) hs hp
              (cell3_from_ineq_thm hnl.1) hb hk3' hXeq
          have hcrit : ({u0, u1} : Set V3) ∈ criticalEdgeX V X :=
            (critical_edgeX_critical_edge_y V X u0 u1).2 ⟨he, hcey⟩
          exact GAMMAX_NO_BETA V ul X {u0, u1} k hp hs hb hXeq hnn hk4 hcrit hg
        ·
          have hk4ge : 4 ≤ k := by omega
          have hX4 : X = mcell4 V ul := by
            rw [hXeq]
            simp only [mcell]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega)]
          have he4 : {u0, u1} ∈ edgeX V (mcell4 V ul) := by rwa [hX4] at he
          have hsub4 : mcell4 V ul ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) := by
            rwa [hX4] at hsub
          exact absurd ⟨ul, hb, he4, hsub4⟩ hno4

  have hstepA :
      (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
          (ccCell V [u0, u1, f i]) =
        gammaX V (ccCell V [u0, u1, f i]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f i]) := by
    simp [hbbA]
  have hstepB :
      (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
          (ccCell V [u1, u0, f (i + 1)]) =
        gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
          criticalWeight V (ccCell V [u1, u0, f (i + 1)]) := by
    simp [hbbB]
  rw [hgg, hstepA, hstepB]
  linarith

theorem real_model_cell23_008 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      (gammaX V (ccCell V [u0, u1, f i]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
          (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
              criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
            0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
          0.008 * azim_mcell V f u0 u1 i ≤
        gg_mcell V f u0 u1 i := by
  intro i hno4
  have haz := CC_3_SUM_fn V u0 u1 w0 n f i (fun X => dihX V X (u0, u1))
    hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr
  have hgg := CC_3_SUM_fn V u0 u1 w0 n f i
    (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X)
    hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr
  obtain ⟨-, -, -, hbbA, hbbB, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have h008 := real_model_008 V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper
    hnc hcey hr hno4

  have hfinS : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} : Set (Set V3)).Finite :=
    Set.Finite.subset (FINITE_EDGE_X2 V {u0, u1} u0 u1 hp hs rfl)
      (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hfinR : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} :
      Set (Set V3)).Finite :=
    Set.Finite.subset hfinS (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩)
  have hlin : setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => 0.008 * dihX V X (u0, u1)) =
      0.008 * setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}
        (fun X => dihX V X (u0, u1)) := by
    simp only [setSum, dif_pos hfinR]
    exact (Finset.mul_sum (s := hfinR.toFinset)
      (f := fun X => dihX V X (u0, u1)) (a := 0.008)).symm
  rw [azim_mcell, gg_mcell, haz, hgg, hbbA, hbbB]
  simp only [add_zero] at h008 ⊢
  linarith [h008, hlin]

theorem GAMMAX_008a (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i) :
    0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1) ≤
      gammaX V (ccCell V [u0, u1, f i]) lmfun *
        criticalWeight V (ccCell V [u0, u1, f i]) := by
  obtain ⟨hk3a, hbarA, -, hbbA, -, -, -, -, -, -, -, -, -, -, hleafA, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnnA, -, -, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hstem := STEM_EDGEX (V := V) (ul := [u0, u1, f i]) hp hs hleafA
  have e0 := (EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hleafA).1
  have e1 := (EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hleafA).2.1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1
  rw [e0, e1] at hstem
  have hX : ccCell V [u0, u1, f i] = mcell3 V (ccUh V [u0, u1, f i]) := by
    unfold ccCell
    rw [hk3a]
    exact (BumpP4.MCELL3 V (ccUh V [u0, u1, f i])).symm
  have h3 := MCELL3_008 V (ccCell V [u0, u1, f i]) u0 u1
    (ccUh V [u0, u1, f i]) hnl hp hs hX hcey hstem hbarA
  rw [hbbA, add_zero] at h3
  exact h3

theorem GAMMAX_008b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i) :
    0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1) ≤
      gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
        criticalWeight V (ccCell V [u1, u0, f (i + 1)]) := by
  obtain ⟨-, -, hbarB, -, hbbB, hk3b, -, -, -, -, -, -, -, -, -, -, hleafB, -, -, -, -, -, -, -, -, -, -, -, -, -, hnnB, -, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hstem := STEM_EDGEX (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB
  have e0B := (EL_CC_UH (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB).1
  have e1B := (EL_CC_UH (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB).2.1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e0B e1B
  rw [e0B, e1B] at hstem
  have hset : ({u1, u0} : Set V3) = {u0, u1} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset] at hstem
  have hk3b' : ccKe V [u1, u0, f (i + 1)] = 3 := hk3b
  have hX : ccCell V [u1, u0, f (i + 1)] = mcell3 V (ccUh V [u1, u0, f (i + 1)]) := by
    unfold ccCell
    rw [hk3b']
    exact (BumpP4.MCELL3 V (ccUh V [u1, u0, f (i + 1)])).symm
  have h3 := MCELL3_008 V (ccCell V [u1, u0, f (i + 1)]) u0 u1
    (ccUh V [u1, u0, f (i + 1)]) hnl hp hs hX hcey hstem hbarB
  rw [hbbB, add_zero] at h3
  exact h3

theorem real_model_3a (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      0 ≤ gammaX V (ccCell V [u0, u1, f i]) lmfun *
        criticalWeight V (ccCell V [u0, u1, f i]) := by
  intro i hno4

  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd01, hd02, -, hd14, -,
    hu01, hu02, -, hu14, -, hetA, -, -, -, -, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  refine mul_nonneg ?_ (CRITICAL_WEIGHT_POS_LE V (ccCell V [u0, u1, f i]))
  rw [mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4]
  exact cell3_from_ineq_thm hnl.1 (dist u0 u1) (dist u0 (f i)) (dist u1 (f i))
    hd01 hd02 hd14 hu01 hu02 hu14 hetA

theorem real_model_3b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      0 ≤ gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
        criticalWeight V (ccCell V [u1, u0, f (i + 1)]) := by
  intro i hno4

  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd01, -, hd02, -, hd12,
    hu01, -, hu02, -, hu12, -, hetB, -, -, -, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  refine mul_nonneg ?_ (CRITICAL_WEIGHT_POS_LE V (ccCell V [u1, u0, f (i + 1)]))
  rw [mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4]
  exact cell3_from_ineq_thm hnl.1 (dist u0 u1) (dist u0 (f (i + 1)))
    (dist u1 (f (i + 1))) hd01 hd02 hd12 hu01 hu02 hu12 hetB

theorem real_model_gr (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i →
      0.008 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  intro i hno4
  have h := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper
    hnc hcey hr i hno4
  have ha := GAMMAX_008a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4
  have hb := GAMMAX_008b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4
  linarith

theorem JSP_BOUNDS (u0 u1 u2 : V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hnc : ¬ Collinear3 u0 u1 u2) (hhl : hl [u0, u1, u2] ≤ 1.34)
    (h1 : 2 * hminus ≤ dist u0 u1) (h2 : 2 ≤ dist u0 u2) (h3 : 2 ≤ dist u1 u2) :
    dist u0 u2 < 2 * hminus ∧ dist u1 u2 < 2 * hminus := by
  have hb1 := JSPEVYT_EXPLICIT u0 u1 u2 hnl hnc hhl h1 h2
  refine ⟨?_, hb1⟩
  have hnc' : ¬ Collinear3 u1 u0 u2 := by
    intro h
    exact hnc (by
      show Collinear ℝ ({u0, u1, u2} : Set V3)
      have h' : Collinear ℝ ({u1, u0, u2} : Set V3) := h
      have hset : ({u1, u0, u2} : Set V3) = ({u0, u1, u2} : Set V3) := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset] at h')
  have hhl' : hl [u1, u0, u2] ≤ 1.34 := by
    have hset : setOfList [u1, u0, u2] = setOfList [u0, u1, u2] := by
      ext x; simp [setOfList, or_comm, or_left_comm]
    have h1r : radV (setOfList [u0, u1, u2]) ≤ 1.34 := by
      have h := hhl
      rw [hl] at h
      exact h
    have h2r : radV (setOfList [u1, u0, u2]) ≤ 1.34 := by
      rw [hset]
      exact h1r
    rw [hl]
    exact h2r
  have h1' : 2 * hminus ≤ dist u1 u0 := by rw [dist_comm]; exact h1
  exact JSPEVYT_EXPLICIT u1 u0 u2 hnl hnc' hhl' h1' h3

private theorem p25w7_rhoX_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x3 x2 x4 x6 x5 := by
  unfold rhoX; ring

private theorem p25w7_rad2X_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rad2X x1 x2 x3 x4 x5 x6 = rad2X x1 x3 x2 x4 x6 x5 := by
  unfold rad2X
  rw [p25w4_deltaX_sym23, p25w7_rhoX_sym23]

private theorem p25w7_rad2Y_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y3 y2 y4 y6 y5 := by
  show rad2XP25 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
    = rad2XP25 (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5)
  exact p25w7_rad2X_sym23 _ _ _ _ _ _

private theorem p25w7_gamma23Keep135X_yOfX_eq (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : criticalEdgeY y1) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) :
    yOfX (gamma23Keep135X (h0cut y1)) y1 y2 y3 y4 y5 y6
      = gamma3f y1 y3 y5 (Real.sqrt 2) lmfun
        + (dihY y1 y2 y3 y4 y5 y6
            - dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2)) * 0.008 := by
  have hsq2 : (Real.sqrt 2 * Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have he0 : dihY y1 y2 y3 y4 y5 y6
      = dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
  have hd : dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2)
      = dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2 := by
    show dihXf (y1 * y1) (Real.sqrt 2 * Real.sqrt 2) (y3 * y3)
      (Real.sqrt 2 * Real.sqrt 2) (y5 * y5) (Real.sqrt 2 * Real.sqrt 2) = _
    rw [hsq2]
  rw [show yOfX (gamma23Keep135X (h0cut y1)) y1 y2 y3 y4 y5 y6
      = gamma23Keep135X (h0cut y1) (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
          (y5 * y5) (y6 * y6) from rfl,
    show gamma23Keep135X (h0cut y1) (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
          (y5 * y5) (y6 * y6)
      = gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y3 * y3) (y5 * y5)
        + (dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
            - dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2) * 0.008 from rfl,
    mi_gamma3_x_gamma3f 0 0 0 y1 y3 y5 hy1.1 hb3 hb3' hb5 hb5',
    ← he0, hd]

theorem real_model_pema (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i ∧
        hl [u0, u1, f i] < 1.34 ∧ ¬ (hl [u0, u1, f (i + 1)] < 1.34) ∧
        azim_mcell V f u0 u1 i < 1.074 →
      a_spine5 + b_spine5 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  intro i h
  obtain ⟨hno4, hltA, hnltB, hazlt⟩ := h
  have hc23 := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper
    hnc hcey hr i hno4
  have hgB := GAMMAX_008b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, hd01, hd02,
    hd03, hd12, hd13, hu01, hu02, hu03, hu12, hu13, hetA, hetB, -, -, hazm, hy4⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  obtain ⟨y4, hy4lo, hy4hi, hy4d, hy4dih, hy4rad2, hy4last⟩ := hy4
  have hjA := JSP_BOUNDS u0 u1 (f i) hnl hcolA (le_of_lt hltA) hcey.1 hd02 hd12
  have hbneg : b_spine5 ≤ 0 := by unfold b_spine5; norm_num
  have hy4ub : y4 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hy4hi
  have hb2' : dist u0 (f (i + 1)) ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hu03
  have hb6' : dist u1 (f (i + 1)) ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hu13

  have hbank := proj_bank_PEMKWU hnl (dist u0 u1) (dist u0 (f (i + 1)))
    (dist u0 (f i)) y4 (dist u1 (f i)) (dist u1 (f (i + 1)))
    hcey.1 hcey.2 hd03 hb2' hd02 (le_of_lt hjA.1) hy4lo hy4ub hd12 (le_of_lt hjA.2)
    hd13 hb6'
  have hbridge := p25w7_gamma23Keep135X_yOfX_eq (dist u0 u1) (dist u0 (f (i + 1)))
    (dist u0 (f i)) y4 (dist u1 (f i)) (dist u1 (f (i + 1))) hcey hd02 (le_of_lt hjA.1)
    hd12 (le_of_lt hjA.2)
  rw [hbridge] at hbank

  have hcwA := critical_weight1a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 hjA
  have hgA := mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdA := mcell3_dihX_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdA' : dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f i)) (Real.sqrt 2)
      (dist u1 (f i)) (Real.sqrt 2) = dihX V (ccCell V [u0, u1, f i]) (u0, u1) := by
    rw [hdA]
    exact (p25w4_dihY_sym23 _ _ _ _ _ _).symm
  have hEq : gamma3f (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) (Real.sqrt 2) lmfun
        + (dihY (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
              (dist u1 (f i)) (dist u1 (f (i + 1)))
            - dihX V (ccCell V [u0, u1, f i]) (u0, u1)) * 0.008
      = (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        0.008 * dihY (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
          (dist u1 (f i)) (dist u1 (f (i + 1))) := by
    rw [hgA, hcwA]
    ring
  have hdyle : dihY (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
      (dist u1 (f i)) (dist u1 (f (i + 1))) ≤ azim_mcell V f u0 u1 i := by
    rw [hazm]
    rw [← p25w4_dihY_sym23 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
      (dist u1 (f (i + 1))) (dist u1 (f i))]
    exact hy4dih

  have hetaBnn : 0 ≤ eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) :=
    ETA_Y_POS_LE_ALT u0 u1 (f (i + 1))
  have hetaAnn : 0 ≤ eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) :=
    ETA_Y_POS_LE_ALT u0 u1 (f i)
  have hsqrt2sq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hetB2 : eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) ^ 2 < 2 := by
    nlinarith [hetB, hetaBnn, hsqrt2sq, Real.sqrt_nonneg 2]
  have hetA134 : eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) ^ 2 ≤ (1.34 : ℝ) ^ 2 :=
    ETA_Y_LEMMA_ALT u0 u1 (f i) 1.34 hcolA (le_of_lt hltA)
  have hlt134B : (1.34 : ℝ) ^ 2 ≤ eta_y (dist u0 u1) (dist u0 (f (i + 1)))
      (dist u1 (f (i + 1))) ^ 2 :=
    ETA_Y_LEMMA u0 u1 (f (i + 1)) 1.34 hcolB (by norm_num) (not_lt.mp hnltB)
  rcases hbank with h1 | h2 | h3 | h4 | h5 | h6
  · have hmain : a_spine5 + b_spine5 * dihY (dist u0 u1) (dist u0 (f (i + 1)))
        (dist u0 (f i)) y4 (dist u1 (f i)) (dist u1 (f (i + 1)))
        < (gammaX V (ccCell V [u0, u1, f i]) lmfun *
              criticalWeight V (ccCell V [u0, u1, f i]) -
            0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
          0.008 * dihY (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
            (dist u1 (f i)) (dist u1 (f (i + 1))) := by
      have h1' := h1
      rw [hdA'] at h1'
      rw [← hEq]
      exact h1'
    have hmul : b_spine5 * azim_mcell V f u0 u1 i ≤
        b_spine5 * dihY (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
          (dist u1 (f i)) (dist u1 (f (i + 1))) :=
      mul_le_mul_of_nonpos_left hdyle hbneg
    have hgap : (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        0.008 * dihY (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
          (dist u1 (f i)) (dist u1 (f (i + 1)))
        ≤ (gammaX V (ccCell V [u0, u1, f i]) lmfun *
              criticalWeight V (ccCell V [u0, u1, f i]) -
            0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
          0.008 * azim_mcell V f u0 u1 i := by
      linarith [hdyle]
    have hfinal : (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        0.008 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
      linarith [hc23, hgB]
    linarith [hmain, hmul, hgap, hfinal]
  · have h2' : rad2YP25 (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i)) y4
        (dist u1 (f i)) (dist u1 (f (i + 1))) < 2 := h2
    rw [p25w7_rad2Y_sym23] at h2'
    linarith [hy4rad2, h2']
  · linarith [hdyle, hazlt, h3]
  · linarith [hetB2, h4]
  · linarith [hlt134B, h5]
  · linarith [hetA134, h6]

theorem real_model_pemb (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i ∧
        ¬ (hl [u0, u1, f i] < 1.34) ∧ hl [u0, u1, f (i + 1)] < 1.34 ∧
        azim_mcell V f u0 u1 i < 1.074 →
      a_spine5 + b_spine5 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  intro i h
  obtain ⟨hno4, hnltA, hltB, hazlt⟩ := h
  have hc23 := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper
    hnc hcey hr i hno4
  have hgA := GAMMAX_008a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, hd01, hd02,
    hd03, hd12, hd13, hu01, hu02, hu03, hu12, hu13, hetA, hetB, -, -, hazm, hy4⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  obtain ⟨y4, hy4lo, hy4hi, hy4d, hy4dih, hy4rad2, hy4last⟩ := hy4
  have hjB := JSP_BOUNDS u0 u1 (f (i + 1)) hnl hcolB (le_of_lt hltB) hcey.1 hd03 hd13
  have hbneg : b_spine5 ≤ 0 := by unfold b_spine5; norm_num
  have hy4ub : y4 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hy4hi
  have hb2' : dist u0 (f i) ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hu02
  have hb6' : dist u1 (f i) ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; exact hu12

  have hbank := proj_bank_PEMKWU hnl (dist u0 u1) (dist u0 (f i))
    (dist u0 (f (i + 1))) y4 (dist u1 (f (i + 1))) (dist u1 (f i))
    hcey.1 hcey.2 hd02 hb2' hd03 (le_of_lt hjB.1) hy4lo hy4ub hd13 (le_of_lt hjB.2)
    hd12 hb6'
  have hbridge := p25w7_gamma23Keep135X_yOfX_eq (dist u0 u1) (dist u0 (f i))
    (dist u0 (f (i + 1))) y4 (dist u1 (f (i + 1))) (dist u1 (f i)) hcey hd03
    (le_of_lt hjB.1) hd13 (le_of_lt hjB.2)
  rw [hbridge] at hbank

  have hcwB := critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 hjB
  have hgB := mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdB := mcell3_dihXb_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdB' : dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f (i + 1))) (Real.sqrt 2)
      (dist u1 (f (i + 1))) (Real.sqrt 2) = dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1) := by
    rw [hdB]
    exact (p25w4_dihY_sym23 _ _ _ _ _ _).symm
  have hEq : gamma3f (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1)))
          (Real.sqrt 2) lmfun
        + (dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
              (dist u1 (f (i + 1))) (dist u1 (f i))
            - dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) * 0.008
      = (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
          (dist u1 (f (i + 1))) (dist u1 (f i)) := by
    rw [hgB, hcwB]
    ring
  have hdyle : dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
      (dist u1 (f (i + 1))) (dist u1 (f i)) ≤ azim_mcell V f u0 u1 i := by
    rw [hazm]
    exact hy4dih

  have hetaAnn : 0 ≤ eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) :=
    ETA_Y_POS_LE_ALT u0 u1 (f i)
  have hsqrt2sq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hetA2 : eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) ^ 2 < 2 := by
    nlinarith [hetA, hetaAnn, hsqrt2sq, Real.sqrt_nonneg 2]
  have hlt134A : (1.34 : ℝ) ^ 2 ≤ eta_y (dist u0 u1) (dist u0 (f i))
      (dist u1 (f i)) ^ 2 :=
    ETA_Y_LEMMA u0 u1 (f i) 1.34 hcolA (by norm_num) (not_lt.mp hnltA)
  have hetB134 : eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) ^ 2
      ≤ (1.34 : ℝ) ^ 2 :=
    ETA_Y_LEMMA_ALT u0 u1 (f (i + 1)) 1.34 hcolB (le_of_lt hltB)
  rcases hbank with h1 | h2 | h3 | h4 | h5 | h6
  · have h1' := h1
    rw [hdB'] at h1'
    have hmain : a_spine5 + b_spine5 * dihY (dist u0 u1) (dist u0 (f i))
        (dist u0 (f (i + 1))) y4 (dist u1 (f (i + 1))) (dist u1 (f i))
        < (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
              criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
            0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
          0.008 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
            (dist u1 (f (i + 1))) (dist u1 (f i)) := by
      rw [← hEq]
      exact h1'
    have hmul : b_spine5 * azim_mcell V f u0 u1 i ≤
        b_spine5 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
          (dist u1 (f (i + 1))) (dist u1 (f i)) :=
      mul_le_mul_of_nonpos_left hdyle hbneg
    have hgap : (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
          (dist u1 (f (i + 1))) (dist u1 (f i))
        ≤ (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
              criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
            0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
          0.008 * azim_mcell V f u0 u1 i := by
      linarith [hdyle]
    have hfinal : (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
      linarith [hc23, hgA]
    linarith [hmain, hmul, hgap, hfinal]
  · have h2' : rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
        (dist u1 (f (i + 1))) (dist u1 (f i)) < 2 := h2
    linarith [hy4rad2, h2']
  · linarith [hdyle, hazlt, h3]
  · linarith [hetA2, h4]
  · linarith [hlt134A, h5]
  · linarith [hetB134, h6]


end Kepler.Text
