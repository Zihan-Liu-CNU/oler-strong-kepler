/-
Kepler.Text.Packing.Ox3q1h.ZtgSpine — Modular `OXLZLEZ` / 3q1h cell-cluster layer.
-/
module

public import Kepler.Text.Packing.Ox3q1h.OxMerge

@[expose] public section

/-!
# Symmetry Kit and `ZTG4` Spine Cluster Inequalities (`Kepler.Text.Packing.Ox3q1h.ZtgSpine`)

Provides 6-edge symmetry identities for `rhoX`, `deltaX`, `rad2Y`, `dihY`,
`beta_bumpA_y`, and `gamma4fgcy`, proves the `GLFVCVK4` / `ZTG4` quarter-spine
bounds (`ztg4w1_gamma_pos`), and discharges the `real_model_ztg4` and `qx` clauses
of the real cell-cluster model.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

theorem rhoX_sym23P25 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x3 x2 x4 x6 x5 := by
  unfold rhoX; ring

theorem rhoX_sym26P25 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x6 x5 x4 x3 x2 := by
  unfold rhoX; ring

theorem deltaX_sym23P25 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := by
  unfold deltaX; ring

theorem rad2YP25_sym23P25 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y3 y2 y4 y6 y5 := by
  show rad2X (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = rad2X (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5)
  unfold rad2X
  rw [rhoX_sym23P25, deltaX_sym23P25]

theorem rad2YP25_sym26P25 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y6 y5 y4 y3 y2 := by
  have hD1 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x6 x5 x4 x3 x2 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX; ring
  show rad2X (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = rad2X (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2)
  unfold rad2X
  rw [rhoX_sym26P25, hD1]

theorem dihY_sym23P25 (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a c b d g e := by
  have hD2 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX; ring
  have hD4 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x3 x2 x4 x6 x5 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX4; ring
  show dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)
      = dihXf (a * a) (c * c) (b * b) (d * d) (g * g) (e * e)
  unfold dihXf
  rw [hD2 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g),
    hD4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)]

theorem dihY_sym26P25 (a b c d e g : ℝ) :
    dihY a b c d e g = dihY a g e d c b := by
  have hD1 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x6 x5 x4 x3 x2 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX; ring
  have hD3 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x6 x5 x4 x3 x2 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX4; ring
  show dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)
      = dihXf (a * a) (g * g) (e * e) (d * d) (c * c) (b * b)
  unfold dihXf
  rw [hD1 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g),
    hD3 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)]

theorem beta_bumpA_y_sym26 (y1 y2 y3 y4 y5 y6 : ℝ) :
    beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 = beta_bumpA_yP25 y1 y6 y5 y4 y3 y2 := by
  simp only [beta_bumpA_yP25]
  ring

theorem gamma4fgcy_sym23P25 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 f = gamma4fgcyP25 y1 y3 y2 y4 y6 y5 f := by
  have hvol : volY y1 y2 y3 y4 y5 y6 = volY y1 y3 y2 y4 y6 y5 := by
    unfold volY volXf
    rw [deltaX_sym23P25]

  have hsol : solY y1 y3 y2 y4 y6 y5 + solY y1 y6 y5 y4 y3 y2 +
      solY y4 y6 y2 y1 y3 y5 + solY y4 y3 y5 y1 y6 y2 =
    solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3 := by
    unfold solY
    rw [← dihY_sym23P25 y1 y2 y3 y4 y5 y6, dihY_sym23P25 y3 y2 y1 y6 y5 y4,
      ← dihY_sym23P25 y2 y3 y1 y5 y6 y4, dihY_sym23P25 y1 y6 y5 y4 y3 y2,
      ← dihY_sym23P25 y6 y1 y5 y3 y4 y2, ← dihY_sym23P25 y5 y6 y1 y2 y3 y4,
      dihY_sym23P25 y4 y6 y2 y1 y3 y5, dihY_sym23P25 y6 y2 y4 y3 y5 y1,
      dihY_sym23P25 y2 y4 y6 y5 y1 y3, dihY_sym23P25 y4 y3 y5 y1 y6 y2,
      dihY_sym23P25 y3 y5 y4 y6 y2 y1, dihY_sym23P25 y5 y4 y3 y2 y1 y6]
    ring
  unfold gamma4fgcyP25 vol4fP25
  rw [hvol, hsol, ← dihY_sym23P25 y1 y2 y3 y4 y5 y6, dihY_sym23P25 y3 y2 y1 y6 y5 y4,
    ← dihY_sym23P25 y2 y3 y1 y5 y6 y4, ← dihY_sym26P25 y4 y3 y5 y1 y6 y2]
  ring

private theorem p25w5_bump_mem (h : ℝ) (hlo : hminus ≤ h) (hhi : h ≤ hplus) :
    (0:ℝ) ≤ bump h ∧ bump h ≤ 0.005 := by
  have h12 : (1.2:ℝ) ≤ hminus := mi_hminus_prop.1
  have hhp : hplus = 1.3254 := rfl
  have hh0 : h0 = 1.26 := rfl
  have hE : hplus - h0 = 0.0654 := by norm_num [hhp, hh0]
  have hp2 : (0:ℝ) < (hplus - h0) ^ 2 := by norm_num [hE]
  have h1 : -(hplus - h0) ≤ h - h0 := by
    have h19 : (2:ℝ) * h0 - hplus = 1.1946 := by norm_num [hh0, hhp]
    linarith
  have h2 : h - h0 ≤ hplus - h0 := by linarith
  have hsq : (h - h0) ^ 2 ≤ (hplus - h0) ^ 2 := by
    have k1 : (0:ℝ) ≤ (hplus - h0) - (h - h0) := by linarith
    have k2 : (0:ℝ) ≤ (hplus - h0) + (h - h0) := by linarith
    have hp0 : (0:ℝ) ≤ ((hplus - h0) - (h - h0)) * ((hplus - h0) + (h - h0)) :=
      mul_nonneg k1 k2
    have e2 : ((hplus - h0) - (h - h0)) * ((hplus - h0) + (h - h0))
        = (hplus - h0) ^ 2 - (h - h0) ^ 2 := by ring
    have hfin : (0:ℝ) ≤ (hplus - h0) ^ 2 - (h - h0) ^ 2 := by rw [← e2]; exact hp0
    linarith
  have ht0 : (0:ℝ) ≤ (h - h0) ^ 2 / (hplus - h0) ^ 2 :=
    div_nonneg (sq_nonneg _) (le_of_lt hp2)
  have ht1 : (h - h0) ^ 2 / (hplus - h0) ^ 2 ≤ 1 := div_le_one hp2 |>.mpr hsq
  constructor
  · unfold bump; linarith
  · unfold bump; linarith

theorem betaBumpLb_le_beta_bumpA_yP25 (y1 y2 y3 y4 y5 y6 : ℝ) :
    betaBumpLb ≤ beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 := by
  simp only [beta_bumpA_yP25]
  split_ifs with k1 k2 k3 k4 k5 k6
  ·
    obtain ⟨c1l, c1h⟩ := k1
    obtain ⟨c4l, c4h⟩ := k4
    have b1 := p25w5_bump_mem (y1 / 2) (by linarith) (by linarith)
    have b4 := p25w5_bump_mem (y4 / 2) (by linarith) (by linarith)
    have hlb : betaBumpLb = -0.005 := rfl
    linarith
  all_goals norm_num [betaBumpLb]

theorem ineq_approxA_ztg4P25 (g : ℝ) (w t : ℕ) (m spine betaA rad2 : ℝ)
    (hgw : g / (w : ℝ) ≤ g / (t : ℝ))
    (hbm : m * betaBumpLb ≤ betaA)
    (hcase : g / (w : ℝ) + m * betaBumpLb > spine ∨ rad2 > 2) :
    g / (t : ℝ) + betaA > spine ∨ rad2 > 2 := by
  rcases hcase with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr h

theorem gamma_wtP25 (g : ℝ) (w t : ℕ) (hg : 0 ≤ g) (ht : t ≤ w) (htp : 0 < t) :
    g / (w : ℝ) ≤ g / (t : ℝ) := by
  have hw : (0 : ℝ) < w := by exact_mod_cast lt_of_lt_of_le htp ht
  rw [div_le_div_iff₀ hw (by exact_mod_cast htp)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hg

theorem ztg4w1_quarter_norm2hh (y1 y2 y3 y4 y5 y6 : ℝ)
    (h : norm2hh y1 y2 y3 y4 y5 y6 < (hplus - hminus) ^ 2) :
    criticalEdgeY y1 ∧ y2 < 2 * hminus ∧ y3 < 2 * hminus ∧ y4 < 2 * hminus ∧
      y5 < 2 * hminus ∧ y6 < 2 * hminus := by
  have hm : (1.2 : ℝ) ≤ hminus := mi_hminus_prop.1
  have hhp : hplus = 1.3254 := rfl
  have hmp : hminus ≤ hplus := by
    have h13 : hminus < 1.3 := mi_hminus_prop.2.1
    linarith

  have hdif : ∀ u v : ℝ, 0 ≤ u → u ≤ v → u ^ 2 ≤ v ^ 2 := by
    intro u v hu hv
    have p1 : (0 : ℝ) ≤ v - u := by linarith
    have p2 : (0 : ℝ) ≤ v + u := by linarith
    have e : v ^ 2 - u ^ 2 = (v - u) * (v + u) := by ring
    linarith [mul_nonneg p1 p2]
  have hsq1 : (0 : ℝ) ≤ hplus - hminus := by linarith
  have hsq2 : hplus - hminus ≤ 2 * hminus - 2 := by linarith
  have hsq3 : (hplus - hminus) ^ 2 ≤ (2 * hminus - 2) ^ 2 := hdif _ _ hsq1 hsq2
  unfold norm2hh at h
  have s1 := sq_nonneg (y1 - hminus - hplus)
  have s2 := sq_nonneg (y2 - 2)
  have s3 := sq_nonneg (y3 - 2)
  have s4 := sq_nonneg (y4 - 2)
  have s5 := sq_nonneg (y5 - 2)
  have s6 := sq_nonneg (y6 - 2)
  have hsub : ∀ y : ℝ, (y - 2) ^ 2 < (hplus - hminus) ^ 2 → y < 2 * hminus := by
    intro y hy
    by_contra hge
    have hy2 : (2 * hminus - 2) ^ 2 ≤ (y - 2) ^ 2 :=
      hdif _ _ (by linarith) (by linarith)
    linarith
  refine ⟨⟨?_, ?_⟩, hsub y2 ?_, hsub y3 ?_, hsub y4 ?_, hsub y5 ?_, hsub y6 ?_⟩
  ·
    by_contra hnc
    have hlt : y1 < 2 * hminus := not_le.mp hnc
    have key : (hplus - hminus) ^ 2 < (y1 - hminus - hplus) ^ 2 := by
      have un : (0 : ℝ) < -(y1 - 2 * hminus) := by linarith
      have vn : (0 : ℝ) < -(y1 - 2 * hplus) := by linarith
      have uv : (y1 - 2 * hminus) * (y1 - 2 * hplus) =
          (-(y1 - 2 * hminus)) * (-(y1 - 2 * hplus)) := by ring
      have e : (y1 - hminus - hplus) ^ 2 - (hplus - hminus) ^ 2 =
          (y1 - 2 * hminus) * (y1 - 2 * hplus) := by ring
      linarith [mul_pos un vn, uv]
    linarith
  ·
    by_contra hnc
    have hgt : 2 * hplus < y1 := not_le.mp hnc
    have key : (hplus - hminus) ^ 2 ≤ (y1 - hminus - hplus) ^ 2 := by
      have e : (y1 - hminus - hplus) ^ 2 - (hplus - hminus) ^ 2 =
          (y1 - 2 * hplus) * (y1 - 2 * hminus) := by ring
      have p : (0 : ℝ) ≤ (y1 - 2 * hplus) * (y1 - 2 * hminus) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  all_goals
    linarith

theorem ztg4w1_bumpA_nonneg (y1 y2 y3 y4 y5 y6 : ℝ)
    (hd : ¬ criticalEdgeY y1 ∨ criticalEdgeY y2 ∨ 2 * hminus ≤ y3 ∨
      2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6 ∨ ¬ criticalEdgeY y4) :
    (0 : ℝ) ≤ beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 := by
  rcases hd with d | d | d | d | d | d
  · have hb : beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 = 0 := by
      simp only [beta_bumpA_yP25, if_neg d]; ring
    linarith
  · have hb : beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 = 0 := by
      simp only [beta_bumpA_yP25,
        if_neg (fun h2 => absurd h2 (not_lt.mpr d.1))]; ring
    linarith
  · have hb : beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 = 0 := by
      simp only [beta_bumpA_yP25,
        if_neg (fun h3 => absurd h3 (not_lt.mpr d))]; ring
    linarith
  · have hb : beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 = 0 := by
      simp only [beta_bumpA_yP25,
        if_neg (fun h5 => absurd h5 (not_lt.mpr d))]; ring
    linarith
  · have hb : beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 = 0 := by
      simp only [beta_bumpA_yP25,
        if_neg (fun h6 => absurd h6 (not_lt.mpr d))]; ring
    linarith
  · have hb : beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 = 0 := by
      simp only [beta_bumpA_yP25, if_neg d]; ring
    linarith

theorem ztg4w1_gamma_pos (hG4 : bank_GLFVCVK4) (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2)
    (hany : 2 * hminus ≤ y3 ∨ 2 * hminus ≤ y4 ∨ 2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6) :
    0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  have hin := hG4 y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5'
    hb6 hb6'
  rcases hin with hg | hn | hr
  · exact hg
  · obtain ⟨-, h2, h3, h4, h5, h6⟩ := ztg4w1_quarter_norm2hh y1 y2 y3 y4 y5 y6 hn
    rcases hany with h | h | h | h
    · exact absurd h (not_le.mpr h3)
    · exact absurd h (not_le.mpr h4)
    · exact absurd h (not_le.mpr h5)
    · exact absurd h (not_le.mpr h6)
  · have heq : rad2YP25 y1 y2 y3 y4 y5 y6 = yOfX rad2X y1 y2 y3 y4 y5 y6 := rfl
    rw [heq] at hrad
    linarith

theorem ztg4w1_finish (y1 y2 y3 y4 y5 y6 : ℝ) (g : ℝ) (w : ℕ) (m : ℝ)
    (hgw : g / (w : ℝ) ≤ g / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ))
    (hbm : m * betaBumpLb ≤ beta_bumpA_yP25 y1 y2 y3 y4 y5 y6)
    (hcase : g / (w : ℝ) + m * betaBumpLb >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    g / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) + beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 := by
  rcases ineq_approxA_ztg4P25 g w (wtcount6Y y1 y2 y3 y4 y5 y6) m
      (aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6) (beta_bumpA_yP25 y1 y2 y3 y4 y5 y6)
      (yOfX rad2X y1 y2 y3 y4 y5 y6) hgw hbm hcase with hc | hr2
  · exact hc
  · have heq : rad2YP25 y1 y2 y3 y4 y5 y6 = yOfX rad2X y1 y2 y3 y4 y5 y6 := rfl
    rw [heq] at hrad
    linarith

theorem ztg4w1_wlog4 (P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop)
    (h23 : ∀ a b c d e g : ℝ, P a b c d e g → P a c b d g e)
    (h26 : ∀ a b c d e g : ℝ, P a b c d e g → P a g e d c b)
    (hmin : ∀ a b c d e g : ℝ, b ≤ c → b ≤ e → b ≤ g → P a b c d e g)
    (y1 y2 y3 y4 y5 y6 : ℝ) : P y1 y2 y3 y4 y5 y6 := by
  have h53 : ∀ a b c d e g : ℝ, P a b c d e g → P a e g d b c := fun a b c d e g h =>
    h26 a c b d g e (h23 a b c d e g h)
  rcases le_total y2 y3 with h32 | h23l
  · rcases le_total y2 y5 with h25 | h52
    · rcases le_total y2 y6 with h26l | h62
      ·
        exact hmin y1 y2 y3 y4 y5 y6 h32 h25 h26l
      ·
        exact h26 y1 y6 y5 y4 y3 y2
          (hmin y1 y6 y5 y4 y3 y2 (le_trans h62 h25) (le_trans h62 h32) h62)
    · rcases le_total y5 y6 with h56 | h65
      ·
        exact h53 y1 y5 y6 y4 y2 y3
          (hmin y1 y5 y6 y4 y2 y3 h56 h52 (le_trans h52 h32))
      ·
        exact h26 y1 y6 y5 y4 y3 y2
          (hmin y1 y6 y5 y4 y3 y2 h65
            (le_trans (le_trans h65 h52) h32) (le_trans h65 h52))
  · rcases le_total y5 y6 with h56 | h65
    · rcases le_total y3 y5 with h35 | h53r
      ·
        exact h23 y1 y3 y2 y4 y6 y5
          (hmin y1 y3 y2 y4 y6 y5 h23l (le_trans h35 h56) h35)
      ·
        exact h53 y1 y5 y6 y4 y2 y3
          (hmin y1 y5 y6 y4 y2 y3 h56 (le_trans h53r h23l) h53r)
    · rcases le_total y3 y6 with h36 | h63
      ·
        exact h23 y1 y3 y2 y4 y6 y5
          (hmin y1 y3 y2 y4 y6 y5 h23l h36 (le_trans h36 h65))
      ·
        exact h26 y1 y6 y5 y4 y3 y2
          (hmin y1 y6 y5 y4 y3 y2 h65 h63 (le_trans h63 h23l))

def ztg4w1_P (y1 y2 y3 y4 y5 y6 : ℝ) : Prop :=
  2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
    2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
    2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
    2 ≤ y6 → y6 ≤ Real.sqrt 8 →
    rad2YP25 y1 y2 y3 y4 y5 y6 < 2 →
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
        beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6

theorem gamma4fgcy_sym26 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 f = gamma4fgcyP25 y1 y6 y5 y4 y3 y2 f := by
  have hD1 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x6 x5 x4 x3 x2 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX; ring
  have hD2 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX; ring
  have hD3 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x6 x5 x4 x3 x2 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX4; ring
  have hD4 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x3 x2 x4 x6 x5 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX4; ring
  have hdy26 : ∀ a b c d e g : ℝ, dihY a b c d e g = dihY a g e d c b := by
    intro a b c d e g
    show dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
      dihXf (a * a) (g * g) (e * e) (d * d) (c * c) (b * b)
    unfold dihXf
    rw [hD1 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g),
      hD3 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)]
  have hdy23 : ∀ a b c d e g : ℝ, dihY a b c d e g = dihY a c b d g e := by
    intro a b c d e g
    show dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
      dihXf (a * a) (c * c) (b * b) (d * d) (g * g) (e * e)
    unfold dihXf
    rw [hD2 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g),
      hD4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)]
  have hvol : volY y1 y2 y3 y4 y5 y6 = volY y1 y6 y5 y4 y3 y2 := by
    unfold volY volXf
    rw [hD1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)]
  have hsol : solY y1 y6 y5 y4 y3 y2 + solY y1 y3 y2 y4 y6 y5 +
      solY y4 y3 y5 y1 y6 y2 + solY y4 y6 y2 y1 y3 y5 =
    solY y1 y2 y3 y4 y5 y6 + solY y1 y5 y6 y4 y2 y3 +
      solY y4 y5 y3 y1 y2 y6 + solY y4 y2 y6 y1 y5 y3 := by
    unfold solY
    rw [hdy26 y1 y6 y5 y4 y3 y2, hdy23 y6 y5 y1 y3 y2 y4, hdy23 y5 y1 y6 y2 y4 y3,
      hdy26 y1 y3 y2 y4 y6 y5, hdy23 y3 y2 y1 y6 y5 y4, hdy23 y2 y1 y3 y5 y4 y6,
      hdy23 y4 y3 y5 y1 y6 y2, hdy23 y3 y5 y4 y6 y2 y1, hdy23 y5 y4 y3 y2 y1 y6,
      hdy23 y4 y6 y2 y1 y3 y5, hdy23 y6 y2 y4 y3 y5 y1, hdy23 y2 y4 y6 y5 y1 y3]
    ring
  unfold gamma4fgcyP25 vol4fP25
  rw [hvol, hsol,
    hdy26 y1 y6 y5 y4 y3 y2,
    hdy23 y6 y5 y1 y3 y2 y4,
    hdy23 y4 y5 y3 y1 y2 y6,
    hdy23 y2 y1 y3 y5 y4 y6]
  ring

theorem ztg4w1_step1
    (hmain : ∀ (y1 y2 y3 y4 y5 y6 : ℝ),
      2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
      2 ≤ y2 → y2 ≤ Real.sqrt 8 → 2 ≤ y3 → y3 ≤ Real.sqrt 8 →
      2 ≤ y4 → y4 ≤ Real.sqrt 8 → 2 ≤ y5 → y5 ≤ Real.sqrt 8 →
      2 ≤ y6 → y6 ≤ Real.sqrt 8 →
      y2 ≤ y3 → y2 ≤ y5 → y2 ≤ y6 →
      rad2YP25 y1 y2 y3 y4 y5 y6 < 2 →
      gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
          beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6)
    (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
        beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 := by
  have hP23 : ∀ a b c d e g : ℝ, ztg4w1_P a b c d e g → ztg4w1_P a c b d g e := by
    intro a b c d e g h
    unfold ztg4w1_P at h ⊢
    intro ha ha' hc hc' hb hb' hd hd' hg hg' he he' hr
    rw [← gamma4fgcy_sym23P25 a b c d e g lmfun, ← wtcount6_y_sym23 a b c d e g,
      ← beta_bumpA_y_sym23 a b c d e g, ← dihY_sym23P25 a b c d e g]
    refine h ha ha' hb hb' hc hc' hd hd' he he' hg hg' ?_
    rw [rad2YP25_sym23P25 a c b d g e] at hr
    exact hr
  have hP26 : ∀ a b c d e g : ℝ, ztg4w1_P a b c d e g → ztg4w1_P a g e d c b := by
    intro a b c d e g h
    unfold ztg4w1_P at h ⊢
    intro ha ha' hg hg' he he' hd hd' hc hc' hb hb' hr
    rw [← gamma4fgcy_sym26 a b c d e g lmfun, ← wtcount6_y_sym26 a b c d e g,
      ← beta_bumpA_y_sym26 a b c d e g, ← dihY_sym26P25 a b c d e g]
    refine h ha ha' hb hb' hc hc' hd hd' he he' hg hg' ?_
    rw [rad2YP25_sym26P25 a g e d c b] at hr
    exact hr
  have hPmin : ∀ a b c d e g : ℝ, b ≤ c → b ≤ e → b ≤ g → ztg4w1_P a b c d e g := by
    intro a b c d e g h1 h2 h3
    unfold ztg4w1_P
    intro ha ha' hb hb' hc hc' hd hd' he he' hg hg' hr
    exact hmain a b c d e g ha ha' hb hb' hc hc' hd hd' he he' hg hg' h1 h2 h3 hr
  exact ztg4w1_wlog4 ztg4w1_P hP23 hP26 hPmin y1 y2 y3 y4 y5 y6
    hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' hrad

theorem ztg4w1_y2bound (hM : bank_MKFKQWU) (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8)
    (hmin3 : y2 ≤ y3) (hmin5 : y2 ≤ y5) (hmin6 : y2 ≤ y6)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) : y2 < 2 * hminus := by
  by_contra h2ge
  have h2lo : 2 * hminus ≤ y2 := not_lt.mp h2ge
  have h3lo : 2 * hminus ≤ y3 := le_trans h2lo hmin3
  have h5lo : 2 * hminus ≤ y5 := le_trans h2lo hmin5
  have h6lo : 2 * hminus ≤ y6 := le_trans h2lo hmin6
  have hin := hM y1 y2 y3 y4 y5 y6 hb1 hb1' h2lo hb2' h3lo hb3' hb4 hb4' h5lo hb5'
    h6lo hb6'
  have heq : rad2YP25 y1 y2 y3 y4 y5 y6 = yOfX rad2X y1 y2 y3 y4 y5 y6 := rfl
  rw [heq] at hrad
  linarith

theorem ztg4w1_ind_le (y : ℝ) : (if criticalEdgeY y then (1 : ℕ) else 0) ≤ 1 := by
  by_cases hc : criticalEdgeY y <;> simp [hc]

theorem ztg4w1_main (hM : bank_MKFKQWU) (hG4 : bank_GLFVCVK4)
    (hZ1111 : bank_ZTGIJCF4_1_1_1_1) (hZ1110 : bank_ZTGIJCF4_1_1_1_0)
    (hZ1101 : bank_ZTGIJCF4_1_1_0_1) (hZ1100 : bank_ZTGIJCF4_1_1_0_0)
    (hZ1011 : bank_ZTGIJCF4_1_0_1_1) (hZ1010 : bank_ZTGIJCF4_1_0_1_0)
    (hZ1001 : bank_ZTGIJCF4_1_0_0_1) (hZ1000 : bank_ZTGIJCF4_1_0_0_0)
    (hZ0111 : bank_ZTGIJCF4_0_1_1_1) (hZ0110 : bank_ZTGIJCF4_0_1_1_0)
    (hZ0101 : bank_ZTGIJCF4_0_1_0_1) (hZ0100 : bank_ZTGIJCF4_0_1_0_0)
    (hZ0011 : bank_ZTGIJCF4_0_0_1_1) (hZ0010 : bank_ZTGIJCF4_0_0_1_0)
    (hZ0001 : bank_ZTGIJCF4_0_0_0_1) (hZ0000 : bank_ZTGIJCF4_0_0_0_0)
    (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8) (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8) (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8)
    (hmin3 : y2 ≤ y3) (hmin5 : y2 ≤ y5) (hmin6 : y2 ≤ y6)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
        beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 := by
  have h2 : y2 < 2 * hminus := ztg4w1_y2bound hM y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 hb2'
    hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' hmin3 hmin5 hmin6 hrad
  have hc1 : criticalEdgeY y1 := ⟨hb1, hb1'⟩
  have hn2 : ¬ criticalEdgeY y2 := fun d => absurd h2 (not_lt.mpr d.1)
  have htp : (0 : ℕ) < wtcount6Y y1 y2 y3 y4 y5 y6 := by
    unfold wtcount6Y wtcount3Y
    rw [if_pos hc1]
    omega
  have hgamma : 2 * hminus ≤ y3 ∨ 2 * hminus ≤ y4 ∨ 2 * hminus ≤ y5 ∨
      2 * hminus ≤ y6 → 0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun :=
    ztg4w1_gamma_pos hG4 y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4'
      hb5 hb5' hb6 hb6' hrad

  have run : ∀ (w : ℕ) (m : ℝ)
      (hge : 2 * hminus ≤ y3 ∨ 2 * hminus ≤ y4 ∨ 2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6)
      (hbm : m * betaBumpLb ≤ beta_bumpA_yP25 y1 y2 y3 y4 y5 y6)
      (hwtle : wtcount6Y y1 y2 y3 y4 y5 y6 ≤ w)
      (hin : gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (w : ℝ) + m * betaBumpLb >
          aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨
        yOfX rad2X y1 y2 y3 y4 y5 y6 > 2),
      gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
          beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 :=
    fun w m hge hbm hwtle hin =>
      ztg4w1_finish y1 y2 y3 y4 y5 y6 (gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun) w m
        (gamma_wtP25 (gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun) w
          (wtcount6Y y1 y2 y3 y4 y5 y6) (le_of_lt (hgamma hge)) hwtle htp)
        hbm hin hrad
  -- Unified leaf runner for all 16 `(i3, i4, i5, i6) ∈ {0, 1}^4` branches of `ZTGIJCF4`.
  have leaf : ∀ (i3 i4 i5 i6 : ℕ), i3 ≤ 1 → i4 ≤ 1 → i5 ≤ 1 → i6 ≤ 1 →
      bank_ZTGIJCF4tmpl i3 i4 i5 i6 →
      (if i3 = 0 then y3 < 2 * hminus else 2 * hminus ≤ y3) →
      (if i4 = 0 then y4 < 2 * hminus else 2 * hminus ≤ y4) →
      (if i5 = 0 then y5 < 2 * hminus else 2 * hminus ≤ y5) →
      (if i6 = 0 then y6 < 2 * hminus else 2 * hminus ≤ y6) →
      gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
          beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 := by
    intro i3 i4 i5 i6 hi3 hi4 hi5 hi6 hZ c3 c4 c5 c6
    have bnd : ∀ (k : ℕ) (y : ℝ), k ≤ 1 → 2 ≤ y → y ≤ Real.sqrt 8 →
        (if k = 0 then y < 2 * hminus else 2 * hminus ≤ y) →
        bank_ZTGIJCF4lo k ≤ y ∧ y ≤ bank_ZTGIJCF4hi k ∧
          (if criticalEdgeY y then (1 : ℕ) else 0) ≤ k := by
      intro k y hk hlo hhi hc
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · simp only [↓reduceIte, bank_ZTGIJCF4lo, bank_ZTGIJCF4hi] at hc ⊢
        have hnc : ¬ criticalEdgeY y := fun d => absurd hc (not_lt.mpr d.1)
        exact ⟨hlo, le_of_lt hc, by simp [hnc]⟩
      · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, bank_ZTGIJCF4lo, bank_ZTGIJCF4hi] at hc ⊢
        exact ⟨hc, hhi, ztg4w1_ind_le y⟩
    obtain ⟨h3lo, h3hi, hw3⟩ := bnd i3 y3 hi3 hb3 hb3' c3
    obtain ⟨h4lo, h4hi, hw4⟩ := bnd i4 y4 hi4 hb4 hb4' c4
    obtain ⟨h5lo, h5hi, hw5⟩ := bnd i5 y5 hi5 hb5 hb5' c5
    obtain ⟨h6lo, h6hi, hw6⟩ := bnd i6 y6 hi6 hb6 hb6' c6
    have hin := hZ y1 y2 y3 y4 y5 y6 hc1.1 hc1.2 hb2 (le_of_lt h2)
      h3lo h3hi h4lo h4hi h5lo h5hi h6lo h6hi
    have hmid : ∀ k : ℕ, k ≤ 1 → bankGenMid k = (k : ℝ) := fun k hk => by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> norm_num [bankGenMid]
    have hw_eq : (1 + bankGenMid i3 + bankGenMid i4 + bankGenMid i5 + bankGenMid i6 : ℝ) =
        ((1 + i3 + i4 + i5 + i6 : ℕ) : ℝ) := by
      rw [hmid i3 hi3, hmid i4 hi4, hmid i5 hi5, hmid i6 hi6]; push_cast; ring
    have hwtle : wtcount6Y y1 y2 y3 y4 y5 y6 ≤ 1 + i3 + i4 + i5 + i6 := by
      unfold wtcount6Y wtcount3Y; rw [if_pos hc1, if_neg hn2]; omega
    rw [hw_eq] at hin
    by_cases h0000 : i3 = 0 ∧ i4 = 0 ∧ i5 = 0 ∧ i6 = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0000
      have hm0 : (if ((1 + 0 + 0 + 0 + 0 : ℕ) : ℝ) = 2 ∧ (0 : ℕ) = 1 then (1 : ℝ) else 0) = 0 := by norm_num
      rw [hm0] at hin
      have ht1 : wtcount6Y y1 y2 y3 y4 y5 y6 = 1 := by omega
      have hn4 : ¬ criticalEdgeY y4 := fun d => absurd c4 (not_lt.mpr d.1)
      refine ztg4w1_finish y1 y2 y3 y4 y5 y6 (gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun) 1 0
        (by rw [ht1]) ?_ hin hrad
      linarith [ztg4w1_bumpA_nonneg y1 y2 y3 y4 y5 y6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hn4)))))]
    · have hge : 2 * hminus ≤ y3 ∨ 2 * hminus ≤ y4 ∨ 2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6 := by
        by_cases h3' : i3 = 1
        · left; subst h3'; simpa using c3
        · by_cases h4' : i4 = 1
          · right; left; subst h4'; simpa using c4
          · by_cases h5' : i5 = 1
            · right; right; left; subst h5'; simpa using c5
            · have h6' : i6 = 1 := by omega
              right; right; right; subst h6'; simpa using c6
      by_cases h0100 : i3 = 0 ∧ i4 = 1 ∧ i5 = 0 ∧ i6 = 0
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h0100
        have hm1 : (if ((1 + 0 + 1 + 0 + 0 : ℕ) : ℝ) = 2 ∧ (1 : ℕ) = 1 then (1 : ℝ) else 0) = 1 := by norm_num
        rw [hm1] at hin
        exact run 2 1 hge (by linarith [betaBumpLb_le_beta_bumpA_yP25 y1 y2 y3 y4 y5 y6]) hwtle hin
      · have hm0 : (if ((1 + i3 + i4 + i5 + i6 : ℕ) : ℝ) = 2 ∧ i4 = 1 then (1 : ℝ) else 0) = 0 := by
          rw [if_neg]; rintro ⟨h2', rfl⟩
          have : 1 + i3 + 1 + i5 + i6 = 2 := by exact_mod_cast h2'
          exact h0100 ⟨by omega, rfl, by omega, by omega⟩
        rw [hm0] at hin
        have hbm : (0 : ℝ) * betaBumpLb ≤ beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 := by
          have hdisj : ¬ criticalEdgeY y1 ∨ criticalEdgeY y2 ∨ 2 * hminus ≤ y3 ∨
              2 * hminus ≤ y5 ∨ 2 * hminus ≤ y6 ∨ ¬ criticalEdgeY y4 := by
            by_cases h3' : i3 = 1
            · right; right; left; subst h3'; simpa using c3
            · by_cases h5' : i5 = 1
              · right; right; right; left; subst h5'; simpa using c5
              · by_cases h6' : i6 = 1
                · right; right; right; right; left; subst h6'; simpa using c6
                · have h40 : i4 = 0 := by omega
                  subst h40; right; right; right; right; right
                  exact fun d => absurd c4 (not_lt.mpr d.1)
          linarith [ztg4w1_bumpA_nonneg y1 y2 y3 y4 y5 y6 hdisj]
        exact run (1 + i3 + i4 + i5 + i6) 0 hge hbm hwtle hin
  by_cases h3 : y3 < 2 * hminus <;> by_cases h4 : y4 < 2 * hminus <;>
    by_cases h5 : y5 < 2 * hminus <;> by_cases h6 : y6 < 2 * hminus
  · exact leaf 0 0 0 0 (by omega) (by omega) (by omega) (by omega) hZ0000 h3 h4 h5 h6
  · exact leaf 0 0 0 1 (by omega) (by omega) (by omega) (by omega) hZ0001 h3 h4 h5 (not_lt.mp h6)
  · exact leaf 0 0 1 0 (by omega) (by omega) (by omega) (by omega) hZ0010 h3 h4 (not_lt.mp h5) h6
  · exact leaf 0 0 1 1 (by omega) (by omega) (by omega) (by omega) hZ0011 h3 h4 (not_lt.mp h5) (not_lt.mp h6)
  · exact leaf 0 1 0 0 (by omega) (by omega) (by omega) (by omega) hZ0100 h3 (not_lt.mp h4) h5 h6
  · exact leaf 0 1 0 1 (by omega) (by omega) (by omega) (by omega) hZ0101 h3 (not_lt.mp h4) h5 (not_lt.mp h6)
  · exact leaf 0 1 1 0 (by omega) (by omega) (by omega) (by omega) hZ0110 h3 (not_lt.mp h4) (not_lt.mp h5) h6
  · exact leaf 0 1 1 1 (by omega) (by omega) (by omega) (by omega) hZ0111 h3 (not_lt.mp h4) (not_lt.mp h5) (not_lt.mp h6)
  · exact leaf 1 0 0 0 (by omega) (by omega) (by omega) (by omega) hZ1000 (not_lt.mp h3) h4 h5 h6
  · exact leaf 1 0 0 1 (by omega) (by omega) (by omega) (by omega) hZ1001 (not_lt.mp h3) h4 h5 (not_lt.mp h6)
  · exact leaf 1 0 1 0 (by omega) (by omega) (by omega) (by omega) hZ1010 (not_lt.mp h3) h4 (not_lt.mp h5) h6
  · exact leaf 1 0 1 1 (by omega) (by omega) (by omega) (by omega) hZ1011 (not_lt.mp h3) h4 (not_lt.mp h5) (not_lt.mp h6)
  · exact leaf 1 1 0 0 (by omega) (by omega) (by omega) (by omega) hZ1100 (not_lt.mp h3) (not_lt.mp h4) h5 h6
  · exact leaf 1 1 0 1 (by omega) (by omega) (by omega) (by omega) hZ1101 (not_lt.mp h3) (not_lt.mp h4) h5 (not_lt.mp h6)
  · exact leaf 1 1 1 0 (by omega) (by omega) (by omega) (by omega) hZ1110 (not_lt.mp h3) (not_lt.mp h4) (not_lt.mp h5) h6
  · exact leaf 1 1 1 1 (by omega) (by omega) (by omega) (by omega) hZ1111 (not_lt.mp h3) (not_lt.mp h4) (not_lt.mp h5) (not_lt.mp h6)

theorem ztg4_ALT (hnl : pack_nonlinear_non_ox3q1h) (y1 y2 y3 y4 y5 y6 : ℝ)
    (hb1 : 2 * hminus ≤ y1) (hb1' : y1 ≤ 2 * hplus)
    (hb2 : 2 ≤ y2) (hb2' : y2 ≤ Real.sqrt 8)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ Real.sqrt 8)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ Real.sqrt 8)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ Real.sqrt 8)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
        beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 >
      aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 := by

  have hM := proj_bank_MKFKQWU hnl
  have hG4 := proj_bank_GLFVCVK4 hnl
  have hZ1111 := proj_bank_ZTGIJCF4_1_1_1_1 hnl
  have hZ1110 := proj_bank_ZTGIJCF4_1_1_1_0 hnl
  have hZ1101 := proj_bank_ZTGIJCF4_1_1_0_1 hnl
  have hZ1100 := proj_bank_ZTGIJCF4_1_1_0_0 hnl
  have hZ1011 := proj_bank_ZTGIJCF4_1_0_1_1 hnl
  have hZ1010 := proj_bank_ZTGIJCF4_1_0_1_0 hnl
  have hZ1001 := proj_bank_ZTGIJCF4_1_0_0_1 hnl
  have hZ1000 := proj_bank_ZTGIJCF4_1_0_0_0 hnl
  have hZ0111 := proj_bank_ZTGIJCF4_0_1_1_1 hnl
  have hZ0110 := proj_bank_ZTGIJCF4_0_1_1_0 hnl
  have hZ0101 := proj_bank_ZTGIJCF4_0_1_0_1 hnl
  have hZ0100 := proj_bank_ZTGIJCF4_0_1_0_0 hnl
  have hZ0011 := proj_bank_ZTGIJCF4_0_0_1_1 hnl
  have hZ0010 := proj_bank_ZTGIJCF4_0_0_1_0 hnl
  have hZ0001 := proj_bank_ZTGIJCF4_0_0_0_1 hnl
  have hZ0000 := proj_bank_ZTGIJCF4_0_0_0_0 hnl
  exact ztg4w1_step1 (ztg4w1_main hM hG4 hZ1111 hZ1110 hZ1101 hZ1100 hZ1011 hZ1010
      hZ1001 hZ1000 hZ0111 hZ0110 hZ0101 hZ0100 hZ0011 hZ0010 hZ0001 hZ0000)
    y1 y2 y3 y4 y5 y6 hb1 hb1' hb2 hb2' hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6' hrad

theorem real_model_ztg4 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      a_spine5 + b_spine5 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  intro i h4

  have hgg := GG_MCELL_GENERAL V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey h4 hr
  have haz := c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc
    hcey hr h4
  obtain ⟨hb01, hb01', hb02, hlt02, hb03, hlt03, hb04, hlt04, hb06, hlt06, hb05,
    hlt05, hrad13, -⟩ := MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1
    hper hnc hcey hr h4
  rw [hgg, haz]

  have le8 : ∀ q : ℝ, q < 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := by
    intro q hq; rw [mi_sqrt8_eq]; linarith
  have hz := ztg4_ALT hnl (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
    (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
    hb01 hb01' hb02 (le8 _ hlt02) hb03 (le8 _ hlt03) hb04 (le8 _ hlt04)
    hb05 (le8 _ hlt05) hb06 (le8 _ hlt06) hrad13

  rw [show a_spine5 = aSpine5 from rfl, show b_spine5 = bSpine5 from rfl]
  exact le_of_lt hz

theorem p25w8_gamma10_gamma11 (hnl : pack_nonlinear_non_ox3q1h)
    (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1lo : 2 * hminus ≤ y1) (h1hi : y1 ≤ 2 * hplus)
    (h2lo : 2 ≤ y2) (h2hi : y2 < 2 * hminus)
    (h3lo : 2 ≤ y3) (h3hi : y3 < 2 * hminus)
    (h4lo : 2 * hminus ≤ y4) (h4hi : y4 ≤ Real.sqrt 8)
    (h5lo : 2 ≤ y5) (h5hi : y5 < 2 * hminus)
    (h6lo : 2 ≤ y6) (h6hi : y6 < 2 * hminus)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    0.0057 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun /
        (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) +
      beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 +
      gamma3f y1 y2 y6 (Real.sqrt 2) lmfun := by
  have h8 : ∀ y : ℝ, 2 ≤ y → y < 2 * hminus → y ≤ Real.sqrt 8 :=
    fun _ _ hy' => le_trans (le_of_lt hy') mi_two_hminus_le_sqrt8
  have hFW := proj_bank_FWGKMBZ hnl y1 y2 y3 y4 y5 y6 h1lo h1hi h2lo
    (h8 y2 h2lo h2hi) h3lo (h8 y3 h3lo h3hi) (le_trans mi_two_le_two_hminus h4lo) h4hi
    h5lo (h8 y5 h5lo h5hi) h6lo (h8 y6 h6lo h6hi)
  have hdelta : 0 < deltaY y1 y2 y3 y4 y5 y6 := hFW
  have h2le : (2 : ℝ) ≤ y1 := le_trans mi_two_le_two_hminus h1lo
  have h2hm4 : 2 * hminus < 4 := by linarith [mi_hminus_prop.2.1]
  have h1lt4 : y1 < 4 := by
    have hhp4 : 2 * hplus < 4 := by norm_num [hplus]
    linarith
  have h2lt4 : y2 < 4 := by linarith
  have h6lt4 : y6 < 4 := by linarith
  have heta2 := p25w8_rad2_eta2 y1 y2 y3 y4 y5 y6 h2le h2lo h6lo
    h1lt4 h2lt4 h6lt4 hrad hdelta
  have heta_lt : eta_y y1 y2 y6 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt heta2
  have h2'22 : y2 ≤ 2 * Real.sqrt 2 :=
    le_trans (le_of_lt h2hi) mi_two_hminus_le_two_sqrt2
  have h6'22 : y6 ≤ 2 * Real.sqrt 2 :=
    le_trans (le_of_lt h6hi) mi_two_hminus_le_two_sqrt2
  have hg3 : 0 ≤ gamma3f y1 y2 y6 (Real.sqrt 2) lmfun :=
    cell3_from_ineq_thm (proj_cell3_bank hnl) y1 y2 y6 h2le h2lo h6lo
      (le_trans h1hi mi_two_hplus_le_two_sqrt2) h2'22 h6'22 heta_lt
  have hGL := proj_bank_GLFVCVK4 hnl y1 y2 y3 y4 y5 y6 h1lo h1hi h2lo
    (h8 y2 h2lo h2hi) h3lo (h8 y3 h3lo h3hi) (le_trans mi_two_le_two_hminus h4lo) h4hi
    h5lo (h8 y5 h5lo h5hi) h6lo (h8 y6 h6lo h6hi)
  have hgpos : 0 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
    rcases hGL with hg | hn | hr
    · exact hg
    · obtain ⟨-, h2c, h3c, h4c, h5c, h6c⟩ := ztg4w1_quarter_norm2hh y1 y2 y3 y4 y5 y6 hn
      linarith
    · have hradY : yOfX rad2X y1 y2 y3 y4 y5 y6 < 2 := hrad
      linarith
  have hSub : 0.0057 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb +
      gamma3f y1 y2 y6 (Real.sqrt 2) lmfun := by
    by_cases he134 : eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2
    · have hQb := proj_bank_QITNPEA5400790175b hnl y1 y2 y3 y4 y5 y6 h1lo h1hi
        h2lo (le_of_lt h2hi) h3lo (le_of_lt h3hi) h4lo h4hi h5lo (le_of_lt h5hi)
        h6lo (le_of_lt h6hi)
      rcases hQb with hq | hr | he
      · linarith
      · have hradY : yOfX rad2X y1 y2 y3 y4 y5 y6 < 2 := hrad
        linarith
      · linarith
    · have hQa := proj_bank_QITNPEA5400790175a hnl y1 y2 y3 y4 y5 y6 h1lo h1hi
        h2lo (le_of_lt h2hi) h3lo (le_of_lt h3hi) h4lo h4hi h5lo (le_of_lt h5hi)
        h6lo (le_of_lt h6hi)
      rcases hQa with hq | hr | he
      · linarith
      · have hradY : yOfX rad2X y1 y2 y3 y4 y5 y6 < 2 := hrad
        linarith
      · exact absurd he he134
  have hbm := betaBumpLb_le_beta_bumpA_yP25 y1 y2 y3 y4 y5 y6
  have hc1 : criticalEdgeY y1 := ⟨h1lo, h1hi⟩
  have hn2 : ¬ criticalEdgeY y2 := fun hc => absurd h2hi (not_lt.mpr hc.1)
  have hn3 : ¬ criticalEdgeY y3 := fun hc => absurd h3hi (not_lt.mpr hc.1)
  have hn5 : ¬ criticalEdgeY y5 := fun hc => absurd h5hi (not_lt.mpr hc.1)
  have hn6 : ¬ criticalEdgeY y6 := fun hc => absurd h6hi (not_lt.mpr hc.1)
  by_cases hc4 : criticalEdgeY y4
  · have hwt : wtcount6Y y1 y2 y3 y4 y5 y6 = 2 := by
      unfold wtcount6Y wtcount3Y
      rw [if_pos hc1, if_neg hn2, if_neg hn3, if_pos hc4, if_neg hn5, if_neg hn6]
    rw [hwt]
    norm_num
    linarith
  · have hwt : wtcount6Y y1 y2 y3 y4 y5 y6 = 1 := by
      unfold wtcount6Y wtcount3Y
      rw [if_pos hc1, if_neg hn2, if_neg hn3, if_neg hc4, if_neg hn5, if_neg hn6]
    rw [hwt]
    norm_num
    linarith

set_option maxHeartbeats 8000000 in

theorem real_model_gamma10 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f i ∧
            ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
                dist u0 (f (i + 1)) < 2 * hminus ∧
                dist u1 (f (i + 1)) < 2 * hminus ∧
                dist (f i) (f (i + 1)) < 2 * hminus)) ∧
          ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
            dist u0 (f (i + 1)) < 2 * hminus ∧
            dist u1 (f (i + 1)) < 2 * hminus) ∧
          ¬ cc_4 V u0 u1 f (i + 1)) →
      0.0057 ≤ gg_mcell V f u0 u1 i +
        gammaX V (ccCell V [u0, u1, f (i + 1)]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f (i + 1)]) := by
  intro i h
  obtain ⟨⟨h4, hnot⟩, ⟨⟨hd02, hd12⟩, hd03, hd13⟩, hno4'⟩ := h
  have hgg := GG_MCELL_GENERAL V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey h4 hr
  have hcw := critical_weight1a V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1
    hper hnc hcey hr hno4' ⟨hd03, hd13⟩
  have hgX := mcell3_gammaX_gamma3f V u0 u1 w0 n f (i + 1) hnl hp hs hr hnc hcey
    hsize hn hno4'
  obtain ⟨hb01, hb01', hb02, hlt02, hb03, hlt03, hb04, hlt04, hb06, hlt06, hb05,
    hlt05, hrad, hdelta⟩ := MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize
    h0 h1 hper hnc hcey hr h4
  have h4lo : 2 * hminus ≤ dist (f i) (f (i + 1)) := by
    by_contra hcon
    exact hnot ⟨hd02, hd12, hd03, hd13, not_le.mp hcon⟩
  have h4hi : dist (f i) (f (i + 1)) ≤ Real.sqrt 8 := by
    rw [mi_sqrt8_eq]
    exact le_of_lt hlt04
  rw [hgg, hcw, hgX, mul_one]
  rw [gamma4fgcy_sym23P25, wtcount6_y_sym23, beta_bumpA_y_sym23]
  have hradP : rad2YP25 (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
      (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1))) < 2 := by
    rw [← rad2YP25_sym23P25]
    exact hrad
  exact p25w8_gamma10_gamma11 hnl (dist u0 u1) (dist u0 (f (i + 1)))
    (dist u0 (f i)) (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1)))
    hb01 hb01' hb03 hd03 hb02 hd02 h4lo h4hi hb06 hd12 hb05 hd13 hradP

set_option maxHeartbeats 8000000 in

theorem real_model_gamma11 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f (i + 1) ∧
            ¬ (dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
                dist u0 (f (i + 1 + 1)) < 2 * hminus ∧
                dist u1 (f (i + 1 + 1)) < 2 * hminus ∧
                dist (f (i + 1)) (f (i + 1 + 1)) < 2 * hminus)) ∧
          ((dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
            dist u0 (f (i + 1 + 1)) < 2 * hminus ∧
            dist u1 (f (i + 1 + 1)) < 2 * hminus) ∧
          ¬ cc_4 V u0 u1 f i) →
      0.0057 ≤ gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
          criticalWeight V (ccCell V [u1, u0, f (i + 1)]) +
        gg_mcell V f u0 u1 (i + 1) := by
  intro i h
  obtain ⟨⟨h4, hnot⟩, ⟨⟨hd03, hd13⟩, hd04, hd14⟩, hno4⟩ := h
  have hcw := critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 ⟨hd03, hd13⟩
  have hgX := mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize
    hn hno4
  have hgg := GG_MCELL_GENERAL V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1
    hper hnc hcey h4 hr
  obtain ⟨hb01, hb01', hb02, hlt02, hb03, hlt03, hb04, hlt04, hb06, hlt06, hb05,
    hlt05, hrad, hdelta⟩ := MCELL4_DOMAIN V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize
    h0 h1 hper hnc hcey hr h4
  have h4lo : 2 * hminus ≤ dist (f (i + 1)) (f (i + 1 + 1)) := by
    by_contra hcon
    exact hnot ⟨hd03, hd13, hd04, hd14, not_le.mp hcon⟩
  have h4hi : dist (f (i + 1)) (f (i + 1 + 1)) ≤ Real.sqrt 8 := by
    rw [mi_sqrt8_eq]
    exact le_of_lt hlt04
  rw [hcw, hgX, hgg, mul_one]
  have hA := p25w8_gamma10_gamma11 hnl (dist u0 u1) (dist u0 (f (i + 1)))
    (dist u0 (f (i + 1 + 1))) (dist (f (i + 1)) (f (i + 1 + 1)))
    (dist u1 (f (i + 1 + 1))) (dist u1 (f (i + 1)))
    hb01 hb01' hb02 hd03 hb03 hd04 h4lo h4hi hb05 hd14 hb06 hd13 hrad
  have hA' : 0.0057 ≤ gamma4fgcyP25 (dist u0 u1) (dist u0 (f (i + 1)))
      (dist u0 (f (i + 1 + 1))) (dist (f (i + 1)) (f (i + 1 + 1)))
      (dist u1 (f (i + 1 + 1))) (dist u1 (f (i + 1))) lmfun /
        (wtcount6Y (dist u0 u1) (dist u0 (f (i + 1)))
          (dist u0 (f (i + 1 + 1))) (dist (f (i + 1)) (f (i + 1 + 1)))
          (dist u1 (f (i + 1 + 1))) (dist u1 (f (i + 1))) : ℝ) +
      beta_bumpA_yP25 (dist u0 u1) (dist u0 (f (i + 1)))
        (dist u0 (f (i + 1 + 1))) (dist (f (i + 1)) (f (i + 1 + 1)))
        (dist u1 (f (i + 1 + 1))) (dist u1 (f (i + 1))) +
      gamma3f (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1)))
        (Real.sqrt 2) lmfun := hA
  linarith

theorem leaf_CIHTIUM (V : Set V3) (u0 u1 u2 : V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hp : Packing V) (hs : saturated V) (hl' : leaf V [u0, u1, u2])
    (hcey : criticalEdgeY (dist u0 u1)) (hd1 : 2 * hminus ≤ dist u0 u2)
    (hd2 : 2 * hminus ≤ dist u1 u2) : False := by
  obtain ⟨-, -, -, -, -, hciht, -⟩ := hnl.1
  have hdom := LEAF_DOMAIN V [u0, u1, u2] hs hp hl'
  simp [elV] at hdom
  obtain ⟨-, hd12lo, hd02lo, hd01lo, hd12hi, hd02hi, hd01hi, heta⟩ := hdom
  have h01lo : 2 * hminus ≤ dist u0 u1 := hcey.1
  have h01hi : dist u0 u1 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; linarith
  have h02hi : dist u0 u2 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; linarith
  have h12hi : dist u1 u2 ≤ Real.sqrt 8 := by rw [mi_sqrt8_eq]; linarith
  have hgt : eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) ^ 2 > 2 :=
    hciht 1 1 1 (dist u0 u1) (dist u0 u2) (dist u1 u2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h01lo h01hi hd1 h02hi hd2 h12hi
  have hnn : 0 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) := by
    unfold eta_y etaY etaX
    exact Real.sqrt_nonneg _
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    Real.sqrt_nonneg (2 : ℝ)]

private theorem p25w5_wtcount6Y_sym26 (y1 y2 y3 y4 y5 y6 : ℝ) :
    wtcount6Y y1 y2 y3 y4 y5 y6 = wtcount6Y y1 y6 y5 y4 y3 y2 := by
  unfold wtcount6Y wtcount3Y
  omega

private theorem p25w5_wtcount6Y_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    wtcount6Y y1 y2 y3 y4 y5 y6 = wtcount6Y y1 y3 y2 y4 y6 y5 := by
  unfold wtcount6Y wtcount3Y
  omega

private theorem p25w5_QITNPEA_9063653052 (y1 y2 y3 y4 y5 y6 : ℝ)
    (hnl : pack_nonlinear_non_ox3q1h)
    (h1lo : 2 * hminus ≤ y1) (h1hi : y1 ≤ 2 * hplus)
    (h2lo : 2 ≤ y2) (h2hi : y2 < 2 * hminus)
    (h3lo : 2 * hminus ≤ y3) (h3hi : y3 ≤ Real.sqrt 8)
    (h4lo : 2 ≤ y4) (h4hi : y4 ≤ Real.sqrt 8)
    (h5lo : 2 ≤ y5) (h5hi : y5 < 2 * hminus)
    (h6lo : 2 ≤ y6) (h6hi : y6 < 2 * hminus)
    (hrad : yOfX rad2X y1 y2 y3 y4 y5 y6 < 2) :
    0.0057 < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun /
      (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) := by
  classical
  have hc1 : criticalEdgeY y1 := ⟨h1lo, h1hi⟩
  have hn2 : ¬ criticalEdgeY y2 := fun hc => absurd h2hi (not_lt.mpr hc.1)
  have hn5 : ¬ criticalEdgeY y5 := fun hc => absurd h5hi (not_lt.mpr hc.1)
  have hn6 : ¬ criticalEdgeY y6 := fun hc => absurd h6hi (not_lt.mpr hc.1)
  have hwtR : (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ)
      = 1 + (if criticalEdgeY y3 then (1 : ℝ) else 0) +
        (if criticalEdgeY y4 then (1 : ℝ) else 0) := by
    unfold wtcount6Y wtcount3Y
    rw [if_pos hc1, if_neg hn2, if_neg hn5, if_neg hn6]
    push_cast
    ring
  have hradE : yOfX rad2X y1 y2 y3 y4 y5 y6
      = rad2YP25 y1 y2 y3 y4 y5 y6 := rfl
  have hnoRad : ∀ h : yOfX rad2X y1 y2 y3 y4 y5 y6 > 2, False := by
    intro h; rw [hradE] at h; exact absurd h (not_lt.mpr (le_of_lt hrad))
  by_cases hc3 : criticalEdgeY y3
  · by_cases hc4 : criticalEdgeY y4
    · have hb := proj_bank_QITNPEA1_1_1 hnl y1 y2 y3 y4 y5 y6 h1lo h1hi h2lo
        (le_of_lt h2hi) hc3.1 hc3.2 hc4.1 hc4.2 h5lo (le_of_lt h5hi) h6lo (le_of_lt h6hi)
      rcases hb with hgt | hbad
      · have hden : (1 + bankGenMid 1 + bankGenMid 1 : ℝ)
            = (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) := by
          rw [hwtR]; norm_num [bankGenMid, hc3, hc4]
        rw [hden] at hgt; exact hgt
      · exfalso; exact hnoRad hbad
    · by_cases h4s : y4 < 2 * hminus
      · have hb := proj_bank_QITNPEA1_1_0 hnl y1 y2 y3 y4 y5 y6 h1lo h1hi h2lo
          (le_of_lt h2hi) hc3.1 hc3.2 h4lo (le_of_lt h4s) h5lo (le_of_lt h5hi) h6lo
          (le_of_lt h6hi)
        rcases hb with hgt | hbad
        · have hden : (1 + bankGenMid 1 + bankGenMid 0 : ℝ)
              = (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) := by
            rw [hwtR]; simp [bankGenMid, hc3, hc4]
          rw [hden] at hgt; exact hgt
        · exfalso; exact hnoRad hbad
      · have h4big : 2 * hplus < y4 := by
          by_contra hle
          exact hc4 ⟨le_of_not_gt h4s, le_of_not_gt hle⟩
        have hb := proj_bank_QITNPEA1_1_2 hnl y1 y2 y3 y4 y5 y6 h1lo h1hi h2lo
          (le_of_lt h2hi) hc3.1 hc3.2 (le_of_lt h4big) h4hi h5lo (le_of_lt h5hi) h6lo
          (le_of_lt h6hi)
        rcases hb with hgt | hbad
        · have hden : (1 + bankGenMid 1 + bankGenMid 2 : ℝ)
              = (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) := by
            rw [hwtR]; simp [bankGenMid, hc3, hc4]
          rw [hden] at hgt; exact hgt
        · exfalso; exact hnoRad hbad
  · have h3big : 2 * hplus < y3 := by
      by_contra hle
      exact hc3 ⟨h3lo, le_of_not_gt hle⟩
    by_cases hc4 : criticalEdgeY y4
    · have hb := proj_bank_QITNPEA1_2_1 hnl y1 y2 y3 y4 y5 y6 h1lo h1hi h2lo
        (le_of_lt h2hi) (le_of_lt h3big) h3hi hc4.1 hc4.2 h5lo (le_of_lt h5hi) h6lo
        (le_of_lt h6hi)
      rcases hb with hgt | hbad
      · have hden : (1 + bankGenMid 2 + bankGenMid 1 : ℝ)
            = (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) := by
          rw [hwtR]; norm_num [bankGenMid, hc3, hc4]
        rw [hden] at hgt; exact hgt
      · exfalso; exact hnoRad hbad
    · by_cases h4s : y4 < 2 * hminus
      · have hb := proj_bank_QITNPEA1_2_0 hnl y1 y2 y3 y4 y5 y6 h1lo h1hi h2lo
          (le_of_lt h2hi) (le_of_lt h3big) h3hi h4lo (le_of_lt h4s) h5lo (le_of_lt h5hi)
          h6lo (le_of_lt h6hi)
        rcases hb with hgt | hbad
        · have hden : (1 + bankGenMid 2 + bankGenMid 0 : ℝ)
              = (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) := by
            rw [hwtR]; simp [bankGenMid, hc3, hc4]
          rw [hden] at hgt; exact hgt
        · exfalso; exact hnoRad hbad
      · have h4big : 2 * hplus < y4 := by
          by_contra hle
          exact hc4 ⟨le_of_not_gt h4s, le_of_not_gt hle⟩
        have hb := proj_bank_QITNPEA1_2_2 hnl y1 y2 y3 y4 y5 y6 h1lo h1hi h2lo
          (le_of_lt h2hi) (le_of_lt h3big) h3hi (le_of_lt h4big) h4hi h5lo (le_of_lt h5hi)
          h6lo (le_of_lt h6hi)
        rcases hb with hgt | hbad
        · have hden : (1 + bankGenMid 2 + bankGenMid 2 : ℝ)
              = (wtcount6Y y1 y2 y3 y4 y5 y6 : ℝ) := by
            rw [hwtR]; simp [bankGenMid, hc3, hc4]
          rw [hden] at hgt; exact hgt
        · exfalso; exact hnoRad hbad

private theorem p25w5_rhoX_sym26 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x1 x6 x5 x4 x3 x2 := by
  unfold rhoX; ring

private theorem p25w5_rad2YP25_sym26 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y6 y5 y4 y3 y2 := by
  unfold rad2YP25 rad2XP25 rad2X
  rw [p25w5_rhoX_sym26 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6),
    p25w4_deltaX_sym26 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)]

private theorem p25w5_wtcount6Y_perm (y1 y2 y3 y4 y5 y6 : ℝ) :
    wtcount6Y y1 y2 y3 y4 y5 y6 = wtcount6Y y1 y5 y6 y4 y2 y3 := by
  unfold wtcount6Y wtcount3Y
  omega

private theorem p25w5_gamma4fgcy_perm (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 f = gamma4fgcyP25 y1 y5 y6 y4 y2 y3 f := by
  rw [p25w4_gamma4fgcy_sym23 y1 y2 y3 y4 y5 y6 f,
    gamma4fgcy_sym26 y1 y3 y2 y4 y6 y5 f]

private theorem p25w5_rad2YP25_perm (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y5 y6 y4 y2 y3 := by
  rw [p25w4_rad2YP25_sym23 y1 y2 y3 y4 y5 y6,
    p25w5_rad2YP25_sym26 y1 y3 y2 y4 y6 y5]

theorem real_model_gamma8 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f i ∧
            ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
                dist u0 (f (i + 1)) < 2 * hminus ∧
                dist u1 (f (i + 1)) < 2 * hminus ∧
                dist (f i) (f (i + 1)) < 2 * hminus)) ∧
          (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
          ¬ (dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus)) →
      0.0057 ≤ gg_mcell V f u0 u1 i := by
  intro i hcase
  obtain ⟨⟨h4, -⟩, ⟨hd02, hd12⟩, hnotboth⟩ := hcase
  have hnot : ¬ ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
      criticalEdgeY (dist (f i) (f (i + 1)))) := by
    rintro ⟨-, h3, h5, -⟩
    exact hnotboth ⟨h3, h5⟩
  have hgg := GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey h4 hnot hr
  obtain ⟨hlo1, hhi1, hd02lo, hd02hi, hd03lo, hd03hi, hd23lo, hd23hi, hd12lo, hd12hi,
    hd13lo, hd13hi, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := mi_sqrt8_eq
  have hu3 : dist u0 (f (i + 1)) ≤ Real.sqrt 8 :=
    le_trans (le_of_lt hd03hi) (le_of_eq hq8.symm)
  have hu4 : dist (f i) (f (i + 1)) ≤ Real.sqrt 8 :=
    le_trans (le_of_lt hd23hi) (le_of_eq hq8.symm)
  have hu5 : dist u1 (f (i + 1)) ≤ Real.sqrt 8 :=
    le_trans (le_of_lt hd13hi) (le_of_eq hq8.symm)
  rw [hgg]
  rw [show gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun
      = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun from rfl]
  by_cases hB : dist u1 (f (i + 1)) < 2 * hminus
  · have hA : 2 * hminus ≤ dist u0 (f (i + 1)) := by
      by_contra hA
      exact hnotboth ⟨not_le.mp hA, hB⟩
    exact le_of_lt (p25w5_QITNPEA_9063653052 (dist u0 u1) (dist u0 (f i))
      (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1)))
      (dist u1 (f i)) hnl hlo1 hhi1 hd02lo hd02 hA hu3 hd23lo hu4 hd13lo hB hd12lo hd12
      hrad2lt)
  · have hA : dist u0 (f (i + 1)) < 2 * hminus := by
      by_contra hA
      exact leaf_CIHTIUM V u0 u1 (f (i + 1)) hnl hp hs
        (LEAF_RANK_LEAF V u0 u1 w0 n f (i + 1) hr) hcey (not_lt.mp hA) (not_lt.mp hB)
    have hz := p25w5_QITNPEA_9063653052 (dist u0 u1) (dist u1 (f i))
      (dist u1 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u0 (f (i + 1)))
      (dist u0 (f i)) hnl hlo1 hhi1 hd12lo hd12 (le_of_not_gt hB) hu5 hd23lo hu4
      hd03lo hA hd02lo hd02 (by
        have h1 : yOfX rad2X (dist u0 u1) (dist u1 (f i)) (dist u1 (f (i + 1)))
            (dist (f i) (f (i + 1))) (dist u0 (f (i + 1))) (dist u0 (f i))
            = rad2YP25 (dist u0 u1) (dist u1 (f i)) (dist u1 (f (i + 1)))
              (dist (f i) (f (i + 1))) (dist u0 (f (i + 1))) (dist u0 (f i)) := rfl
        rw [h1, ← p25w5_rad2YP25_sym26 (dist u0 u1) (dist u0 (f i))
          (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1)))
          (dist u1 (f i))]
        exact hrad2lt)
    rw [show gamma4fgcy (dist u0 u1) (dist u1 (f i)) (dist u1 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u0 (f (i + 1))) (dist u0 (f i)) lmfun
        = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun from by
      rw [show gamma4fgcy (dist u0 u1) (dist u1 (f i)) (dist u1 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u0 (f (i + 1))) (dist u0 (f i)) lmfun
          = gamma4fgcyP25 (dist u0 u1) (dist u1 (f i)) (dist u1 (f (i + 1)))
            (dist (f i) (f (i + 1))) (dist u0 (f (i + 1))) (dist u0 (f i)) lmfun
          from rfl,
        ← gamma4fgcy_sym26 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun]
      rfl] at hz
    rw [show (wtcount6Y (dist u0 u1) (dist u1 (f i)) (dist u1 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u0 (f (i + 1))) (dist u0 (f i)) : ℝ)
        = (wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) : ℝ) from by
      rw [p25w5_wtcount6Y_sym26 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))]] at hz
    exact le_of_lt hz

theorem real_model_gamma8b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f i ∧
            ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
                dist u0 (f (i + 1)) < 2 * hminus ∧
                dist u1 (f (i + 1)) < 2 * hminus ∧
                dist (f i) (f (i + 1)) < 2 * hminus)) ∧
          (dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
          ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus)) →
      0.0057 ≤ gg_mcell V f u0 u1 i := by
  intro i hcase
  obtain ⟨⟨h4, -⟩, ⟨hd03, hd13⟩, hnotboth⟩ := hcase
  have hnot : ¬ ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
      criticalEdgeY (dist (f i) (f (i + 1)))) := by
    rintro ⟨⟨h2, h6⟩, -, -, -⟩
    exact hnotboth ⟨h2, h6⟩
  have hgg := GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey h4 hnot hr
  obtain ⟨hlo1, hhi1, hd02lo, hd02hi, hd03lo, hd03hi, hd23lo, hd23hi, hd12lo, hd12hi,
    hd13lo, hd13hi, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := mi_sqrt8_eq
  have hu2 : dist u0 (f i) ≤ Real.sqrt 8 :=
    le_trans (le_of_lt hd02hi) (le_of_eq hq8.symm)
  have hu3 : dist u0 (f (i + 1)) ≤ Real.sqrt 8 :=
    le_trans (le_of_lt hd03hi) (le_of_eq hq8.symm)
  have hu4 : dist (f i) (f (i + 1)) ≤ Real.sqrt 8 :=
    le_trans (le_of_lt hd23hi) (le_of_eq hq8.symm)
  have hu6 : dist u1 (f i) ≤ Real.sqrt 8 :=
    le_trans (le_of_lt hd12hi) (le_of_eq hq8.symm)
  rw [hgg]
  rw [show gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun
      = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun from rfl]
  by_cases hC : dist u0 (f i) < 2 * hminus
  · have hD : 2 * hminus ≤ dist u1 (f i) := by
      by_contra hD
      exact hnotboth ⟨hC, not_le.mp hD⟩
    have hz := p25w5_QITNPEA_9063653052 (dist u0 u1) (dist u1 (f (i + 1)))
      (dist u1 (f i)) (dist (f i) (f (i + 1))) (dist u0 (f i)) (dist u0 (f (i + 1)))
      hnl hlo1 hhi1 hd13lo hd13 hD hu6 hd23lo hu4 hd02lo hC hd03lo hd03
      (by
        have h1 : yOfX rad2X (dist u0 u1) (dist u1 (f (i + 1))) (dist u1 (f i))
            (dist (f i) (f (i + 1))) (dist u0 (f i)) (dist u0 (f (i + 1)))
            = rad2YP25 (dist u0 u1) (dist u1 (f (i + 1))) (dist u1 (f i))
              (dist (f i) (f (i + 1))) (dist u0 (f i)) (dist u0 (f (i + 1))) := rfl
        rw [h1, ← p25w5_rad2YP25_perm (dist u0 u1) (dist u0 (f i))
          (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1)))
          (dist u1 (f i))]
        exact hrad2lt)
    rw [show gamma4fgcy (dist u0 u1) (dist u1 (f (i + 1))) (dist u1 (f i))
        (dist (f i) (f (i + 1))) (dist u0 (f i)) (dist u0 (f (i + 1))) lmfun
        = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun from by
      rw [show gamma4fgcy (dist u0 u1) (dist u1 (f (i + 1))) (dist u1 (f i))
          (dist (f i) (f (i + 1))) (dist u0 (f i)) (dist u0 (f (i + 1))) lmfun
          = gamma4fgcyP25 (dist u0 u1) (dist u1 (f (i + 1))) (dist u1 (f i))
            (dist (f i) (f (i + 1))) (dist u0 (f i)) (dist u0 (f (i + 1))) lmfun
          from rfl,
        ← p25w5_gamma4fgcy_perm (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun]
      rfl] at hz
    rw [show (wtcount6Y (dist u0 u1) (dist u1 (f (i + 1))) (dist u1 (f i))
        (dist (f i) (f (i + 1))) (dist u0 (f i)) (dist u0 (f (i + 1))) : ℝ)
        = (wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) : ℝ) from by
      rw [p25w5_wtcount6Y_perm (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))]] at hz
    exact le_of_lt hz
  · have hD : dist u1 (f i) < 2 * hminus := by
      by_contra hD
      exact leaf_CIHTIUM V u0 u1 (f i) hnl hp hs (LEAF_RANK_LEAF V u0 u1 w0 n f i hr)
        hcey (not_lt.mp hC) (not_lt.mp hD)
    have hz := p25w5_QITNPEA_9063653052 (dist u0 u1) (dist u0 (f (i + 1)))
      (dist u0 (f i)) (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1)))
      hnl hlo1 hhi1 hd03lo hd03 (le_of_not_gt hC) hu2 hd23lo hu4 hd12lo hD hd13lo hd13
      (by
        have h1 : yOfX rad2X (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
            (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1)))
            = rad2YP25 (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
              (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1))) := rfl
        rw [h1, ← p25w4_rad2YP25_sym23 (dist u0 u1) (dist u0 (f i))
          (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1)))
          (dist u1 (f i))]
        exact hrad2lt)
    rw [show gamma4fgcy (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
        (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1))) lmfun
        = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun from by
      rw [show gamma4fgcy (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
          (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1))) lmfun
          = gamma4fgcyP25 (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
            (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1))) lmfun from rfl,
        ← p25w4_gamma4fgcy_sym23 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun]
      rfl] at hz
    rw [show (wtcount6Y (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
        (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1))) : ℝ)
        = (wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) : ℝ) from by
      rw [p25w5_wtcount6Y_sym23 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))]] at hz
    exact le_of_lt hz

theorem real_model_gaz9 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f i ∧
            ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
                dist u0 (f (i + 1)) < 2 * hminus ∧
                dist u1 (f (i + 1)) < 2 * hminus ∧
                dist (f i) (f (i + 1)) < 2 * hminus)) ∧
          (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) →
      0.213849 - 0.119482 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by

  intro i ⟨⟨h4, hnot5⟩, ⟨hd02, hd12⟩, hd03, hd13⟩
  obtain ⟨hlo1, hhi1, hd02lo, hd02lt, hd03lo, hd03lt, hd23lo, hd23lt, hd12lo, hd12lt,
    hd13lo, hd13lt, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hazimD := c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc
    hcey hr h4
  have hq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := mi_sqrt8_eq
  set y1 := dist u0 u1 with hy1
  set y2 := dist u0 (f i) with hy2
  set y3 := dist u0 (f (i + 1)) with hy3
  set y4 := dist (f i) (f (i + 1)) with hy4
  set y5 := dist u1 (f (i + 1)) with hy5
  set y6 := dist u1 (f i) with hy6
  have e02 : y2 ≤ 2 * hminus := le_of_lt hd02
  have e03 : y3 ≤ 2 * hminus := le_of_lt hd03
  have e05 : y5 ≤ 2 * hminus := le_of_lt hd13
  have e06 : y6 ≤ 2 * hminus := le_of_lt hd12
  have b4 : y4 ≤ Real.sqrt 8 := le_trans (le_of_lt hd23lt) (le_of_eq hq8.symm)
  have hhmp : hminus ≤ hplus := by
    have hhp : hplus = 1.3254 := rfl
    linarith [mi_hminus_prop.1, mi_hminus_prop.2.1]

  have hb1 := p25w5_bump_mem (y1 / 2) (by linarith) (by linarith)

  have hnc2 : ¬ criticalEdgeY y2 := fun hc => absurd hd02 (not_lt.mpr hc.1)
  have hnc3 : ¬ criticalEdgeY y3 := fun hc => absurd hd03 (not_lt.mpr hc.1)
  have hnc5 : ¬ criticalEdgeY y5 := fun hc => absurd hd13 (not_lt.mpr hc.1)
  have hnc6 : ¬ criticalEdgeY y6 := fun hc => absurd hd12 (not_lt.mpr hc.1)
  have hblb : betaBumpLb = -0.005 := rfl
  have hr2E : yOfX rad2X y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y2 y3 y4 y5 y6 := rfl
  have hgamE : gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun
      = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := rfl
  by_cases hc4 : criticalEdgeY y4
  ·
    obtain ⟨hc4lo, hc4hi⟩ := hc4
    have hb4 := p25w5_bump_mem (y4 / 2) (by linarith [hc4lo]) (by linarith [hc4hi])
    have hgg := GG_MCELL_BETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
      hcey h4 ⟨hd02, hd12⟩ hd03 hd13 ⟨hc4lo, hc4hi⟩ hr
    have hbank := proj_bank_QITNPEA2134082733 hnl y1 y2 y3 y4 y5 y6
      hlo1 hhi1 hd02lo e02 hd03lo e03 hc4lo b4 hd13lo e05 hd12lo e06
    rcases hbank with h | h
    · rw [hgg, hazimD, hgamE]
      linarith [hb1.1, hb4.2, hblb]
    · rw [hr2E] at h
      exact absurd h (not_lt.mpr (le_of_lt hrad2lt))
  ·
    have hd23big : 2 * hplus < y4 := by
      by_cases hsm : y4 < 2 * hminus
      · exact absurd ⟨hd02, hd12, hd03, hd13, hsm⟩ hnot5
      · exact not_le.mp fun hle => hc4 ⟨not_lt.1 hsm, hle⟩
    have hnot : ¬ ((y2 < 2 * hminus ∧ y6 < 2 * hminus) ∧ y3 < 2 * hminus ∧
        y5 < 2 * hminus ∧ criticalEdgeY y4) := fun hc => hc4 hc.2.2.2
    have hgg := GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
      hcey h4 hnot hr
    have hwt : wtcount6Y y1 y2 y3 y4 y5 y6 = 1 := by
      unfold wtcount6Y wtcount3Y
      rw [if_pos hcey, if_neg hnc2, if_neg hnc3, if_neg hc4, if_neg hnc5, if_neg hnc6]
    rw [hgg, hwt, hazimD, hgamE]
    norm_num
    by_cases hT : 0.213849 - 0.119482 * dihY y1 y2 y3 y4 y5 y6 ≤ betaBumpLb
    ·
      have hbank := proj_bank_QITNPEA9939613598 hnl y1 y2 y3 y4 y5 y6
        hlo1 hhi1 hd02lo e02 hd03lo e03 (le_of_lt hd23big) b4 hd13lo e05 hd12lo e06
      rcases hbank with h | h
      · linarith [hT, hblb]
      · rw [hr2E] at h
        exact absurd h (not_lt.mpr (le_of_lt hrad2lt))
    ·
      have hbank := proj_bank_QITNPEA2134082733 hnl y1 y2 y3 y4 y5 y6
        hlo1 hhi1 hd02lo e02 hd03lo e03
        (le_trans (by linarith [hhmp]) (le_of_lt hd23big)) b4 hd13lo e05 hd12lo e06
      rcases hbank with h | h
      · push_neg at hT
        linarith [h, hT, hblb]
      · rw [hr2E] at h
        exact absurd h (not_lt.mpr (le_of_lt hrad2lt))

theorem real_model_azim2 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f i ∧
            ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
                dist u0 (f (i + 1)) < 2 * hminus ∧
                dist u1 (f (i + 1)) < 2 * hminus ∧
                dist (f i) (f (i + 1)) < 2 * hminus)) ∧
          ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
            dist u0 (f (i + 1)) < 2 * hminus ∧
            dist u1 (f (i + 1)) < 2 * hminus) ∧
          2 * hplus < dist (f i) (f (i + 1))) →
      0.00457511 + 0.00609451 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by

  intro i hcase
  obtain ⟨⟨h4, -⟩, ⟨⟨hd02, hd12⟩, hd03, hd13⟩, hd23big⟩ := hcase
  have hnc4 : ¬ criticalEdgeY (dist (f i) (f (i + 1))) := fun hc =>
    absurd hd23big (not_lt.mpr hc.2)
  have hnc2 : ¬ criticalEdgeY (dist u0 (f i)) := fun hc =>
    absurd hd02 (not_lt.mpr hc.1)
  have hnc6 : ¬ criticalEdgeY (dist u1 (f i)) := fun hc =>
    absurd hd12 (not_lt.mpr hc.1)
  have hnc3 : ¬ criticalEdgeY (dist u0 (f (i + 1))) := fun hc =>
    absurd hd03 (not_lt.mpr hc.1)
  have hnc5 : ¬ criticalEdgeY (dist u1 (f (i + 1))) := fun hc =>
    absurd hd13 (not_lt.mpr hc.1)
  have hnot : ¬ ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
      criticalEdgeY (dist (f i) (f (i + 1)))) := fun hc => hnc4 hc.2.2.2
  have hgg := GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey h4 hnot hr
  have hwt : wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 1 := by
    unfold wtcount6Y wtcount3Y
    rw [if_pos hcey, if_neg hnc2, if_neg hnc3, if_neg hnc4, if_neg hnc5, if_neg hnc6]
  have hazim := c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4
  obtain ⟨hlo1, hhi1, hd02lo, hd02lt, hd03lo, hd03lt, hd23lo, hd23lt, hd12lo, hd12lt,
    hd13lo, hd13lt, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := mi_sqrt8_eq
  have hbank := proj_bank_QITNPEA9939613598 hnl (dist u0 u1) (dist u0 (f i))
    (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
    hlo1 hhi1 hd02lo (le_of_lt hd02) hd03lo (le_of_lt hd03)
    (le_of_lt hd23big) (le_trans (le_of_lt hd23lt) (le_of_eq hq8.symm))
    hd13lo (le_of_lt hd13) hd12lo (le_of_lt hd12)
  have hgam : gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun
      = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun := rfl
  rcases hbank with h | h
  · rw [hgg, hwt, hazim, hgam]
    norm_num
    linarith
  · have hr2 : yOfX rad2X (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
        = rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := rfl
    rw [hr2] at h
    exact absurd h (not_lt.mpr (le_of_lt hrad2lt))

private theorem p25w1_setSum_insert {α : Type*} {s : Set α} {a : α} (ha : a ∉ s)
    (hs : s.Finite) (f : α → ℝ) : setSum (insert a s) f = f a + setSum s f := by
  rw [setSum, setSum, dif_pos (hs.insert a), dif_pos hs,
    Set.Finite.toFinset_insert (hs.insert a)]
  exact Finset.sum_insert (by simpa using ha)

private theorem p25w1_setSum_insert_insert {α : Type*} {a b : α} {R : Set α}
    (hab : a ≠ b) (ha : a ∉ R) (hb : b ∉ R) (hR : R.Finite) (f : α → ℝ) :
    setSum (insert a (insert b R)) f = f a + f b + setSum R f := by
  have ha' : a ∉ insert b R := by
    intro h
    rcases Set.mem_insert_iff.mp h with h1 | h1
    · exact hab h1
    · exact ha h1
  rw [p25w1_setSum_insert ha' (hR.insert b) f, p25w1_setSum_insert hb hR f]
  ring

theorem CC_3_SUM_SET (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hno4 : ¬ cc_4 V u0 u1 f i)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} =
      insert (ccCell V [u0, u1, f i]) (insert (ccCell V [u1, u0, f (i + 1)])
        {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
          X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
          X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}) := by

  have hd := NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i
    hp hs hr hnc rfl hn (by simpa [cc_4, elV] using hno4)
  obtain ⟨-, -, hsubA, hsubB, hne⟩ := hd
  obtain ⟨-, hleafA, -, -, e0A, e1A, -, -, -⟩ :=
    p25m_cc3_wit V u0 u1 w0 n f i hp hs hr hnc hn hno4
  obtain ⟨-, hleafB, -, -, e0B, e1B, -, -, -⟩ :=
    p25m_cc3_wit_b V u0 u1 w0 n f i hp hs hr hnc hn hno4
  have hedgeA : ({u0, u1} : Set V3) ∈ edgeX V (ccCell V [u0, u1, f i]) := by
    have hE := STEM_EDGEX (V := V) (ul := [u0, u1, f i]) hp hs hleafA
    have hpair : ({(ccUh V [u0, u1, f i]).getD 0 0,
        (ccUh V [u0, u1, f i]).getD 1 0} : Set V3) = {u0, u1} := by
      rw [e0A, e1A]
    rwa [hpair] at hE
  have hedgeB : ({u0, u1} : Set V3) ∈ edgeX V (ccCell V [u1, u0, f (i + 1)]) := by
    have hE := STEM_EDGEX (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB
    have hpair : ({(ccUh V [u1, u0, f (i + 1)]).getD 0 0,
        (ccUh V [u1, u0, f (i + 1)]).getD 1 0} : Set V3) = {u0, u1} := by
      rw [e0B, e1B]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [hpair] at hE
  have hmemA : ccCell V [u0, u1, f i] ∈
      {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} :=
    ⟨CC_CELL_IN_MCELL_SET (V := V) (ul := [u0, u1, f i]) hs hp hleafA, hedgeA, hsubA⟩
  have hmemB : ccCell V [u1, u0, f (i + 1)] ∈
      {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} :=
    ⟨CC_CELL_IN_MCELL_SET (V := V) (ul := [u1, u0, f (i + 1)]) hs hp hleafB,
      hedgeB, hsubB⟩
  refine Set.ext fun X => ?_
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
  constructor
  · intro hX
    by_cases hXa : X = ccCell V [u0, u1, f i]
    · exact Or.inl hXa
    · by_cases hXb : X = ccCell V [u1, u0, f (i + 1)]
      · exact Or.inr (Or.inl hXb)
      · exact Or.inr (Or.inr ⟨hX.1, hX.2.1, hX.2.2, hXa, hXb⟩)
  · rintro (rfl | rfl | ⟨hm, he, hsub, -, -⟩)
    · exact hmemA
    · exact hmemB
    · exact ⟨hm, he, hsub⟩

theorem CC_3_SUM_fn (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (fn : Set V3 → ℝ) (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V)
    (h1 : u1 ∈ V) (hper : periodic f n) (hno4 : ¬ cc_4 V u0 u1 f i)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} fn =
      fn (ccCell V [u0, u1, f i]) + fn (ccCell V [u1, u0, f (i + 1)]) +
        setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
          X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
          X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} fn := by

  have hfinS : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))} : Set (Set V3)).Finite :=
    Set.Finite.subset (FINITE_EDGE_X2 V {u0, u1} u0 u1 hp hs rfl)
      (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hfinR : ({X : Set V3 | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧
      X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]} :
      Set (Set V3)).Finite :=
    Set.Finite.subset hfinS (fun z hz => ⟨hz.1, hz.2.1, hz.2.2.1⟩)
  have hne : ccCell V [u0, u1, f i] ≠ ccCell V [u1, u0, f (i + 1)] := by
    have hd := NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i
      hp hs hr hnc rfl hn (by simpa [cc_4, elV] using hno4)
    exact hd.2.2.2.2
  rw [CC_3_SUM_SET V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hno4 hnc hcey hr]
  exact p25w1_setSum_insert_insert hne
    (fun (h : ccCell V [u0, u1, f i] ∈ {X : Set V3 | X ∈ mcellSet V ∧
        {u0, u1} ∈ edgeX V X ∧ X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}) =>
      h.2.2.2.1 rfl)
    (fun (h : ccCell V [u1, u0, f (i + 1)] ∈ {X : Set V3 | X ∈ mcellSet V ∧
        {u0, u1} ∈ edgeX V X ∧ X ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
        X ≠ ccCell V [u0, u1, f i] ∧ X ≠ ccCell V [u1, u0, f (i + 1)]}) =>
      h.2.2.2.2 rfl) hfinR fn

theorem EDGE_IMP_K23 (V : Set V3) (X : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V)
    (h1 : u1 ∈ V) (hper : periodic f n) (hno4 : ¬ cc_4 V u0 u1 f i)
    (hnc : ¬ Collinear3 u0 u1 w0) (hcey : criticalEdgeY (dist u0 u1))
    (hr : leaf_rank V [u0, u1] w0 n f) (hm : X ∈ mcellSet V)
    (he : {u0, u1} ∈ edgeX V X)
    (hX : X ⊆ wedgeGe u0 u1 (f i) (f (i + 1))) :
    ∃ k v1 v2, barV V 3 [u0, u1, v1, v2] ∧ (k = 2 ∨ k = 3) ∧
      X = mcell k V [u0, u1, v1, v2] := by

  have _ := hnl
  have _ := hn
  have _ := hsize
  have _ := h0
  have _ := h1
  have _ := hper
  have _ := hnc
  have _ := hcey
  have _ := hr
  obtain ⟨k, ul, rfl, hbar⟩ := hm
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k ≤ 1 := by omega
    have hem := BumpP4.EDGE_IMP_K2 V ul k hs hp hbar hk1
    rw [hem] at he
    exact absurd he (Set.notMem_empty _)
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  ·
    have hk : k = 2 := by omega
    subst hk
    obtain ⟨vl, hbvl, hu0, hu1, hcell⟩ := MCELL2_EDGE_FIRST hs hp hbar he
    obtain ⟨a, b, c, d, hvlab⟩ := BARV_3_EXPLICIT V vl hbvl
    have hlist : vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0, vl.getD 3 0] := by
      subst hvlab
      simp
    refine ⟨2, vl.getD 2 0, vl.getD 3 0, ?_, Or.inl rfl, ?_⟩
    · have h1 : [u0, u1, vl.getD 2 0, vl.getD 3 0] = vl := by
        rw [hlist, hu0, hu1]
        rfl
      rw [h1]
      exact hbvl
    · have h1 : [u0, u1, vl.getD 2 0, vl.getD 3 0] = vl := by
        rw [hlist, hu0, hu1]
        rfl
      have hmc : mcell 2 V ul = mcell2 V ul := by
        simp [mcell]
      rw [hmc, hcell, h1]
      rfl
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  ·
    have hk : k = 3 := by omega
    subst hk
    obtain ⟨vl, hbvl, hu0, hu1, hcell⟩ := MCELL3_EDGE_FIRST hs hp hbar he
    obtain ⟨a, b, c, d, hvlab⟩ := BARV_3_EXPLICIT V vl hbvl
    have hlist : vl = [vl.getD 0 0, vl.getD 1 0, vl.getD 2 0, vl.getD 3 0] := by
      subst hvlab
      simp
    refine ⟨3, vl.getD 2 0, vl.getD 3 0, ?_, Or.inr rfl, ?_⟩
    · have h1 : [u0, u1, vl.getD 2 0, vl.getD 3 0] = vl := by
        rw [hlist, hu0, hu1]
        rfl
      rw [h1]
      exact hbvl
    · have h1 : [u0, u1, vl.getD 2 0, vl.getD 3 0] = vl := by
        rw [hlist, hu0, hu1]
        rfl
      have hmc : mcell 3 V ul = mcell3 V ul := by
        simp [mcell]
      rw [hmc, hcell, h1]
      rfl
  ·
    exfalso
    have hmc : mcell k V ul = mcell4 V ul := by
      unfold mcell
      rw [if_neg (by omega : ¬ k = 0), if_neg (by omega : ¬ k = 1),
        if_neg (by omega : ¬ k = 2), if_neg (by omega : ¬ k = 3)]
    rw [hmc] at he hX
    exact hno4 ⟨ul, hbar, he, hX⟩

theorem CC_2_PROPS (V : Set V3) (X : Set V3) (u0 u1 : V3) (vl : List V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hcey : criticalEdgeY (dist u0 u1)) (hX : X = mcell2 V vl)
    (he : {u0, u1} ∈ edgeX V X) (hb : barV V 3 vl) :
    ¬ nullSet X ∧
      gammaX V X lmfun =
        gamma2_x_div_azim_v2 (h0cut (dist u0 u1)) (dist u0 u1 * dist u0 u1) *
          dihX V X (u0, u1) ∧
      0 < dihX V X (u0, u1) ∧
      0.008 * dihX V X (u0, u1) < gammaX V X lmfun := by
  have _ := hnl
  subst hX

  have hnu : ¬ nullSet (mcell2 V vl) := by
    intro hnull
    rw [BumpP4.MCELL2] at hnull
    have hempt := BumpP4.RIJRIED V vl 2 hnull
    rw [← BumpP4.MCELL2] at hempt
    rw [hempt] at he
    exact Set.notMem_empty _ he

  have hed : ({u0, u1} : Set V3) = ({elV vl 0, elV vl 1} : Set V3) :=
    BumpP4.MCELL2_EDGE V vl _ hs hp hb he
  have he' : ({elV vl 0, elV vl 1} : Set V3) ∈ edgeX V (mcell2 V vl) := hed ▸ he

  obtain ⟨-, hG⟩ := GAMMAX_GAMMA2_X V (mcell2 V vl) vl
    (dist (elV vl 0) (elV vl 1)) (dist (elV vl 0) (mxi V vl))
    (dist (elV vl 0) (omegaListN V vl 3)) (dist (mxi V vl) (omegaListN V vl 3))
    (dist (elV vl 1) (omegaListN V vl 3)) (dist (elV vl 1) (mxi V vl))
    hs hp hb rfl hnu rfl rfl rfl rfl rfl rfl

  have hncpl := NOT_COPLANAR_EXTREME_MCELL2 V vl hp hs hb hnu
  have hfan := notcoplanar_imp_notcollinear_fan hncpl
  have hc2 : ¬ Collinear ℝ ({elV vl 0, elV vl 1, mxi V vl} : Set V3) := hfan.2.1
  have hc3 : ¬ Collinear ℝ ({elV vl 0, elV vl 1, omegaListN V vl 3} : Set V3) :=
    hfan.2.2
  have hby : dihV (elV vl 0) (elV vl 1) (mxi V vl) (omegaListN V vl 3)
      = dihY (dist (elV vl 0) (elV vl 1)) (dist (elV vl 0) (mxi V vl))
          (dist (elV vl 0) (omegaListN V vl 3)) (dist (mxi V vl) (omegaListN V vl 3))
          (dist (elV vl 1) (omegaListN V vl 3)) (dist (elV vl 1) (mxi V vl)) :=
    DIHV_EQ_DIH_Y_4PT_B _ _ _ _ hc2 hc3
  have hdih : dihX V (mcell2 V vl) (elV vl 0, elV vl 1)
      = dihY (dist (elV vl 0) (elV vl 1)) (dist (elV vl 0) (mxi V vl))
          (dist (elV vl 0) (omegaListN V vl 3)) (dist (mxi V vl) (omegaListN V vl 3))
          (dist (elV vl 1) (omegaListN V vl 3)) (dist (elV vl 1) (mxi V vl)) := by
    rw [MCELL2_DIHX V (mcell2 V vl) vl hs hp hb rfl hnu, hby]

  have hy1u : dist (elV vl 0) (elV vl 1) = dist u0 u1 := by
    rcases (pair_eq_pair_iff.mp hed) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [dist_comm]
  have hdihu : dihX V (mcell2 V vl) (elV vl 0, elV vl 1)
      = dihX V (mcell2 V vl) (u0, u1) := by
    rcases (pair_eq_pair_iff.mp hed) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact DIHX_SYM V (mcell2 V vl) (elV vl 0) (elV vl 1) hp hs
        ⟨2, vl, (BumpP4.MCELL2 V vl).symm, hb⟩ he'

  have hpos : 0 < dihX V (mcell2 V vl) (u0, u1) := by
    have hp0 := MCELL2_DIHX_POS V (mcell2 V vl) vl hs hp hb rfl he'
    rwa [hdihu] at hp0

  have h008 : (0.008 : ℝ) <
      gamma2_x_div_azim_v2 (h0cut (dist u0 u1)) (dist u0 u1 * dist u0 u1) := by
    have hy2 : (2 : ℝ) ≤ dist u0 u1 := le_trans mi_two_le_two_hminus hcey.1
    have hhp : dist u0 u1 ≤ 2 * hplus := hcey.2
    exact bank_GRKIBMPAV2_proof (dist u0 u1) 1 1 1 1 1 hy2 hhp
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨hnu, ?_, hpos, ?_⟩
  · rw [hG, ← hdih, hy1u, hdihu]
  · rw [hG, ← hdih, hy1u, hdihu]
    exact mul_lt_mul_of_pos_right h008 hpos

theorem MCELL2_CRITICAL_WEIGHT1 (V : Set V3) (X : Set V3) (u0 u1 : V3)
    (vl : List V3) (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V)
    (hs : saturated V) (hcey : criticalEdgeY (dist u0 u1))
    (hX : X = mcell2 V vl) (he : {u0, u1} ∈ edgeX V X) (hb : barV V 3 vl) :
    criticalWeight V X = 1 := by
  subst hX
  obtain ⟨hc1, hc2⟩ := hcey

  have hed : ({u0, u1} : Set V3) = ({elV vl 0, elV vl 1} : Set V3) :=
    BumpP4.MCELL2_EDGE V vl _ hs hp hb he

  have hCE : criticalEdgeX V (mcell2 V vl) = insert ({u0, u1} : Set V3) ∅ := by
    ext e
    simp only [criticalEdgeX, Set.mem_setOf_eq]
    constructor
    · rintro ⟨p, q, rfl, hEd, -, -⟩
      have hpe := BumpP4.MCELL2_EDGE V vl ({p, q} : Set V3) hs hp hb hEd
      rw [← hed] at hpe
      rw [hpe]
      simp
    · rintro (rfl | hE0')
      · refine ⟨u0, u1, rfl, he, ?_, ?_⟩
        · rw [HL_2 u0 u1]; linarith
        · rw [HL_2 u0 u1]; linarith
      · exact absurd hE0' (by simp)
  have hCW : criticalWeight V (mcell2 V vl) =
      1 / ((criticalEdgeX V (mcell2 V vl)).ncard : ℝ) := rfl
  rw [hCW, hCE]
  have hnc : (insert ({u0, u1} : Set V3) (∅ : Set (Set V3))).ncard = 1 := by
    rw [Set.ncard_insert_of_notMem (by simp) (by simp)]
    simp
  rw [hnc]
  norm_num

theorem MCELL3_CRITICAL_WEIGHT (V : Set V3) (X : Set V3) (u0 u1 v1 v2 : V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hcey : criticalEdgeY (dist u0 u1)) (hX : X = mcell3 V [u0, u1, v1, v2])
    (he : {u0, u1} ∈ edgeX V X) (hb : barV V 3 [u0, u1, v1, v2]) :
    criticalWeight V X =
      1 / (wtcount3Y (dist u0 u1) (dist u0 v1) (dist u1 v1)) := by
  subst hX

  have hnu : ¬ nullSet (mcell3 V [u0, u1, v1, v2]) := by
    intro hnull
    rw [BumpP4.MCELL3] at hnull
    have hempt := BumpP4.RIJRIED V [u0, u1, v1, v2] 3 hnull
    rw [← BumpP4.MCELL3] at hempt
    rw [hempt] at he
    exact Set.notMem_empty _ he
  exact p25w6_weight3_core V u0 u1 v1 v2 hp hs hnu hcey he hb

end Kepler.Text
