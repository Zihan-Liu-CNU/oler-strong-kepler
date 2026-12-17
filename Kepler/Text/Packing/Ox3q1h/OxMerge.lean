/-
Kepler.Text.Packing.Ox3q1h.OxMerge — Modular `OXLZLEZ` / 3q1h cell-cluster layer.
-/
module

public import Kepler.Text.Packing.Ox3q1h.CellDomain

@[expose] public section

/-!
# 3q1h Inequality Merge and Quarter/3-Cell Bounds (`Kepler.Text.Packing.Ox3q1h.OxMerge`)

Unpacks the `ox3q1hP25` nonlinear inequality bundle onto the real cell-cluster
model (`real_model_ox3q1h_merge`), bridges 3-cell `gammaX`/`dihX` witnesses to
`gamma3f`/`dihY`, proves critical-weight bounds (`critical_weight1a`,
`critical_weight1b`), and derives the `real_model_quqy`/`azim1`/`gaz4`/`gaz6` clauses.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

theorem real_model_ox3q1h_merge (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hox : ox3q1hP25) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V)
    (h1 : u1 ∈ V) (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ((Set.ncard (s_leaf V [u0, u1]) = 4 ∧ ∃ i, cc_4 V u0 u1 f i ∧
        2 * hminus ≤ dist (f i) (f (i + 1)) ∧
          dist (f i) (f (i + 1)) ≤ 2 * hplus ∧
        cc_4 V u0 u1 f (i + 1) ∧
          (dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
          dist u0 (f (i + 1 + 1)) < 2 * hminus ∧
          dist u1 (f (i + 1 + 1)) < 2 * hminus ∧
          dist (f (i + 1)) (f (i + 1 + 1)) < 2 * hminus ∧
        cc_4 V u0 u1 f (i + 2) ∧
          (dist u0 (f (i + 2)) < 2 * hminus ∧ dist u1 (f (i + 2)) < 2 * hminus) ∧
          dist u0 (f (i + 2 + 1)) < 2 * hminus ∧
          dist u1 (f (i + 2 + 1)) < 2 * hminus ∧
          dist (f (i + 2)) (f (i + 2 + 1)) < 2 * hminus ∧
        cc_4 V u0 u1 f (i + 3) ∧
          (dist u0 (f (i + 3)) < 2 * hminus ∧ dist u1 (f (i + 3)) < 2 * hminus) ∧
          dist u0 (f (i + 3 + 1)) < 2 * hminus ∧
          dist u1 (f (i + 3 + 1)) < 2 * hminus ∧
          dist (f (i + 3)) (f (i + 3 + 1)) < 2 * hminus) →
      0 ≤ ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i) := by
  intro hmain
  obtain ⟨hcard, i, h4i, hC1lo, hC1hi, h4i1, hdA, hdE1, hdE2, hdE3, h4i2, hdG, hdH1, hdH2,
    hdH3, h4i3, hdJ, hdK1, hdK2, hdK3⟩ := hmain
  have hsz := hsize.2
  have hn4 : n = 4 := by omega
  subst hn4
  obtain ⟨g0_0, g0_1, g0_2, g0_3, g0_4, hox_1⟩ := hox
  obtain ⟨g1_0, g1_1, g1_2, g1_3, g1_4, hox_2⟩ := hox_1
  obtain ⟨g2_0, g2_1, g2_2, g2_3, g2_4, hox_3⟩ := hox_2
  obtain ⟨g3_0, g3_1, g3_2, g3_3, g3_4, hox_4⟩ := hox_3
  obtain ⟨g4_0, g4_1, g4_2, g4_3, g4_4, hox_5⟩ := hox_4
  obtain ⟨g5_0, g5_1, g5_2, g5_3, g5_4, hox_6⟩ := hox_5
  obtain ⟨g6_0, g6_1, g6_2, g6_3, g6_4, hox_7⟩ := hox_6
  obtain ⟨g7_0, g7_1, g7_2, g7_3, g7_4, hox_8⟩ := hox_7
  obtain ⟨g8_0, g8_1, g8_2, g8_3, g8_4, hox_9⟩ := hox_8
  obtain ⟨g9_0, g9_1, g9_2, g9_3, g9_4, hox_10⟩ := hox_9
  obtain ⟨g10_0, g10_1, g10_2, g10_3, g10_4, hox_11⟩ := hox_10
  obtain ⟨g11_0, g11_1, g11_2, g11_3, g11_4, hox_12⟩ := hox_11
  obtain ⟨g12_0, g12_1, g12_2, g12_3, g12_4, hox_13⟩ := hox_12
  obtain ⟨g13_0, g13_1, g13_2, g13_3, g13_4, hox_14⟩ := hox_13
  obtain ⟨g14_0, g14_1, g14_2, g14_3, g14_4, hox_15⟩ := hox_14
  obtain ⟨g15_0, g15_1, g15_2, g15_3, g15_4, hox_16⟩ := hox_15
  obtain ⟨g16_0, g16_1, g16_2, g16_3, g16_4, hox_17⟩ := hox_16
  obtain ⟨g17_0, g17_1, g17_2, g17_3, g17_4, hox_18⟩ := hox_17
  obtain ⟨g18_0, g18_1, g18_2, g18_3, g18_4, hox_19⟩ := hox_18
  obtain ⟨g19_0, g19_1, g19_2, g19_3, g19_4, hox_20⟩ := hox_19
  obtain ⟨g20_0, g20_1, g20_2, g20_3, g20_4, hox_21⟩ := hox_20
  obtain ⟨g21_0, g21_1, g21_2, g21_3, g21_4, hox_22⟩ := hox_21
  obtain ⟨g22_0, g22_1, g22_2, g22_3, g22_4, hox_23⟩ := hox_22
  obtain ⟨g23_0, g23_1, g23_2, g23_3, g23_4, hox_24⟩ := hox_23
  obtain ⟨g24_0, g24_1, g24_2, g24_3, g24_4, hox_25⟩ := hox_24
  obtain ⟨g25_0, g25_1, g25_2, g25_3, g25_4, hox_26⟩ := hox_25
  obtain ⟨g26_0, g26_1, g26_2, g26_3, g26_4, hox_27⟩ := hox_26
  obtain ⟨g27_0, g27_1, g27_2, g27_3, g27_4, hox_28⟩ := hox_27
  obtain ⟨g28_0, g28_1, g28_2, g28_3, g28_4, hox_29⟩ := hox_28
  obtain ⟨g29_0, g29_1, g29_2, g29_3, g29_4, hox_30⟩ := hox_29
  obtain ⟨g30_0, g30_1, g30_2, g30_3, g30_4, hox_31⟩ := hox_30
  obtain ⟨g31_0, g31_1, g31_2, g31_3, g31_4, hox_32⟩ := hox_31
  obtain ⟨g32_0, g32_1, g32_2, g32_3, g32_4, hox_33⟩ := hox_32
  obtain ⟨g33_0, g33_1, g33_2, g33_3, g33_4, hox_34⟩ := hox_33
  obtain ⟨g34_0, g34_1, g34_2, g34_3, g34_4, hox_35⟩ := hox_34
  obtain ⟨g35_0, g35_1, g35_2, g35_3, g35_4, hox_36⟩ := hox_35
  obtain ⟨g36_0, g36_1, g36_2, g36_3, g36_4, hox_37⟩ := hox_36
  obtain ⟨g37_0, g37_1, g37_2, g37_3, g37_4, hox_38⟩ := hox_37
  obtain ⟨g38_0, g38_1, g38_2, g38_3, g38_4, hox_39⟩ := hox_38
  obtain ⟨g39_0, g39_1, g39_2, g39_3, g39_4, hox_40⟩ := hox_39
  obtain ⟨g40_0, g40_1, g40_2, g40_3, g40_4, hox_41⟩ := hox_40
  obtain ⟨g41_0, g41_1, g41_2, g41_3, g41_4, hox_42⟩ := hox_41
  obtain ⟨g42_0, g42_1, g42_2, g42_3, g42_4, hox_43⟩ := hox_42
  obtain ⟨g43_0, g43_1, g43_2, g43_3, g43_4, hox_44⟩ := hox_43
  obtain ⟨g44_0, g44_1, g44_2, g44_3, g44_4, hox_45⟩ := hox_44
  obtain ⟨g45_0, g45_1, g45_2, g45_3, g45_4⟩ := hox_45
  set Y := dist u0 u1 with hYdef
  set C1 := dist (f i) (f (i + 1)) with hC1def
  set K2 := dist (f (i + 3)) (f (i + 3 + 1)) with hK2def
  set K3 := dist (f (i + 2)) (f (i + 2 + 1)) with hK3def
  set K4 := dist (f (i + 1)) (f (i + 1 + 1)) with hK4def
  set a12 := dist u0 (f i) with ha12
  set a14 := dist u0 (f (i + 1)) with ha14
  set a23 := dist u0 (f (i + 3)) with ha23
  set a34 := dist u0 (f (i + 2)) with ha34
  set b12 := dist u1 (f i) with hb12
  set b14 := dist u1 (f (i + 1)) with hb14
  set b23 := dist u1 (f (i + 3)) with hb23
  set b34 := dist u1 (f (i + 2)) with hb34
  have hgam : ∀ a b c d e g : ℝ, gamma4fgcyP25 a b c d e g lmfun
      = gamma4fgcy a b c d e g lmfun := fun a b c d e g => rfl
  have hf4 : f (i + 3 + 1) = f i := hper i
  have hK2e : dist (f (i + 3)) (f i) = K2 := by rw [hK2def, hf4]
  have hhm1 : (1.2:ℝ) ≤ hminus := mi_hminus_prop.1
  have hhm2 : hminus < (1.3:ℝ) := mi_hminus_prop.2.1
  have hh0 : Kepler.Text.h0 = (1.26:ℝ) := rfl
  have hhp : hplus = (1.3254:ℝ) := rfl
  have hm4i := MCELL4_DOMAIN V u0 u1 w0 4 f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4i
  have hm4i1 := MCELL4_DOMAIN V u0 u1 w0 4 f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey hr
    h4i1
  have hm4i2 := MCELL4_DOMAIN V u0 u1 w0 4 f (i + 2) hnl hn hp hs hsize h0 h1 hper hnc hcey hr
    h4i2
  have hm4i3 := MCELL4_DOMAIN V u0 u1 w0 4 f (i + 3) hnl hn hp hs hsize h0 h1 hper hnc hcey hr
    h4i3
  have hYl : 2 * hminus ≤ Y := hm4i.1
  have hYh : Y ≤ 2 * hplus := hm4i.2.1
  have hC1l : 2 * hminus ≤ C1 := hC1lo
  have hC1h : C1 ≤ 2 * hplus := hC1hi
  have ha12l : 2 ≤ a12 := by rw [ha12, ← hf4]; exact hm4i3.2.2.2.2.1
  have ha14l : 2 ≤ a14 := hm4i.2.2.2.2.1
  have ha23l : 2 ≤ a23 := hm4i3.2.2.1
  have ha34l : 2 ≤ a34 := hm4i2.2.2.1
  have hb12l : 2 ≤ b12 := by rw [hb12, ← hf4]; exact hm4i3.2.2.2.2.2.2.2.2.2.2.1
  have hb14l : 2 ≤ b14 := hm4i.2.2.2.2.2.2.2.2.2.2.1
  have hb23l : 2 ≤ b23 := hm4i3.2.2.2.2.2.2.2.2.1
  have hb34l : 2 ≤ b34 := hm4i2.2.2.2.2.2.2.2.2.1
  have ha12h : a12 < 2 * hminus := by rw [ha12, ← hf4]; exact hdK1
  have ha14h : a14 < 2 * hminus := hdA.1
  have ha23h : a23 < 2 * hminus := hdJ.1
  have ha34h : a34 < 2 * hminus := hdG.1
  have hb12h : b12 < 2 * hminus := by rw [hb12, ← hf4]; exact hdK2
  have hb14h : b14 < 2 * hminus := hdA.2
  have hb23h : b23 < 2 * hminus := hdJ.2
  have hb34h : b34 < 2 * hminus := hdG.2
  have hK2l : 2 ≤ K2 := hm4i3.2.2.2.2.2.2.1
  have hK2h : K2 < 2 * hminus := hdK3
  have hK3l : 2 ≤ K3 := hm4i2.2.2.2.2.2.2.1
  have hK3h : K3 < 2 * hminus := hdH3
  have hK4l : 2 ≤ K4 := hm4i1.2.2.2.2.2.2.1
  have hK4h : K4 < 2 * hminus := hdE3
  have ha12u : a12 ≤ 2 * hminus := le_of_lt ha12h
  have ha14u : a14 ≤ 2 * hminus := le_of_lt ha14h
  have ha23u : a23 ≤ 2 * hminus := le_of_lt ha23h
  have ha34u : a34 ≤ 2 * hminus := le_of_lt ha34h
  have hb12u : b12 ≤ 2 * hminus := le_of_lt hb12h
  have hb14u : b14 ≤ 2 * hminus := le_of_lt hb14h
  have hb23u : b23 ≤ 2 * hminus := le_of_lt hb23h
  have hb34u : b34 ≤ 2 * hminus := le_of_lt hb34h
  have hK2u : K2 ≤ 2 * hminus := le_of_lt hK2h
  have hK3u : K3 ≤ 2 * hminus := le_of_lt hK3h
  have hK4u : K4 ≤ 2 * hminus := le_of_lt hK4h
  have hceyC1 : criticalEdgeY C1 := by
    unfold criticalEdgeY
    exact ⟨by linarith only [hC1l, hC1h], by linarith only [hC1l, hC1h]⟩
  have eβ : gg_mcell V f u0 u1 i = gamma4fgcyP25 Y a12 a14 C1 b14 b12 lmfun / 2
      + bump (Y / 2) - bump (C1 / 2) :=
    GG_MCELL_BETA V u0 u1 w0 4 f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4i
      ⟨ha12h, hb12h⟩ ha14h hb14h hceyC1 hr
  have e4 : gg_mcell V f u0 u1 (i + 1) = gamma4fgcyP25 Y a14 a34 K4 b34 b14 lmfun :=
    GG_MCELL_QUARTER V u0 u1 w0 4 f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey h4i1
      ⟨ha14h, hb14h⟩ ha34h hb34h hK4h hr
  have e3 : gg_mcell V f u0 u1 (i + 1 + 1) = gamma4fgcyP25 Y a34 a23 K3 b23 b34 lmfun :=
    GG_MCELL_QUARTER V u0 u1 w0 4 f (i + 1 + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey h4i2
      ⟨ha34h, hb34h⟩ ha23h hb23h hK3h hr
  have e2 : gg_mcell V f u0 u1 (i + 2 + 1)
      = gamma4fgcyP25 Y a23 (dist u0 (f (i + 3 + 1))) K2 (dist u1 (f (i + 3 + 1))) b23 lmfun :=
    GG_MCELL_QUARTER V u0 u1 w0 4 f (i + 2 + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey h4i3
      ⟨ha23h, hb23h⟩ hdK1 hdK2 hK2h hr
  have hpg := (real_periodic_data V u0 u1 f 4 hper).2.1
  have hpa := (real_periodic_data V u0 u1 f 4 hper).1
  have hsg := periodic_sum hpg (by norm_num) i
  have hsa := periodic_sum hpa (by norm_num) i
  have hr4 : Finset.range 4 = Finset.Icc 0 3 := by
    ext x
    simp only [Finset.mem_range, Finset.mem_Icc]
    omega
  have hs4 : ∑ x ∈ Finset.Icc i (i + 3), gg_mcell V f u0 u1 x
      = gg_mcell V f u0 u1 i + gg_mcell V f u0 u1 (i + 1)
        + gg_mcell V f u0 u1 (i + 1 + 1) + gg_mcell V f u0 u1 (i + 2 + 1) := by
    rw [Finset.sum_Icc_succ_top (show i ≤ i + 2 + 1 by omega),
      Finset.sum_Icc_succ_top (show i ≤ i + 1 + 1 by omega),
      Finset.sum_Icc_succ_top (show i ≤ i + 0 + 1 by omega),
      Finset.Icc_self, Finset.sum_singleton]
  have hsa4 : ∑ x ∈ Finset.Icc i (i + 3), azim_mcell V f u0 u1 x
      = azim_mcell V f u0 u1 i + azim_mcell V f u0 u1 (i + 1)
        + azim_mcell V f u0 u1 (i + 1 + 1) + azim_mcell V f u0 u1 (i + 2 + 1) := by
    rw [Finset.sum_Icc_succ_top (show i ≤ i + 2 + 1 by omega),
      Finset.sum_Icc_succ_top (show i ≤ i + 1 + 1 by omega),
      Finset.sum_Icc_succ_top (show i ≤ i + 0 + 1 by omega),
      Finset.Icc_self, Finset.sum_singleton]
  have hsuma := real_model_sum_azim V u0 u1 w0 4 f hnl hn hp hs hsize h0 h1 hper hnc hcey hr
  rw [← hr4, ← hsa] at hsuma
  have e3' : 4 - 1 + i = i + 3 := by omega
  rw [e3'] at hsuma
  rw [hsa4] at hsuma
  have hd1 := c_4_azim_mcell_dih_y V u0 u1 w0 4 f i hn hp hs hsize h0 h1 hper hnc hcey hr h4i
  have hd1' := c_4_azim_mcell_dih_y V u0 u1 w0 4 f (i + 1) hn hp hs hsize h0 h1 hper hnc hcey
    hr h4i1
  have hd2' := c_4_azim_mcell_dih_y V u0 u1 w0 4 f (i + 1 + 1) hn hp hs hsize h0 h1 hper hnc
    hcey hr h4i2
  have hd3' := c_4_azim_mcell_dih_y V u0 u1 w0 4 f (i + 2 + 1) hn hp hs hsize h0 h1 hper hnc
    hcey hr h4i3
  rw [hd1, hd1', hd2', hd3'] at hsuma
  simp only [hf4] at hsuma
  rw [← hYdef, ← ha12, ← ha14, ← ha23, ← ha34, ← hb12, ← hb14, ← hb23, ← hb34, ← hC1def,
    ← hK3def, ← hK4def, hK2e] at hsuma
  have hdih : dihY Y a12 a14 C1 b14 b12 + dihY Y a23 a12 K2 b12 b23
      + dihY Y a34 a23 K3 b23 b34 + dihY Y a14 a34 K4 b34 b14 = 2 * Real.pi := by
    linarith only [hsuma]
  rw [← hr4, ← hsg, e3', hs4, eβ, e4, e3, e2]
  simp only [hf4]
  rw [← ha12, ← hb12]
  simp only [hgam]
  have hm12l : 2 ≤ (a12 + b12) / 2 := by linarith only [ha12l, hb12l]
  have hm12u : (a12 + b12) / 2 ≤ 2 * hminus := by linarith only [ha12u, hb12u]
  have hm23l : 2 ≤ (a23 + b23) / 2 := by linarith only [ha23l, hb23l]
  have hm23u : (a23 + b23) / 2 ≤ 2 * hminus := by linarith only [ha23u, hb23u]
  have hm34l : 2 ≤ (a34 + b34) / 2 := by linarith only [ha34l, hb34l]
  have hm34u : (a34 + b34) / 2 ≤ 2 * hminus := by linarith only [ha34u, hb34u]
  have hm14l : 2 ≤ (a14 + b14) / 2 := by linarith only [ha14l, hb14l]
  have hm14u : (a14 + b14) / 2 ≤ 2 * hminus := by linarith only [ha14u, hb14u]
  let leaf {τ c1 c2 c3 c4 b1 b2 b3 b4 d1 d2 d3 d4 yl yh cl ch k2l k2h k3l k3h k4l k4h : ℝ}
      (g0 : ∀ y1 y12 y23 y34 y41 : ℝ, yl ≤ y1 → y1 ≤ yh → 2 ≤ y12 → y12 ≤ 2 * hminus →
        2 ≤ y23 → y23 ≤ 2 * hminus → 2 ≤ y34 → y34 ≤ 2 * hminus → 2 ≤ y41 → y41 ≤ 2 * hminus →
        2 * Real.pi * τ + (b1 + b2 + b3 + b4) * y1 + 2 * (c1 + c2) * y12 + 2 * (c2 + c3) * y23 +
        2 * (c3 + c4) * y34 + 2 * (c4 + c1) * y41 + (d1 + d2 + d3 + d4) < 0)
      (g1 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, yl ≤ y1 → y1 ≤ yh → 2 ≤ y2 → y2 ≤ 2 * hminus →
        2 ≤ y3 → y3 ≤ 2 * hminus → cl ≤ y4 → y4 ≤ ch → 2 ≤ y5 → y5 ≤ 2 * hminus →
        2 ≤ y6 → y6 ≤ 2 * hminus → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 +
        (bump (y1 / 2) - bump (y4 / 2)) + τ * dihY y1 y2 y3 y4 y5 y6 + b1 * y1 +
        c1 * (y2 + y3 + y5 + y6) + d1 > 0)
      (g2 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, yl ≤ y1 → y1 ≤ yh → 2 ≤ y2 → y2 ≤ 2 * hminus →
        2 ≤ y3 → y3 ≤ 2 * hminus → k2l ≤ y4 → y4 ≤ k2h → 2 ≤ y5 → y5 ≤ 2 * hminus →
        2 ≤ y6 → y6 ≤ 2 * hminus → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
        τ * dihY y1 y2 y3 y4 y5 y6 + b2 * y1 + c2 * (y2 + y3 + y5 + y6) + d2 > 0)
      (g3 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, yl ≤ y1 → y1 ≤ yh → 2 ≤ y2 → y2 ≤ 2 * hminus →
        2 ≤ y3 → y3 ≤ 2 * hminus → k3l ≤ y4 → y4 ≤ k3h → 2 ≤ y5 → y5 ≤ 2 * hminus →
        2 ≤ y6 → y6 ≤ 2 * hminus → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
        τ * dihY y1 y2 y3 y4 y5 y6 + b3 * y1 + c3 * (y2 + y3 + y5 + y6) + d3 > 0)
      (g4 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, yl ≤ y1 → y1 ≤ yh → 2 ≤ y2 → y2 ≤ 2 * hminus →
        2 ≤ y3 → y3 ≤ 2 * hminus → k4l ≤ y4 → y4 ≤ k4h → 2 ≤ y5 → y5 ≤ 2 * hminus →
        2 ≤ y6 → y6 ≤ 2 * hminus → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
        τ * dihY y1 y2 y3 y4 y5 y6 + b4 * y1 + c4 * (y2 + y3 + y5 + y6) + d4 > 0)
      (hyl : yl ≤ Y) (hyh : Y ≤ yh) (hcl : cl ≤ C1) (hch : C1 ≤ ch)
      (hk2l : k2l ≤ K2) (hk2h : K2 ≤ k2h) (hk3l : k3l ≤ K3) (hk3h : K3 ≤ k3h)
      (hk4l : k4l ≤ K4) (hk4h : K4 ≤ k4h) :
      0 ≤ gamma4fgcy Y a12 a14 C1 b14 b12 lmfun / 2 + bump (Y / 2) - bump (C1 / 2) +
        gamma4fgcy Y a14 a34 K4 b34 b14 lmfun + gamma4fgcy Y a34 a23 K3 b23 b34 lmfun +
        gamma4fgcy Y a23 a12 K2 b12 b23 lmfun := by
    have key := ox3q1h_merge_combine hdih
      (g1 Y a12 a14 C1 b14 b12 hyl hyh ha12l ha12u ha14l ha14u hcl hch hb14l hb14u hb12l hb12u)
      (g2 Y a23 a12 K2 b12 b23 hyl hyh ha23l ha23u ha12l ha12u hk2l hk2h hb12l hb12u hb23l hb23u)
      (g3 Y a34 a23 K3 b23 b34 hyl hyh ha34l ha34u ha23l ha23u hk3l hk3h hb23l hb23u hb34l hb34u)
      (g4 Y a14 a34 K4 b34 b14 hyl hyh ha14l ha14u ha34l ha34u hk4l hk4h hb34l hb34u hb14l hb14u)
      (g0 Y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2) ((a14 + b14) / 2) hyl hyh hm12l hm12u hm23l hm23u hm34l hm34u hm14l hm14u)
      rfl rfl rfl rfl
    linarith [key]
  rcases le_total (2 * Kepler.Text.h0) (Y) with hY0 | hY0
  · rcases le_total (2 * Kepler.Text.h0) (C1) with hC0 | hC0
    · rcases le_total (hminus + 1) (K4) with hK4a | hK4a
      · exact leaf g8_0 g8_1 g8_2 g8_3 g8_4 hY0 hYh hC0 hC1h hK2l hK2u hK3l hK3u hK4a hK4u
      · rcases le_total (hminus + 1) (K3) with hK3a | hK3a
        · exact leaf g9_0 g9_1 g9_2 g9_3 g9_4 hY0 hYh hC0 hC1h hK2l hK2u hK3a hK3u hK4l hK4a
        · rcases le_total (hminus + 1) (K2) with hK2a | hK2a
          · exact leaf g10_0 g10_1 g10_2 g10_3 g10_4 hY0 hYh hC0 hC1h hK2a hK2u hK3l hK3a hK4l hK4a
          · rcases le_total (Kepler.Text.h0 + hplus) (Y) with hYa | hYa
            · rcases le_total (1 * Kepler.Text.h0 / 2 + 3 * hplus / 2) (Y) with hYb | hYb
              · rcases le_total (1 * hminus / 2 + 3 / 2) (K4) with hK4b | hK4b
                · exact leaf g11_0 g11_1 g11_2 g11_3 g11_4 hYa hYh hC0 hC1h hK2l hK2a hK3l hK3a hK4b hK4a
                · rcases le_total (1 * hminus / 2 + 3 / 2) (K3) with hK3b | hK3b
                  · exact leaf g12_0 g12_1 g12_2 g12_3 g12_4 hYa hYh hC0 hC1h hK2l hK2a hK3b hK3a hK4l hK4b
                  · rcases le_total (1 * hminus / 2 + 3 / 2) (K2) with hK2b | hK2b
                    · exact leaf g13_0 g13_1 g13_2 g13_3 g13_4 hYa hYh hC0 hC1h hK2b hK2a hK3l hK3b hK4l hK4b
                    · rcases le_total (Kepler.Text.h0 + hplus) (C1) with hC1a | hC1a
                      · exact leaf g14_0 g14_1 g14_2 g14_3 g14_4 hYa hYh hC1a hC1h hK2l hK2b hK3l hK3b hK4l hK4b
                      · exact leaf g15_0 g15_1 g15_2 g15_3 g15_4 hYb hYh hC0 hC1a hK2l hK2b hK3l hK3b hK4l hK4b
              · rcases le_total (1 * hminus / 2 + 3 / 2) (K4) with hK4b | hK4b
                · exact leaf g11_0 g11_1 g11_2 g11_3 g11_4 hYa hYh hC0 hC1h hK2l hK2a hK3l hK3a hK4b hK4a
                · rcases le_total (1 * hminus / 2 + 3 / 2) (K3) with hK3b | hK3b
                  · exact leaf g12_0 g12_1 g12_2 g12_3 g12_4 hYa hYh hC0 hC1h hK2l hK2a hK3b hK3a hK4l hK4b
                  · rcases le_total (1 * hminus / 2 + 3 / 2) (K2) with hK2b | hK2b
                    · exact leaf g13_0 g13_1 g13_2 g13_3 g13_4 hYa hYh hC0 hC1h hK2b hK2a hK3l hK3b hK4l hK4b
                    · rcases le_total (Kepler.Text.h0 + hplus) (C1) with hC1a | hC1a
                      · exact leaf g14_0 g14_1 g14_2 g14_3 g14_4 hYa hYh hC1a hC1h hK2l hK2b hK3l hK3b hK4l hK4b
                      · rcases le_total (1 * hminus / 4 + 7 / 4) (K4) with hK4c | hK4c
                        · exact leaf g16_0 g16_1 g16_2 g16_3 g16_4 hYa hYb hC0 hC1a hK2l hK2b hK3l hK3b hK4c hK4b
                        · rcases le_total (1 * hminus / 4 + 7 / 4) (K3) with hK3c | hK3c
                          · exact leaf g17_0 g17_1 g17_2 g17_3 g17_4 hYa hYb hC0 hC1a hK2l hK2b hK3c hK3b hK4l hK4c
                          · rcases le_total (1 * hminus / 4 + 7 / 4) (K2) with hK2c | hK2c
                            · exact leaf g18_0 g18_1 g18_2 g18_3 g18_4 hYa hYb hC0 hC1a hK2c hK2b hK3l hK3c hK4l hK4c
                            · rcases le_total (3 * Kepler.Text.h0 / 4 + 5 * hplus / 4) (Y) with hYc | hYc
                              · exact leaf g19_0 g19_1 g19_2 g19_3 g19_4 hYc hYb hC0 hC1a hK2l hK2c hK3l hK3c hK4l hK4c
                              · rcases le_total (3 * Kepler.Text.h0 / 2 + 1 * hplus / 2) (C1) with hC1b | hC1b
                                · exact leaf g20_0 g20_1 g20_2 g20_3 g20_4 hYa hYc hC1b hC1a hK2l hK2c hK3l hK3c hK4l hK4c
                                · exact leaf g21_0 g21_1 g21_2 g21_3 g21_4 hYa hYc hC0 hC1b hK2l hK2c hK3l hK3c hK4l hK4c
            · rcases le_total (1 * hminus / 2 + 3 / 2) (K4) with hK4b | hK4b
              · exact leaf g22_0 g22_1 g22_2 g22_3 g22_4 hY0 hYa hC0 hC1h hK2l hK2a hK3l hK3a hK4b hK4a
              · rcases le_total (1 * hminus / 2 + 3 / 2) (K3) with hK3b | hK3b
                · exact leaf g23_0 g23_1 g23_2 g23_3 g23_4 hY0 hYa hC0 hC1h hK2l hK2a hK3b hK3a hK4l hK4b
                · rcases le_total (1 * hminus / 2 + 3 / 2) (K2) with hK2b | hK2b
                  · exact leaf g24_0 g24_1 g24_2 g24_3 g24_4 hY0 hYa hC0 hC1h hK2b hK2a hK3l hK3b hK4l hK4b
                  · rcases le_total (Kepler.Text.h0 + hplus) (C1) with hC1a | hC1a
                    · rcases le_total (3 * Kepler.Text.h0 / 2 + 1 * hplus / 2) (Y) with hYa2 | hYa2
                      · exact leaf g25_0 g25_1 g25_2 g25_3 g25_4 hYa2 hYa hC1a hC1h hK2l hK2b hK3l hK3b hK4l hK4b
                      · rcases le_total (1 * hminus / 4 + 7 / 4) (K4) with hK4c | hK4c
                        · exact leaf g26_0 g26_1 g26_2 g26_3 g26_4 hY0 hYa2 hC1a hC1h hK2l hK2b hK3l hK3b hK4c hK4b
                        · rcases le_total (1 * hminus / 4 + 7 / 4) (K3) with hK3c | hK3c
                          · exact leaf g27_0 g27_1 g27_2 g27_3 g27_4 hY0 hYa2 hC1a hC1h hK2l hK2b hK3c hK3b hK4l hK4c
                          · rcases le_total (1 * hminus / 4 + 7 / 4) (K2) with hK2c | hK2c
                            · exact leaf g28_0 g28_1 g28_2 g28_3 g28_4 hY0 hYa2 hC1a hC1h hK2c hK2b hK3l hK3c hK4l hK4c
                            · rcases le_total (1 * Kepler.Text.h0 / 2 + 3 * hplus / 2) (C1) with hC1c | hC1c
                              · rcases le_total (7 * Kepler.Text.h0 / 4 + 1 * hplus / 4) (Y) with hYd | hYd
                                · exact leaf g29_0 g29_1 g29_2 g29_3 g29_4 hYd hYa2 hC1c hC1h hK2l hK2c hK3l hK3c hK4l hK4c
                                · exact leaf g30_0 g30_1 g30_2 g30_3 g30_4 hY0 hYd hC1c hC1h hK2l hK2c hK3l hK3c hK4l hK4c
                              · exact leaf g31_0 g31_1 g31_2 g31_3 g31_4 hY0 hYa2 hC1a hC1c hK2l hK2c hK3l hK3c hK4l hK4c
                    · exact leaf g32_0 g32_1 g32_2 g32_3 g32_4 hY0 hYa hC0 hC1a hK2l hK2b hK3l hK3b hK4l hK4b
    · rcases le_total (hminus + 1) (K4) with hK4a | hK4a
      · exact leaf g33_0 g33_1 g33_2 g33_3 g33_4 hY0 hYh hC1l hC0 hK2l hK2u hK3l hK3u hK4a hK4u
      · rcases le_total (hminus + 1) (K3) with hK3a | hK3a
        · exact leaf g34_0 g34_1 g34_2 g34_3 g34_4 hY0 hYh hC1l hC0 hK2l hK2u hK3a hK3u hK4l hK4a
        · rcases le_total (hminus + 1) (K2) with hK2a | hK2a
          · exact leaf g35_0 g35_1 g35_2 g35_3 g35_4 hY0 hYh hC1l hC0 hK2a hK2u hK3l hK3a hK4l hK4a
          · rcases le_total (Kepler.Text.h0 + hplus) (Y) with hYa | hYa
            · rcases le_total (1 * Kepler.Text.h0 / 2 + 3 * hplus / 2) (Y) with hYb | hYb
              · rcases le_total (1 * hminus / 2 + 3 / 2) (K4) with hK4b | hK4b
                · exact leaf g36_0 g36_1 g36_2 g36_3 g36_4 hYa hYh hC1l hC0 hK2l hK2a hK3l hK3a hK4b hK4a
                · rcases le_total (1 * hminus / 2 + 3 / 2) (K3) with hK3b | hK3b
                  · exact leaf g37_0 g37_1 g37_2 g37_3 g37_4 hYa hYh hC1l hC0 hK2l hK2a hK3b hK3a hK4l hK4b
                  · rcases le_total (1 * hminus / 2 + 3 / 2) (K2) with hK2b | hK2b
                    · exact leaf g38_0 g38_1 g38_2 g38_3 g38_4 hYa hYh hC1l hC0 hK2b hK2a hK3l hK3b hK4l hK4b
                    · exact leaf g39_0 g39_1 g39_2 g39_3 g39_4 hYb hYh hC1l hC0 hK2l hK2b hK3l hK3b hK4l hK4b
              · rcases le_total (1 * hminus / 2 + 3 / 2) (K4) with hK4b | hK4b
                · exact leaf g36_0 g36_1 g36_2 g36_3 g36_4 hYa hYh hC1l hC0 hK2l hK2a hK3l hK3a hK4b hK4a
                · rcases le_total (1 * hminus / 2 + 3 / 2) (K3) with hK3b | hK3b
                  · exact leaf g37_0 g37_1 g37_2 g37_3 g37_4 hYa hYh hC1l hC0 hK2l hK2a hK3b hK3a hK4l hK4b
                  · rcases le_total (1 * hminus / 2 + 3 / 2) (K2) with hK2b | hK2b
                    · exact leaf g38_0 g38_1 g38_2 g38_3 g38_4 hYa hYh hC1l hC0 hK2b hK2a hK3l hK3b hK4l hK4b
                    · rcases le_total (1 * hminus / 4 + 7 / 4) (K4) with hK4c | hK4c
                      · exact leaf g40_0 g40_1 g40_2 g40_3 g40_4 hYa hYb hC1l hC0 hK2l hK2b hK3l hK3b hK4c hK4b
                      · rcases le_total (1 * hminus / 4 + 7 / 4) (K3) with hK3c | hK3c
                        · exact leaf g41_0 g41_1 g41_2 g41_3 g41_4 hYa hYb hC1l hC0 hK2l hK2b hK3c hK3b hK4l hK4c
                        · rcases le_total (1 * hminus / 4 + 7 / 4) (K2) with hK2c | hK2c
                          · exact leaf g42_0 g42_1 g42_2 g42_3 g42_4 hYa hYb hC1l hC0 hK2c hK2b hK3l hK3c hK4l hK4c
                          · rcases le_total (3 * Kepler.Text.h0 / 4 + 5 * hplus / 4) (Y) with hYc | hYc
                            · exact leaf g43_0 g43_1 g43_2 g43_3 g43_4 hYc hYb hC1l hC0 hK2l hK2c hK3l hK3c hK4l hK4c
                            · exact leaf g44_0 g44_1 g44_2 g44_3 g44_4 hYa hYc hC1l hC0 hK2l hK2c hK3l hK3c hK4l hK4c
            · exact leaf g45_0 g45_1 g45_2 g45_3 g45_4 hY0 hYa hC1l hC0 hK2l hK2a hK3l hK3a hK4l hK4a
  · rcases le_total (2 * Kepler.Text.h0) (C1) with hC0 | hC0
    · rcases le_total (hminus + 1) (K4) with hK4a | hK4a
      · exact leaf g0_0 g0_1 g0_2 g0_3 g0_4 hYl hY0 hC0 hC1h hK2l hK2u hK3l hK3u hK4a hK4u
      · rcases le_total (hminus + 1) (K3) with hK3a | hK3a
        · exact leaf g1_0 g1_1 g1_2 g1_3 g1_4 hYl hY0 hC0 hC1h hK2l hK2u hK3a hK3u hK4l hK4a
        · rcases le_total (hminus + 1) (K2) with hK2a | hK2a
          · exact leaf g2_0 g2_1 g2_2 g2_3 g2_4 hYl hY0 hC0 hC1h hK2a hK2u hK3l hK3a hK4l hK4a
          · exact leaf g3_0 g3_1 g3_2 g3_3 g3_4 hYl hY0 hC0 hC1h hK2l hK2a hK3l hK3a hK4l hK4a
    · rcases le_total (hminus + 1) (K4) with hK4a | hK4a
      · exact leaf g4_0 g4_1 g4_2 g4_3 g4_4 hYl hY0 hC1l hC0 hK2l hK2u hK3l hK3u hK4a hK4u
      · rcases le_total (hminus + 1) (K3) with hK3a | hK3a
        · exact leaf g5_0 g5_1 g5_2 g5_3 g5_4 hYl hY0 hC1l hC0 hK2l hK2u hK3a hK3u hK4l hK4a
        · rcases le_total (hminus + 1) (K2) with hK2a | hK2a
          · exact leaf g6_0 g6_1 g6_2 g6_3 g6_4 hYl hY0 hC1l hC0 hK2a hK2u hK3l hK3a hK4l hK4a
          · exact leaf g7_0 g7_1 g7_2 g7_3 g7_4 hYl hY0 hC1l hC0 hK2l hK2a hK3l hK3a hK4l hK4a

theorem p25m_dihY_rev (a b c d e f : ℝ) :
    dihY a b c d e f = dihY a f e d c b := by
  unfold dihY dihXf
  have h1 : deltaX (a * a) (f * f) (e * e) (d * d) (c * c) (b * b)
      = deltaX (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) := by
    simp only [deltaX]; ring
  have h2 : deltaX4 (a * a) (f * f) (e * e) (d * d) (c * c) (b * b)
      = deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f) := by
    simp only [deltaX4]; ring
  simp only [h1, h2]

theorem p25m_cc3_wit (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (hno4 : ¬ cc_4 V u0 u1 f i) :
    ccKe V [u0, u1, f i] = 3 ∧
      leaf V [u0, u1, f i] ∧
      barV V 3 (ccUh V [u0, u1, f i]) ∧
      ccUh V [u0, u1, f i] =
        [(ccUh V [u0, u1, f i]).getD 0 0, (ccUh V [u0, u1, f i]).getD 1 0,
          (ccUh V [u0, u1, f i]).getD 2 0, (ccUh V [u0, u1, f i]).getD 3 0] ∧
      (ccUh V [u0, u1, f i]).getD 0 0 = u0 ∧
      (ccUh V [u0, u1, f i]).getD 1 0 = u1 ∧
      (ccUh V [u0, u1, f i]).getD 2 0 = f i ∧
      ccCell V [u0, u1, f i] = mcell 3 V (ccUh V [u0, u1, f i]) ∧
      ¬ nullSet (ccCell V [u0, u1, f i]) := by
  have hd := NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i hp hs
    hr hnc rfl hn hno4
  obtain ⟨-, hk3, -, -, -⟩ := hd
  have hk3' : ccKe V [u0, u1, f i] = 3 := hk3
  have hmem := LEAF_RANK_S_LEAF V [u0, u1] w0 n f i hr
  have hleaf : leaf V [u0, u1, f i] := by
    have h2 := hmem
    simp only [s_leaf, Set.mem_setOf_eq] at h2
    exact h2.1
  have hbar : barV V 3 (ccUh V [u0, u1, f i]) :=
    (Classical.choose_spec (cc_uh_exists V [u0, u1, f i]) hp hs hleaf).1
  have htr : truncateSimplex 2 (ccUh V [u0, u1, f i]) = [u0, u1, f i] :=
    (Classical.choose_spec (cc_uh_exists V [u0, u1, f i]) hp hs hleaf).2.1
  have hlist := LIST_OF_CC_UH (V := V) (ul := [u0, u1, f i]) hs hp hleaf
  have htrI := htr
  rw [hlist, (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2] at htrI
  obtain ⟨e0, e12⟩ := List.cons.inj htrI
  obtain ⟨e1, e2t⟩ := List.cons.inj e12
  obtain ⟨e2, -⟩ := List.cons.inj e2t
  refine ⟨hk3', hleaf, hbar, hlist, e0, e1, e2, ?_,
    CC_CELL_NOT_NULLSET (V := V) (ul := [u0, u1, f i]) hp hs hleaf⟩
  unfold ccCell
  rw [hk3']

theorem p25m_cc3_wit_b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (hno4 : ¬ cc_4 V u0 u1 f i) :
    ccKe V [u1, u0, f (i + 1)] = 3 ∧
      leaf V [u1, u0, f (i + 1)] ∧
      barV V 3 (ccUh V [u1, u0, f (i + 1)]) ∧
      ccUh V [u1, u0, f (i + 1)] =
        [(ccUh V [u1, u0, f (i + 1)]).getD 0 0, (ccUh V [u1, u0, f (i + 1)]).getD 1 0,
          (ccUh V [u1, u0, f (i + 1)]).getD 2 0, (ccUh V [u1, u0, f (i + 1)]).getD 3 0] ∧
      (ccUh V [u1, u0, f (i + 1)]).getD 0 0 = u1 ∧
      (ccUh V [u1, u0, f (i + 1)]).getD 1 0 = u0 ∧
      (ccUh V [u1, u0, f (i + 1)]).getD 2 0 = f (i + 1) ∧
      ccCell V [u1, u0, f (i + 1)] = mcell 3 V (ccUh V [u1, u0, f (i + 1)]) ∧
      ¬ nullSet (ccCell V [u1, u0, f (i + 1)]) := by
  have hd := NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i hp hs
    hr hnc rfl hn hno4
  obtain ⟨hk3b, -, -, -, -⟩ := hd
  have hk3b' : ccKe V [u1, u0, f (i + 1)] = 3 := hk3b
  have hmemB := LEAF_RANK_S_LEAF V [u0, u1] w0 n f (i + 1) hr
  have hleafB : leaf V [u1, u0, f (i + 1)] := by
    have h2 : f (i + 1) ∈ s_leaf V [u1, u0] := by
      rw [S_LEAF_SYM V u0 u1 hp hs]
      exact hmemB
    have h3 := h2
    simp only [s_leaf, Set.mem_setOf_eq] at h3
    exact h3.1
  have hbarB : barV V 3 (ccUh V [u1, u0, f (i + 1)]) :=
    (Classical.choose_spec (cc_uh_exists V [u1, u0, f (i + 1)]) hp hs hleafB).1
  have htrB : truncateSimplex 2 (ccUh V [u1, u0, f (i + 1)]) = [u1, u0, f (i + 1)] :=
    (Classical.choose_spec (cc_uh_exists V [u1, u0, f (i + 1)]) hp hs hleafB).2.1
  have hlistB := LIST_OF_CC_UH (V := V) (ul := [u1, u0, f (i + 1)]) hs hp hleafB
  have htrI := htrB
  rw [hlistB, (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2] at htrI
  obtain ⟨e0, e12⟩ := List.cons.inj htrI
  obtain ⟨e1, e2t⟩ := List.cons.inj e12
  obtain ⟨e2, -⟩ := List.cons.inj e2t
  refine ⟨hk3b', hleafB, hbarB, hlistB, e0, e1, e2, ?_,
    CC_CELL_NOT_NULLSET (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB⟩
  unfold ccCell
  rw [hk3b']

theorem mcell3_gammaX_gamma3f (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n)
    (hn : 1 < n) (hno4 : ¬ cc_4 V u0 u1 f i) :
    gammaX V (ccCell V [u0, u1, f i]) lmfun =
      gamma3f (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) (Real.sqrt 2) lmfun := by

  obtain ⟨-, hleaf, hbar, hlist, e0, e1, e2, hcell, hnn⟩ :=
    p25m_cc3_wit V u0 u1 w0 n f i hp hs hr hnc hn hno4
  have hres := gammaX_gamma3f (V := V) (X := ccCell V [u0, u1, f i])
    (ul := ccUh V [u0, u1, f i])
    (u0 := (ccUh V [u0, u1, f i]).getD 0 0) (u1 := (ccUh V [u0, u1, f i]).getD 1 0)
    (u2 := (ccUh V [u0, u1, f i]).getD 2 0) (u3 := (ccUh V [u0, u1, f i]).getD 3 0)
    (y4 := dist u1 (f i)) (y5 := dist u0 (f i)) (y6 := dist u0 u1)
    hs hp hbar hcell hnn hlist (by rw [e1, e2]) (by rw [e0, e2]) (by rw [e0, e1])
  exact hres.2.2.2.2.2.2.2.trans (by
    calc gamma3f (dist u1 (f i)) (dist u0 (f i)) (dist u0 u1) (Real.sqrt 2) lmfun
        = gamma3f (dist u0 (f i)) (dist u0 u1) (dist u1 (f i)) (Real.sqrt 2) lmfun :=
          (mi_gamma3f_sym _ _ _).2
      _ = gamma3f (dist u0 u1) (dist u1 (f i)) (dist u0 (f i)) (Real.sqrt 2) lmfun :=
          (mi_gamma3f_sym _ _ _).2
      _ = gamma3f (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) (Real.sqrt 2) lmfun :=
          (mi_gamma3f_sym _ _ _).1)

theorem mcell3_dihX_dih_y (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n)
    (hn : 1 < n) (hno4 : ¬ cc_4 V u0 u1 f i) :
    dihX V (ccCell V [u0, u1, f i]) (u0, u1) =
      dihY (dist u0 u1) (dist u0 (f i)) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
        (dist u1 (f i)) := by

  obtain ⟨-, hleaf, hbar, hlist, e0, e1, e2, hcell, hnn⟩ :=
    p25m_cc3_wit V u0 u1 w0 n f i hp hs hr hnc hn hno4
  have hres := gammaX_gamma3f (V := V) (X := ccCell V [u0, u1, f i])
    (ul := ccUh V [u0, u1, f i])
    (u0 := (ccUh V [u0, u1, f i]).getD 0 0) (u1 := (ccUh V [u0, u1, f i]).getD 1 0)
    (u2 := (ccUh V [u0, u1, f i]).getD 2 0) (u3 := (ccUh V [u0, u1, f i]).getD 3 0)
    (y4 := dist u1 (f i)) (y5 := dist u0 (f i)) (y6 := dist u0 u1)
    hs hp hbar hcell hnn hlist (by rw [e1, e2]) (by rw [e0, e2]) (by rw [e0, e1])
  have dX := hres.2.2.2.2.1
  rw [e0, e1] at dX
  rw [dX]
  exact p25m_dihY_rev _ _ _ _ _ _

theorem mcell3_gammaXb_gamma3f (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n)
    (hn : 1 < n) (hno4 : ¬ cc_4 V u0 u1 f i) :
    gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun =
      gamma3f (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1)))
        (Real.sqrt 2) lmfun := by

  obtain ⟨-, hleafB, hbarB, hlistB, e0, e1, e2, hcellB, hnnB⟩ :=
    p25m_cc3_wit_b V u0 u1 w0 n f i hp hs hr hnc hn hno4
  have hres := gammaX_gamma3f (V := V) (X := ccCell V [u1, u0, f (i + 1)])
    (ul := ccUh V [u1, u0, f (i + 1)])
    (u0 := (ccUh V [u1, u0, f (i + 1)]).getD 0 0)
    (u1 := (ccUh V [u1, u0, f (i + 1)]).getD 1 0)
    (u2 := (ccUh V [u1, u0, f (i + 1)]).getD 2 0)
    (u3 := (ccUh V [u1, u0, f (i + 1)]).getD 3 0)
    (y4 := dist u0 (f (i + 1))) (y5 := dist u1 (f (i + 1))) (y6 := dist u1 u0)
    hs hp hbarB hcellB hnnB hlistB (by rw [e1, e2]) (by rw [e0, e2]) (by rw [e0, e1])
  have hx := hres.2.2.2.2.2.2.2
  rw [dist_comm u1 u0] at hx
  exact hx.trans (by
    calc gamma3f (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) (dist u0 u1) (Real.sqrt 2) lmfun
        = gamma3f (dist u1 (f (i + 1))) (dist u0 u1) (dist u0 (f (i + 1))) (Real.sqrt 2) lmfun :=
          (mi_gamma3f_sym _ _ _).2
      _ = gamma3f (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) (Real.sqrt 2) lmfun :=
          (mi_gamma3f_sym _ _ _).2)

theorem mcell3_dihXb_dih_y (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n)
    (hn : 1 < n) (hno4 : ¬ cc_4 V u0 u1 f i) :
    dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1) =
      dihY (dist u0 u1) (dist u0 (f (i + 1))) (Real.sqrt 2) (Real.sqrt 2)
        (Real.sqrt 2) (dist u1 (f (i + 1))) := by

  obtain ⟨-, hleafB, hbarB, hlistB, e0, e1, e2, hcellB, hnnB⟩ :=
    p25m_cc3_wit_b V u0 u1 w0 n f i hp hs hr hnc hn hno4
  have hu0ne : u0 ≠ u1 := by
    intro h
    apply hnc
    rw [h]
    show Collinear ℝ ({u1, u1, w0} : Set V3)
    have hset : ({u1, u1, w0} : Set V3) = {u1, w0} := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset]
    exact collinear_pair ℝ u1 w0
  have hne : mcell 3 V (ccUh V [u1, u0, f (i + 1)]) ≠ ∅ := by
    intro h0
    apply hnnB
    rw [hcellB, h0]
    exact measure_empty
  have hVXeq : VX V (ccCell V [u1, u0, f (i + 1)]) =
      V ∩ ccCell V [u1, u0, f (i + 1)] :=
    HDTFNFZ (v := u0) hs hp hbarB hcellB hnnB
  have hcap : V ∩ ccCell V [u1, u0, f (i + 1)]
      = setOfList (truncateSimplex 2 (ccUh V [u1, u0, f (i + 1)])) := by
    rw [hcellB]
    exact LEPJBDJ V (ccUh V [u1, u0, f (i + 1)]) 3 hs hp hbarB (by omega) (by omega) hne
  have hsetB : setOfList (truncateSimplex 2 (ccUh V [u1, u0, f (i + 1)]))
      = ({u1, u0, f (i + 1)} : Set V3) := by
    rw [hlistB, (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2, e0, e1, e2]
    ext z
    simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hu0V : u0 ∈ VX V (ccCell V [u1, u0, f (i + 1)]) := by
    rw [hVXeq, hcap, hsetB]
    simp
  have hu1V : u1 ∈ VX V (ccCell V [u1, u0, f (i + 1)]) := by
    rw [hVXeq, hcap, hsetB]
    simp
  have hed : ({u0, u1} : Set V3) ∈ edgeX V (ccCell V [u1, u0, f (i + 1)]) :=
    ⟨u0, u1, rfl, hu0V, hu1V, hu0ne⟩
  have hms : ccCell V [u1, u0, f (i + 1)] ∈ mcellSet V := CC_CELL_IN_MCELL_SET hs hp hleafB
  have dSymm := DIHX_SYM V (ccCell V [u1, u0, f (i + 1)]) u0 u1 hp hs hms hed
  have hres := gammaX_gamma3f (V := V) (X := ccCell V [u1, u0, f (i + 1)])
    (ul := ccUh V [u1, u0, f (i + 1)])
    (u0 := (ccUh V [u1, u0, f (i + 1)]).getD 0 0)
    (u1 := (ccUh V [u1, u0, f (i + 1)]).getD 1 0)
    (u2 := (ccUh V [u1, u0, f (i + 1)]).getD 2 0)
    (u3 := (ccUh V [u1, u0, f (i + 1)]).getD 3 0)
    (y4 := dist u0 (f (i + 1))) (y5 := dist u1 (f (i + 1))) (y6 := dist u1 u0)
    hs hp hbarB hcellB hnnB hlistB (by rw [e1, e2]) (by rw [e0, e2]) (by rw [e0, e1])
  have dXB := hres.2.2.2.2.1
  rw [e0, e1] at dXB
  rw [dSymm, dXB, dist_comm u1 u0]

theorem MCELL3_EDGE_EXPLICIT (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hs : saturated V) (hn : ¬ nullSet (mcell3 V [u0, u1, u2, u3]))
    (hb : barV V 3 [u0, u1, u2, u3]) :
    edgeX V (mcell3 V [u0, u1, u2, u3]) =
      {{u0, u1}, {u0, u2}, {u1, u2}} := by

  have hv1 : voronoiNondg V [u0, u1] := hb.2 [u0, u1] ⟨⟨[u2, u3], rfl⟩, by simp⟩
  have hv0 : voronoiNondg V [u0] := hb.2 [u0] ⟨⟨[u1, u2, u3], rfl⟩, by simp⟩
  have hv2 : voronoiNondg V [u0, u1, u2] := hb.2 [u0, u1, u2] ⟨⟨[u3], rfl⟩, by simp⟩
  have hd01 : u0 ≠ u1 := by
    intro h
    refine p25m_vn_contra hv1 hv0 ?_ ?_
    · rw [← h]; ext z; simp only [setOfList, List.mem_cons, Set.mem_setOf_eq]; tauto
    · simp
  have hd02 : u0 ≠ u2 := by
    intro h
    refine p25m_vn_contra hv2 hv1 ?_ ?_
    · rw [← h]; ext z; simp only [setOfList, List.mem_cons, Set.mem_setOf_eq]; tauto
    · simp
  have hd12 : u1 ≠ u2 := by
    intro h
    refine p25m_vn_contra hv2 hv1 ?_ ?_
    · rw [← h]; ext z; simp only [setOfList, List.mem_cons, Set.mem_setOf_eq]; tauto
    · simp
  have hne : mcell3 V [u0, u1, u2, u3] ≠ ∅ := by
    intro h0
    apply hn
    rw [h0]
    exact measure_empty
  have hVX : VX V (mcell3 V [u0, u1, u2, u3])
      = setOfList (truncateSimplex 2 [u0, u1, u2, u3]) := by
    have h1 : VX V (mcell3 V [u0, u1, u2, u3])
        = V ∩ mcell3 V [u0, u1, u2, u3] :=
      HDTFNFZ (v := u0) (k := 3) hs hp hb rfl hn
    rw [h1, show mcell3 V [u0, u1, u2, u3] = mcell 3 V [u0, u1, u2, u3] from rfl,
      LEPJBDJ V [u0, u1, u2, u3] 3 hs hp hb (by omega) (by omega) hne]
  have htr : setOfList (truncateSimplex 2 [u0, u1, u2, u3]) = ({u0, u1, u2} : Set V3) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
    ext z
    simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hVX3 : ∀ z : V3, z ∈ VX V (mcell3 V [u0, u1, u2, u3]) ↔
      z ∈ ({u0, u1, u2} : Set V3) := by
    intro z
    rw [hVX, htr]
  have pEq : ∀ (p q : V3), ({p, q} : Set V3) = {q, p} := by
    intro p q
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hpair : ∀ p q : V3, p ∈ ({u0, u1, u2} : Set V3) →
      q ∈ ({u0, u1, u2} : Set V3) → p ≠ q →
      ({p, q} : Set V3) = ({u0, u1} : Set V3) ∨ ({p, q} : Set V3) = {u0, u2} ∨
        ({p, q} : Set V3) = {u1, u2} := by
    intro p q hp hq hpq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with ha3 | ha3 | ha3 <;> rcases hq with hb3 | hb3 | hb3
    · exact absurd (ha3.trans hb3.symm) hpq
    · rw [ha3, hb3]; exact Or.inl rfl
    · rw [ha3, hb3]; exact Or.inr (Or.inl rfl)
    · rw [ha3, hb3]; exact Or.inl (pEq u1 u0)
    · exact absurd (ha3.trans hb3.symm) hpq
    · rw [ha3, hb3]; exact Or.inr (Or.inr rfl)
    · rw [ha3, hb3]; exact Or.inr (Or.inl (pEq u2 u0))
    · rw [ha3, hb3]; exact Or.inr (Or.inr (pEq u2 u1))
    · exact absurd (ha3.trans hb3.symm) hpq
  ext e
  simp only [edgeX, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, b, rfl, ha, hbv, hab⟩
    rcases hpair a b ((hVX3 a).mp ha) ((hVX3 b).mp hbv) hab with h | h | h
    · simp only [h]
      exact Set.mem_insert ({u0, u1} : Set V3) _
    · simp only [h]
      exact Set.mem_insert_of_mem (y := ({u0, u1} : Set V3))
        (Set.mem_insert ({u0, u2} : Set V3) _)
    · simp [h]
  · rintro (rfl | rfl | rfl)
    · exact ⟨u0, u1, rfl, (hVX3 u0).mpr (by simp), (hVX3 u1).mpr (by simp), hd01⟩
    · exact ⟨u0, u2, rfl, (hVX3 u0).mpr (by simp), (hVX3 u2).mpr (by simp), hd02⟩
    · exact ⟨u1, u2, rfl, (hVX3 u1).mpr (by simp), (hVX3 u2).mpr (by simp), hd12⟩

private theorem p25w6_wtcount3_core (B : Set (Set V3)) (u0 u1 v1 : V3) (hB : B.Finite)
    (hE0 : ({u0, u1} : Set V3) ∈ B ↔ criticalEdgeY (dist u0 u1))
    (hE1 : ({u0, v1} : Set V3) ∈ B ↔ criticalEdgeY (dist u0 v1))
    (hE2 : ({u1, v1} : Set V3) ∈ B ↔ criticalEdgeY (dist u1 v1))
    (h01 : u0 ≠ u1) (h02 : u0 ≠ v1) (h12 : u1 ≠ v1) :
    Set.ncard (insert ({u0, u1} : Set V3) (insert ({u0, v1} : Set V3)
        (insert ({u1, v1} : Set V3) (∅ : Set (Set V3)))) ∩ B) =
      wtcount3Y (dist u0 u1) (dist u0 v1) (dist u1 v1) := by
  rw [CARD_INSERT_INTER ({u0, u1} : Set V3) (insert ({u0, v1} : Set V3)
    (insert ({u1, v1} : Set V3) (∅ : Set (Set V3)))) B hB]
  rw [hE0]
  have n0 : ({u0, u1} : Set V3) ∉ (insert ({u0, v1} : Set V3)
      (insert ({u1, v1} : Set V3) (∅ : Set (Set V3)))) := by
    simp [Set.pair_eq_pair_iff, ne_comm, eq_comm, h01, h02, h12]
  simp only [n0, not_false_iff, and_true]
  rw [CARD_INSERT_INTER ({u0, v1} : Set V3) (insert ({u1, v1} : Set V3)
    (∅ : Set (Set V3))) B hB]
  rw [hE1]
  have n1 : ({u0, v1} : Set V3) ∉ (insert ({u1, v1} : Set V3)
      (∅ : Set (Set V3))) := by
    simp [Set.pair_eq_pair_iff, ne_comm, eq_comm, h01, h02, h12]
  simp only [n1, not_false_iff, and_true]
  rw [CARD_INSERT_INTER ({u1, v1} : Set V3) (∅ : Set (Set V3)) B hB]
  rw [hE2]
  have n2 : ({u1, v1} : Set V3) ∉ (∅ : Set (Set V3)) := by simp
  simp only [n2, not_false_iff, and_true]
  simp only [Set.empty_inter, Set.ncard_empty]
  unfold wtcount3Y
  split_ifs <;> omega

theorem p25w6_weight3_core (V : Set V3) (u0 u1 v1 v2 : V3)
    (hp : Packing V) (hs : saturated V)
    (hnu : ¬ nullSet (mcell3 V [u0, u1, v1, v2]))
    (hcey : criticalEdgeY (dist u0 u1))
    (he : {u0, u1} ∈ edgeX V (mcell3 V [u0, u1, v1, v2]))
    (hb : barV V 3 [u0, u1, v1, v2]) :
    criticalWeight V (mcell3 V [u0, u1, v1, v2]) =
      1 / (wtcount3Y (dist u0 u1) (dist u0 v1) (dist u1 v1)) := by

  have hv01 : voronoiNondg V [u0, u1] := hb.2 [u0, u1] ⟨⟨[v1, v2], rfl⟩, by simp⟩
  have hv012 : voronoiNondg V [u0, u1, v1] := hb.2 [u0, u1, v1] ⟨⟨[v2], rfl⟩, by simp⟩
  have h01 : u0 ≠ u1 := by
    intro h
    rw [h] at he
    simp only [edgeX, Set.mem_setOf_eq] at he
    obtain ⟨a, b, hpe, -, -, hne⟩ := he
    have h2 : ({a, b} : Set V3) = {u1} := by rw [← hpe]; ext z; simp
    have ha : a = u1 :=
      Set.mem_singleton_iff.1 (by rw [← h2]; exact Set.mem_insert a _)
    have hbq : b = u1 := Set.mem_singleton_iff.1 (by rw [← h2]; simp)
    exact hne (ha.trans hbq.symm)
  have h02 : u0 ≠ v1 := by
    intro h
    refine p25m_vn_contra hv012 hv01 ?_ ?_
    · rw [← h]
      ext z
      simp only [setOfList, List.mem_cons, Set.mem_setOf_eq]
      tauto
    · simp
  have h12 : u1 ≠ v1 := by
    intro h
    refine p25m_vn_contra hv012 hv01 ?_ ?_
    · rw [← h]
      ext z
      simp only [setOfList, List.mem_cons, Set.mem_setOf_eq]
      tauto
    · simp

  have hE := MCELL3_EDGE_EXPLICIT V u0 u1 v1 v2 hp hs hnu hb

  have hE0 : ({u0, u1} : Set V3) ∈ criticalEdgeX V (mcell3 V [u0, u1, v1, v2]) ↔
      criticalEdgeY (dist u0 u1) := by
    constructor
    · intro hm
      simp only [criticalEdgeX, Set.mem_setOf_eq] at hm
      obtain ⟨p, q, hpg, -, hlo, hhi⟩ := hm
      have m0 : u0 ∈ ({p, q} : Set V3) := by rw [← hpg]; simp
      have m1 : u1 ∈ ({p, q} : Set V3) := by rw [← hpg]; simp
      rcases Set.mem_insert_iff.1 m0 with rfl | rfl <;>
        rcases Set.mem_insert_iff.1 m1 with rfl | rfl
      · exact absurd rfl h01
      · rw [HL_2 u0 u1] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      · rw [HL_2 u1 u0, dist_comm u1 u0] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      · exact absurd rfl h01
    · intro hc
      obtain ⟨hc1, hc2⟩ := hc
      refine ⟨u0, u1, rfl, ?_, ?_, ?_⟩
      · rw [hE]
        exact Set.mem_insert ({u0, u1} : Set V3) _
      · rw [HL_2 u0 u1]; linarith
      · rw [HL_2 u0 u1]; linarith
  have hE1 : ({u0, v1} : Set V3) ∈ criticalEdgeX V (mcell3 V [u0, u1, v1, v2]) ↔
      criticalEdgeY (dist u0 v1) := by
    constructor
    · intro hm
      simp only [criticalEdgeX, Set.mem_setOf_eq] at hm
      obtain ⟨p, q, hpg, -, hlo, hhi⟩ := hm
      have m0 : u0 ∈ ({p, q} : Set V3) := by rw [← hpg]; simp
      have m1 : v1 ∈ ({p, q} : Set V3) := by rw [← hpg]; simp
      rcases Set.mem_insert_iff.1 m0 with rfl | rfl <;>
        rcases Set.mem_insert_iff.1 m1 with rfl | rfl
      · exact absurd rfl h02
      · rw [HL_2 u0 v1] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      · rw [HL_2 v1 u0, dist_comm v1 u0] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      · exact absurd rfl h02
    · intro hc
      obtain ⟨hc1, hc2⟩ := hc
      refine ⟨u0, v1, rfl, ?_, ?_, ?_⟩
      · rw [hE]
        exact Set.mem_insert_of_mem ({u0, u1} : Set V3)
          (Set.mem_insert ({u0, v1} : Set V3) _)
      · rw [HL_2 u0 v1]; linarith
      · rw [HL_2 u0 v1]; linarith
  have hE2 : ({u1, v1} : Set V3) ∈ criticalEdgeX V (mcell3 V [u0, u1, v1, v2]) ↔
      criticalEdgeY (dist u1 v1) := by
    constructor
    · intro hm
      simp only [criticalEdgeX, Set.mem_setOf_eq] at hm
      obtain ⟨p, q, hpg, -, hlo, hhi⟩ := hm
      have m1 : u1 ∈ ({p, q} : Set V3) := by rw [← hpg]; simp
      have m2 : v1 ∈ ({p, q} : Set V3) := by rw [← hpg]; simp
      rcases Set.mem_insert_iff.1 m1 with rfl | rfl <;>
        rcases Set.mem_insert_iff.1 m2 with rfl | rfl
      · exact absurd rfl h12
      · rw [HL_2 u1 v1] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      · rw [HL_2 v1 u1, dist_comm v1 u1] at hlo hhi
        exact ⟨by linarith, by linarith⟩
      · exact absurd rfl h12
    · intro hc
      obtain ⟨hc1, hc2⟩ := hc
      refine ⟨u1, v1, rfl, ?_, ?_, ?_⟩
      · rw [hE]
        simp
      · rw [HL_2 u1 v1]; linarith
      · rw [HL_2 u1 v1]; linarith

  have hfin3 : (insert ({u0, u1} : Set V3) (insert ({u0, v1} : Set V3)
      (insert ({u1, v1} : Set V3) (∅ : Set (Set V3))))).Finite := by simp
  have hsub3 : ∀ e ∈ criticalEdgeX V (mcell3 V [u0, u1, v1, v2]),
      e ∈ insert ({u0, u1} : Set V3) (insert ({u0, v1} : Set V3)
        (insert ({u1, v1} : Set V3) (∅ : Set (Set V3)))) := by
    intro e hec
    simp only [criticalEdgeX, Set.mem_setOf_eq] at hec
    obtain ⟨p, q, rfl, hEd, -, -⟩ := hec
    rw [hE] at hEd
    simpa using hEd
  have hBfin : (criticalEdgeX V (mcell3 V [u0, u1, v1, v2])).Finite :=
    hfin3.subset hsub3
  have heq : criticalEdgeX V (mcell3 V [u0, u1, v1, v2]) =
      insert ({u0, u1} : Set V3) (insert ({u0, v1} : Set V3)
        (insert ({u1, v1} : Set V3) (∅ : Set (Set V3)))) ∩
      criticalEdgeX V (mcell3 V [u0, u1, v1, v2]) := by
    ext e
    exact ⟨fun hc => ⟨hsub3 e hc, hc⟩, fun h => h.2⟩
  have hCW : criticalWeight V (mcell3 V [u0, u1, v1, v2]) =
      1 / ((criticalEdgeX V (mcell3 V [u0, u1, v1, v2])).ncard : ℝ) := rfl
  rw [hCW, heq]
  exact congrArg (fun x : ℕ => (1 : ℝ) / (x : ℝ))
    (p25w6_wtcount3_core (criticalEdgeX V (mcell3 V [u0, u1, v1, v2])) u0 u1 v1 hBfin
      hE0 hE1 hE2 h01 h02 h12)

private theorem p25w6_cc3_weight_wit (V : Set V3) (u0 u1 u2 : V3) (u3 : V3)
    (hp : Packing V) (hs : saturated V)
    (hlist : ccUh V [u0, u1, u2] =
      [(ccUh V [u0, u1, u2]).getD 0 0, (ccUh V [u0, u1, u2]).getD 1 0,
        (ccUh V [u0, u1, u2]).getD 2 0, (ccUh V [u0, u1, u2]).getD 3 0])
    (e0 : (ccUh V [u0, u1, u2]).getD 0 0 = u0)
    (e1 : (ccUh V [u0, u1, u2]).getD 1 0 = u1)
    (e2 : (ccUh V [u0, u1, u2]).getD 2 0 = u2)
    (hbar : barV V 3 (ccUh V [u0, u1, u2]))
    (hcell : ccCell V [u0, u1, u2] = mcell 3 V (ccUh V [u0, u1, u2]))
    (hnn : ¬ nullSet (ccCell V [u0, u1, u2]))
    (hcey : criticalEdgeY (dist u0 u1))
    (hd1 : dist u0 u2 < 2 * hminus) (hd2 : dist u1 u2 < 2 * hminus) :
    criticalWeight V (ccCell V [u0, u1, u2]) = 1 := by
  have hnu3 : ¬ nullSet (mcell3 V (ccUh V [u0, u1, u2])) := by
    rw [BumpP4.MCELL3, ← hcell]
    exact hnn

  have hnu3' : ¬ nullSet (mcell3 V [(ccUh V [u0, u1, u2]).getD 0 0,
      (ccUh V [u0, u1, u2]).getD 1 0, (ccUh V [u0, u1, u2]).getD 2 0,
      (ccUh V [u0, u1, u2]).getD 3 0]) := by
    rw [← hlist]
    exact hnu3
  have hcey' : criticalEdgeY (dist ((ccUh V [u0, u1, u2]).getD 0 0)
      ((ccUh V [u0, u1, u2]).getD 1 0)) := by
    rw [e0, e1]
    exact hcey
  have hbar' : barV V 3 [((ccUh V [u0, u1, u2]).getD 0 0), ((ccUh V [u0, u1, u2]).getD 1 0),
      ((ccUh V [u0, u1, u2]).getD 2 0), ((ccUh V [u0, u1, u2]).getD 3 0)] := by
    rw [← hlist]
    exact hbar
  have hEd := MCELL3_EDGE_EXPLICIT V ((ccUh V [u0, u1, u2]).getD 0 0)
    ((ccUh V [u0, u1, u2]).getD 1 0) ((ccUh V [u0, u1, u2]).getD 2 0)
    ((ccUh V [u0, u1, u2]).getD 3 0) hp hs hnu3' hbar'
  have he' : ({((ccUh V [u0, u1, u2]).getD 0 0), ((ccUh V [u0, u1, u2]).getD 1 0)} : Set V3) ∈
      edgeX V (mcell3 V [((ccUh V [u0, u1, u2]).getD 0 0), ((ccUh V [u0, u1, u2]).getD 1 0),
        ((ccUh V [u0, u1, u2]).getD 2 0), ((ccUh V [u0, u1, u2]).getD 3 0)]) := by
    rw [hEd, e0, e1]
    exact Set.mem_insert ({u0, u1} : Set V3) _
  rw [hcell, ← BumpP4.MCELL3, hlist]
  rw [p25w6_weight3_core V ((ccUh V [u0, u1, u2]).getD 0 0)
    ((ccUh V [u0, u1, u2]).getD 1 0) ((ccUh V [u0, u1, u2]).getD 2 0)
    ((ccUh V [u0, u1, u2]).getD 3 0) hp hs hnu3' hcey' he' hbar']
  rw [e0, e1, e2]
  have hwt : wtcount3Y (dist u0 u1) (dist u0 u2) (dist u1 u2) = 1 := by
    unfold wtcount3Y
    rw [if_pos hcey,
      if_neg (by intro hc; exact absurd hd1 (not_lt.mpr hc.1)),
      if_neg (by intro hc; exact absurd hd2 (not_lt.mpr hc.1))]
  rw [hwt]
  norm_num

theorem critical_weight1a (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i)
    (hd : dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) :
    criticalWeight V (ccCell V [u0, u1, f i]) = 1 := by
  obtain ⟨hk3, hleaf, hbar, hlist, e0, e1, e2, hcell, hnn⟩ :=
    p25m_cc3_wit V u0 u1 w0 n f i hp hs hr hnc hn hno4
  exact p25w6_cc3_weight_wit V u0 u1 (f i) ((ccUh V [u0, u1, f i]).getD 3 0) hp hs hlist
    e0 e1 e2 hbar hcell hnn hcey hd.1 hd.2

theorem critical_weight1b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i)
    (hd : dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) :
    criticalWeight V (ccCell V [u1, u0, f (i + 1)]) = 1 := by
  obtain ⟨hk3, hleaf, hbar, hlist, e0, e1, e2, hcell, hnn⟩ :=
    p25m_cc3_wit_b V u0 u1 w0 n f i hp hs hr hnc hn hno4
  have hcey' : criticalEdgeY (dist u1 u0) := by
    rw [dist_comm u1 u0]
    exact hcey
  exact p25w6_cc3_weight_wit V u1 u0 (f (i + 1)) ((ccUh V [u1, u0, f (i + 1)]).getD 3 0)
    hp hs hlist e0 e1 e2 hbar hcell hnn hcey' hd.2 hd.1

private theorem p25w8_deltaX_sym14 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x4 x5 x3 x1 x2 x6 := by
  unfold deltaX; ring

private theorem p25w8_rhoX_sym14 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rhoX x1 x2 x3 x4 x5 x6 = rhoX x4 x5 x3 x1 x2 x6 := by
  unfold rhoX; ring

private theorem p25w8_rad2X_sym14 (x1 x2 x3 x4 x5 x6 : ℝ) :
    rad2X x1 x2 x3 x4 x5 x6 = rad2X x4 x5 x3 x1 x2 x6 := by
  unfold rad2X
  rw [p25w8_rhoX_sym14, p25w8_deltaX_sym14]

private theorem p25w8_upsX_sq_pos (a b c : ℝ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (ha' : a < 4) (hb' : b < 4) (hc' : c < 4) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c)
      = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
    unfold upsX; ring
  rw [hfac]
  repeat' apply mul_pos
  · linarith
  · linarith
  · linarith
  · linarith

theorem p25w8_rad2_x_eta_x (x1 x2 x3 x4 x5 x6 : ℝ)
    (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6)
    (hup : 0 < upsX x4 x5 x6) (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    etaX x4 x5 x6 ^ 2 ≤ rad2X x1 x2 x3 x4 x5 x6 := by
  have hpos : 0 < x4 * x5 * x6 := mul_pos (mul_pos h4 h5) h6
  have heta : etaX x4 x5 x6 ^ 2 = x4 * x5 * x6 / upsX x4 x5 x6 := by
    unfold etaX
    exact Real.sq_sqrt (le_of_lt (div_pos hpos hup))
  have hchi0 : (x4 * x5 * x6) * (4 * deltaX x1 x2 x3 x4 x5 x6)
      ≤ upsX x4 x5 x6 * rhoX x1 x2 x3 x4 x5 x6 := by
    have hid : rhoX x1 x2 x3 x4 x5 x6 * upsX x4 x5 x6
        = (-x1*x4*x4 + x1*x4*x5 + x2*x4*x5 - x2*x5*x5 + x1*x4*x6 + x3*x4*x6
            + x2*x5*x6 + x3*x5*x6 - 2*x4*x5*x6 - x3*x6*x6) ^ 2
          + 4 * deltaX x1 x2 x3 x4 x5 x6 * (x4 * x5 * x6) := by
      simp only [rhoX, deltaX, upsX]
      ring
    have hcomm : 4 * deltaX x1 x2 x3 x4 x5 x6 * (x4 * x5 * x6)
        = (x4 * x5 * x6) * (4 * deltaX x1 x2 x3 x4 x5 x6) := by ring
    have hsq := sq_nonneg ((-x1*x4*x4 + x1*x4*x5 + x2*x4*x5 - x2*x5*x5 + x1*x4*x6
      + x3*x4*x6 + x2*x5*x6 + x3*x5*x6 - 2*x4*x5*x6 - x3*x6*x6 : ℝ))
    linarith
  rw [heta]
  have hd0 : 0 < deltaX x1 x2 x3 x4 x5 x6 * 4 := by linarith
  rw [rad2X]
  rw [div_le_div_iff₀ hup hd0]
  linarith [hchi0]

theorem p25w8_rad2_eta2 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : 2 ≤ y1) (h2 : 2 ≤ y2) (h6 : 2 ≤ y6)
    (h1' : y1 < 4) (h2' : y2 < 4) (h6' : y6 < 4)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    eta_y y1 y2 y6 ^ 2 < 2 := by
  have hy1 : 0 < y1 := by linarith
  have hy2 : 0 < y2 := by linarith
  have hy6 : 0 < y6 := by linarith
  have hp1 : 0 < y1 * y1 := mul_pos hy1 hy1
  have hp2 : 0 < y2 * y2 := mul_pos hy2 hy2
  have hp6 : 0 < y6 * y6 := mul_pos hy6 hy6
  have hup := p25w8_upsX_sq_pos y1 y2 y6 h1 h2 h6 h1' h2' h6'
  have hd' : 0 < deltaX (y4 * y4) (y5 * y5) (y3 * y3) (y1 * y1) (y2 * y2)
      (y6 * y6) := by
    rw [p25w8_deltaX_sym14]
    exact hd
  have hrad' : rad2X (y4 * y4) (y5 * y5) (y3 * y3) (y1 * y1) (y2 * y2)
      (y6 * y6) < 2 := by
    rw [p25w8_rad2X_sym14]
    exact hrad
  have heta := p25w8_rad2_x_eta_x (y4 * y4) (y5 * y5) (y3 * y3) (y1 * y1)
    (y2 * y2) (y6 * y6) hp1 hp2 hp6 hup hd'
  have heq : eta_y y1 y2 y6 ^ 2
      = etaX (y1 * y1) (y2 * y2) (y6 * y6) ^ 2 := rfl
  rw [heq]
  linarith

theorem p25w8_g_quqya (hnl : pack_nonlinear_non_ox3q1h) (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : 2 * hminus ≤ y1) (h1' : y1 ≤ 2 * hplus)
    (h2 : 2 ≤ y2) (h2' : y2 < 2 * hminus)
    (h3 : 2 ≤ y3) (h3' : y3 < 2 * hminus)
    (h4 : 2 ≤ y4) (h4' : y4 < 2 * hminus)
    (h5 : 2 ≤ y5) (h5' : y5 < 2 * hminus)
    (h6 : 2 ≤ y6) (h6' : y6 < 2 * hminus)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
      gamma3f y1 y2 y6 (Real.sqrt 2) lmfun := by
  have h8 : ∀ y : ℝ, 2 ≤ y → y < 2 * hminus → y ≤ Real.sqrt 8 :=
    fun _ _ hy' => le_trans (le_of_lt hy') mi_two_hminus_le_sqrt8
  have hFW := proj_bank_FWGKMBZ hnl y1 y2 y3 y4 y5 y6 h1 h1' h2 (h8 y2 h2 h2')
    h3 (h8 y3 h3 h3') h4 (h8 y4 h4 h4') h5 (h8 y5 h5 h5') h6 (h8 y6 h6 h6')
  have hdelta : 0 < deltaY y1 y2 y3 y4 y5 y6 := hFW
  have h2le : (2 : ℝ) ≤ y1 := le_trans mi_two_le_two_hminus h1
  have h2hm4 : 2 * hminus < 4 := by linarith [mi_hminus_prop.2.1]
  have h1lt4 : y1 < 4 := by
    have hhp4 : 2 * hplus < 4 := by norm_num [hplus]
    linarith
  have h2lt4 : y2 < 4 := by linarith
  have h6lt4 : y6 < 4 := by linarith
  have heta2 := p25w8_rad2_eta2 y1 y2 y3 y4 y5 y6 h2le h2 h6
    h1lt4 h2lt4 h6lt4 hrad hdelta
  have heta_nn : 0 ≤ eta_y y1 y2 y6 := by
    unfold eta_y etaY etaX
    exact Real.sqrt_nonneg _
  have heta_lt : eta_y y1 y2 y6 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt heta2
  have h2'22 : y2 ≤ 2 * Real.sqrt 2 :=
    le_trans (le_of_lt h2') mi_two_hminus_le_two_sqrt2
  have h6'22 : y6 ≤ 2 * Real.sqrt 2 :=
    le_trans (le_of_lt h6') mi_two_hminus_le_two_sqrt2
  have hg3 : 0 ≤ gamma3f y1 y2 y6 (Real.sqrt 2) lmfun :=
    cell3_from_ineq_thm (proj_cell3_bank hnl) y1 y2 y6 h2le h2 h6
      (le_trans h1' mi_two_hplus_le_two_sqrt2) h2'22 h6'22 heta_lt
  have hFHa := proj_bank_FHBVYXZa hnl y1 y2 y3 y4 y5 y6 h1 h1' h2 (le_of_lt h2')
    h3 (le_of_lt h3') h4 (le_of_lt h4') h5 (le_of_lt h5') h6 (le_of_lt h6')
  have hFHb := proj_bank_FHBVYXZb hnl y1 y2 y3 y4 y5 y6 h1 h1' h2 (le_of_lt h2')
    h3 (le_of_lt h3') h4 (le_of_lt h4') h5 (le_of_lt h5') h6 (le_of_lt h6')
  have heq : rad2YP25 y1 y2 y3 y4 y5 y6 = yOfX rad2X y1 y2 y3 y4 y5 y6 := rfl
  by_cases he134 : eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2
  · rcases hFHb with hg | hr | he
    · linarith
    · rw [heq] at hrad
      linarith
    · linarith
  · rcases hFHa with hg | hr | he
    · linarith
    · rw [heq] at hrad
      linarith
    · exact absurd he he134

theorem real_model_quqy (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f i ∧
            (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
            dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
            dist (f i) (f (i + 1)) < 2 * hminus) ∧
          ¬ cc_4 V u0 u1 f (i + 1)) →
      0 ≤ gg_mcell V f u0 u1 i +
        gammaX V (ccCell V [u0, u1, f (i + 1)]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f (i + 1)]) := by
  intro i h
  obtain ⟨⟨h4, ⟨hd02, hd12⟩, hd03, hd13, hd4⟩, hno4'⟩ := h
  have hgg := GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey h4 ⟨hd02, hd12⟩ hd03 hd13 hd4 hr
  have hcw := critical_weight1a V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1
    hper hnc hcey hr hno4' ⟨hd03, hd13⟩
  have hgX := mcell3_gammaX_gamma3f V u0 u1 w0 n f (i + 1) hnl hp hs hr hnc hcey
    hsize hn hno4'
  obtain ⟨hb01, hb01', hb02, hlt02, hb03, hlt03, hb04, hlt04, hb06, hlt06, hb05,
    hlt05, hrad, hdelta⟩ := MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize
    h0 h1 hper hnc hcey hr h4
  rw [hgg, hcw, hgX, mul_one]
  rw [p25w4_gamma4fgcy_sym23]
  have hradP : rad2YP25 (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
      (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1))) < 2 := by
    rw [← p25w4_rad2YP25_sym23]
    exact hrad
  exact p25w8_g_quqya hnl (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
    (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1)))
    hb01 hb01' hb03 hd03 hb02 hd02 hb04 hd4
    hb06 hd12 hb05 hd13 hradP

theorem real_model_quqy_sym (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f (i + 1) ∧
            (dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
            dist u0 (f (i + 1 + 1)) < 2 * hminus ∧
            dist u1 (f (i + 1 + 1)) < 2 * hminus ∧
            dist (f (i + 1)) (f (i + 1 + 1)) < 2 * hminus) ∧
          ¬ cc_4 V u0 u1 f i) →
      0 ≤ gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
          criticalWeight V (ccCell V [u1, u0, f (i + 1)]) +
        gg_mcell V f u0 u1 (i + 1) := by
  intro i h
  obtain ⟨⟨h4, ⟨hd03, hd13⟩, hd04, hd14, hd34⟩, hno4⟩ := h
  have hcw := critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 ⟨hd03, hd13⟩
  have hgX := mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize
    hn hno4
  have hgg := GG_MCELL_QUARTER V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1
    hper hnc hcey h4 ⟨hd03, hd13⟩ hd04 hd14 hd34 hr
  obtain ⟨hb01, hb01', hb02, hlt02, hb03, hlt03, hb04, hlt04, hb06, hlt06, hb05,
    hlt05, hrad, hdelta⟩ := MCELL4_DOMAIN V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize
    h0 h1 hper hnc hcey hr h4
  rw [hcw, hgX, hgg, mul_one]
  have hA := p25w8_g_quqya hnl (dist u0 u1) (dist u0 (f (i + 1)))
    (dist u0 (f (i + 1 + 1))) (dist (f (i + 1)) (f (i + 1 + 1)))
    (dist u1 (f (i + 1 + 1))) (dist u1 (f (i + 1)))
    hb01 hb01' hb02 hd03 hb03 hd04 hb04 hd34
    hb05 hd14 hb06 hd13 hrad
  have hA' : 0 ≤ gamma4fgcyP25 (dist u0 u1) (dist u0 (f (i + 1)))
      (dist u0 (f (i + 1 + 1))) (dist (f (i + 1)) (f (i + 1 + 1)))
      (dist u1 (f (i + 1 + 1))) (dist u1 (f (i + 1))) lmfun +
      gamma3f (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1)))
        (Real.sqrt 2) lmfun := hA
  linarith

theorem real_model_azim1 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus →
      -0.0659 + 0.042 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by

  intro i h4 hsmall
  obtain ⟨⟨hd02, hd12⟩, hd03, hd13, hd23⟩ := hsmall
  have hgg := GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    ⟨hd02, hd12⟩ hd03 hd13 hd23 hr
  have hazim := c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, hd23lo, -, hd12lo, -, hd13lo, -, -, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hbank := proj_bank_QITNPEA5653753305 hnl (dist u0 u1) (dist u0 (f i))
    (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
    hlo1 hhi1 hd02lo (le_of_lt hd02) hd03lo (le_of_lt hd03) hd23lo (le_of_lt hd23)
    hd13lo (le_of_lt hd13) hd12lo (le_of_lt hd12)
  have hgam : gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun
      = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun := rfl
  rw [hgg, hazim, hgam]
  linarith

theorem real_model_gaz4 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus →
      -0.0142852 + 0.00609451 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by

  intro i h4 hsmall
  obtain ⟨⟨hd02, hd12⟩, hd03, hd13, hd23⟩ := hsmall
  have hgg := GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    ⟨hd02, hd12⟩ hd03 hd13 hd23 hr
  have hazim := c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, hd23lo, -, hd12lo, -, hd13lo, -, -, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hbank := proj_bank_QITNPEA6206775865 hnl (dist u0 u1) (dist u0 (f i))
    (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
    hlo1 hhi1 hd02lo (le_of_lt hd02) hd03lo (le_of_lt hd03) hd23lo (le_of_lt hd23)
    hd13lo (le_of_lt hd13) hd12lo (le_of_lt hd12)
  have hgam : gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun
      = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun := rfl
  rw [hgg, hazim, hgam]
  linarith

theorem real_model_gaz6 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus →
      0.161517 - 0.119482 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by

  intro i h4 hsmall
  obtain ⟨⟨hd02, hd12⟩, hd03, hd13, hd23⟩ := hsmall
  have hgg := GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    ⟨hd02, hd12⟩ hd03 hd13 hd23 hr
  have hazim := c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, hd23lo, -, hd12lo, -, hd13lo, -, -, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hbank := proj_bank_QITNPEA3848804089 hnl (dist u0 u1) (dist u0 (f i))
    (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
    hlo1 hhi1 hd02lo (le_of_lt hd02) hd03lo (le_of_lt hd03) hd23lo (le_of_lt hd23)
    hd13lo (le_of_lt hd13) hd12lo (le_of_lt hd12)
  have hgam : gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun
      = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun := rfl
  rw [hgg, hazim, hgam]
  linarith

theorem real_model_gamma_qx (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus) →
      0 ≤ gg_mcell V f u0 u1 i := by

  intro i h4 hnot5
  obtain ⟨hlo1, hhi1, hd02lo, hd02lt, hd03lo, hd03lt, hd23lo, hd23lt, hd12lo, hd12lt,
    hd13lo, hd13lt, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  by_cases hbeta : (criticalEdgeY (dist (f i) (f (i + 1))) ∧
      dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
      dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus)
  · obtain ⟨hd4c, hd02s, hd12s, hd03s, hd13s⟩ := hbeta
    have hgg := GG_MCELL_BETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
      ⟨hd02s, hd12s⟩ hd03s hd13s hd4c hr
    have hbank := proj_bank_GLFVCVK4a8328676778 hnl (dist u0 u1) (dist u0 (f i))
      (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1)))
      (dist u1 (f i))
      hlo1 hhi1 hd02lo (le_of_lt hd02s) hd03lo (le_of_lt hd03s)
      hd4c.1 hd4c.2 hd13lo (le_of_lt hd13s) hd12lo (le_of_lt hd12s)
    rcases hbank with h | h
    · have hbf : betaBumpForceY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
          = bump (dist u0 u1 / 2) - bump (dist (f i) (f (i + 1)) / 2) := rfl
      have hgam : gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun
          = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
            (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun := rfl
      rw [hbf] at h
      rw [hgg, hgam]
      linarith
    · have hr2 : yOfX rad2X (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
          = rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
            (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := rfl
      rw [hr2] at h
      exact absurd h (not_lt.mpr (le_of_lt hrad2lt))
  · have hnot : ¬ ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        criticalEdgeY (dist (f i) (f (i + 1)))) := by
      intro hc
      exact hbeta ⟨hc.2.2.2, hc.1.1, hc.1.2, hc.2.1, hc.2.2.1⟩
    have hgg := GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
      hcey h4 hnot hr
    have hq8 : Real.sqrt 8 = 2 * Real.sqrt 2 := mi_sqrt8_eq
    have hwt1 : 0 < wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
      unfold wtcount6Y wtcount3Y
      rw [if_pos hcey]
      simp
    have hbank := proj_bank_GLFVCVK4 hnl (dist u0 u1) (dist u0 (f i))
      (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1)))
      (dist u1 (f i))
      hlo1 hhi1 hd02lo (le_trans (le_of_lt hd02lt) (le_of_eq hq8.symm))
      hd03lo (le_trans (le_of_lt hd03lt) (le_of_eq hq8.symm))
      hd23lo (le_trans (le_of_lt hd23lt) (le_of_eq hq8.symm))
      hd13lo (le_trans (le_of_lt hd13lt) (le_of_eq hq8.symm))
      hd12lo (le_trans (le_of_lt hd12lt) (le_of_eq hq8.symm))
    rcases hbank with h | hnorm | h
    · have hgam : gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun
          = gamma4fgcy (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
            (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun := rfl
      rw [hgg, hgam]
      exact le_of_lt (div_pos h (by exact_mod_cast hwt1))
    · exfalso
      obtain ⟨h12lo, h12hi, -⟩ := mi_hminus_prop
      have hhp : hplus = 1.3254 := rfl
      have hhmhp : 0 < hplus - hminus := by linarith
      unfold norm2hh at hnorm
      have e02 : (0:ℝ) ≤ dist u0 (f i) - 2 := by linarith
      have e12 : (0:ℝ) ≤ dist u1 (f i) - 2 := by linarith
      have e03 : (0:ℝ) ≤ dist u0 (f (i + 1)) - 2 := by linarith
      have e13 : (0:ℝ) ≤ dist u1 (f (i + 1)) - 2 := by linarith
      have e23 : (0:ℝ) ≤ dist (f i) (f (i + 1)) - 2 := by linarith
      have n01 : (0:ℝ) ≤ (dist u0 u1 - hminus - hplus) ^ 2 := sq_nonneg _
      have n02 : (0:ℝ) ≤ (dist u0 (f i) - 2) ^ 2 := sq_nonneg _
      have n12 : (0:ℝ) ≤ (dist u1 (f i) - 2) ^ 2 := sq_nonneg _
      have n03 : (0:ℝ) ≤ (dist u0 (f (i + 1)) - 2) ^ 2 := sq_nonneg _
      have n13 : (0:ℝ) ≤ (dist u1 (f (i + 1)) - 2) ^ 2 := sq_nonneg _
      have n23 : (0:ℝ) ≤ (dist (f i) (f (i + 1)) - 2) ^ 2 := sq_nonneg _
      have s02 : (dist u0 (f i) - 2) ^ 2 < (hplus - hminus) ^ 2 :=
        lt_of_le_of_lt (by linarith) hnorm
      have s12 : (dist u1 (f i) - 2) ^ 2 < (hplus - hminus) ^ 2 :=
        lt_of_le_of_lt (by linarith) hnorm
      have s03 : (dist u0 (f (i + 1)) - 2) ^ 2 < (hplus - hminus) ^ 2 :=
        lt_of_le_of_lt (by linarith) hnorm
      have s13 : (dist u1 (f (i + 1)) - 2) ^ 2 < (hplus - hminus) ^ 2 :=
        lt_of_le_of_lt (by linarith) hnorm
      have s23 : (dist (f i) (f (i + 1)) - 2) ^ 2 < (hplus - hminus) ^ 2 :=
        lt_of_le_of_lt (by linarith) hnorm
      have l02 : dist u0 (f i) - 2 ≤ hplus - hminus :=
        (sq_le_sq₀ e02 hhmhp.le).mp (le_of_lt s02)
      have l12 : dist u1 (f i) - 2 ≤ hplus - hminus :=
        (sq_le_sq₀ e12 hhmhp.le).mp (le_of_lt s12)
      have l03 : dist u0 (f (i + 1)) - 2 ≤ hplus - hminus :=
        (sq_le_sq₀ e03 hhmhp.le).mp (le_of_lt s03)
      have l13 : dist u1 (f (i + 1)) - 2 ≤ hplus - hminus :=
        (sq_le_sq₀ e13 hhmhp.le).mp (le_of_lt s13)
      have l23 : dist (f i) (f (i + 1)) - 2 ≤ hplus - hminus :=
        (sq_le_sq₀ e23 hhmhp.le).mp (le_of_lt s23)
      have f02 : dist u0 (f i) < 2 * hminus := by linarith
      have f12 : dist u1 (f i) < 2 * hminus := by linarith
      have f03 : dist u0 (f (i + 1)) < 2 * hminus := by linarith
      have f13 : dist u1 (f (i + 1)) < 2 * hminus := by linarith
      have f23 : dist (f i) (f (i + 1)) < 2 * hminus := by linarith
      exact hnot5 ⟨f02, f12, f03, f13, f23⟩
    · have hr2 : yOfX rad2X (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
          = rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
            (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := rfl
      rw [hr2] at h
      exact absurd h (not_lt.mpr (le_of_lt hrad2lt))

theorem real_model_g_qxd (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, (cc_4 V u0 u1 f i ∧
        ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
            dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
            dist (f i) (f (i + 1)) < 2 * hminus)) →
      2.3 < azim_mcell V f u0 u1 i → 0.0057 ≤ gg_mcell V f u0 u1 i := by

  intro i hcase hazim
  obtain ⟨h4, -⟩ := hcase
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
  have b2 : y2 ≤ Real.sqrt 8 := le_trans (le_of_lt hd02lt) (le_of_eq hq8.symm)
  have b3 : y3 ≤ Real.sqrt 8 := le_trans (le_of_lt hd03lt) (le_of_eq hq8.symm)
  have b4 : y4 ≤ Real.sqrt 8 := le_trans (le_of_lt hd23lt) (le_of_eq hq8.symm)
  have b5 : y5 ≤ Real.sqrt 8 := le_trans (le_of_lt hd13lt) (le_of_eq hq8.symm)
  have b6 : y6 ≤ Real.sqrt 8 := le_trans (le_of_lt hd12lt) (le_of_eq hq8.symm)
  rw [hazimD] at hazim

  have hd23big : 2 * hplus < y4 := by
    by_contra hcon
    push_neg at hcon
    have hbank := proj_bank_BIXPCGW1738910218a2 hnl y1 y2 y3 y4 y5 y6
      hlo1 hhi1 hd02lo b2 hd03lo b3 hd23lo hcon hd13lo b5 hd12lo b6
    linarith

  have hs2 : y2 < 2 * hminus := by
    by_contra hcon
    have hbank := proj_bank_BIXPCGW7080972881a2 hnl y1 y2 y3 y4 y5 y6
      hlo1 hhi1 (not_lt.1 hcon) b2 hd03lo b3 hd23lo b4 hd13lo b5 hd12lo b6
    linarith
  have hs3 : y3 < 2 * hminus := by
    by_contra hcon
    have hdy := p25w4_dihY_sym23 y1 y2 y3 y4 y5 y6
    have hbank := proj_bank_BIXPCGW7080972881a2 hnl y1 y3 y2 y4 y6 y5
      hlo1 hhi1 (not_lt.1 hcon) b3 hd02lo b2 hd23lo b4 hd12lo b6 hd13lo b5
    rw [← hdy] at hbank
    linarith
  have hs5 : y5 < 2 * hminus := by
    by_contra hcon
    have t1 := p25w4_dihY_sym26 y1 y2 y3 y4 y5 y6
    have t2 := p25w4_dihY_sym23 y1 y6 y5 y4 y3 y2
    have hbank := proj_bank_BIXPCGW7080972881a2 hnl y1 y5 y6 y4 y2 y3
      hlo1 hhi1 (not_lt.1 hcon) b5 hd12lo b6 hd23lo b4 hd02lo b2 hd03lo b3
    rw [← t2, ← t1] at hbank
    linarith
  have hs6 : y6 < 2 * hminus := by
    by_contra hcon
    have hdy := p25w4_dihY_sym26 y1 y2 y3 y4 y5 y6
    have hbank := proj_bank_BIXPCGW7080972881a2 hnl y1 y6 y5 y4 y3 y2
      hlo1 hhi1 (not_lt.1 hcon) b6 hd13lo b5 hd23lo b4 hd03lo b3 hd02lo b2
    rw [← hdy] at hbank
    linarith

  have hnc2 : ¬ criticalEdgeY y2 := fun hc => absurd hs2 (not_lt.mpr hc.1)
  have hnc3 : ¬ criticalEdgeY y3 := fun hc => absurd hs3 (not_lt.mpr hc.1)
  have hnc4 : ¬ criticalEdgeY y4 := fun hc => absurd hd23big (not_lt.mpr hc.2)
  have hnc5 : ¬ criticalEdgeY y5 := fun hc => absurd hs5 (not_lt.mpr hc.1)
  have hnc6 : ¬ criticalEdgeY y6 := fun hc => absurd hs6 (not_lt.mpr hc.1)
  have hnot : ¬ ((y2 < 2 * hminus ∧ y6 < 2 * hminus) ∧ y3 < 2 * hminus ∧
      y5 < 2 * hminus ∧ criticalEdgeY y4) := fun hc => hnc4 hc.2.2.2
  have hgg := GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey h4 hnot hr
  have hwt : wtcount6Y y1 y2 y3 y4 y5 y6 = 1 := by
    unfold wtcount6Y wtcount3Y
    rw [if_pos hcey, if_neg hnc2, if_neg hnc3, if_neg hnc4, if_neg hnc5, if_neg hnc6]
  have hbank := proj_bank_BIXPCGW7274157868a hnl y1 y2 y3 y4 y5 y6
    hlo1 hhi1 hd02lo (le_of_lt hs2) hd03lo (le_of_lt hs3)
    (le_of_lt hd23big) b4 hd13lo (le_of_lt hs5) hd12lo (le_of_lt hs6)
  rw [hgg, hwt]
  rcases hbank with h | h
  · have hgam : gamma4fgcyP25 y1 y2 y3 y4 y5 y6 lmfun
        = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := rfl
    rw [hgam]
    norm_num
    linarith
  · linarith

theorem wtcount6_y_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    wtcount6Y y1 y2 y3 y4 y5 y6 = wtcount6Y y1 y3 y2 y4 y6 y5 := by
  unfold wtcount6Y wtcount3Y
  ring

theorem wtcount6_y_sym26 (y1 y2 y3 y4 y5 y6 : ℝ) :
    wtcount6Y y1 y2 y3 y4 y5 y6 = wtcount6Y y1 y6 y5 y4 y3 y2 := by
  unfold wtcount6Y wtcount3Y
  ring

theorem beta_bumpA_y_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 = beta_bumpA_yP25 y1 y3 y2 y4 y6 y5 := by
  simp only [beta_bumpA_yP25]
  ring

end Kepler.Text
