/-
  Kepler.Text.Local.PentHexDirect.PentGeom

  Standalone 5-gon Geometry Bridge:
  - Extracts cyclic `v : Fin 5 → V3` in `Poly5 d_min` from `ConvexLocalFan V E FF` (`V.ncard = 5`),
    proving `tauFun V E FF = tau5 v`.
  - Proves the exact 3-triangle fan split (`poly5_fan_split`) and the exact 1-ear + 4-triangle
    Lagrange telescoping identity (`poly5_ear_quad_lagrange`) on `Poly5`.

  Imports ONLY `Kepler.Geom.*`, `Kepler.Text.Fan`, `Kepler.Text.LocalAuto1`, and `VarPoly5`.
  ZERO imports from `LocalAuto2..38`, `LocalConcl`, or `Nli`.
  Zero `sorry`, zero `native_decide`.
-/
module

public import Kepler.Geom.Aff
public import Kepler.Geom.Azim
public import Kepler.Geom.Coplanar
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Local.Scs.Defs
public import Kepler.Text.Local.PentHexDirect.VarPoly5

@[expose] public section

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Classical Complex

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Kepler.Text.Local.PentHexDirect

/-! ## 1. Constant Bridges (`sol0V = sol0`, `rhoV = rho`) -/

lemma sol0V_eq_sol0 : sol0V = sol0 := by
  unfold sol0V sol0 solY
  rw [dihY_regular_eq_arccos]
  ring

lemma rhoV_eq_rho (y : ℝ) : rhoV y = rho y := by
  unfold rhoV rho const1
  rw [show solY 2 2 2 2 2 2 = sol0 from sol0V_eq_sol0]
  have h52 : (2 : ℝ) * h0 - 2 = 2.52 - 2 := by unfold h0; norm_num
  rw [h52]
  ring

/-! ## 2. Frame Bridge: `azim`, `det3`, `dihTri`, and `Collinear3` -/

lemma not_collinear3_of_cross3_pos {a b : V3} (ha : a ≠ 0) (hc : 0 < ‖cross3 a b‖) :
    ¬ Collinear3 0 a b := by
  intro hcol
  rw [collinear3_iff_smul ha] at hcol
  obtain ⟨t, ht⟩ := hcol
  have hb : b = t • a := by simpa [sub_zero] using ht
  have h0 : cross3 a b = 0 := by
    rw [hb]
    ext i
    fin_cases i <;> simp [cross3, PiLp.smul_apply] <;> ring
  rw [h0, norm_zero] at hc
  linarith

private lemma cross3_eq_crossProduct (a b : V3) :
    (cross3 a b).ofLp = crossProduct a.ofLp b.ofLp := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct]

private lemma det3_orthonormal3_pos {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3) :
    0 < det3 e1 e2 e3 := by
  rw [det3_cyclic, det3_cyclic]
  unfold det3
  rw [dot3_eq_dotProduct, dotProduct_comm, cross3_eq_crossProduct]
  exact he.2.2.2.2.2.2

private lemma det3_add_mid (a b1 b2 c : V3) : det3 a (b1 + b2) c = det3 a b1 c + det3 a b2 c := by
  rw [det3_cyclic, det3_add_left, det3_cyclic, det3_cyclic, det3_cyclic b2, det3_cyclic c]

private lemma det3_add_right (a b c1 c2 : V3) : det3 a b (c1 + c2) = det3 a b c1 + det3 a b c2 := by
  rw [det3_cyclic, det3_cyclic, det3_add_left, det3_cyclic, det3_cyclic c2]

private lemma det3_frame_rep {e1 e2 e3 w w1 w2 : V3} {nw r1 r2 ψ1 ψ2 h1 h2 : ℝ}
    (hw : w = nw • e3)
    (hw1 : w1 = (r1 * Real.cos ψ1) • e1 + (r1 * Real.sin ψ1) • e2 + h1 • w)
    (hw2 : w2 = (r2 * Real.cos ψ2) • e1 + (r2 * Real.sin ψ2) • e2 + h2 • w) :
    det3 w w1 w2 = nw * r1 * r2 * Real.sin (ψ2 - ψ1) * det3 e1 e2 e3 := by
  have hd_w1 : det3 w w1 w2 =
      det3 w ((r1 * Real.cos ψ1) • e1 + (r1 * Real.sin ψ1) • e2) w2 := by
    rw [hw1, det3_add_mid, det3_smul_mid, det3_cyclic w w w2, det3_cyclic w w2 w, det3_self_right, mul_zero, add_zero]
  have hd_w2 : det3 w ((r1 * Real.cos ψ1) • e1 + (r1 * Real.sin ψ1) • e2) w2 =
      det3 w ((r1 * Real.cos ψ1) • e1 + (r1 * Real.sin ψ1) • e2)
        ((r2 * Real.cos ψ2) • e1 + (r2 * Real.sin ψ2) • e2) := by
    rw [hw2, det3_add_right, det3_smul_right,
        det3_cyclic w ((r1 * Real.cos ψ1) • e1 + (r1 * Real.sin ψ1) • e2) w,
        det3_self_right, mul_zero, add_zero]
  rw [hd_w1, hd_w2, hw, det3_smul_left, det3_add_mid, det3_add_right, det3_add_right,
      det3_smul_mid, det3_smul_mid, det3_smul_mid, det3_smul_mid,
      det3_smul_right, det3_smul_right, det3_smul_right, det3_smul_right,
      det3_self_right, det3_self_right, det3_swap e3 e1 e2, det3_cyclic e3 e1 e2, Real.sin_sub]
  ring

private lemma cross3_dot_frame_rep {e1 e2 e3 w w1 w2 : V3} {nw r1 r2 ψ1 ψ2 h1 h2 : ℝ}
    (he : Orthonormal3 e1 e2 e3) (hw : w = nw • e3)
    (hw1 : w1 = (r1 * Real.cos ψ1) • e1 + (r1 * Real.sin ψ1) • e2 + h1 • w)
    (hw2 : w2 = (r2 * Real.cos ψ2) • e1 + (r2 * Real.sin ψ2) • e2 + h2 • w) :
    dot3 (cross3 w w1) (cross3 w w2) = nw ^ 2 * r1 * r2 * Real.cos (ψ2 - ψ1) := by
  have he11 : dot3 e1 e1 = 1 := by rw [dot3_eq_dotProduct]; exact he.1
  have he22 : dot3 e2 e2 = 1 := by rw [dot3_eq_dotProduct]; exact he.2.1
  have he33 : dot3 e3 e3 = 1 := by rw [dot3_eq_dotProduct]; exact he.2.2.1
  have he12 : dot3 e1 e2 = 0 := by rw [dot3_eq_dotProduct]; exact he.2.2.2.1
  have he13 : dot3 e1 e3 = 0 := by rw [dot3_eq_dotProduct]; exact he.2.2.2.2.1
  have he23 : dot3 e2 e3 = 0 := by rw [dot3_eq_dotProduct]; exact he.2.2.2.2.2.1
  have he21 : dot3 e2 e1 = 0 := by rw [dot3_comm, he12]
  have he31 : dot3 e3 e1 = 0 := by rw [dot3_comm, he13]
  have he32 : dot3 e3 e2 = 0 := by rw [dot3_comm, he23]
  have hww : dot3 w w = nw ^ 2 := by rw [hw, dot3_smul_left, dot3_smul_right, he33]; ring
  have hww1 : dot3 w w1 = h1 * nw ^ 2 := by
    rw [hw1, dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
        hww, hw, dot3_smul_left, dot3_smul_left, he31, he32]; ring
  have hww2 : dot3 w w2 = h2 * nw ^ 2 := by
    rw [hw2, dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
        hww, hw, dot3_smul_left, dot3_smul_left, he31, he32]; ring
  have hw12 : dot3 w1 w2 = r1 * r2 * Real.cos (ψ2 - ψ1) + h1 * h2 * nw ^ 2 := by
    rw [hw1, hw2,
        dot3_add_left, dot3_add_left, dot3_add_right, dot3_add_right,
        dot3_add_right, dot3_add_right, dot3_add_right, dot3_add_right,
        dot3_smul_left, dot3_smul_left, dot3_smul_left, dot3_smul_left,
        dot3_smul_left, dot3_smul_left, dot3_smul_left, dot3_smul_left, dot3_smul_left,
        dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
        dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
        hww, hw, dot3_smul_left, dot3_smul_left, dot3_smul_right, dot3_smul_right,
        he11, he22, he12, he21, he13, he31, he23, he32, Real.cos_sub]
    ring
  rw [dot3_cross3_cross3, dot3_comm w1 w, hww, hw12, hww1, hww2]
  ring

private lemma azim_frame_spec_p {v w w1 w2 : V3}
    (h1 : ¬ Collinear3 v w w1) (h2 : ¬ Collinear3 v w w2)
    {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3)
    (hax : (w - v : V3) = dist w v • e3) (hw : w ≠ v) :
    ∃ ψ r1 r2 : ℝ, 0 < r1 ∧ 0 < r2 ∧
      zOf e1 e2 (w1 - v) = (r1 : ℂ) * Complex.exp ((ψ : ℂ) * I) ∧
      zOf e1 e2 (w2 - v) = (r2 : ℂ) * Complex.exp (((ψ + azim v w w1 w2 : ℝ) : ℂ) * I) := by
  obtain ⟨-, -, _, _, hframes⟩ := azim_master v w w1 w2
  obtain ⟨ψ, r1, r2, rep1, rep2, hr1, hr2⟩ := hframes e1 e2 e3 he hax hw
  exact ⟨ψ, r1, r2, hr1 h1, hr2 h2, zOf_of_rep he hax rep1, zOf_of_rep he hax rep2⟩

private lemma exp_pos_mul_eq_p {r1 r2 θ1 θ2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h : (r1 : ℂ) * Complex.exp ((θ1 : ℂ) * I) = (r2 : ℂ) * Complex.exp ((θ2 : ℂ) * I)) :
    Complex.exp ((θ1 : ℂ) * I) = Complex.exp ((θ2 : ℂ) * I) := by
  have hn := congrArg norm h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr1, abs_of_pos hr2,
    Complex.norm_exp_ofReal_mul_I, mul_one] at hn
  rw [hn] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hr2)) h

theorem azim_add_of_le_p {v w w1 u w2 : V3} (hw : w ≠ v)
    (h1 : ¬ Collinear3 v w w1) (hu : ¬ Collinear3 v w u) (h2 : ¬ Collinear3 v w w2)
    (hle : azim v w w1 u ≤ azim v w w1 w2) :
    azim v w w1 w2 = azim v w w1 u + azim v w u w2 := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (w - v) (sub_ne_zero.mpr hw)
  have hax : (w - v : V3) = dist w v • f3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨ψ, r1, ru, hr1, hru, hz1, hzu⟩ := azim_frame_spec_p h1 hu hon hax hw
  obtain ⟨ψ2, r1', r2, hr1', hr2, hz1', hz2⟩ := azim_frame_spec_p h1 h2 hon hax hw
  obtain ⟨ψ', ru', r2', hru', hr2', hzu', hz2'⟩ := azim_frame_spec_p hu h2 hon hax hw
  have hψ1 : Complex.exp ((ψ : ℂ) * I) = Complex.exp ((ψ2 : ℂ) * I) :=
    exp_pos_mul_eq_p hr1 hr1' (hz1.symm.trans hz1')
  have hE2 : Complex.exp (((ψ + azim v w w1 u : ℝ) : ℂ) * I) = Complex.exp ((ψ' : ℂ) * I) :=
    exp_pos_mul_eq_p hru hru' (hzu.symm.trans hzu')
  have hE1' : Complex.exp (((ψ2 + azim v w w1 w2 : ℝ) : ℂ) * I) =
      Complex.exp (((ψ' + azim v w u w2 : ℝ) : ℂ) * I) :=
    exp_pos_mul_eq_p hr2 hr2' (hz2.symm.trans hz2')
  have hexp_add : ∀ a b : ℝ, Complex.exp (((a + b : ℝ) : ℂ) * I) =
      Complex.exp ((a : ℂ) * I) * Complex.exp ((b : ℂ) * I) := fun a b => by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hexp_add, hexp_add] at hE1'
  rw [hexp_add] at hE2
  rw [← hψ1, ← hE2] at hE1'
  have hE3 : Complex.exp ((azim v w w1 w2 : ℂ) * I) =
      Complex.exp (((azim v w w1 u + azim v w u w2 : ℝ) : ℂ) * I) := by
    have hkey : Complex.exp ((ψ : ℂ) * I) * Complex.exp ((azim v w w1 w2 : ℂ) * I) =
        Complex.exp ((ψ : ℂ) * I) * Complex.exp (((azim v w w1 u + azim v w u w2 : ℝ) : ℂ) * I) := by
      rw [hE1', mul_assoc, ← hexp_add]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hkey
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE3
  have hre : azim v w w1 w2 = azim v w w1 u + azim v w u w2 + n * (2 * Real.pi) := by
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  have hlo1 := azim_nonneg v w w1 u
  have hhi1 := azim_lt_two_pi v w w1 u
  have hlo2 := azim_nonneg v w u w2
  have hhi2 := azim_lt_two_pi v w u w2
  have hlo3 := azim_nonneg v w w1 w2
  have hhi3 := azim_lt_two_pi v w w1 w2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  rw [hn0] at hre
  simpa using hre

/-- From `azim 0 w w1 w2 ≤ π`, we get BOTH `0 ≤ det3 w w1 w2` AND `azim 0 w w1 w2 = dihTri w w1 w2`! -/
theorem det3_nonneg_and_dihTri_of_azim_le_pi {w w1 w2 : V3} (hw : w ≠ 0)
    (hc1 : 0 < ‖cross3 w w1‖) (hc2 : 0 < ‖cross3 w w2‖)
    (hle : azim 0 w w1 w2 ≤ Real.pi) :
    0 ≤ det3 w w1 w2 ∧ azim 0 w w1 w2 = dihTri w w1 w2 := by
  have hnc1 : ¬ Collinear3 0 w w1 := not_collinear3_of_cross3_pos hw hc1
  have hnc2 : ¬ Collinear3 0 w w2 := not_collinear3_of_cross3_pos hw hc2
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul w hw
  have hax : (w - 0 : V3) = dist w 0 • e3 := by simpa [dist_zero_right] using halign
  obtain ⟨-, -, h1f, h2f, hframes⟩ := azim_master 0 w w1 w2
  obtain ⟨ψ, r1, r2, rep1, rep2, hr1, hr2⟩ := hframes e1 e2 e3 hon hax hw
  have hr1p : 0 < r1 := hr1 hnc1
  have hr2p : 0 < r2 := hr2 hnc2
  have hw1_eq : w1 = (r1 * Real.cos ψ) • e1 + (r1 * Real.sin ψ) • e2 + h1f • w := by
    simpa [sub_zero] using rep1
  have hw2_eq : w2 = (r2 * Real.cos (ψ + azim 0 w w1 w2)) • e1 +
      (r2 * Real.sin (ψ + azim 0 w w1 w2)) • e2 + h2f • w := by
    simpa [sub_zero] using rep2
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hdet_eq := det3_frame_rep halign hw1_eq hw2_eq
  rw [show ψ + azim 0 w w1 w2 - ψ = azim 0 w w1 w2 by ring] at hdet_eq
  have hsin_nn : 0 ≤ Real.sin (azim 0 w w1 w2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (azim_nonneg 0 w w1 w2) hle
  have hdet_nn : 0 ≤ det3 w w1 w2 := by
    rw [hdet_eq]
    have hde := det3_orthonormal3_pos hon
    positivity
  refine ⟨hdet_nn, ?_⟩
  have hdot := cross3_dot_frame_rep hon halign hw1_eq hw2_eq
  rw [show ψ + azim 0 w w1 w2 - ψ = azim 0 w w1 w2 by ring] at hdot
  have hnorm1 : ‖cross3 w w1‖ = ‖w‖ * r1 := by
    have hsq := cross3_dot_frame_rep hon halign hw1_eq hw1_eq
    rw [dot3_self, sub_self, Real.cos_zero] at hsq
    nlinarith [sq_eq_sq₀ hc1.le (mul_pos hnw hr1p).le |>.mp (by linarith : ‖cross3 w w1‖ ^ 2 = (‖w‖ * r1) ^ 2)]
  have hnorm2 : ‖cross3 w w2‖ = ‖w‖ * r2 := by
    have hsq := cross3_dot_frame_rep hon halign hw2_eq hw2_eq
    rw [dot3_self, sub_self, Real.cos_zero] at hsq
    nlinarith [sq_eq_sq₀ hc2.le (mul_pos hnw hr2p).le |>.mp (by linarith : ‖cross3 w w2‖ ^ 2 = (‖w‖ * r2) ^ 2)]
  have hcos_eq : Real.cos (azim 0 w w1 w2) = Real.cos (dihTri w w1 w2) := by
    rw [(cos_sin_dihTri hnw hc1 hc2 hdet_nn).1, hdot, hnorm1, hnorm2]
    field_simp [hnw.ne', hr1p.ne', hr2p.ne']
  have hmem1 : azim 0 w w1 w2 ∈ Set.Icc 0 Real.pi := ⟨azim_nonneg 0 w w1 w2, hle⟩
  have hmem2 : dihTri w w1 w2 ∈ Set.Icc 0 Real.pi := by
    rw [dihTri_eq_arccos hc1 hc2]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  exact Real.injOn_cos hmem1 hmem2 hcos_eq

/-- If `w1, w2` satisfy `0 ≤ azim 0 w u w1 < π`, `0 ≤ azim 0 w u w2 ≤ π`, and `0 ≤ det3 w w1 w2`,
then `azim 0 w u w1 ≤ azim 0 w u w2`! -/
lemma azim_le_of_det3_nonneg {w u w1 w2 : V3} (hw : w ≠ 0)
    (hcu : 0 < ‖cross3 w u‖) (hc1 : 0 < ‖cross3 w w1‖) (hc2 : 0 < ‖cross3 w w2‖)
    (h1_lt : azim 0 w u w1 < Real.pi) (_h2_le : azim 0 w u w2 ≤ Real.pi)
    (hdet : 0 ≤ det3 w w1 w2) :
    azim 0 w u w1 ≤ azim 0 w u w2 := by
  have hncu : ¬ Collinear3 0 w u := not_collinear3_of_cross3_pos hw hcu
  have hnc1 : ¬ Collinear3 0 w w1 := not_collinear3_of_cross3_pos hw hc1
  have hnc2 : ¬ Collinear3 0 w w2 := not_collinear3_of_cross3_pos hw hc2
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul w hw
  have hax : (w - 0 : V3) = dist w 0 • e3 := by simpa [dist_zero_right] using halign
  obtain ⟨-, -, hu1, hw1f, hframes1⟩ := azim_master 0 w u w1
  obtain ⟨ψ1, ru1, r1, repu1, rep1, hru1, hr1⟩ := hframes1 e1 e2 e3 hon hax hw
  obtain ⟨-, -, hu2, hw2f, hframes2⟩ := azim_master 0 w u w2
  obtain ⟨ψ2, ru2, r2, repu2, rep2, hru2, hr2⟩ := hframes2 e1 e2 e3 hon hax hw
  have hru1p : 0 < ru1 := hru1 hncu
  have hru2p : 0 < ru2 := hru2 hncu
  have hr1p : 0 < r1 := hr1 hnc1
  have hr2p : 0 < r2 := hr2 hnc2
  -- Show ψ1 and ψ2 differ by a multiple of 2π, so cos/sin match!
  have hz1 : zOf e1 e2 (u - 0) = (ru1 : ℂ) * Complex.exp ((ψ1 : ℂ) * I) := zOf_of_rep hon hax repu1
  have hz2 : zOf e1 e2 (u - 0) = (ru2 : ℂ) * Complex.exp ((ψ2 : ℂ) * I) := zOf_of_rep hon hax repu2
  have hexp_eq : Complex.exp ((ψ1 : ℂ) * I) = Complex.exp ((ψ2 : ℂ) * I) :=
    exp_pos_mul_eq_p hru1p hru2p (hz1.symm.trans hz2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have hψ_diff : ψ1 = ψ2 + n * (2 * Real.pi) := by
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  have hw1_eq : w1 = (r1 * Real.cos (ψ1 + azim 0 w u w1)) • e1 +
      (r1 * Real.sin (ψ1 + azim 0 w u w1)) • e2 + hw1f • w := by simpa [sub_zero] using rep1
  have hw2_eq : w2 = (r2 * Real.cos (ψ2 + azim 0 w u w2)) • e1 +
      (r2 * Real.sin (ψ2 + azim 0 w u w2)) • e2 + hw2f • w := by simpa [sub_zero] using rep2
  have hdet_eq := det3_frame_rep halign hw1_eq hw2_eq
  have hsin_eq : Real.sin (ψ2 + azim 0 w u w2 - (ψ1 + azim 0 w u w1)) =
      Real.sin (azim 0 w u w2 - azim 0 w u w1) := by
    rw [hψ_diff]
    have : ψ2 + azim 0 w u w2 - (ψ2 + ↑n * (2 * Real.pi) + azim 0 w u w1) =
        (azim 0 w u w2 - azim 0 w u w1) + (-n : ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_int_mul_two_pi]
  rw [hsin_eq] at hdet_eq
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hde := det3_orthonormal3_pos hon
  have hsin_nn : 0 ≤ Real.sin (azim 0 w u w2 - azim 0 w u w1) := by
    have hcoeff : 0 < ‖w‖ * r1 * r2 * det3 e1 e2 e3 := by positivity
    nlinarith
  by_contra hlt
  push Not at hlt
  have hpos : 0 < azim 0 w u w1 - azim 0 w u w2 := by linarith
  have hlt_pi : azim 0 w u w1 - azim 0 w u w2 < Real.pi := by linarith [azim_nonneg 0 w u w2]
  have hsin_pos : 0 < Real.sin (azim 0 w u w1 - azim 0 w u w2) :=
    Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
  have hneg : Real.sin (azim 0 w u w2 - azim 0 w u w1) = -Real.sin (azim 0 w u w1 - azim 0 w u w2) := by
    rw [← Real.sin_neg]; congr 1; ring
  linarith

/-- Pure `nlinarith`: for `a, b, c` in `[2, 2.52]` with edges `dist a b ∈ [2, √8]`, `dist b c ≤ √8`,
and diagonal `dist a c ≥ 2.52`, we ALWAYS have `dihTri a b c < π`! -/
lemma dihTri_lt_pi_of_adj_diag {a b c : V3}
    (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52)
    (hb1 : 2 ≤ ‖b‖) (hb2 : ‖b‖ ≤ 2.52)
    (hc1 : 2 ≤ ‖c‖) (hc2 : ‖c‖ ≤ 2.52)
    (hab1 : 2 ≤ dist a b) (hab2 : dist a b ≤ Real.sqrt 8)
    (hbc2 : dist b c ≤ Real.sqrt 8) (hac1 : 2.52 ≤ dist a c)
    (hcab : 0 < ‖cross3 a b‖) (hcac : 0 < ‖cross3 a c‖) :
    dihTri a b c < Real.pi := by
  have hle : dihTri a b c ≤ Real.pi := by rw [dihTri_eq_arccos hcab hcac]; exact Real.arccos_le_pi _
  apply lt_of_le_of_ne hle
  intro hpi
  have hanti := cross3_antiparallel_of_dihTri_pi hcab hcac hpi
  have hdot_cr : dot3 (cross3 a b) (cross3 a c) = -(‖cross3 a b‖ * ‖cross3 a c‖) := by
    conv_lhs => rw [hanti]
    rw [dot3_smul_right, dot3_self]; field_simp [hcab.ne']
  have hlag := dot3_cross3_cross3 a b a c
  rw [dot3_self, dot3_comm b a] at hlag
  have h2ab := two_dot_eq_norm_sq_sub_dist_sq a b; rw [← dot3_eq_dotProduct] at h2ab
  have h2ac := two_dot_eq_norm_sq_sub_dist_sq a c; rw [← dot3_eq_dotProduct] at h2ac
  have h2bc := two_dot_eq_norm_sq_sub_dist_sq b c; rw [← dot3_eq_dotProduct] at h2bc
  have hcr_prod : ‖a‖ ^ 2 * dot3 b c = dot3 a b * dot3 a c - ‖cross3 a b‖ * ‖cross3 a c‖ := by linarith
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hdab_nn : 0 ≤ dot3 a b := by
    have h1 : dist a b ^ 2 ≤ 8 := by nlinarith [dist_nonneg (x := a) (y := b), Real.sqrt_nonneg 8, hsq8]
    nlinarith
  have hdbc_nn : 0 ≤ dot3 b c := by
    have h1 : dist b c ^ 2 ≤ 8 := by nlinarith [dist_nonneg (x := b) (y := c), Real.sqrt_nonneg 8, hsq8]
    nlinarith
  have hcab_sq : ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - dot3 a b ^ 2 := by
    rw [← dot3_self (cross3 a b), dot3_cross3_cross3, dot3_self, dot3_self, dot3_comm b a]; ring
  have hcac_sq : ‖cross3 a c‖ ^ 2 = ‖a‖ ^ 2 * ‖c‖ ^ 2 - dot3 a c ^ 2 := by
    rw [← dot3_self (cross3 a c), dot3_cross3_cross3, dot3_self, dot3_self, dot3_comm c a]; ring
  rcases le_or_gt (dot3 a c) 0 with hdac_le | hdac_pos
  · nlinarith [mul_pos hcab hcac]
  · -- Both `dot3 a b > 0` and `dot3 a c > 0`: show `(dot3 a b)(dot3 a c) < ‖cross3 a b‖ * ‖cross3 a c‖`
    have hdab_ub : dot3 a b ≤ 0.7 * (‖a‖ * ‖b‖) := by
      have ha_conv : 0 ≤ (2.52 - ‖a‖) * (‖a‖ - 2) := mul_nonneg (by linarith) (by linarith)
      have hb_conv : 0 ≤ (2.52 - ‖b‖) * (‖b‖ - 2) := mul_nonneg (by linarith) (by linarith)
      have hab_conv : 0 ≤ (2.52 - ‖a‖) * (2.52 - ‖b‖) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hdac_ub : dot3 a c ≤ 0.5 * (‖a‖ * ‖c‖) := by nlinarith
    have hsq_lt : (dot3 a b * dot3 a c) ^ 2 < (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 := by
      have h1 : dot3 a b ^ 2 ≤ 0.49 * (‖a‖ ^ 2 * ‖b‖ ^ 2) := by nlinarith
      have h2 : dot3 a c ^ 2 ≤ 0.25 * (‖a‖ ^ 2 * ‖c‖ ^ 2) := by nlinarith
      have h3 : ‖a‖ ^ 2 * ‖c‖ ^ 2 * dot3 a b ^ 2 ≤ 0.49 * (‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2) := by
        nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖c‖]
      have h4 : ‖a‖ ^ 2 * ‖b‖ ^ 2 * dot3 a c ^ 2 ≤ 0.25 * (‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2) := by
        nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
      have h5 : (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 - (dot3 a b * dot3 a c) ^ 2 =
          ‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2 - ‖a‖ ^ 2 * ‖c‖ ^ 2 * dot3 a b ^ 2 -
            ‖a‖ ^ 2 * ‖b‖ ^ 2 * dot3 a c ^ 2 := by
        rw [mul_pow, hcab_sq, hcac_sq]; ring
      have ha4 : 0 < ‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2 := by positivity
      linarith
    have hlt_prod : dot3 a b * dot3 a c < ‖cross3 a b‖ * ‖cross3 a c‖ := by
      nlinarith [mul_pos hcab hcac, mul_nonneg hdab_nn hdac_pos.le]
    have hnn_lhs : 0 ≤ ‖a‖ ^ 2 * dot3 b c := mul_nonneg (by positivity) hdbc_nn
    linarith

/-! ## 3. Cyclic 5-Vertex Extraction from `ConvexLocalFan V E FF` (`V.ncard = 5`) -/

private lemma mem_dart1_endpoints5 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) : d.1 ∈ V ∧ d.2 ∈ V ∧ d.1 ≠ d.2 := by
  have he : {d.1, d.2} ∈ E := hd
  have hv1 : d.1 ∈ V := hfan.1 (Set.mem_sUnion.mpr ⟨{d.1, d.2}, he, by simp⟩)
  have hv2 : d.2 ∈ V := hfan.1 (Set.mem_sUnion.mpr ⟨{d.1, d.2}, he, by simp⟩)
  have hne : d.1 ≠ d.2 := by
    intro h
    have hcard : ({d.1, d.2} : Set V3).ncard = 2 := by
      have hg := hfan.2.1 {d.1, d.2} he
      rw [Set.ncard_eq_toFinset_card {d.1, d.2} hg.1]
      exact hg.2
    rw [h, Set.pair_eq_singleton, Set.ncard_singleton] at hcard
    omega
  exact ⟨hv1, hv2, hne⟩

private lemma sigmaFan_of_two5 {V : Set V3} {E : Set (Set V3)} (_hfan : FAN 0 V E)
    {v u w : V3} (hne : u ≠ w) (hee : ee v E = {u, w}) :
    sigmaFan 0 Set.univ E v u = w := by
  have hse : setOfEdge v Set.univ E = ee v E := by ext z; simp [setOfEdge, ee]
  unfold sigmaFan
  rw [hse, hee]
  have hnot : ({u, w} : Set V3) ≠ {u} := by
    intro h
    have : w ∈ ({u} : Set V3) := by rw [← h]; simp
    exact hne (Set.mem_singleton_iff.mp this).symm
  rw [if_neg hnot]
  have hex : ∃ z, z ∈ ({u, w} : Set V3) ∧ z ≠ u ∧
      ∀ z1 ∈ ({u, w} : Set V3), z1 ≠ u → azim 0 v u z ≤ azim 0 v u z1 := by
    refine ⟨w, by simp, hne.symm, fun z1 hz1 hz1ne => ?_⟩
    rcases Set.mem_insert_iff.mp hz1 with rfl | hzw
    · exact (hz1ne rfl).elim
    · rw [Set.mem_singleton_iff.mp hzw]
  have hspec := Classical.epsilon_spec hex
  rcases Set.mem_insert_iff.mp hspec.1 with hzu | hzw
  · exact (hspec.2.1 hzu).elim
  · exact Set.mem_singleton_iff.mp hzw

private lemma dart1_ncard_eq_two_mul_V5 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hdeg : ∀ u ∈ V, (ee u E).ncard = 2) :
    (dart1OfFan V E).ncard = 2 * V.ncard := by
  have hfinV : V.Finite := hfan.2.2.1.1
  have hfinD : (dart1OfFan V E).Finite := finite_dart1_fan hfan
  have hbi : hfinD.toFinset = hfinV.toFinset.biUnion (fun u =>
      (hfinV.subset (fun w (hw : w ∈ ee u E) =>
        hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩))).toFinset.map
        ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨a, b⟩
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · intro hab; have hm := mem_dart1_endpoints5 hfan hab; exact ⟨a, hm.1, b, hab, rfl⟩
    · rintro ⟨u, -, w, hw, h⟩; cases h; exact hw
  rw [Set.ncard_eq_toFinset_card _ hfinD, Set.ncard_eq_toFinset_card _ hfinV, hbi, Finset.card_biUnion]
  · calc ∑ u ∈ hfinV.toFinset,
          ((hfinV.subset (fun w (hw : w ∈ ee u E) =>
            hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩))).toFinset.map
            ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩).card
        = ∑ u ∈ hfinV.toFinset, 2 := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.card_map, ← Set.ncard_eq_toFinset_card (ee u E)
              (hfinV.subset (fun w (hw : w ∈ ee u E) =>
                hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩)))]
            exact hdeg u (hfinV.mem_toFinset.mp hu)
      _ = 2 * hfinV.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro u1 _ u2 _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
    obtain ⟨w1, -, rfl⟩ := hp1; obtain ⟨w2, -, h2⟩ := hp2
    exact hne (Prod.mk.inj h2).1.symm

private lemma isCyclic5_has_adj (a b c : Fin 5) (h : IsCyclic5 a b c) :
    (b = a + 1 ∧ c ≠ a) ∨ (c = b + 1 ∧ a ≠ b) ∨ (a = c + 1 ∧ b ≠ c) := by
  revert h; unfold IsCyclic5; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma fin5_val_succ_mod (i : Fin 5) : (i + 1).val = (i.val + 1) % 5 := by
  fin_cases i <;> decide

private lemma fin5_41 (i : Fin 5) : i + 4 + 1 = i := by fin_cases i <;> decide
private lemma fin5_11 (i : Fin 5) : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
private lemma fin5_12 (i : Fin 5) : i + 1 + 2 = i + 3 := by fin_cases i <;> decide
private lemma fin5_13 (i : Fin 5) : i + 1 + 3 = i + 4 := by fin_cases i <;> decide
private lemma fin5_14 (i : Fin 5) : i + 1 + 4 = i := by fin_cases i <;> decide
private lemma fin5_21 (i : Fin 5) : i + 2 + 1 = i + 3 := by fin_cases i <;> decide
private lemma fin5_22 (i : Fin 5) : i + 2 + 2 = i + 4 := by fin_cases i <;> decide
private lemma fin5_23 (i : Fin 5) : i + 2 + 3 = i := by fin_cases i <;> decide
private lemma fin5_24 (i : Fin 5) : i + 2 + 4 = i + 1 := by fin_cases i <;> decide
private lemma fin5_31 (i : Fin 5) : i + 3 + 1 = i + 4 := by fin_cases i <;> decide
private lemma fin5_32 (i : Fin 5) : i + 3 + 2 = i := by fin_cases i <;> decide
private lemma fin5_33 (i : Fin 5) : i + 3 + 3 = i + 1 := by fin_cases i <;> decide
private lemma fin5_34 (i : Fin 5) : i + 3 + 4 = i + 2 := by fin_cases i <;> decide
private lemma fin5_42 (i : Fin 5) : i + 4 + 2 = i + 1 := by fin_cases i <;> decide
private lemma fin5_43 (i : Fin 5) : i + 4 + 3 = i + 2 := by fin_cases i <;> decide
private lemma fin5_44 (i : Fin 5) : i + 4 + 4 = i + 3 := by fin_cases i <;> decide

/-- **MAIN EXTRACTION THEOREM**:
Any 5-vertex `ConvexLocalFan V E FF` with `V ⊆ ballAnnulus`, perimeter edges in `[2, 2*h0]`,
and non-edges `≥ d_min` (`2.52 ≤ d_min`) yields a cyclic `v : Fin 5 → V3` with
`v ∈ Poly5 d_min` AND `tauFun V E FF = tau5 v`! -/
theorem convexLocalFan_card5_to_Poly5G {e0_hi d_min : ℝ}
    (he_lo : 2.52 ≤ e0_hi) (he_hi : e0_hi ≤ Real.sqrt 8) (hd_min : 2.52 ≤ d_min)
    {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hclf : ConvexLocalFan V E FF) (hball : V ⊆ ballAnnulus) (hcard : V.ncard = 5)
    (hdiag_in : ∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → d_min ≤ dist v w)
    (v0 w0 : V3) (hpro_mem : {v0, w0} ∈ E)
    (hpro_bd : 2 ≤ dist v0 w0 ∧ dist v0 w0 ≤ e0_hi)
    (hother : ∀ u w : V3, {u, w} ∈ E → {u, w} ≠ ({v0, w0} : Set V3) →
      2 ≤ dist u w ∧ dist u w ≤ 2 * h0) :
    ∃ v : Fin 5 → V3, v ∈ Poly5G e0_hi d_min ∧
      ({v 0, v 1} : Set V3) = {v0, w0} ∧ tauFun V E FF = tau5 v := by
  obtain ⟨⟨hfan, x0, hx0D, hFFeq, hdih, hdeg⟩, hconv⟩ := hclf
  set H := hypermapOfFan 0 V E hfan
  set f := H.faceMap
  have hD_coe : (H.darts : Set (V3 × V3)) = dart1OfFan V E := by
    dsimp [H, hypermapOfFan]; exact (finite_dart1_fan hfan).coe_toFinset
  have hD_card : H.darts.card = 10 := by
    have hc := dart1_ncard_eq_two_mul_V5 hfan hdeg
    rw [hcard] at hc; rw [← Set.ncard_coe_finset, hD_coe]; omega
  have hFF_card : FF.ncard = 5 := by have h1 := hdih.1; omega
  have hord : HasOrders f 5 := by rw [← hFF_card]; exact hdih.2.2.1
  have hd_mem_FF : ∀ n : ℕ, (f ^ n) x0 ∈ FF := fun n => by rw [hFFeq]; exact ⟨n, rfl⟩
  have hFF_sub_D : FF ⊆ (H.darts : Set (V3 × V3)) := by
    intro y hy; rw [hFFeq] at hy; obtain ⟨n, rfl⟩ := hy
    induction n with
    | zero => simpa using hx0D
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_contra hnot
      have h1 : f (f ((f ^ k) x0)) = f ((f ^ k) x0) := H.faceMap_permutes _ hnot
      have h2 : f ((f ^ k) x0) = (f ^ k) x0 := f.injective h1
      rw [h2] at hnot; exact hnot ih
  have hd_in_dart1 : ∀ n : ℕ, (f ^ n) x0 ∈ dart1OfFan V E := fun n =>
    hD_coe ▸ hFF_sub_D (hd_mem_FF n)
  have hf_on_dart1 : ∀ d ∈ dart1OfFan V E, f d = fFanPair 0 V E d := fun d hd => by
    dsimp [f, H, hypermapOfFan]
    exact apply_extendPerm_of_mem (by rw [(finite_dart1_fan hfan).coe_toFinset]; exact hd)
  have hf_fst : ∀ n : ℕ, ((f ^ (n + 1)) x0).1 = ((f ^ n) x0).2 := fun n => by
    rw [pow_succ', Equiv.Perm.mul_apply, hf_on_dart1 _ (hd_in_dart1 n)]; rfl
  have hf_mod : ∀ n : ℕ, (f ^ n) x0 = (f ^ (n % 5)) x0 := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, Equiv.Perm.mul_apply, pow_mul, hord.2, one_pow, Equiv.Perm.one_apply]
  let d : Fin 5 → V3 × V3 := fun i => (f ^ i.val) x0
  let v : Fin 5 → V3 := fun i => (d i).1
  have hd_eq : ∀ i : Fin 5, d i = (v i, v (i + 1)) := by
    intro i
    refine Prod.ext rfl ?_
    change (d i).2 = ((f ^ (i + 1).val) x0).1
    rw [fin5_val_succ_mod, ← hf_mod (i.val + 1), hf_fst]
  have hd_mem_d1 : ∀ i : Fin 5, (v i, v (i + 1)) ∈ dart1OfFan V E := fun i => by
    rw [← hd_eq i]; exact hd_in_dart1 i.val
  have he_mem : ∀ i : Fin 5, {v i, v (i + 1)} ∈ E := fun i => hd_mem_d1 i
  have hFF_range : FF = Set.range d := by
    ext y; rw [hFFeq]; constructor
    · rintro ⟨n, rfl⟩; refine ⟨⟨n % 5, Nat.mod_lt n (by omega)⟩, (hf_mod n).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
  have hV_sub : V ⊆ Set.range v := by
    intro u hu
    have hne_ee : (ee u E).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hdeg u hu]; omega)
    obtain ⟨w, hw⟩ := hne_ee
    have huwD : (u, w) ∈ (H.darts : Set (V3 × V3)) := by rw [hD_coe]; exact hw
    have hcov := hdih.2.1 x0 hx0D; rw [← hFFeq] at hcov; rw [← hcov] at huwD
    rcases huwD with hmem | ⟨y, hy, hyEq⟩
    · rw [hFF_range] at hmem; obtain ⟨i, hi⟩ := hmem
      exact ⟨i, congrArg Prod.fst hi⟩
    · have hyD : y ∈ dart1OfFan V E := hD_coe ▸ hFF_sub_D hy
      have hn : H.nodeMap y = nFanPair 0 V E y := by
        dsimp [H, hypermapOfFan]
        exact apply_extendPerm_of_mem (by rw [(finite_dart1_fan hfan).coe_toFinset]; exact hyD)
      rw [hn] at hyEq
      rw [hFF_range] at hy; obtain ⟨i, rfl⟩ := hy
      exact ⟨i, (Prod.mk.inj hyEq).1⟩
  have hrange_sub : Set.range v ⊆ V := by
    rintro _ ⟨i, rfl⟩; exact (mem_dart1_endpoints5 hfan (hd_mem_d1 i)).1
  have hV_eq : V = Set.range v := Set.Subset.antisymm hV_sub hrange_sub
  -- From `V = Set.range v` and `V.ncard = 5`, `v` is injective!
  have hv_inj : Function.Injective v := by
    have hcard_img : (Finset.univ.image v).card = 5 := by
      have hset : (Finset.univ.image v : Set V3) = V := by
        rw [hV_eq]; ext x; simp
      rw [← Set.ncard_coe_finset, hset, hcard]
    have hcard_eq : (Finset.univ.image v).card = (Finset.univ : Finset (Fin 5)).card := by
      simpa using hcard_img
    have hinjOn := Finset.card_image_iff.mp hcard_eq
    intro i j hij
    exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hd_inj : Function.Injective d := by
    intro i j hij
    exact hv_inj (congrArg Prod.fst hij)
  -- Each vertex has exact 2-element neighborhood `ee (v i) E = {v (i+1), v (i+4)}`
  have hee_eq : ∀ i : Fin 5, ee (v i) E = {v (i + 1), v (i + 4)} := by
    intro i
    have hne14 : v (i + 1) ≠ v (i + 4) := fun h => by
      have := hv_inj h; revert this; fin_cases i <;> decide
    have he4 : {v i, v (i + 4)} ∈ E := by
      have h := he_mem (i + 4); rw [fin5_41, Set.pair_comm] at h; exact h
    have hsub2 : ({v (i + 1), v (i + 4)} : Set V3) ⊆ ee (v i) E := by
      intro z hz; rcases hz with rfl | rfl
      · exact he_mem i
      · exact he4
    have hfin : (ee (v i) E).Finite :=
      hfan.2.2.1.1.subset (fun w hw => hfan.1 (Set.mem_sUnion.mpr ⟨{v i, w}, hw, by simp⟩))
    have hc1 : ({v (i + 1), v (i + 4)} : Set V3).ncard = 2 := Set.ncard_pair hne14
    have hc2 : (ee (v i) E).ncard = 2 := hdeg (v i) (hrange_sub ⟨i, rfl⟩)
    exact (Set.eq_of_subset_of_ncard_le hsub2 (by omega) hfin).symm
  have hdiag_not_E : ∀ i : Fin 5, {v i, v (i + 2)} ∉ E := by
    intro i h
    have hmem : v (i + 2) ∈ ee (v i) E := h
    rw [hee_eq i] at hmem
    rcases hmem with h1 | h4
    · have := hv_inj h1; revert this; fin_cases i <;> decide
    · have := hv_inj h4; revert this; fin_cases i <;> decide
  -- Find the unique cyclic shift `s : Fin 5` placing `{v0, w0}` at edge `0` (`{v s, v (s + 1)}`)!
  have hv0_mem : v0 ∈ V := hfan.1 (Set.mem_sUnion.mpr ⟨{v0, w0}, hpro_mem, by simp⟩)
  obtain ⟨k0, hk0⟩ := hV_sub hv0_mem
  have hw0_ee : w0 ∈ ee (v k0) E := by rw [hk0]; exact hpro_mem
  rw [hee_eq k0] at hw0_ee
  have hex_shift : ∃ s : Fin 5, ({v s, v (s + 1)} : Set V3) = {v0, w0} := by
    rcases hw0_ee with hw1 | hw4
    · exact ⟨k0, by rw [hk0, hw1]⟩
    · refine ⟨k0 + 4, ?_⟩
      rw [fin5_41, hk0, hw4, Set.pair_comm]
  obtain ⟨s, hs_edge⟩ := hex_shift
  have hsq8_le_301 : Real.sqrt 8 ≤ 3.01 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.01)]; exact Real.sqrt_le_sqrt (by norm_num)
  have he_hi301 : e0_hi ≤ 3.01 := le_trans he_hi hsq8_le_301
  -- Norm, edge, and diagonal bounds on the shifted 5-tuple `vs i := v (s + i)`!
  let vs : Fin 5 → V3 := fun i => v (s + i)
  let ds : Fin 5 → V3 × V3 := fun i => d (s + i)
  have hvs_inj : Function.Injective vs := fun a b h => by
    have := hv_inj h; exact add_left_cancel this
  have hds_inj : Function.Injective ds := fun a b h => by
    have := hd_inj h; exact add_left_cancel this
  have hs_edge' : ({vs 0, vs 1} : Set V3) = {v0, w0} := by
    simp only [vs, add_zero]; exact hs_edge
  have hnorm : ∀ i : Fin 5, 2 ≤ ‖vs i‖ ∧ ‖vs i‖ ≤ 2.52 := by
    intro i
    have hb := hball (hrange_sub ⟨s + i, rfl⟩)
    simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
               dist_zero_right, not_lt] at hb
    have h52 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
    exact ⟨hb.2, by linarith [hb.1]⟩
  have hedge : ∀ i : Fin 5, 2 ≤ dist (vs i) (vs (i + 1)) ∧ dist (vs i) (vs (i + 1)) ≤ edgeHi5 e0_hi i := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; unfold edgeHi5; simp only [↓reduceIte]
      have hpair : (vs 0 = v0 ∧ vs 1 = w0) ∨ (vs 0 = w0 ∧ vs 1 = v0) := by
        have h1 : vs 0 ∈ ({v0, w0} : Set V3) := by rw [← hs_edge']; simp
        have h2 : vs 1 ∈ ({v0, w0} : Set V3) := by rw [← hs_edge']; simp
        have hne : vs 0 ≠ vs 1 := fun h => by have := hvs_inj h; exact absurd this (by decide)
        rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
        · exact absurd h2.symm hne
        · exact Or.inl ⟨rfl, h2⟩
        · exact Or.inr ⟨rfl, h2⟩
        · exact absurd h2.symm hne
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [zero_add]; rw [h1, h2]; exact hpro_bd
      · simp only [zero_add]; rw [h1, h2, dist_comm]; exact hpro_bd
    · unfold edgeHi5; simp only [hi0, ↓reduceIte]
      have hmem_e : {vs i, vs (i + 1)} ∈ E := by
        have := he_mem (s + i); rwa [add_assoc] at this
      have hne_pro : ({vs i, vs (i + 1)} : Set V3) ≠ {v0, w0} := by
        intro heq; rw [← hs_edge'] at heq
        have h1 : vs i ∈ ({vs 0, vs 1} : Set V3) := by rw [← heq]; simp
        have h2 : vs (i + 1) ∈ ({vs 0, vs 1} : Set V3) := by rw [← heq]; simp
        rcases h1 with h1 | h1
        · exact hi0 (hvs_inj h1)
        · have hi1 : i = 1 := hvs_inj h1
          rcases h2 with h2 | h2
          · have : i + 1 = 0 := hvs_inj h2; subst hi1; revert this; decide
          · have : i + 1 = 1 := hvs_inj h2; subst hi1; revert this; decide
      have h := hother (vs i) (vs (i + 1)) hmem_e hne_pro
      have h52 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
      exact ⟨h.1, by linarith [h.2]⟩
  have hdiag : ∀ i : Fin 5, d_min ≤ dist (vs i) (vs (i + 2)) := by
    intro i
    have hne : vs i ≠ vs (i + 2) := fun h => by
      have := hvs_inj h; revert this; fin_cases i <;> decide
    have hnotE : {vs i, vs (i + 2)} ∉ E := by
      have := hdiag_not_E (s + i); rwa [add_assoc] at this
    exact hdiag_in (vs i) (vs (i + 2)) hne (hrange_sub ⟨s + i, rfl⟩) (hrange_sub ⟨s + (i + 2), rfl⟩) hnotE
  have hd_lo : (2 : ℝ) ≤ d_min := by linarith
  have hcr : ∀ {x y : Fin 5}, x ≠ y → 0 < ‖cross3 (vs x) (vs y)‖ := fun hxy =>
    cross3_pos_of_bounds_G he_hi301 hd_lo hnorm hedge hdiag hxy
  have hv_ne0 : ∀ i : Fin 5, vs i ≠ 0 := fun i => norm_pos_iff.mp (by linarith [(hnorm i).1])
  have hsig : ∀ i : Fin 5, sigmaFan 0 Set.univ E (vs i) (vs (i + 1)) = vs (i + 4) := by
    intro i
    have hne14 : vs (i + 1) ≠ vs (i + 4) := fun h => by
      have := hvs_inj h; revert this; fin_cases i <;> decide
    have hee' : ee (vs i) E = {vs (i + 1), vs (i + 4)} := by
      have h := hee_eq (s + i); simpa only [vs, add_assoc] using h
    exact sigmaFan_of_two5 hfan hne14 hee'
  have hA : ∀ i : Fin 5, azimInFan (ds i) E = azim 0 (vs i) (vs (i + 1)) (vs (i + 4)) ∧
      wedgeInFanGe (ds i) E = wedgeGe 0 (vs i) (vs (i + 1)) (vs (i + 4)) := by
    intro i
    have hdeq' : ds i = (vs i, vs (i + 1)) := by
      have h := hd_eq (s + i); simpa only [ds, vs, add_assoc] using h
    rw [hdeq']
    have hgt : 1 < (ee (vs i) E).ncard := by rw [hdeg (vs i) (hrange_sub ⟨s + i, rfl⟩)]; omega
    exact ⟨by unfold azimInFan; simp [hgt, hsig i], by unfold wedgeInFanGe; simp [hgt, hsig i]⟩
  have hconv_i : ∀ i : Fin 5, azim 0 (vs i) (vs (i + 1)) (vs (i + 4)) ≤ Real.pi ∧
      ∀ j : Fin 5, azim 0 (vs i) (vs (i + 1)) (vs j) ≤ azim 0 (vs i) (vs (i + 1)) (vs (i + 4)) := by
    intro i
    have hc := hconv (ds i) (by rw [hFF_range]; exact ⟨s + i, rfl⟩)
    rw [(hA i).1, (hA i).2] at hc
    exact ⟨hc.1, fun j => (hc.2 (hrange_sub ⟨s + j, rfl⟩)).2⟩
  have hdet_adj : ∀ i j : Fin 5, 0 ≤ det3 (vs i) (vs (i + 1)) (vs j) := by
    intro i j
    by_cases hij : i = j
    · rw [← hij, det3_cyclic, det3_self_right]
    · by_cases hi1j : i + 1 = j
      · rw [← hi1j, det3_self_right]
      · exact (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i)
          (hcr (fin5_ne_add i (by decide : (1 : Fin 5) ≠ 0))) (hcr hij)
          (le_trans ((hconv_i i).2 j) (hconv_i i).1)).1
  have hdet : ∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (vs a) (vs b) (vs c) := by
    intro a b c hcyc
    rcases isCyclic5_has_adj a b c hcyc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hdet_adj a c
    · rw [det3_cyclic]; exact hdet_adj b a
    · rw [det3_cyclic, det3_cyclic]; exact hdet_adj c b
  have hedge_sq8 : ∀ i : Fin 5, dist (vs i) (vs (i + 1)) ≤ Real.sqrt 8 := fun i => by
    have h := (hedge i).2; unfold edgeHi5 at h
    split_ifs at h
    · exact le_trans h he_hi
    · exact le_trans h (le_trans he_lo he_hi)
  have hang_eq : ∀ i : Fin 5, poly5Angle vs i = azim 0 (vs i) (vs (i + 1)) (vs (i + 4)) := by
    intro i
    have hc1 := hcr (fin5_ne_add i (by decide : (1 : Fin 5) ≠ 0))
    have hc2 := hcr (fin5_ne_add i (by decide : (2 : Fin 5) ≠ 0))
    have hc3 := hcr (fin5_ne_add i (by decide : (3 : Fin 5) ≠ 0))
    have hc4 := hcr (fin5_ne_add i (by decide : (4 : Fin 5) ≠ 0))
    have hnc1 := not_collinear3_of_cross3_pos (hv_ne0 i) hc1
    have hnc2 := not_collinear3_of_cross3_pos (hv_ne0 i) hc2
    have hnc3 := not_collinear3_of_cross3_pos (hv_ne0 i) hc3
    have hnc4 := not_collinear3_of_cross3_pos (hv_ne0 i) hc4
    have h12_eq := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc1 hc2
      (le_trans ((hconv_i i).2 (i + 2)) (hconv_i i).1)).2
    have h12_lt : azim 0 (vs i) (vs (i + 1)) (vs (i + 2)) < Real.pi := by
      rw [h12_eq]
      have he12 : dist (vs (i + 1)) (vs (i + 2)) ≤ Real.sqrt 8 := by
        have h := hedge_sq8 (i + 1); rwa [fin5_11] at h
      exact dihTri_lt_pi_of_adj_diag (hnorm i).1 (hnorm i).2 (hnorm (i + 1)).1 (hnorm (i + 1)).2
        (hnorm (i + 2)).1 (hnorm (i + 2)).2 (hedge i).1 (hedge_sq8 i) he12
        (le_trans hd_min (hdiag i)) hc1 hc2
    have hle_23 : azim 0 (vs i) (vs (i + 1)) (vs (i + 2)) ≤ azim 0 (vs i) (vs (i + 1)) (vs (i + 3)) :=
      azim_le_of_det3_nonneg (hv_ne0 i) hc1 hc2 hc3 h12_lt
        (le_trans ((hconv_i i).2 (i + 3)) (hconv_i i).1)
        (hdet _ _ _ (isCyclic5_shift i 2 3 (by decide)))
    have hadd1 := azim_add_of_le_p (hv_ne0 i) hnc1 hnc3 hnc4 ((hconv_i i).2 (i + 3))
    have hadd2 := azim_add_of_le_p (hv_ne0 i) hnc1 hnc2 hnc3 hle_23
    have h23_le_pi : azim 0 (vs i) (vs (i + 2)) (vs (i + 3)) ≤ Real.pi := by
      linarith [azim_nonneg 0 (vs i) (vs (i + 1)) (vs (i + 2)), hadd2, (hconv_i i).2 (i + 3), (hconv_i i).1]
    have h34_le_pi : azim 0 (vs i) (vs (i + 3)) (vs (i + 4)) ≤ Real.pi := by
      linarith [azim_nonneg 0 (vs i) (vs (i + 1)) (vs (i + 3)), hadd1, (hconv_i i).1]
    have h23_eq := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc2 hc3 h23_le_pi).2
    have h34_eq := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc3 hc4 h34_le_pi).2
    unfold poly5Angle
    linarith
  have hmem : vs ∈ Poly5G e0_hi d_min := ⟨hnorm, hedge, hdiag, hdet, fun i => by rw [hang_eq i]; exact (hconv_i i).1⟩
  refine ⟨vs, hmem, hs_edge', ?_⟩
  unfold tauFun tau5
  rw [hFF_card]
  have hFF_range_s : FF = Set.range ds := by
    rw [hFF_range]; ext y; constructor
    · rintro ⟨i, rfl⟩; exact ⟨i - s, by dsimp [ds]; rw [add_sub_cancel]⟩
    · rintro ⟨i, rfl⟩; exact ⟨s + i, rfl⟩
  have hfinFF : FF.Finite := by rw [hFF_range_s]; exact Set.finite_range ds
  unfold setSum
  rw [dif_pos hfinFF]
  have hfs : hfinFF.toFinset = Finset.univ.image ds := by
    ext y; simp [hFF_range_s]
  rw [hfs, Finset.sum_image (fun a _ b _ h => hds_inj h)]
  have hsum_eq : (∑ i : Fin 5, rhoFun ‖(ds i).1‖ * azimInFan (ds i) E) =
      ∑ i : Fin 5, rhoV ‖vs i‖ * poly5Angle vs i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfst : (ds i).1 = vs i := rfl
    rw [hfst, (hA i).1, hang_eq i, rho_rho_fun, ← rhoV_eq_rho]
  rw [hsum_eq, sol0V_eq_sol0]
  norm_num; ring

/-- Standard 5-gon extraction (`std5` and `pent_diag`), corollary of `convexLocalFan_card5_to_Poly5G`. -/
theorem convexLocalFan_card5_to_Poly5 {d_min : ℝ} (hd_min : 2.52 ≤ d_min)
    {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hclf : ConvexLocalFan V E FF) (hball : V ⊆ ballAnnulus) (hcard : V.ncard = 5)
    (hdiag_in : ∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → d_min ≤ dist v w)
    (hedge_in : ∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) :
    ∃ v : Fin 5 → V3, v ∈ Poly5 d_min ∧ tauFun V E FF = tau5 v := by
  have hE_ne : ∃ v0 w0 : V3, {v0, w0} ∈ E := by
    obtain ⟨⟨hfan, x0, hx0D, -, -, -⟩, -⟩ := hclf
    have hd1 : x0 ∈ dart1OfFan V E := by
      have : ((hypermapOfFan 0 V E hfan).darts : Set (V3 × V3)) = dart1OfFan V E := (finite_dart1_fan hfan).coe_toFinset
      exact this ▸ hx0D
    exact ⟨x0.1, x0.2, hd1⟩
  obtain ⟨v0, w0, hmem0⟩ := hE_ne
  have h52 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  have h252_sq8 : (2.52 : ℝ) ≤ Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.52)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hbd0 := hedge_in v0 w0 hmem0
  obtain ⟨v, hv, -, htau⟩ := convexLocalFan_card5_to_Poly5G (le_refl 2.52) h252_sq8 hd_min
    hclf hball hcard hdiag_in v0 w0 hmem0 ⟨hbd0.1, by linarith [hbd0.2]⟩ (fun u w huw _ => hedge_in u w huw)
  exact ⟨v, hv, htau⟩

/-- Prolonged 5-gon extraction (`pent_pro`), placing the prolonged edge `{v0, w0}` at index `0`! -/
theorem convexLocalFan_card5_pro_to_Poly5Pro
    {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hclf : ConvexLocalFan V E FF) (hball : V ⊆ ballAnnulus) (hcard : V.ncard = 5)
    (hdiag_in : ∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w)
    (v0 w0 : V3) (hpro_mem : {v0, w0} ∈ E)
    (hpro_lo : 2 * h0 ≤ dist v0 w0) (hpro_hi : dist v0 w0 ≤ Real.sqrt 8)
    (hother : ∀ u w : V3, {u, w} ∈ E → {u, w} ≠ ({v0, w0} : Set V3) →
      2 ≤ dist u w ∧ dist u w ≤ 2 * h0) :
    ∃ v : Fin 5 → V3, v ∈ Poly5Pro ∧ 2.52 ≤ dist (v 0) (v 1) ∧ tauFun V E FF = tau5 v := by
  have h52 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  have h252_sq8 : (2.52 : ℝ) ≤ Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.52)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsq8_301 : Real.sqrt 8 ≤ 3.01 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.01)]; exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨v, hv, hedge0, htau⟩ := convexLocalFan_card5_to_Poly5G h252_sq8 (le_refl _) (le_refl 2.52)
    hclf hball hcard (fun a b hab ha hb hne => by linarith [hdiag_in a b hab ha hb hne])
    v0 w0 hpro_mem ⟨by linarith, hpro_hi⟩ hother
  have hv_pro : v ∈ Poly5Pro := by
    refine ⟨hv.1, fun i => ⟨(hv.2.1 i).1, le_trans (hv.2.1 i).2 ?_⟩, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩
    unfold edgeHi5; split_ifs; exact hsq8_301; exact le_refl 2.52
  have hdist0 : 2.52 ≤ dist (v 0) (v 1) := by
    have h0 : v 0 ∈ ({v0, w0} : Set V3) := by rw [← hedge0]; simp
    have h1 : v 1 ∈ ({v0, w0} : Set V3) := by rw [← hedge0]; simp
    have hne : v 0 ≠ v 1 := fun h => by
      have := (hv.2.1 0).1; simp only [zero_add] at this; rw [h, dist_self] at this; linarith
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · rw [h0, h1]; linarith
    · rw [h0, h1, dist_comm]; linarith
    · exact absurd (h0.trans h1.symm) hne
  exact ⟨v, hv_pro, hdist0, htau⟩

/-! ## 4. Exact 5-gon Triangulation Identities on `Poly5` -/

/-- Exact 3-triangle fan split at any vertex `j : Fin 5` on `Poly5 d_min`:
`tau5 v = tauTri (v (j+1)) (v j) (v (j+2)) + tauTri (v j) (v (j+2)) (v (j+3)) + tauTri (v (j+4)) (v j) (v (j+3))`. -/
theorem poly5G_fan_split {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min) {v : Fin 5 → V3}
    (hv : v ∈ Poly5G e0_hi d_min) (j : Fin 5) :
    tau5 v =
      tauTri (v (j + 1)) (v j) (v (j + 2)) +
      tauTri (v j) (v (j + 2)) (v (j + 3)) +
      tauTri (v (j + 4)) (v j) (v (j + 3)) := by
  have hcr := fun {x y : Fin 5} (hxy : x ≠ y) => poly5G_cross3_pos he_hi hd_lo hv hxy
  have hnp : ∀ i : Fin 5, 0 < ‖v i‖ := fun i => by linarith [(hv.1 i).1]
  -- Angle at j+1: poly5Angle v (j+1) = dihTri (v (j+1)) (v (j+2)) (v j)
  have ha1 : poly5Angle v (j + 1) = dihTri (v (j + 1)) (v j) (v (j + 2)) := by
    have h := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (j + 1)
    rw [fin5_11, fin5_14, dihTri_sym] at h; exact h
  -- Angle at j+4: poly5Angle v (j+4) = dihTri (v (j+4)) (v j) (v (j+3))
  have ha4 : poly5Angle v (j + 4) = dihTri (v (j + 4)) (v j) (v (j + 3)) := by
    have h := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (j + 4)
    rw [fin5_41, fin5_44] at h; exact h
  -- Angle at j+2: splits into (j+3, j) + (j, j+1)
  have ha2 : poly5Angle v (j + 2) =
      dihTri (v (j + 2)) (v (j + 3)) (v j) + dihTri (v (j + 2)) (v j) (v (j + 1)) := by
    have h0 : poly5Angle v (j + 2) =
        dihTri (v (j + 2)) (v (j + 3)) (v (j + 4)) +
        dihTri (v (j + 2)) (v (j + 4)) (v j) +
        dihTri (v (j + 2)) (v j) (v (j + 1)) := by
      unfold poly5Angle; rw [fin5_21, fin5_22, fin5_23, fin5_24]
    have h340 : dihTri (v (j + 2)) (v (j + 3)) (v j) =
        dihTri (v (j + 2)) (v (j + 3)) (v (j + 4)) + dihTri (v (j + 2)) (v (j + 4)) (v j) := by
      have hc23 : 0 < ‖cross3 (v (j + 2)) (v (j + 3))‖ := by
        have := hcr (fin5_ne_add (j + 2) (by decide : (1 : Fin 5) ≠ 0)); rwa [fin5_21] at this
      have hc24 : 0 < ‖cross3 (v (j + 2)) (v (j + 4))‖ := by
        have := hcr (fin5_ne_add (j + 2) (by decide : (2 : Fin 5) ≠ 0)); rwa [fin5_22] at this
      have hc20 : 0 < ‖cross3 (v (j + 2)) (v j)‖ := by
        have := hcr (fin5_ne_add (j + 2) (by decide : (3 : Fin 5) ≠ 0)); rwa [fin5_23] at this
      have hc21 : 0 < ‖cross3 (v (j + 2)) (v (j + 1))‖ := by
        have := hcr (fin5_ne_add (j + 2) (by decide : (4 : Fin 5) ≠ 0)); rwa [fin5_24] at this
      have hnn : 0 ≤ dihTri (v (j + 2)) (v j) (v (j + 1)) := by
        rw [dihTri_eq_arccos hc20 hc21]; exact Real.arccos_nonneg _
      have hd1 : 0 ≤ det3 (v (j + 2)) (v (j + 3)) (v (j + 4)) := by
        have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (j + 2) 1 2 (by decide)); rwa [fin5_21, fin5_22] at this
      have hd2 : 0 ≤ det3 (v (j + 2)) (v (j + 4)) (v j) := by
        have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (j + 2) 2 3 (by decide)); rwa [fin5_22, fin5_23] at this
      exact dihTri_add_of_det3_nonneg (hnp (j + 2)) hc23 hc24 hc20 hd1 hd2 (by linarith [hv.2.2.2.2 (j + 2)])
    linarith
  -- Angle at j+3: splits into (j+4, j) + (j, j+2)
  have ha3 : poly5Angle v (j + 3) =
      dihTri (v (j + 3)) (v (j + 4)) (v j) + dihTri (v (j + 3)) (v j) (v (j + 2)) := by
    have h0 : poly5Angle v (j + 3) =
        dihTri (v (j + 3)) (v (j + 4)) (v j) +
        dihTri (v (j + 3)) (v j) (v (j + 1)) +
        dihTri (v (j + 3)) (v (j + 1)) (v (j + 2)) := by
      unfold poly5Angle; rw [fin5_31, fin5_32, fin5_33, fin5_34]
    have hc34 : 0 < ‖cross3 (v (j + 3)) (v (j + 4))‖ := by
      have := hcr (fin5_ne_add (j + 3) (by decide : (1 : Fin 5) ≠ 0)); rwa [fin5_31] at this
    have hc30 : 0 < ‖cross3 (v (j + 3)) (v j)‖ := by
      have := hcr (fin5_ne_add (j + 3) (by decide : (2 : Fin 5) ≠ 0)); rwa [fin5_32] at this
    have hc31 : 0 < ‖cross3 (v (j + 3)) (v (j + 1))‖ := by
      have := hcr (fin5_ne_add (j + 3) (by decide : (3 : Fin 5) ≠ 0)); rwa [fin5_33] at this
    have hc32 : 0 < ‖cross3 (v (j + 3)) (v (j + 2))‖ := by
      have := hcr (fin5_ne_add (j + 3) (by decide : (4 : Fin 5) ≠ 0)); rwa [fin5_34] at this
    have hnn : 0 ≤ dihTri (v (j + 3)) (v (j + 4)) (v j) := by
      rw [dihTri_eq_arccos hc34 hc30]; exact Real.arccos_nonneg _
    have hd1 : 0 ≤ det3 (v (j + 3)) (v j) (v (j + 1)) := by
      have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (j + 3) 2 3 (by decide)); rwa [fin5_32, fin5_33] at this
    have hd2 : 0 ≤ det3 (v (j + 3)) (v (j + 1)) (v (j + 2)) := by
      have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (j + 3) 3 4 (by decide)); rwa [fin5_33, fin5_34] at this
    have h012 := dihTri_add_of_det3_nonneg (hnp (j + 3)) hc30 hc31 hc32 hd1 hd2 (by linarith [hv.2.2.2.2 (j + 3)])
    linarith
  -- Angle at j: directly the 3-term definition of `poly5Angle v j`!
  have ha0 : poly5Angle v j =
      dihTri (v j) (v (j + 1)) (v (j + 2)) +
      dihTri (v j) (v (j + 2)) (v (j + 3)) +
      dihTri (v j) (v (j + 3)) (v (j + 4)) := rfl
  -- Sum over `Fin 5` shifted by `j`
  unfold tau5
  have hsum : (∑ i : Fin 5, rhoV ‖v i‖ * poly5Angle v i) =
      rhoV ‖v j‖ * poly5Angle v j + rhoV ‖v (j + 1)‖ * poly5Angle v (j + 1) +
      rhoV ‖v (j + 2)‖ * poly5Angle v (j + 2) + rhoV ‖v (j + 3)‖ * poly5Angle v (j + 3) +
      rhoV ‖v (j + 4)‖ * poly5Angle v (j + 4) := by
    fin_cases j <;> simp [Fin.sum_univ_five] <;> ring
  rw [hsum, ha0, ha1, ha2, ha3, ha4, tauTri_eq_rho_sum, tauTri_eq_rho_sum, tauTri_eq_rho_sum,
      dihTri_sym (v j) (v (j + 1)) (v (j + 2)), dihTri_sym (v (j + 2)) (v j) (v (j + 1))]
  ring

/-- Exact 1-ear + 4-triangle Lagrange telescoping identity on `Poly5 d_min`:
cuts off ear `(v (i+1), v i, v (i+2))` along diagonal `(v i, v (i+2))`, and applies the
symmetric 4-triangle Lagrange identity to the remaining 4-gon `(v i, v (i+2), v (i+3), v (i+4))`! -/
theorem poly5G_ear_quad_lagrange {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd_lo : 2 ≤ d_min) {v : Fin 5 → V3}
    (hv : v ∈ Poly5G e0_hi d_min) (i : Fin 5) (cDih r1 : ℝ) :
    let Q (a b c : V3) : ℝ :=
      (1 / 2) * tauTri a b c +
      cDih * (dihTri a b c - dihTri b c a - dihTri c a b) +
      r1 * (2 * ‖a‖ - ‖b‖ - ‖c‖)
    tau5 v =
      tauTri (v (i + 1)) (v i) (v (i + 2)) +
      Q (v (i + 3)) (v (i + 4)) (v (i + 2)) +
      Q (v i) (v (i + 2)) (v (i + 4)) +
      Q (v (i + 4)) (v i) (v (i + 3)) +
      Q (v (i + 2)) (v (i + 3)) (v i) := by
  -- Use two fan splits: at `j = i` (diagonal `i, i+3`) and at `j = i + 2` (diagonal `i+2, i+4`)!
  have hfan1 := poly5G_fan_split he_hi hd_lo hv i
  have hfan2 : tau5 v =
      tauTri (v (i + 1)) (v i) (v (i + 2)) +
      tauTri (v (i + 3)) (v (i + 4)) (v (i + 2)) +
      tauTri (v i) (v (i + 2)) (v (i + 4)) := by
    have h := poly5G_fan_split he_hi hd_lo hv (i + 2)
    rw [fin5_21, fin5_22, fin5_23, fin5_24] at h
    -- Reorder triangle vertices (tauTri is symmetric under vertex permutations)
    have hperm : ∀ a b c : V3, tauTri a b c = tauTri b c a := fun a b c => by
      rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum]; ring
    have hswap : ∀ a b c : V3, tauTri a b c = tauTri a c b := fun a b c => by
      rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum, dihTri_sym a b c, dihTri_sym b c a, dihTri_sym c a b]; ring
    have ht1 : tauTri (v (i + 1)) (v (i + 2)) (v i) = tauTri (v (i + 1)) (v i) (v (i + 2)) := hswap _ _ _
    have ht2 : tauTri (v (i + 3)) (v (i + 2)) (v (i + 4)) = tauTri (v (i + 3)) (v (i + 4)) (v (i + 2)) := hswap _ _ _
    have ht3 : tauTri (v (i + 2)) (v (i + 4)) (v i) = tauTri (v i) (v (i + 2)) (v (i + 4)) := by
      rw [hperm, hperm]
    linarith
  -- Now prove the 4 dihedral splitting identities on the 4-gon `(v i, v (i+2), v (i+3), v (i+4))`!
  have hcr := fun {x y : Fin 5} (hxy : x ≠ y) => poly5G_cross3_pos he_hi hd_lo hv hxy
  have hnp : ∀ m : Fin 5, 0 < ‖v m‖ := fun m => by linarith [(hv.1 m).1]
  have hc02 := hcr (fin5_ne_add i (by decide : (2 : Fin 5) ≠ 0))
  have hc03 := hcr (fin5_ne_add i (by decide : (3 : Fin 5) ≠ 0))
  have hc04 := hcr (fin5_ne_add i (by decide : (4 : Fin 5) ≠ 0))
  have hc01 := hcr (fin5_ne_add i (by decide : (1 : Fin 5) ≠ 0))
  have hc23 : 0 < ‖cross3 (v (i + 2)) (v (i + 3))‖ := by
    have := hcr (fin5_ne_add (i + 2) (by decide : (1 : Fin 5) ≠ 0)); rwa [fin5_21] at this
  have hc24 : 0 < ‖cross3 (v (i + 2)) (v (i + 4))‖ := by
    have := hcr (fin5_ne_add (i + 2) (by decide : (2 : Fin 5) ≠ 0)); rwa [fin5_22] at this
  have hc20 : 0 < ‖cross3 (v (i + 2)) (v i)‖ := by
    have := hcr (fin5_ne_add (i + 2) (by decide : (3 : Fin 5) ≠ 0)); rwa [fin5_23] at this
  have hc21 : 0 < ‖cross3 (v (i + 2)) (v (i + 1))‖ := by
    have := hcr (fin5_ne_add (i + 2) (by decide : (4 : Fin 5) ≠ 0)); rwa [fin5_24] at this
  have hc34 : 0 < ‖cross3 (v (i + 3)) (v (i + 4))‖ := by
    have := hcr (fin5_ne_add (i + 3) (by decide : (1 : Fin 5) ≠ 0)); rwa [fin5_31] at this
  have hc30 : 0 < ‖cross3 (v (i + 3)) (v i)‖ := by
    have := hcr (fin5_ne_add (i + 3) (by decide : (2 : Fin 5) ≠ 0)); rwa [fin5_32] at this
  have hc32 : 0 < ‖cross3 (v (i + 3)) (v (i + 2))‖ := by
    have := hcr (fin5_ne_add (i + 3) (by decide : (4 : Fin 5) ≠ 0)); rwa [fin5_34] at this
  have hc40 : 0 < ‖cross3 (v (i + 4)) (v i)‖ := by
    have := hcr (fin5_ne_add (i + 4) (by decide : (1 : Fin 5) ≠ 0)); rwa [fin5_41] at this
  have hc42 : 0 < ‖cross3 (v (i + 4)) (v (i + 2))‖ := by
    have := hcr (fin5_ne_add (i + 4) (by decide : (3 : Fin 5) ≠ 0)); rwa [fin5_43] at this
  have hc43 : 0 < ‖cross3 (v (i + 4)) (v (i + 3))‖ := by
    have := hcr (fin5_ne_add (i + 4) (by decide : (4 : Fin 5) ≠ 0)); rwa [fin5_44] at this
  -- 4-gon split at v i: (2, 4) = (2, 3) + (3, 4)
  have hd0 : dihTri (v i) (v (i + 2)) (v (i + 4)) =
      dihTri (v i) (v (i + 2)) (v (i + 3)) + dihTri (v i) (v (i + 3)) (v (i + 4)) := by
    have hnn : 0 ≤ dihTri (v i) (v (i + 1)) (v (i + 2)) := by rw [dihTri_eq_arccos hc01 hc02]; exact Real.arccos_nonneg _
    exact dihTri_add_of_det3_nonneg (hnp i) hc02 hc03 hc04
      (hv.2.2.2.1 _ _ _ (isCyclic5_shift i 2 3 (by decide)))
      (hv.2.2.2.1 _ _ _ (isCyclic5_shift i 3 4 (by decide)))
      (by have h := hv.2.2.2.2 i; unfold poly5Angle at h; linarith)
  -- 4-gon split at v (i+2): (3, 0) = (3, 4) + (4, 0)
  have hd2 : dihTri (v (i + 2)) (v (i + 3)) (v i) =
      dihTri (v (i + 2)) (v (i + 3)) (v (i + 4)) + dihTri (v (i + 2)) (v (i + 4)) (v i) := by
    have hnn : 0 ≤ dihTri (v (i + 2)) (v i) (v (i + 1)) := by rw [dihTri_eq_arccos hc20 hc21]; exact Real.arccos_nonneg _
    have hle := hv.2.2.2.2 (i + 2); unfold poly5Angle at hle; rw [fin5_21, fin5_22, fin5_23, fin5_24] at hle
    exact dihTri_add_of_det3_nonneg (hnp (i + 2)) hc23 hc24 hc20
      (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (i + 2) 1 2 (by decide)); rwa [fin5_21, fin5_22] at this)
      (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (i + 2) 2 3 (by decide)); rwa [fin5_22, fin5_23] at this)
      (by linarith)
  -- 4-gon split at v (i+3): (4, 2) = (4, 0) + (0, 2)
  have hd3 : dihTri (v (i + 3)) (v (i + 4)) (v (i + 2)) =
      dihTri (v (i + 3)) (v (i + 4)) (v i) + dihTri (v (i + 3)) (v i) (v (i + 2)) := by
    have hpa := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (i + 3); rw [fin5_31, fin5_34] at hpa
    have h3_sum : poly5Angle v (i + 3) =
        dihTri (v (i + 3)) (v (i + 4)) (v i) + dihTri (v (i + 3)) (v i) (v (i + 2)) := by
      have h0 : poly5Angle v (i + 3) =
          dihTri (v (i + 3)) (v (i + 4)) (v i) + dihTri (v (i + 3)) (v i) (v (i + 1)) +
          dihTri (v (i + 3)) (v (i + 1)) (v (i + 2)) := by
        unfold poly5Angle; rw [fin5_31, fin5_32, fin5_33, fin5_34]
      have hc31 : 0 < ‖cross3 (v (i + 3)) (v (i + 1))‖ := by
        have := hcr (fin5_ne_add (i + 3) (by decide : (3 : Fin 5) ≠ 0)); rwa [fin5_33] at this
      have hnn : 0 ≤ dihTri (v (i + 3)) (v (i + 4)) (v i) := by rw [dihTri_eq_arccos hc34 hc30]; exact Real.arccos_nonneg _
      have h012 := dihTri_add_of_det3_nonneg (hnp (i + 3)) hc30 hc31 hc32
        (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (i + 3) 2 3 (by decide)); rwa [fin5_32, fin5_33] at this)
        (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (i + 3) 3 4 (by decide)); rwa [fin5_33, fin5_34] at this)
        (by linarith [hv.2.2.2.2 (i + 3)])
      linarith
    linarith
  -- 4-gon split at v (i+4): (0, 3) = (0, 2) + (2, 3)
  have hd4 : dihTri (v (i + 4)) (v i) (v (i + 3)) =
      dihTri (v (i + 4)) (v i) (v (i + 2)) + dihTri (v (i + 4)) (v (i + 2)) (v (i + 3)) := by
    have hpa := poly5Angle_eq_dihTri_adj_G he_hi hd_lo hv (i + 4); rw [fin5_41, fin5_44] at hpa
    have h4_sum : poly5Angle v (i + 4) =
        dihTri (v (i + 4)) (v i) (v (i + 2)) + dihTri (v (i + 4)) (v (i + 2)) (v (i + 3)) := by
      have h0 : poly5Angle v (i + 4) =
          dihTri (v (i + 4)) (v i) (v (i + 1)) + dihTri (v (i + 4)) (v (i + 1)) (v (i + 2)) +
          dihTri (v (i + 4)) (v (i + 2)) (v (i + 3)) := by
        unfold poly5Angle; rw [fin5_41, fin5_42, fin5_43, fin5_44]
      have hc41 : 0 < ‖cross3 (v (i + 4)) (v (i + 1))‖ := by
        have := hcr (fin5_ne_add (i + 4) (by decide : (2 : Fin 5) ≠ 0)); rwa [fin5_42] at this
      have hnn : 0 ≤ dihTri (v (i + 4)) (v (i + 2)) (v (i + 3)) := by rw [dihTri_eq_arccos hc42 hc43]; exact Real.arccos_nonneg _
      have h012 := dihTri_add_of_det3_nonneg (hnp (i + 4)) hc40 hc41 hc42
        (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (i + 4) 1 2 (by decide)); rwa [fin5_41, fin5_42] at this)
        (by have := hv.2.2.2.1 _ _ _ (isCyclic5_shift (i + 4) 2 3 (by decide)); rwa [fin5_42, fin5_43] at this)
        (by linarith [hv.2.2.2.2 (i + 4)])
      linarith
    linarith
  -- Combine `hfan1`, `hfan2`, and `hd0, hd2, hd3, hd4` by linear combination!
  have hperm : ∀ a b c : V3, tauTri a b c = tauTri b c a := fun a b c => by
    rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum]; ring
  have hmid_eq : tauTri (v i) (v (i + 2)) (v (i + 3)) = tauTri (v (i + 2)) (v (i + 3)) (v i) := hperm _ _ _
  dsimp only
  linear_combination (1 / 2) * hfan1 + (1 / 2) * hfan2 + (1 / 2) * hmid_eq -
    cDih * hd0 - cDih * hd2 - cDih * hd3 - cDih * hd4


theorem poly5_fan_split {d_min : ℝ} (hd_lo : 2 ≤ d_min) {v : Fin 5 → V3}
    (hv : v ∈ Poly5 d_min) (j : Fin 5) :
    tau5 v =
      tauTri (v (j + 1)) (v j) (v (j + 2)) +
      tauTri (v j) (v (j + 2)) (v (j + 3)) +
      tauTri (v (j + 4)) (v j) (v (j + 3)) :=
  poly5G_fan_split (by norm_num) hd_lo hv j

theorem poly5_ear_quad_lagrange {d_min : ℝ} (hd_lo : 2 ≤ d_min) {v : Fin 5 → V3}
    (hv : v ∈ Poly5 d_min) (i : Fin 5) (cDih r1 : ℝ) :
    let Q (a b c : V3) : ℝ :=
      (1 / 2) * tauTri a b c +
      cDih * (dihTri a b c - dihTri b c a - dihTri c a b) +
      r1 * (2 * ‖a‖ - ‖b‖ - ‖c‖)
    tau5 v =
      tauTri (v (i + 1)) (v i) (v (i + 2)) +
      Q (v (i + 3)) (v (i + 4)) (v (i + 2)) +
      Q (v i) (v (i + 2)) (v (i + 4)) +
      Q (v (i + 4)) (v i) (v (i + 3)) +
      Q (v (i + 2)) (v (i + 3)) (v i) :=
  poly5G_ear_quad_lagrange (by norm_num) hd_lo hv i cDih r1

end Kepler.Text.Local.PentHexDirect
