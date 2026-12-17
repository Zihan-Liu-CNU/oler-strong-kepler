/-
Kepler.Text.Packing.CountSpheres.FacePolygon — 2D planar frame, cyclic vertex
ordering, convexity edge-support, and supporting half-spaces for each face of
the polar polytope.
-/
module

public import Kepler.Text.Packing.CountSpheres.PolarPolytope

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.CountSpheres

open Kepler.Geom Kepler.Text Kepler.Text.Fan.GaussBonnet Set Classical
open scoped BigOperators

namespace CapConfig

variable (C : CapConfig)

/-! ## Section 1: 2D Cross-Product & Angular Helpers -/

def cross2 (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

lemma cross2_cramer (a b c : ℂ) :
    (a.re * b.im - a.im * b.re) • c =
      (c.re * b.im - c.im * b.re) • a + (a.re * c.im - a.im * c.re) • b := by
  apply Complex.ext <;> simp <;> ring

lemma complex_eq_norm_mul_exp_ang (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp ((ang z : ℂ) * Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  unfold ang angArg
  split
  · rw [show (((z.arg + 2 * Real.pi : ℝ) : ℂ)) * Complex.I =
        (z.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact h.symm
  · exact h.symm

lemma cross2_eq_mul_sin_sub {z w : ℂ} (_hz : z ≠ 0) (_hw : w ≠ 0) :
    cross2 z w = ‖z‖ * ‖w‖ * Real.sin (ang w - ang z) := by
  have hz_eq := complex_eq_norm_mul_exp_ang z
  have hw_eq := complex_eq_norm_mul_exp_ang w
  have hzre : z.re = ‖z‖ * Real.cos (ang z) := by
    conv_lhs => rw [hz_eq]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hzim : z.im = ‖z‖ * Real.sin (ang z) := by
    conv_lhs => rw [hz_eq]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hwre : w.re = ‖w‖ * Real.cos (ang w) := by
    conv_lhs => rw [hw_eq]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hwim : w.im = ‖w‖ * Real.sin (ang w) := by
    conv_lhs => rw [hw_eq]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [cross2, hzre, hzim, hwre, hwim, Real.sin_sub]; ring

lemma dot2_div_norm_eq_cos_sub {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    (z.re * w.re + z.im * w.im) / (‖z‖ * ‖w‖) = Real.cos (ang w - ang z) := by
  have hz_eq := complex_eq_norm_mul_exp_ang z
  have hw_eq := complex_eq_norm_mul_exp_ang w
  have hzr : z.re = ‖z‖ * Real.cos (ang z) := by
    conv_lhs => rw [hz_eq]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hzi : z.im = ‖z‖ * Real.sin (ang z) := by
    conv_lhs => rw [hz_eq]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hwr : w.re = ‖w‖ * Real.cos (ang w) := by
    conv_lhs => rw [hw_eq]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hwi : w.im = ‖w‖ * Real.sin (ang w) := by
    conv_lhs => rw [hw_eq]
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hzr, hzi, hwr, hwi, Real.cos_sub]
  field_simp [norm_ne_zero_iff.mpr hz, norm_ne_zero_iff.mpr hw]

lemma exists_real_smul_of_cross2_eq_zero {d w : ℂ} (hd : d ≠ 0) (h0 : cross2 d w = 0) :
    ∃ t : ℝ, w = (t : ℂ) * d := by
  have hdet : d.re * w.im - d.im * w.re = 0 := h0
  by_cases hre : d.re ≠ 0
  · refine ⟨w.re / d.re, Complex.ext ?_ ?_⟩
    · simp; field_simp [hre]
    · simp; field_simp [hre]; linarith
  · push Not at hre
    have him : d.im ≠ 0 := fun hi0 => hd (Complex.ext hre hi0)
    have hvre : w.re = 0 := by
      rw [hre, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left him
    refine ⟨w.im / d.im, Complex.ext ?_ ?_⟩
    · simp [hre, hvre]
    · simp; field_simp [him]

lemma dihV_zero_unit {u x y : V3} (hu : dotV u u = 1) :
    dihV 0 u x y = Real.arccos
      (dotV (x - dotV x u • u) (y - dotV y u • u) /
        (‖x - dotV x u • u‖ * ‖y - dotV y u • u‖)) := by
  have hu' : u.ofLp ⬝ᵥ u.ofLp = 1 := dotV_eq_dotProduct u u ▸ hu
  simp only [dihV, arcV, sub_zero, dist_zero_right, hu', one_smul, WithLp.ofLp_zero,
    dotV_eq_dotProduct]

lemma triple_on_plane {e1 e2 u0 : V3}
    (h11 : dotV e1 e1 = 1) (h22 : dotV e2 e2 = 1) (h33 : dotV u0 u0 = 1)
    (h12 : dotV e1 e2 = 0) (h13 : dotV e1 u0 = 0) (h23 : dotV e2 u0 = 0)
    (hcr : crossV e1 e2 = u0) (hcr23 : crossV e2 u0 = e1) (hcr31 : crossV u0 e1 = e2)
    (a1 b1 a2 b2 a3 b3 c0 : ℝ) :
    dotV (crossV (c0 • u0 + a1 • e1 + b1 • e2) (c0 • u0 + a2 • e1 + b2 • e2))
      (c0 • u0 + a3 • e1 + b3 • e2) =
    c0 * ((a2 - a1) * (b3 - b1) - (b2 - b1) * (a3 - a1)) := by
  have hlin1 : ∀ u v w : V3, crossV (u + v) w = crossV u w + crossV v w := by
    intro u v w; ext idx; fin_cases idx <;> simp [crossV, PiLp.add_apply] <;> ring
  have hlin2 : ∀ u v w : V3, crossV u (v + w) = crossV u v + crossV u w := by
    intro u v w; ext idx; fin_cases idx <;> simp [crossV, PiLp.add_apply] <;> ring
  have hsm1 : ∀ (t : ℝ) (u v : V3), crossV (t • u) v = t • crossV u v := by
    intro t u v; ext idx; fin_cases idx <;> simp [crossV, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hsm2 : ∀ (t : ℝ) (u v : V3), crossV u (t • v) = t • crossV u v := by
    intro t u v; ext idx; fin_cases idx <;> simp [crossV, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hself : ∀ u : V3, crossV u u = 0 := by
    intro u; ext idx; fin_cases idx <;> simp [crossV] <;> ring
  have hcr21 : crossV e2 e1 = -u0 := by rw [crossV_anticomm, hcr]
  have hcr32 : crossV u0 e2 = -e1 := by rw [crossV_anticomm, hcr23]
  have hcr13 : crossV e1 u0 = -e2 := by rw [crossV_anticomm, hcr31]
  simp only [hlin1, hlin2, hsm1, hsm2, hself, hcr, hcr21, hcr23, hcr32, hcr31, hcr13,
    dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right, dotV_neg_left,
    dotV_zero_left, h11, h22, h33, h12, h13, h23,
    dotV_comm e2 e1, dotV_comm u0 e1, dotV_comm u0 e2]
  ring

/-! ## Section 2: Right-Handed Frame & Cyclic Face Setup -/

private lemma exists_frame_u {v : V3} (hv : v ∈ C.V) :
    ∃ e1 e2 : V3, dotV e1 e1 = 1 ∧ dotV e2 e2 = 1 ∧
      dotV e1 e2 = 0 ∧ dotV e1 (C.u v) = 0 ∧ dotV e2 (C.u v) = 0 ∧
      crossV e1 e2 = C.u v := by
  have hu_ne : C.u v ≠ 0 := fun h => by
    have := C.norm_u hv; rw [h, norm_zero] at this; norm_num at this
  obtain ⟨e1, e2, e3, hon, heq⟩ := exists_on3_eq_smul (C.u v) hu_ne
  rw [C.norm_u hv, one_smul] at heq
  have h11 : dotV e1 e1 = 1 := by rw [← dotV_eq_dotProduct]; exact hon.1
  have h22 : dotV e2 e2 = 1 := by rw [← dotV_eq_dotProduct]; exact hon.2.1
  have h33 : dotV e3 e3 = 1 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.1
  have h12 : dotV e1 e2 = 0 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.2.1
  have h13 : dotV e1 e3 = 0 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.2.2.1
  have h23 : dotV e2 e3 = 0 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.2.2.2.1
  have hpos : 0 < dotV (crossV e1 e2) e3 := by
    rw [← dotV_eq_dotProduct, crossV_eq_crossProduct]; exact hon.2.2.2.2.2.2
  have hcr : crossV e1 e2 = e3 := by
    have hnorm : dotV (crossV e1 e2) (crossV e1 e2) = 1 := by
      rw [crossV_dot_lagrange, h11, h22, h12]; norm_num
    have hcram := cramer_3d e1 e2 e3 (crossV e1 e2)
    have hdot1 : dotV (crossV e2 e3) (crossV e1 e2) = 0 := by
      rw [crossV_dot_lagrange, dotV_comm e2 e1, h12, dotV_comm e3 e2, h23, h22,
        dotV_comm e3 e1, h13]; ring
    have hdot2 : dotV (crossV e3 e1) (crossV e1 e2) = 0 := by
      rw [crossV_dot_lagrange, dotV_comm e3 e1, h13, dotV_comm e3 e2, h23, h11, h12]; ring
    rw [hdot1, hdot2, zero_smul, zero_smul, zero_add, zero_add, hnorm, one_smul] at hcram
    have hsq : dotV (crossV e1 e2) e3 ^ 2 = 1 := by
      have h := congrArg (fun z => dotV z z) hcram
      rw [dotV_smul_left, dotV_smul_right, hnorm, h33] at h; linarith
    have hone : dotV (crossV e1 e2) e3 = 1 := by nlinarith
    rw [hone, one_smul] at hcram; exact hcram
  rw [heq]
  exact ⟨e1, e2, h11, h22, h12, h13, h23, hcr⟩

/-- Intermediate planar-coordinate & cyclic-vertex setup for face `v`. -/
structure FaceSetup (C : CapConfig) (v : V3) where
  hv : v ∈ C.V
  e1 : V3
  e2 : V3
  h11 : dotV e1 e1 = 1
  h22 : dotV e2 e2 = 1
  h33 : dotV (C.u v) (C.u v) = 1
  h12 : dotV e1 e2 = 0
  h13 : dotV e1 (C.u v) = 0
  h23 : dotV e2 (C.u v) = 0
  hcr : crossV e1 e2 = C.u v
  hcr23 : crossV e2 (C.u v) = e1
  hcr31 : crossV (C.u v) e1 = e2
  k : ℕ
  hk : 3 ≤ k
  hk_eq : k = (C.faceVerts v).ncard
  p : ℕ → V3
  hper : ∀ i, p (i + k) = p i
  hmem : ∀ i, p i ∈ C.faceVerts v
  hinj : ∀ i < k, ∀ j < k, p i = p j → i = j
  hsurj : ∀ q ∈ C.faceVerts v, ∃ i < k, p i = q
  hΦ_ne : ∀ q ∈ C.faceVerts v, (⟨dotV (q - C.center v) e1, dotV (q - C.center v) e2⟩ : ℂ) ≠ 0
  hmono : ∀ i < k, ∀ j < k, i ≤ j →
    ang ⟨dotV (p i - C.center v) e1, dotV (p i - C.center v) e2⟩ ≤
    ang ⟨dotV (p j - C.center v) e1, dotV (p j - C.center v) e2⟩
  hstep : ∀ i < k,
    let β := if i + 1 < k
      then ang ⟨dotV (p (i + 1) - C.center v) e1, dotV (p (i + 1) - C.center v) e2⟩ -
           ang ⟨dotV (p i - C.center v) e1, dotV (p i - C.center v) e2⟩
      else 2 * Real.pi + ang ⟨dotV (p 0 - C.center v) e1, dotV (p 0 - C.center v) e2⟩ -
           ang ⟨dotV (p i - C.center v) e1, dotV (p i - C.center v) e2⟩
    0 < β ∧ β < Real.pi
  hcross_pos : ∀ i, 0 < cross2
    ⟨dotV (p i - C.center v) e1, dotV (p i - C.center v) e2⟩
    ⟨dotV (p (i + 1) - C.center v) e1, dotV (p (i + 1) - C.center v) e2⟩
  hdet : ∀ i, 0 < dotV (crossV (C.u v) (p i)) (p (i + 1))
  hedge_nonneg : ∀ i, ∀ q ∈ C.face v,
    0 ≤ cross2
      ((⟨dotV (p (i + 1) - C.center v) e1, dotV (p (i + 1) - C.center v) e2⟩ : ℂ) -
       ⟨dotV (p i - C.center v) e1, dotV (p i - C.center v) e2⟩)
      ((⟨dotV (q - C.center v) e1, dotV (q - C.center v) e2⟩ : ℂ) -
       ⟨dotV (p i - C.center v) e1, dotV (p i - C.center v) e2⟩)
  hsupp : ∀ i, ∃ w ∈ C.V, w ≠ v ∧ dotV (C.a w) (p i) = 1 ∧ dotV (C.a w) (p (i + 1)) = 1

namespace FaceSetup

variable {C : CapConfig} {v : V3} (S : C.FaceSetup v)

noncomputable def Φ (q : V3) : ℂ := ⟨dotV (q - C.center v) S.e1, dotV (q - C.center v) S.e2⟩
noncomputable def Ψ (z : ℂ) : V3 := C.center v + z.re • S.e1 + z.im • S.e2

lemma hk_pos : 0 < S.k := by have := S.hk; omega

lemma Ψ_Φ {q : V3} (hq : dotV (C.a v) q = 1) : S.Ψ (S.Φ q) = q := by
  have hqu : dotV (q - C.center v) (C.u v) = 0 := by
    rw [dotV_sub_left, center, dotV_smul_left, S.h33, mul_one]
    rw [C.dotV_a_eq, ← div_eq_inv_mul, div_eq_one_iff_eq (C.cos_pos S.hv).ne'] at hq
    rw [dotV_comm, hq, sub_self]
  have hcram := cramer_3d S.e1 S.e2 (C.u v) (q - C.center v)
  rw [S.hcr, S.hcr23, S.hcr31, S.h33, one_smul, dotV_comm (C.u v), hqu, zero_smul, add_zero,
    dotV_comm S.e1, dotV_comm S.e2] at hcram
  simp only [Ψ, Φ]; rw [add_assoc, ← hcram]; abel

lemma Φ_Ψ (z : ℂ) : S.Φ (S.Ψ z) = z := by
  apply Complex.ext
  · simp only [Φ, Ψ, add_assoc, add_sub_cancel_left, dotV_add_left, dotV_smul_left,
      S.h11, S.h12, dotV_comm S.e2 S.e1]; ring
  · simp only [Φ, Ψ, add_assoc, add_sub_cancel_left, dotV_add_left, dotV_smul_left,
      S.h22, S.h12]; ring

lemma Φ_lin (t1 t2 : ℝ) (q1 q2 : V3) (hsum : t1 + t2 = 1) :
    S.Φ (t1 • q1 + t2 • q2) = (t1 : ℂ) * S.Φ q1 + (t2 : ℂ) * S.Φ q2 := by
  have heq : t1 • q1 + t2 • q2 - C.center v = t1 • (q1 - C.center v) + t2 • (q2 - C.center v) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hsum, one_smul]
  apply Complex.ext <;> simp [Φ, heq, dotV_add_left, dotV_smul_left]

lemma Φ_center : S.Φ (C.center v) = 0 := by
  apply Complex.ext <;> simp [Φ, dotV_zero_left]

lemma det_eq {q1 q2 : V3} (hq1 : dotV (C.a v) q1 = 1) (hq2 : dotV (C.a v) q2 = 1) :
    dotV (crossV (C.u v) q1) q2 = cross2 (S.Φ q1) (S.Φ q2) := by
  set z1 := S.Φ q1; set z2 := S.Φ q2
  have hq1_eq : q1 = S.Ψ z1 := (S.Ψ_Φ hq1).symm
  have hq2_eq : q2 = S.Ψ z2 := (S.Ψ_Φ hq2).symm
  rw [hq1_eq, hq2_eq]
  have hc1 : crossV (C.u v) (C.center v + z1.re • S.e1 + z1.im • S.e2) =
      z1.re • S.e2 - z1.im • S.e1 := by
    have h0 : crossV (C.u v) (C.center v) = 0 := by
      rw [center]; ext i; fin_cases i <;>
        simp [crossV, PiLp.smul_apply, smul_eq_mul] <;> ring
    have hlin : ∀ a b c1 : V3, crossV a (b + c1) = crossV a b + crossV a c1 := by
      intro a b c1; ext i; fin_cases i <;> simp [crossV, PiLp.add_apply] <;> ring
    have hsm : ∀ (t : ℝ) (a b : V3), crossV a (t • b) = t • crossV a b := by
      intro t a b; ext i; fin_cases i <;> simp [crossV, PiLp.smul_apply, smul_eq_mul] <;> ring
    have hcr32 : crossV (C.u v) S.e2 = -S.e1 := by rw [crossV_anticomm, S.hcr23]
    rw [hlin, hlin, h0, zero_add, hsm, hsm, S.hcr31, hcr32, smul_neg, sub_eq_add_neg]
  dsimp only [Ψ]
  rw [hc1]
  simp only [dotV_sub_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
    center, S.h11, S.h22, S.h12, S.h13, S.h23, dotV_comm S.e2 S.e1, cross2]
  ring

lemma diff_eq_Φ {q1 q2 : V3} (hq1 : dotV (C.a v) q1 = 1) (hq2 : dotV (C.a v) q2 = 1) :
    q1 - q2 = (S.Φ q1 - S.Φ q2).re • S.e1 + (S.Φ q1 - S.Φ q2).im • S.e2 := by
  conv_lhs => rw [← S.Ψ_Φ hq1, ← S.Ψ_Φ hq2]
  simp only [Ψ, Complex.sub_re, Complex.sub_im]; module

lemma triple_eq {q1 q2 q3 : V3} (hq1 : dotV (C.a v) q1 = 1)
    (hq2 : dotV (C.a v) q2 = 1) (hq3 : dotV (C.a v) q3 = 1) :
    dotV (crossV q1 q2) q3 =
      Real.cos (C.theta v) * cross2 (S.Φ q2 - S.Φ q1) (S.Φ q3 - S.Φ q1) := by
  set z1 := S.Φ q1; set z2 := S.Φ q2; set z3 := S.Φ q3
  conv_lhs => rw [← S.Ψ_Φ hq1, ← S.Ψ_Φ hq2, ← S.Ψ_Φ hq3]
  simpa only [Ψ, center, cross2, Complex.sub_re, Complex.sub_im] using
    triple_on_plane S.h11 S.h22 S.h33 S.h12 S.h13 S.h23 S.hcr S.hcr23 S.hcr31
      z1.re z1.im z2.re z2.im z3.re z3.im (Real.cos (C.theta v))

lemma p_prev_succ (i : ℕ) : S.p (i + S.k - 1 + 1) = S.p i := by
  have hk := S.hk_pos
  rw [show i + S.k - 1 + 1 = i + S.k by omega, S.hper]

lemma p_ne_next (i : ℕ) : S.p (i + 1) ≠ S.p i := fun h => by
  have := S.hcross_pos i
  change 0 < cross2 (S.Φ (S.p i)) (S.Φ (S.p (i + 1))) at this
  rw [h, cross2] at this; ring_nf at this; exact lt_irrefl 0 this

lemma p_ne_prev (i : ℕ) : S.p (i + S.k - 1) ≠ S.p i := fun h => by
  have h1 := S.p_prev_succ i
  have := S.hcross_pos (i + S.k - 1)
  change 0 < cross2 (S.Φ (S.p (i + S.k - 1))) (S.Φ (S.p (i + S.k - 1 + 1))) at this
  rw [h1, h, cross2] at this; ring_nf at this; exact lt_irrefl 0 this

lemma center_ne_p (i : ℕ) : C.center v ≠ S.p i := fun h =>
  S.hΦ_ne (S.p i) (S.hmem i) (by change S.Φ (S.p i) = 0; rw [← h, S.Φ_center])

end FaceSetup

/-! ## Section 3: Constructing `FaceSetup C v` -/

theorem exists_faceSetup (v : V3) (hv : v ∈ C.V) : Nonempty (C.FaceSetup v) := by
  classical
  obtain ⟨e1, e2, h11, h22, h12, h13, h23, hcr⟩ := C.exists_frame_u hv
  have h33 : dotV (C.u v) (C.u v) = 1 := C.dotV_u_self hv
  have hcr23 : crossV e2 (C.u v) = e1 := by
    have h1 : dotV (crossV e2 (C.u v) - e1) (crossV e2 (C.u v) - e1) = 0 := by
      simp only [dotV_sub_left, dotV_sub_right, crossV_dot_lagrange, h22, h33, h11,
        h23, dotV_comm e1 (crossV e2 (C.u v))]
      rw [crossV_dot_cycle e2 (C.u v) e1, crossV_dot_cycle (C.u v) e1 e2, hcr, h33]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (dotV_self_eq_norm_sq _ ▸ h1)))
  have hcr31 : crossV (C.u v) e1 = e2 := by
    have h1 : dotV (crossV (C.u v) e1 - e2) (crossV (C.u v) e1 - e2) = 0 := by
      simp only [dotV_sub_left, dotV_sub_right, crossV_dot_lagrange, h33, h11, h22,
        dotV_comm (C.u v) e1, h13, dotV_comm e2 (crossV (C.u v) e1)]
      rw [crossV_dot_cycle (C.u v) e1 e2, hcr, h33]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (dotV_self_eq_norm_sq _ ▸ h1)))
  let Φ : V3 → ℂ := fun q => ⟨dotV (q - C.center v) e1, dotV (q - C.center v) e2⟩
  let Ψ : ℂ → V3 := fun z => C.center v + z.re • e1 + z.im • e2
  have hΨ_Φ : ∀ q : V3, dotV (C.a v) q = 1 → Ψ (Φ q) = q := by
    intro q hq
    have hqu : dotV (q - C.center v) (C.u v) = 0 := by
      rw [dotV_sub_left, center, dotV_smul_left, h33, mul_one]
      rw [C.dotV_a_eq, ← div_eq_inv_mul, div_eq_one_iff_eq (C.cos_pos hv).ne'] at hq
      rw [dotV_comm, hq, sub_self]
    have hcram := cramer_3d e1 e2 (C.u v) (q - C.center v)
    rw [hcr, hcr23, hcr31, h33, one_smul, dotV_comm (C.u v), hqu, zero_smul, add_zero,
      dotV_comm e1, dotV_comm e2] at hcram
    simp only [Ψ, Φ]; rw [add_assoc, ← hcram]; abel
  have hΦ_Ψ : ∀ z : ℂ, Φ (Ψ z) = z := by
    intro z; apply Complex.ext
    · simp only [Φ, Ψ, add_assoc, add_sub_cancel_left, dotV_add_left, dotV_smul_left,
        h11, h12, dotV_comm e2 e1]; ring
    · simp only [Φ, Ψ, add_assoc, add_sub_cancel_left, dotV_add_left, dotV_smul_left,
        h22, h12]; ring
  have hΦ_lin : ∀ (t1 t2 : ℝ) (q1 q2 : V3), t1 + t2 = 1 →
      Φ (t1 • q1 + t2 • q2) = (t1 : ℂ) * Φ q1 + (t2 : ℂ) * Φ q2 := by
    intro t1 t2 q1 q2 hsum
    have heq : t1 • q1 + t2 • q2 - C.center v = t1 • (q1 - C.center v) + t2 • (q2 - C.center v) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hsum, one_smul]
    apply Complex.ext <;> simp [Φ, heq, dotV_add_left, dotV_smul_left]
  have hΦ_center : Φ (C.center v) = 0 := by
    apply Complex.ext <;> simp [Φ, dotV_zero_left]
  have hdet_eq : ∀ q1 q2 : V3, dotV (C.a v) q1 = 1 → dotV (C.a v) q2 = 1 →
      dotV (crossV (C.u v) q1) q2 = cross2 (Φ q1) (Φ q2) := by
    intro q1 q2 hq1 hq2
    set z1 := Φ q1; set z2 := Φ q2
    have hq1_eq : q1 = Ψ z1 := (hΨ_Φ q1 hq1).symm
    have hq2_eq : q2 = Ψ z2 := (hΨ_Φ q2 hq2).symm
    rw [hq1_eq, hq2_eq]
    have hc1 : crossV (C.u v) (C.center v + z1.re • e1 + z1.im • e2) =
        z1.re • e2 - z1.im • e1 := by
      have h0 : crossV (C.u v) (C.center v) = 0 := by
        rw [center]; ext i; fin_cases i <;>
          simp [crossV, PiLp.smul_apply, smul_eq_mul] <;> ring
      have hlin : ∀ a b c1 : V3, crossV a (b + c1) = crossV a b + crossV a c1 := by
        intro a b c1; ext i; fin_cases i <;> simp [crossV, PiLp.add_apply] <;> ring
      have hsm : ∀ (t : ℝ) (a b : V3), crossV a (t • b) = t • crossV a b := by
        intro t a b; ext i; fin_cases i <;> simp [crossV, PiLp.smul_apply, smul_eq_mul] <;> ring
      have hcr32 : crossV (C.u v) e2 = -e1 := by rw [crossV_anticomm, hcr23]
      rw [hlin, hlin, h0, zero_add, hsm, hsm, hcr31, hcr32, smul_neg, sub_eq_add_neg]
    dsimp only [Ψ]; rw [hc1]
    simp only [dotV_sub_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      center, h11, h22, h12, h13, h23, dotV_comm e2 e1, cross2]
    ring
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := C.exists_face_ball hv
  have hΨ_ball : ∀ z : ℂ, ‖z‖ ≤ ρ → Ψ z ∈ C.face v ∧ ∀ w ∈ C.V, w ≠ v → dotV (C.a w) (Ψ z) < 1 := by
    intro z hz
    have hzu : dotV (C.u v) (z.re • e1 + z.im • e2) = 0 := by
      rw [dotV_add_right, dotV_smul_right, dotV_smul_right, dotV_comm (C.u v) e1,
        dotV_comm (C.u v) e2, h13, h23]; ring
    have hzn : ‖z.re • e1 + z.im • e2‖ = ‖z‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg z)).mp
      rw [← dotV_self_eq_norm_sq, Complex.sq_norm, Complex.normSq_apply]
      simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
        h11, h22, h12, dotV_comm e2 e1]; ring
    simpa only [Ψ, add_assoc] using hρ_ball (z.re • e1 + z.im • e2) hzu (by rw [hzn]; exact hz)
  have hΦ_ne_zero : ∀ q ∈ C.faceVerts v, Φ q ≠ 0 := by
    intro q hq h0
    have hqc : q = C.center v := by rw [← hΨ_Φ q hq.1.2, h0]; simp [Ψ]
    have hp1 := (hΨ_ball (ρ : ℂ) (by simp [abs_of_pos hρ_pos])).1
    have hp2 := (hΨ_ball (-(ρ : ℂ)) (by simp [abs_of_pos hρ_pos])).1
    have hmid : q ∈ openSegment ℝ (Ψ (ρ : ℂ)) (Ψ (-(ρ : ℂ))) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        rw [hqc]; simp only [Ψ, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
          zero_smul, add_zero]; module⟩
    have heq := hq.2 hp1 hp2 hmid
    have hzero : ρ • e1 = 0 := by
      have h := congrArg (fun x => x - C.center v) heq
      rw [hqc] at h; simpa [Ψ] using h
    have he10 : e1 = 0 := (smul_eq_zero.mp hzero).resolve_left hρ_pos.ne'
    rw [he10, dotV_zero_left] at h11; norm_num at h11
  have hang_inj : Set.InjOn (fun q => ang (Φ q)) (C.faceVerts v) := by
    intro q1 hq1 q2 hq2 hang
    by_contra hne
    have hz1 : Φ q1 ≠ 0 := hΦ_ne_zero q1 hq1
    have hz2 : Φ q2 ≠ 0 := hΦ_ne_zero q2 hq2
    have harg : (Φ q1).arg = (Φ q2).arg := by
      dsimp only [ang, angArg] at hang
      split at hang <;> split at hang
      · linarith
      · linarith [Complex.neg_pi_lt_arg (Φ q1), Complex.arg_le_pi (Φ q2)]
      · linarith [Complex.neg_pi_lt_arg (Φ q2), Complex.arg_le_pi (Φ q1)]
      · exact hang
    have hratio : Φ q1 = ((‖Φ q1‖ / ‖Φ q2‖ : ℝ) : ℂ) * Φ q2 := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (Φ q1)
      have h2 := Complex.norm_mul_exp_arg_mul_I (Φ q2)
      have h2n : (‖Φ q2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz2)
      calc Φ q1 = (‖Φ q1‖ : ℂ) * Complex.exp ((Φ q1).arg * Complex.I) := h1.symm
        _ = ((‖Φ q1‖ / ‖Φ q2‖ : ℝ) : ℂ) * ((‖Φ q2‖ : ℂ) * Complex.exp ((Φ q2).arg * Complex.I)) := by
          rw [harg]; push_cast; field_simp [h2n]
        _ = ((‖Φ q1‖ / ‖Φ q2‖ : ℝ) : ℂ) * Φ q2 := by rw [h2]
    have hnorm_ne : ‖Φ q1‖ ≠ ‖Φ q2‖ := by
      intro hne_n
      have hΦeq : Φ q1 = Φ q2 := by
        rw [hratio, hne_n, div_self (norm_ne_zero_iff.mpr hz2)]; simp
      exact hne (by rw [← hΨ_Φ q1 hq1.1.2, ← hΨ_Φ q2 hq2.1.2, hΦeq])
    have hopen : ∀ (a b : V3), a ∈ C.faceVerts v → b ∈ C.faceVerts v →
        0 < ‖Φ a‖ / ‖Φ b‖ → ‖Φ a‖ / ‖Φ b‖ < 1 →
        Φ a = ((‖Φ a‖ / ‖Φ b‖ : ℝ) : ℂ) * Φ b → False := by
      intro a b ha hb hpos hlt hr
      set lam := ‖Φ a‖ / ‖Φ b‖
      have ha_eq : a = lam • b + (1 - lam) • C.center v := by
        rw [← hΨ_Φ a ha.1.2, ← hΨ_Φ (lam • b + (1 - lam) • C.center v)
          (by rw [dotV_add_right, dotV_smul_right, dotV_smul_right, hb.1.2,
            (C.center_mem_face hv).2]; ring)]
        congr 1
        rw [hΦ_lin lam (1 - lam) b (C.center v) (by ring), hΦ_center, mul_zero, add_zero, hr]
      have hmem : a ∈ openSegment ℝ b (C.center v) :=
        ⟨lam, 1 - lam, hpos, by linarith, by ring, ha_eq.symm⟩
      have heq : b = a := ha.2 hb.1 (C.center_mem_face hv) hmem
      have h1 : lam = 1 := by
        rw [show lam = ‖Φ a‖ / ‖Φ b‖ from rfl, heq, div_self (norm_ne_zero_iff.mpr (hΦ_ne_zero a ha))]
      linarith
    rcases lt_or_gt_of_ne hnorm_ne with hlt | hgt
    · exact hopen q1 q2 hq1 hq2 (div_pos (norm_pos_iff.mpr hz1) (norm_pos_iff.mpr hz2))
        ((div_lt_one (norm_pos_iff.mpr hz2)).mpr hlt) hratio
    · have hratio2 : Φ q2 = ((‖Φ q2‖ / ‖Φ q1‖ : ℝ) : ℂ) * Φ q1 := by
        have h1n : (‖Φ q1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz1)
        have h2n : (‖Φ q2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz2)
        calc Φ q2 = ((‖Φ q2‖ / ‖Φ q1‖ : ℝ) : ℂ) * (((‖Φ q1‖ / ‖Φ q2‖ : ℝ) : ℂ) * Φ q2) := by
              push_cast; field_simp [h1n, h2n]
          _ = ((‖Φ q2‖ / ‖Φ q1‖ : ℝ) : ℂ) * Φ q1 := by rw [← hratio]
      exact hopen q2 q1 hq2 hq1 (div_pos (norm_pos_iff.mpr hz2) (norm_pos_iff.mpr hz1))
        ((div_lt_one (norm_pos_iff.mpr hz1)).mpr hgt) hratio2
  let Wfin : Finset V3 := (C.faceVerts_finite v hv).toFinset
  let Angs : Finset ℝ := Wfin.image (fun q => ang (Φ q))
  have hcard_eq : Angs.card = Wfin.card :=
    Finset.card_image_of_injOn (fun a ha b hb h =>
      hang_inj ((C.faceVerts_finite v hv).mem_toFinset.mp ha)
        ((C.faceVerts_finite v hv).mem_toFinset.mp hb) h)
  let k := Wfin.card
  have hk_ncard : k = (C.faceVerts v).ncard := (Set.ncard_eq_toFinset_card _ _).symm
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hW0 : (C.faceVerts_finite v hv).toFinset = ∅ := Finset.card_eq_zero.mp hk0
    have hemp : C.faceVerts v = ∅ := by
      ext q; rw [← (C.faceVerts_finite v hv).mem_toFinset, hW0]; simp
    have hfe := C.face_eq_convexHull_faceVerts v hv
    rw [hemp, convexHull_empty] at hfe
    have := C.center_mem_face hv; rw [hfe] at this; exact this
  let emb : Fin k ↪o ℝ := (Angs.orderEmbOfFin hcard_eq)
  have hex_v : ∀ i : Fin k, ∃ q ∈ C.faceVerts v, ang (Φ q) = emb i := by
    intro i
    have hmem : emb i ∈ Angs := Finset.orderEmbOfFin_mem Angs hcard_eq i
    obtain ⟨q, hqW, hqang⟩ := Finset.mem_image.mp hmem
    exact ⟨q, (C.faceVerts_finite v hv).mem_toFinset.mp hqW, hqang⟩
  let pFin : Fin k → V3 := fun i => Classical.choose (hex_v i)
  have hpFin_mem : ∀ i : Fin k, pFin i ∈ C.faceVerts v := fun i => (Classical.choose_spec (hex_v i)).1
  have hpFin_ang : ∀ i : Fin k, ang (Φ (pFin i)) = emb i := fun i => (Classical.choose_spec (hex_v i)).2
  let p : ℕ → V3 := fun i => pFin ⟨i % k, Nat.mod_lt i hk_pos⟩
  have hp_per : ∀ i, p (i + k) = p i := fun i => by simp [p, Nat.add_mod_right]
  have hp_mem : ∀ i, p i ∈ C.faceVerts v := fun i => hpFin_mem _
  have hp_inj : ∀ i < k, ∀ j < k, p i = p j → i = j := by
    intro i hi j hj heq
    have h1 : ang (Φ (p i)) = ang (Φ (p j)) := congrArg (fun x => ang (Φ x)) heq
    simp only [p, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, hpFin_ang] at h1
    exact congrArg Fin.val (emb.injective h1)
  have hp_surj : ∀ q ∈ C.faceVerts v, ∃ i < k, p i = q := by
    intro q hq
    have hmemA : ang (Φ q) ∈ Angs :=
      Finset.mem_image.mpr ⟨q, (C.faceVerts_finite v hv).mem_toFinset.mpr hq, rfl⟩
    have hrange := Finset.range_orderEmbOfFin Angs hcard_eq
    have hmemR : ang (Φ q) ∈ Set.range emb := by rwa [hrange]
    obtain ⟨i, hi⟩ := hmemR
    refine ⟨i.1, i.2, ?_⟩
    apply hang_inj (hp_mem i.1) hq
    simp only [p, Nat.mod_eq_of_lt i.2, hpFin_ang, hi]
  have hmono_p : ∀ i < k, ∀ j < k, i ≤ j → ang (Φ (p i)) ≤ ang (Φ (p j)) := fun i hi j hj hij => by
    simp only [p, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, hpFin_ang]; exact emb.monotone hij
  have hstep_pos_lt_pi : ∀ i < k,
      let β := if i + 1 < k then ang (Φ (p (i + 1))) - ang (Φ (p i))
               else 2 * Real.pi + ang (Φ (p 0)) - ang (Φ (p i))
      0 < β ∧ β < Real.pi := by
    intro i hi
    have hβpos : 0 < (if i + 1 < k then ang (Φ (p (i + 1))) - ang (Φ (p i))
        else 2 * Real.pi + ang (Φ (p 0)) - ang (Φ (p i))) := by
      split
      · next hlt =>
        simp only [p, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hlt, hpFin_ang]
        exact sub_pos.mpr (emb.strictMono (show (⟨i, hi⟩ : Fin k) < ⟨i + 1, hlt⟩ by simp))
      · linarith [ang_nonneg (Φ (p 0)), ang_lt_two_pi (Φ (p i))]
    refine ⟨hβpos, ?_⟩
    by_contra hge; push Not at hge
    set θ0 := ang (Φ (p i))
    have hall_le : ∀ q ∈ C.faceVerts v,
        (Complex.exp (-(θ0 * Complex.I)) * Φ q).im ≤ 0 := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := hp_surj q hq
      have harg_q := complex_eq_norm_mul_exp_ang (Φ (p j))
      have him : (Complex.exp (-(θ0 * Complex.I)) * Φ (p j)).im =
          ‖Φ (p j)‖ * Real.sin (ang (Φ (p j)) - θ0) := by
        conv_lhs => rw [harg_q]
        rw [show Complex.exp (-(θ0 * Complex.I)) * (↑‖Φ (p j)‖ * Complex.exp (↑(ang (Φ (p j))) * Complex.I)) =
            ↑‖Φ (p j)‖ * Complex.exp (↑(ang (Φ (p j)) - θ0) * Complex.I) by
              rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring]
        simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.mul_im, Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [him]
      refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) ?_
      by_cases hji : j ≤ i
      · have hle_ang : ang (Φ (p j)) ≤ θ0 := hmono_p j hj i hi hji
        by_cases hlt1 : i + 1 < k
        · have h1 : θ0 - ang (Φ (p j)) ∈ Set.Icc 0 Real.pi :=
            ⟨by linarith, by linarith [ang_nonneg (Φ (p j)), ang_lt_two_pi (Φ (p (i + 1))), if_pos hlt1 ▸ hge]⟩
          have hs := Real.sin_nonneg_of_mem_Icc h1
          rw [show ang (Φ (p j)) - θ0 = -(θ0 - ang (Φ (p j))) by ring, Real.sin_neg]; linarith
        · have h0le : ang (Φ (p 0)) ≤ ang (Φ (p j)) := hmono_p 0 hk_pos j hj (Nat.zero_le j)
          have h1 : θ0 - ang (Φ (p j)) ∈ Set.Icc 0 Real.pi :=
            ⟨by linarith, by linarith [if_neg hlt1 ▸ hge]⟩
          have hs := Real.sin_nonneg_of_mem_Icc h1
          rw [show ang (Φ (p j)) - θ0 = -(θ0 - ang (Φ (p j))) by ring, Real.sin_neg]; linarith
      · have hlt1 : i + 1 < k := by omega
        have hle_j : ang (Φ (p (i + 1))) ≤ ang (Φ (p j)) := hmono_p (i + 1) hlt1 j hj (by omega)
        have hge_pi : Real.pi ≤ ang (Φ (p j)) - θ0 := by linarith [if_pos hlt1 ▸ hge]
        have hlt_2pi : ang (Φ (p j)) - θ0 ≤ 2 * Real.pi := by
          linarith [ang_lt_two_pi (Φ (p j)), ang_nonneg (Φ (p i))]
        have hs := Real.sin_nonneg_of_mem_Icc (show ang (Φ (p j)) - θ0 - Real.pi ∈ Set.Icc 0 Real.pi from
          ⟨by linarith, by linarith⟩)
        rw [Real.sin_sub_pi] at hs; linarith
    let S_half : Set V3 := {q | (Complex.exp (-(θ0 * Complex.I)) * Φ q).im ≤ 0}
    have hS_conv : Convex ℝ S_half := by
      intro x hx y hy a1 b1 ha1 hb1 hab
      change (Complex.exp (-(θ0 * Complex.I)) * Φ x).im ≤ 0 at hx
      change (Complex.exp (-(θ0 * Complex.I)) * Φ y).im ≤ 0 at hy
      change (Complex.exp (-(θ0 * Complex.I)) * Φ (a1 • x + b1 • y)).im ≤ 0
      rw [hΦ_lin a1 b1 x y hab, mul_add, Complex.add_im]
      have hmul : ∀ (r : ℝ) (z : ℂ), (Complex.exp (-(θ0 * Complex.I)) * (↑r * z)).im =
          r * (Complex.exp (-(θ0 * Complex.I)) * z).im := fun r z => by
        rw [← mul_assoc, mul_comm (Complex.exp _) (r : ℂ), mul_assoc, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hmul, hmul]; nlinarith
    have hsub : C.face v ⊆ S_half := by
      rw [C.face_eq_convexHull_faceVerts v hv]
      exact convexHull_min hall_le hS_conv
    let z_test : ℂ := (ρ : ℂ) * Complex.exp (((θ0 + Real.pi / 2 : ℝ) : ℂ) * Complex.I)
    have hzt_norm : ‖z_test‖ ≤ ρ := by
      simp only [z_test, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one, le_rfl]
    have hmem_test : Ψ z_test ∈ S_half := hsub (hΨ_ball z_test hzt_norm).1
    change (Complex.exp (-(θ0 * Complex.I)) * Φ (Ψ z_test)).im ≤ 0 at hmem_test
    rw [hΦ_Ψ] at hmem_test
    have hval : (Complex.exp (-(θ0 * Complex.I)) * z_test).im = ρ := by
      simp only [z_test]
      rw [mul_left_comm, ← Complex.exp_add,
        show -(↑θ0 * Complex.I) + ↑(θ0 + Real.pi / 2) * Complex.I = ↑(Real.pi / 2) * Complex.I by
          push_cast; ring, Complex.exp_mul_I]
      simp
    linarith
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk_le2 : k ≤ 2 := by omega
    have hsum_2pi : ∑ i ∈ Finset.range k,
        (if i + 1 < k then ang (Φ (p (i + 1))) - ang (Φ (p i))
         else 2 * Real.pi + ang (Φ (p 0)) - ang (Φ (p i))) = 2 * Real.pi := by
      have h1 : ∀ m : ℕ, 0 < m → m ≤ k →
          ∑ i ∈ Finset.range m, (if i + 1 < k then ang (Φ (p (i + 1))) - ang (Φ (p i))
            else 2 * Real.pi + ang (Φ (p 0)) - ang (Φ (p i))) =
            if m < k then ang (Φ (p m)) - ang (Φ (p 0)) else 2 * Real.pi := by
        intro m; induction m with
        | zero => intro h; omega
        | succ n ih =>
          intro _ hn; rw [Finset.sum_range_succ]
          by_cases hn0 : n = 0
          · subst hn0; simp only [Finset.range_zero, Finset.sum_empty, zero_add]
            split <;> simp_all
          · rw [ih (by omega) (by omega), if_pos (by omega)]; split <;> ring
      simpa using h1 k hk_pos le_rfl
    have hlt_k : ∑ i ∈ Finset.range k,
        (if i + 1 < k then ang (Φ (p (i + 1))) - ang (Φ (p i))
         else 2 * Real.pi + ang (Φ (p 0)) - ang (Φ (p i))) < (k : ℝ) * Real.pi := by
      calc _ < ∑ _i ∈ Finset.range k, Real.pi :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk_pos.ne')
              (fun i hi => (hstep_pos_lt_pi i (Finset.mem_range.mp hi)).2)
        _ = (k : ℝ) * Real.pi := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk_le2
    nlinarith [Real.pi_pos]
  have hcross_pos : ∀ i : ℕ, 0 < cross2 (Φ (p i)) (Φ (p (i + 1))) := by
    intro i
    have hi : i % k < k := Nat.mod_lt i hk_pos
    have hp_i : p i = p (i % k) := by simp [p]
    have hp_i1 : p (i + 1) = p (i % k + 1) := by simp [p, Nat.add_mod]
    rw [hp_i, hp_i1]
    set j := i % k
    have hstep := hstep_pos_lt_pi j hi
    rw [cross2_eq_mul_sin_sub (hΦ_ne_zero _ (hp_mem j)) (hΦ_ne_zero _ (hp_mem (j + 1)))]
    refine mul_pos (mul_pos (norm_pos_iff.mpr (hΦ_ne_zero _ (hp_mem j)))
      (norm_pos_iff.mpr (hΦ_ne_zero _ (hp_mem (j + 1))))) ?_
    by_cases hlt : j + 1 < k
    · rw [if_pos hlt] at hstep
      exact Real.sin_pos_of_pos_of_lt_pi hstep.1 hstep.2
    · have hjk : j + 1 = k := by omega
      have hp0 : p (j + 1) = p 0 := by rw [hjk]; simpa using hp_per 0
      rw [hp0]; rw [if_neg hlt] at hstep
      have heq : ang (Φ (p 0)) - ang (Φ (p j)) =
          (2 * Real.pi + ang (Φ (p 0)) - ang (Φ (p j))) - 2 * Real.pi := by ring
      rw [heq, Real.sin_sub_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi hstep.1 hstep.2
  have hdet_all : ∀ i, 0 < dotV (crossV (C.u v) (p i)) (p (i + 1)) := fun i => by
    rw [hdet_eq (p i) (p (i + 1)) (hp_mem i).1.2 (hp_mem (i + 1)).1.2]
    exact hcross_pos i
  have hedge_nonneg : ∀ i, ∀ q ∈ C.face v,
      0 ≤ cross2 (Φ (p (i + 1)) - Φ (p i)) (Φ q - Φ (p i)) := by
    intro i
    have hverts : ∀ q ∈ C.faceVerts v,
        0 ≤ cross2 (Φ (p (i + 1)) - Φ (p i)) (Φ q - Φ (p i)) := by
      intro q hq
      by_contra hneg; push Not at hneg
      set z1 := Φ (p i); set z2 := Φ (p (i + 1)); set z := Φ q
      have h12 : 0 < cross2 z1 z2 := hcross_pos i
      have hid : cross2 (z2 - z1) (z - z1) = cross2 z1 z2 - cross2 z1 z - cross2 z z2 := by
        simp only [cross2, Complex.sub_re, Complex.sub_im]; ring
      set s1 := cross2 z1 z; set s2 := cross2 z z2
      have hsum_gt : cross2 z1 z2 < s1 + s2 := by linarith [hid]
      rcases lt_or_ge 0 s1 with hs1 | hs1
      · rcases lt_or_ge 0 s2 with hs2 | hs2
        · obtain ⟨j, hj, rfl⟩ := hp_surj q hq
          have hi : i % k < k := Nat.mod_lt i hk_pos
          set m := i % k
          have hz1_eq : z1 = Φ (p m) := by simp [z1, m, p]
          have hz2_eq : z2 = Φ (p (m + 1)) := by simp [z2, m, p, Nat.add_mod]
          have h1a : ang z1 = ang (Φ (p m)) := congrArg ang hz1_eq
          have h2a : ang z2 = ang (Φ (p (m + 1))) := congrArg ang hz2_eq
          have hs1_sin : 0 < Real.sin (ang z - ang z1) := by
            have h := cross2_eq_mul_sin_sub (hΦ_ne_zero _ (hp_mem i)) (hΦ_ne_zero _ hq)
            change s1 = ‖z1‖ * ‖z‖ * Real.sin (ang z - ang z1) at h
            exact pos_of_mul_pos_right (h ▸ hs1)
              (mul_pos (norm_pos_iff.mpr (hΦ_ne_zero _ (hp_mem i))) (norm_pos_iff.mpr (hΦ_ne_zero _ hq))).le
          have hs2_sin : 0 < Real.sin (ang z2 - ang z) := by
            have h := cross2_eq_mul_sin_sub (hΦ_ne_zero _ hq) (hΦ_ne_zero _ (hp_mem (i + 1)))
            change s2 = ‖z‖ * ‖z2‖ * Real.sin (ang z2 - ang z) at h
            exact pos_of_mul_pos_right (h ▸ hs2)
              (mul_pos (norm_pos_iff.mpr (hΦ_ne_zero _ hq)) (norm_pos_iff.mpr (hΦ_ne_zero _ (hp_mem (i + 1))))).le
          have hstep := hstep_pos_lt_pi m hi
          by_cases hlt : m + 1 < k
          · rw [if_pos hlt] at hstep
            have hlt1 : ang z1 < ang z := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with heq | hlt'
              · rw [heq, sub_self, Real.sin_zero] at hs1_sin; exact lt_irrefl 0 hs1_sin
              · have hgt_pi : Real.pi < ang z1 - ang z := by
                  by_contra hle2; push Not at hle2
                  have hsn := Real.sin_nonneg_of_mem_Icc (show ang z1 - ang z ∈ Set.Icc 0 Real.pi from ⟨by linarith, hle2⟩)
                  rw [show ang z - ang z1 = -(ang z1 - ang z) by ring, Real.sin_neg] at hs1_sin; linarith
                have h2_gt : Real.pi < ang z2 - ang z := by linarith [hstep.1, h1a, h2a]
                have h2_lt : ang z2 - ang z < 2 * Real.pi := by linarith [ang_lt_two_pi z2, ang_nonneg z]
                have hsn := Real.sin_nonneg_of_mem_Icc (show ang z2 - ang z - Real.pi ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
                rw [Real.sin_sub_pi] at hsn; linarith
            have hlt2 : ang z < ang z2 := by
              by_contra hle; push Not at hle
              rcases eq_or_lt_of_le hle with heq | hlt'
              · rw [heq, sub_self, Real.sin_zero] at hs2_sin; exact lt_irrefl 0 hs2_sin
              · have hgt_pi : Real.pi < ang z - ang z2 := by
                  by_contra hle2; push Not at hle2
                  have hsn := Real.sin_nonneg_of_mem_Icc (show ang z - ang z2 ∈ Set.Icc 0 Real.pi from ⟨by linarith, hle2⟩)
                  rw [show ang z2 - ang z = -(ang z - ang z2) by ring, Real.sin_neg] at hs2_sin; linarith
                have h1_gt : Real.pi < ang z - ang z1 := by linarith [hstep.1, h1a, h2a]
                have h1_lt : ang z - ang z1 < 2 * Real.pi := by linarith [ang_lt_two_pi z, ang_nonneg z1]
                have hsn := Real.sin_nonneg_of_mem_Icc (show ang z - ang z1 - Real.pi ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
                rw [Real.sin_sub_pi] at hsn; linarith
            have hmj : (⟨m, hi⟩ : Fin k) < ⟨j, hj⟩ := by
              refine emb.lt_iff_lt.mp ?_
              rw [h1a] at hlt1
              simpa only [z, p, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, hpFin_ang] using hlt1
            have hjm1 : (⟨j, hj⟩ : Fin k) < ⟨m + 1, hlt⟩ := by
              refine emb.lt_iff_lt.mp ?_
              rw [h2a] at hlt2
              simpa only [z, p, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hj, hpFin_ang] using hlt2
            exact absurd hjm1 (not_lt.mpr (Nat.succ_le_of_lt hmj))
          · have hmk : m + 1 = k := by omega
            have hp0 : p (m + 1) = p 0 := by rw [hmk]; simpa using hp_per 0
            rw [if_neg hlt] at hstep
            have hle_hi : ang z ≤ ang z1 := by
              rw [h1a]; exact hmono_p j hj m hi (by omega)
            have hle_lo : ang z2 ≤ ang z := by
              rw [h2a, hp0]; exact hmono_p 0 hk_pos j hj (Nat.zero_le j)
            have h1gt : Real.pi < ang z1 - ang z := by
              by_contra hle2; push Not at hle2
              have hsn := Real.sin_nonneg_of_mem_Icc (show ang z1 - ang z ∈ Set.Icc 0 Real.pi from ⟨by linarith, hle2⟩)
              rw [show ang z - ang z1 = -(ang z1 - ang z) by ring, Real.sin_neg] at hs1_sin; linarith
            have h2gt : Real.pi < ang z - ang z2 := by
              by_contra hle2; push Not at hle2
              have hsn := Real.sin_nonneg_of_mem_Icc (show ang z - ang z2 ∈ Set.Icc 0 Real.pi from ⟨by linarith, hle2⟩)
              rw [show ang z2 - ang z = -(ang z - ang z2) by ring, Real.sin_neg] at hs2_sin; linarith
            linarith [ang_lt_two_pi z1, ang_nonneg z2]
        · have hs1_gt : cross2 z1 z2 < s1 := by linarith
          have hs1_pos : 0 < s1 := lt_trans h12 hs1_gt
          have hcram := cross2_cramer z1 z z2
          have hc_eq : s1 • z2 = (cross2 z1 z2) • z + (-s2) • z1 := by
            have h1 : z2.re * z.im - z2.im * z.re = -s2 := by simp only [s2, cross2]; ring
            have h3 : z1.re * z.im - z1.im * z.re = s1 := rfl
            rw [h3, h1] at hcram; rw [hcram]; abel
          set α := cross2 z1 z2 / s1
          set γ := (-s2) / s1
          have hα : 0 < α := div_pos h12 hs1_pos
          have hγ : 0 ≤ γ := div_nonneg (by linarith) hs1_pos.le
          have hsum_pos : 0 < α + γ := by linarith
          have hsum_lt : α + γ < 1 := by
            rw [show α + γ = (cross2 z1 z2 - s2) / s1 by ring, div_lt_one hs1_pos]; linarith
          set w_mid : V3 := (α / (α + γ)) • q + (γ / (α + γ)) • p i
          have hfrac_sum : α / (α + γ) + γ / (α + γ) = 1 := by
            rw [← add_div, div_self hsum_pos.ne']
          have hw_mem : w_mid ∈ C.face v :=
            C.face_convex v hq.1 (hp_mem i).1 (div_nonneg hα.le hsum_pos.le)
              (div_nonneg hγ hsum_pos.le) hfrac_sum
          have hp2_eq : p (i + 1) = (α + γ) • w_mid + (1 - (α + γ)) • C.center v := by
            rw [← hΨ_Φ (p (i + 1)) (hp_mem (i + 1)).1.2,
              ← hΨ_Φ ((α + γ) • w_mid + (1 - (α + γ)) • C.center v)
                (by rw [dotV_add_right, dotV_smul_right, dotV_smul_right, hw_mem.2,
                  (C.center_mem_face hv).2]; ring)]
            congr 1
            rw [hΦ_lin (α + γ) (1 - (α + γ)) w_mid (C.center v) (by ring), hΦ_center, mul_zero, add_zero,
              hΦ_lin (α / (α + γ)) (γ / (α + γ)) q (p i) hfrac_sum]
            have hdiv : z2 = (α : ℂ) * z + (γ : ℂ) * z1 := by
              have h1 := congrArg (fun x : ℂ => ((s1⁻¹ : ℝ) : ℂ) * x) hc_eq
              simp only [Complex.real_smul] at h1
              push_cast at h1 ⊢
              rw [show (s1⁻¹ : ℂ) * (↑s1 * z2) = z2 by
                rw [← mul_assoc]; norm_cast; rw [inv_mul_cancel₀ hs1_pos.ne', Complex.ofReal_one, one_mul]] at h1
              rw [h1]; simp only [α, γ]; push_cast; ring
            rw [show Φ (p (i + 1)) = z2 from rfl, hdiv]
            simp only [z, z1]
            rw [mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
              mul_div_cancel₀ _ hsum_pos.ne', mul_div_cancel₀ _ hsum_pos.ne']
          have hmem_seg : p (i + 1) ∈ openSegment ℝ w_mid (C.center v) :=
            ⟨α + γ, 1 - (α + γ), hsum_pos, by linarith, by ring, hp2_eq.symm⟩
          have heq : w_mid = p (i + 1) := (hp_mem (i + 1)).2 hw_mem (C.center_mem_face hv) hmem_seg
          have hφ := congrArg Φ (heq ▸ hp2_eq)
          rw [hΦ_lin (α + γ) (1 - (α + γ)) (p (i + 1)) (C.center v) (by ring), hΦ_center, mul_zero, add_zero] at hφ
          have hzero : ((1 - (α + γ) : ℝ) : ℂ) * Φ (p (i + 1)) = 0 := by
            push_cast at hφ ⊢; linear_combination hφ
          exact hΦ_ne_zero _ (hp_mem (i + 1))
            ((mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith)))
      · have hs2_gt : cross2 z1 z2 < s2 := by linarith
        have hs2_pos : 0 < s2 := lt_trans h12 hs2_gt
        have hcram := cross2_cramer z z2 z1
        have hc_eq : s2 • z1 = (cross2 z1 z2) • z + (-s1) • z2 := by
          have h1 : z.re * z2.im - z.im * z2.re = s2 := rfl
          have h2 : z1.re * z2.im - z1.im * z2.re = cross2 z1 z2 := rfl
          have h3 : z.re * z1.im - z.im * z1.re = -s1 := by simp only [s1, cross2]; ring
          rw [h1, h2, h3] at hcram; exact hcram
        set α := cross2 z1 z2 / s2
        set γ := (-s1) / s2
        have hα : 0 < α := div_pos h12 hs2_pos
        have hγ : 0 ≤ γ := div_nonneg (by linarith) hs2_pos.le
        have hsum_pos : 0 < α + γ := by linarith
        have hsum_lt : α + γ < 1 := by
          rw [show α + γ = (cross2 z1 z2 - s1) / s2 by ring, div_lt_one hs2_pos]; linarith
        set w_mid : V3 := (α / (α + γ)) • q + (γ / (α + γ)) • p (i + 1)
        have hfrac_sum : α / (α + γ) + γ / (α + γ) = 1 := by
          rw [← add_div, div_self hsum_pos.ne']
        have hw_mem : w_mid ∈ C.face v :=
          C.face_convex v hq.1 (hp_mem (i + 1)).1 (div_nonneg hα.le hsum_pos.le)
            (div_nonneg hγ hsum_pos.le) hfrac_sum
        have hp1_eq : p i = (α + γ) • w_mid + (1 - (α + γ)) • C.center v := by
          rw [← hΨ_Φ (p i) (hp_mem i).1.2,
            ← hΨ_Φ ((α + γ) • w_mid + (1 - (α + γ)) • C.center v)
              (by rw [dotV_add_right, dotV_smul_right, dotV_smul_right, hw_mem.2,
                (C.center_mem_face hv).2]; ring)]
          congr 1
          rw [hΦ_lin (α + γ) (1 - (α + γ)) w_mid (C.center v) (by ring), hΦ_center, mul_zero, add_zero,
            hΦ_lin (α / (α + γ)) (γ / (α + γ)) q (p (i + 1)) hfrac_sum]
          have hdiv : z1 = (α : ℂ) * z + (γ : ℂ) * z2 := by
            have h1 := congrArg (fun x : ℂ => ((s2⁻¹ : ℝ) : ℂ) * x) hc_eq
            simp only [Complex.real_smul] at h1
            push_cast at h1 ⊢
            rw [show (s2⁻¹ : ℂ) * (↑s2 * z1) = z1 by
              rw [← mul_assoc]; norm_cast; rw [inv_mul_cancel₀ hs2_pos.ne', Complex.ofReal_one, one_mul]] at h1
            rw [h1]; simp only [α, γ]; push_cast; ring
          rw [show Φ (p i) = z1 from rfl, hdiv]
          simp only [z, z2]
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            mul_div_cancel₀ _ hsum_pos.ne', mul_div_cancel₀ _ hsum_pos.ne']
        have hmem_seg : p i ∈ openSegment ℝ w_mid (C.center v) :=
          ⟨α + γ, 1 - (α + γ), hsum_pos, by linarith, by ring, hp1_eq.symm⟩
        have heq : w_mid = p i := (hp_mem i).2 hw_mem (C.center_mem_face hv) hmem_seg
        have hφ := congrArg Φ (heq ▸ hp1_eq)
        rw [hΦ_lin (α + γ) (1 - (α + γ)) (p i) (C.center v) (by ring), hΦ_center, mul_zero, add_zero] at hφ
        have hzero : ((1 - (α + γ) : ℝ) : ℂ) * Φ (p i) = 0 := by
          push_cast at hφ ⊢; linear_combination hφ
        exact hΦ_ne_zero _ (hp_mem i)
          ((mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith)))
    let Hset : Set V3 := {q | 0 ≤ cross2 (Φ (p (i + 1)) - Φ (p i)) (Φ q - Φ (p i))}
    have hH_conv : Convex ℝ Hset := by
      intro x hx y hy a1 b1 ha1 hb1 hab
      change 0 ≤ cross2 (Φ (p (i + 1)) - Φ (p i)) (Φ x - Φ (p i)) at hx
      change 0 ≤ cross2 (Φ (p (i + 1)) - Φ (p i)) (Φ y - Φ (p i)) at hy
      change 0 ≤ cross2 (Φ (p (i + 1)) - Φ (p i)) (Φ (a1 • x + b1 • y) - Φ (p i))
      rw [hΦ_lin a1 b1 x y hab]
      have hsub : ((a1 : ℂ) * Φ x + (b1 : ℂ) * Φ y) - Φ (p i) =
          (a1 : ℂ) * (Φ x - Φ (p i)) + (b1 : ℂ) * (Φ y - Φ (p i)) := by
        have h1 : (a1 : ℂ) + (b1 : ℂ) = 1 := by exact_mod_cast hab
        calc ((a1 : ℂ) * Φ x + (b1 : ℂ) * Φ y) - Φ (p i)
            = ((a1 : ℂ) * Φ x + (b1 : ℂ) * Φ y) - ((a1 : ℂ) + (b1 : ℂ)) * Φ (p i) := by
              rw [h1, one_mul]
          _ = _ := by ring
      rw [hsub]
      have hlin : ∀ u1 u2 u3 : ℂ, cross2 u1 ((a1 : ℂ) * u2 + (b1 : ℂ) * u3) =
          a1 * cross2 u1 u2 + b1 * cross2 u1 u3 := fun u1 u2 u3 => by
        simp [cross2]; ring
      rw [hlin]; nlinarith
    intro q hq
    rw [C.face_eq_convexHull_faceVerts v hv] at hq
    exact convexHull_min
      (show C.faceVerts v ⊆ {q : V3 | 0 ≤ cross2 (Φ (p (i + 1)) - Φ (p i)) (Φ q - Φ (p i))} from hverts)
      hH_conv hq
  have hsupp : ∀ i, ∃ w ∈ C.V, w ≠ v ∧ dotV (C.a w) (p i) = 1 ∧ dotV (C.a w) (p (i + 1)) = 1 := by
    intro i
    set mid := (1 / 2 : ℝ) • p i + (1 / 2 : ℝ) • p (i + 1)
    have hmid_face : mid ∈ C.face v :=
      C.face_convex v (hp_mem i).1 (hp_mem (i + 1)).1 (by norm_num) (by norm_num) (by norm_num)
    by_contra hno; push Not at hno
    have hstrict_mid : ∀ w ∈ C.V, w ≠ v → dotV (C.a w) mid < 1 := by
      intro w hw hne
      have hle : dotV (C.a w) mid ≤ 1 := hmid_face.1 w hw
      refine lt_of_le_of_ne hle fun heq => ?_
      have h1 : dotV (C.a w) (p i) ≤ 1 := (hp_mem i).1.1 w hw
      have h2 : dotV (C.a w) (p (i + 1)) ≤ 1 := (hp_mem (i + 1)).1.1 w hw
      rw [dotV_add_right, dotV_smul_right, dotV_smul_right] at heq
      exact hno w hw hne (by linarith) (by linarith)
    let R := C.V.erase v
    have hR : R.Nonempty := by
      have hcard : 1 < C.V.card := by have := C.hcard; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
      by_cases hav : a = v
      · exact ⟨b, Finset.mem_erase.mpr ⟨by rw [← hav]; exact hab.symm, hb⟩⟩
      · exact ⟨a, Finset.mem_erase.mpr ⟨hav, ha⟩⟩
    let d := mid - C.center v
    let δ := R.inf' hR (fun w => 1 - dotV (C.a w) mid)
    let M := R.sup' hR (fun w => |dotV (C.a w) d|) + 1
    have hδ : 0 < δ := (Finset.lt_inf'_iff hR).mpr fun w hw =>
      sub_pos.mpr (hstrict_mid w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw))
    have hM : 0 < M := by
      have ⟨w0, hw0⟩ := hR
      have : 0 ≤ R.sup' hR (fun w => |dotV (C.a w) d|) :=
        le_trans (abs_nonneg _) (Finset.le_sup' (f := fun w => |dotV (C.a w) d|) hw0)
      linarith
    set ε := δ / M
    have hε : 0 < ε := div_pos hδ hM
    have hout_mem : mid + ε • d ∈ C.face v := by
      refine ⟨fun w hw => ?_, ?_⟩
      · by_cases hvw : w = v
        · subst hvw
          rw [dotV_add_right, dotV_smul_right, hmid_face.2, dotV_sub_right, hmid_face.2,
            (C.center_mem_face hv).2]; ring_nf; exact le_rfl
        · have hwR : w ∈ R := Finset.mem_erase.mpr ⟨hvw, hw⟩
          have h1 : δ ≤ 1 - dotV (C.a w) mid := Finset.inf'_le _ hwR
          have h2 : |dotV (C.a w) d| ≤ M := by
            have := Finset.le_sup' (f := fun w => |dotV (C.a w) d|) hwR; linarith
          rw [dotV_add_right, dotV_smul_right]
          have h3 : ε * dotV (C.a w) d ≤ δ := by
            calc ε * dotV (C.a w) d ≤ ε * |dotV (C.a w) d| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
              _ ≤ (δ / M) * M := mul_le_mul_of_nonneg_left h2 hε.le
              _ = δ := div_mul_cancel₀ δ hM.ne'
          linarith
      · rw [dotV_add_right, dotV_smul_right, hmid_face.2, dotV_sub_right, hmid_face.2,
          (C.center_mem_face hv).2]; ring
    have hge := hedge_nonneg i (mid + ε • d) hout_mem
    have hΦ_out : Φ (mid + ε • d) =
        ((1 + ε : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * Φ (p i) + ((1 / 2 : ℝ) : ℂ) * Φ (p (i + 1))) := by
      have h1 : mid + ε • d - C.center v = (1 + ε) • (mid - C.center v) := by
        simp only [d]; module
      have h2 : Φ mid = ((1 / 2 : ℝ) : ℂ) * Φ (p i) + ((1 / 2 : ℝ) : ℂ) * Φ (p (i + 1)) :=
        hΦ_lin (1 / 2) (1 / 2) (p i) (p (i + 1)) (by norm_num)
      rw [← h2]; apply Complex.ext <;> simp [Φ, h1, dotV_smul_left]
    rw [hΦ_out] at hge
    have hval : cross2 (Φ (p (i + 1)) - Φ (p i))
        (((1 + ε : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * Φ (p i) + ((1 / 2 : ℝ) : ℂ) * Φ (p (i + 1))) - Φ (p i)) =
        -(ε * cross2 (Φ (p i)) (Φ (p (i + 1)))) := by
      simp only [cross2, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hval] at hge
    nlinarith [hcross_pos i]
  exact ⟨{
    hv := hv, e1 := e1, e2 := e2, h11 := h11, h22 := h22, h33 := h33,
    h12 := h12, h13 := h13, h23 := h23, hcr := hcr, hcr23 := hcr23, hcr31 := hcr31,
    k := k, hk := hk3, hk_eq := hk_ncard, p := p, hper := hp_per, hmem := hp_mem,
    hinj := hp_inj, hsurj := hp_surj, hΦ_ne := hΦ_ne_zero, hmono := hmono_p,
    hstep := hstep_pos_lt_pi, hcross_pos := hcross_pos, hdet := hdet_all,
    hedge_nonneg := hedge_nonneg, hsupp := hsupp
  }⟩

end CapConfig
end Kepler.Text.CountSpheres
