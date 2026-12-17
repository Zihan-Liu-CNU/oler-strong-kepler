/-
Kepler.Text.Packing.CountSpheres.JensenArea — Single-triangle spherical excess
lower bound (exact orthogonal-basis Girard evaluation + symmetrization) and
Jensen's inequality for `regularSphericalPolygonAreaP22`, replacing the 1,500-LOC
HOL `GOTCJAH` + `EUSOTYP` machinery.
-/
module

public import Kepler.Text.Packing.CountSpheres.Defs
public import Kepler.Text.Fan.GaussBonnet.DiscreteGaussBonnet
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.CountSpheres

open Kepler.Geom Kepler.Text Kepler.Text.Fan.GaussBonnet Set Classical
open scoped BigOperators

private lemma mul_sqrt_sq (a b : ℝ) (hb : 0 ≤ b) : (a * Real.sqrt b) ^ 2 = a ^ 2 * b := by
  rw [mul_pow, Real.sq_sqrt hb]

private lemma crossV_lin_comb (m e : V3) (x1 y1 x2 y2 : ℝ) :
    crossV (x1 • m + y1 • e) (x2 • m + y2 • e) = (x1 * y2 - y1 * x2) • crossV m e := by
  ext i; fin_cases i <;>
    simp [crossV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-! ## Part 1: Analytic convexity & symmetrization of `g_c(x) = x - arcsin (c * sin x)` -/

private lemma sin_mul_abs_lt_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    |c * Real.sin x| < 1 := by
  rw [abs_mul, abs_of_pos hc0]
  have hs : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
  nlinarith

private lemma deriv_arcsin_c_sin {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (x : ℝ) :
    HasDerivAt (fun t => Real.arcsin (c * Real.sin t))
      (c * Real.cos x / Real.sqrt (1 - (c * Real.sin x) ^ 2)) x := by
  have habs := sin_mul_abs_lt_one hc0 hc1 x
  have h1 : c * Real.sin x ≠ -1 := by linarith [(abs_lt.mp habs).1]
  have h2 : c * Real.sin x ≠ 1 := by linarith [(abs_lt.mp habs).2]
  have h := (Real.hasDerivAt_arcsin h1 h2).comp x ((Real.hasDerivAt_sin x).const_mul c)
  refine h.congr_deriv ?_; ring

/-- For fixed `g1 < g2` in `(-π/2, π/2)`, `c ↦ arcsin (c * sin g2) - arcsin (c * sin g1)`
is increasing on `(0, 1)`, so replacing `c ≤ c0` only increases the subtracted term. -/
theorem arcsin_sub_mono_c {c c0 g1 g2 : ℝ} (hc0 : 0 < c) (hcc : c ≤ c0) (hc01 : c0 < 1)
    (hg1 : -(Real.pi / 2) < g1) (hg2 : g2 < Real.pi / 2) (h12 : g1 < g2) :
    Real.arcsin (c * Real.sin g2) - Real.arcsin (c * Real.sin g1) ≤
      Real.arcsin (c0 * Real.sin g2) - Real.arcsin (c0 * Real.sin g1) := by
  let F : ℝ → ℝ := fun t => Real.arcsin (t * Real.sin g2) - Real.arcsin (t * Real.sin g1)
  have hderiv : ∀ t ∈ Set.Icc c c0,
      HasDerivAt F (Real.sin g2 / Real.sqrt (1 - (t * Real.sin g2) ^ 2) -
        Real.sin g1 / Real.sqrt (1 - (t * Real.sin g1) ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hc01
    have hD : ∀ g : ℝ, HasDerivAt (fun s => Real.arcsin (s * Real.sin g))
        (Real.sin g / Real.sqrt (1 - (t * Real.sin g) ^ 2)) t := fun g => by
      have habs := sin_mul_abs_lt_one ht0 ht1 g
      have hlin : HasDerivAt (fun s : ℝ => s * Real.sin g) (Real.sin g) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.sin g)
      have h := (Real.hasDerivAt_arcsin (by linarith [(abs_lt.mp habs).1])
        (by linarith [(abs_lt.mp habs).2])).comp t hlin
      refine h.congr_deriv ?_; ring
    exact (hD g2).sub (hD g1)
  have hmono : MonotoneOn F (Set.Icc c c0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c c0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Icc c c0 := interior_subset ht
    rw [(hderiv t ht').deriv]
    have ht0 : 0 < t := lt_of_lt_of_le hc0 ht'.1
    have ht1 : t < 1 := lt_of_le_of_lt ht'.2 hc01
    have hs12 : Real.sin g1 < Real.sin g2 :=
      Real.strictMonoOn_sin ⟨hg1.le, (lt_trans h12 hg2).le⟩ ⟨(lt_trans hg1 h12).le, hg2.le⟩ h12
    have hD1 : 0 < 1 - (t * Real.sin g1) ^ 2 := by
      have := sin_mul_abs_lt_one ht0 ht1 g1; nlinarith [(abs_lt.mp this).1, (abs_lt.mp this).2]
    have hD2 : 0 < 1 - (t * Real.sin g2) ^ 2 := by
      have := sin_mul_abs_lt_one ht0 ht1 g2; nlinarith [(abs_lt.mp this).1, (abs_lt.mp this).2]
    have hS1 : 0 < Real.sqrt (1 - (t * Real.sin g1) ^ 2) := Real.sqrt_pos.mpr hD1
    have hS2 : 0 < Real.sqrt (1 - (t * Real.sin g2) ^ 2) := Real.sqrt_pos.mpr hD2
    rw [sub_nonneg, div_le_div_iff₀ hS1 hS2]
    by_cases hsign : Real.sin g1 ≤ 0 ∧ 0 ≤ Real.sin g2
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hsign.1 hS2.le)
        (mul_nonneg hsign.2 hS1.le)
    · have hsq_diff : (Real.sin g2 * Real.sqrt (1 - (t * Real.sin g1) ^ 2)) ^ 2 -
          (Real.sin g1 * Real.sqrt (1 - (t * Real.sin g2) ^ 2)) ^ 2 =
          (Real.sin g2 - Real.sin g1) * (Real.sin g2 + Real.sin g1) := by
        rw [mul_sqrt_sq _ _ hD1.le, mul_sqrt_sq _ _ hD2.le]; ring
      rcases lt_or_ge 0 (Real.sin g1) with h1p | h1np
      · have h2p : 0 < Real.sin g2 := lt_trans h1p hs12
        have hsq : (Real.sin g1 * Real.sqrt (1 - (t * Real.sin g2) ^ 2)) ^ 2 ≤
            (Real.sin g2 * Real.sqrt (1 - (t * Real.sin g1) ^ 2)) ^ 2 := by
          nlinarith [hsq_diff]
        have h := sq_le_sq.mp hsq
        rwa [abs_of_nonneg (mul_nonneg h1p.le hS2.le), abs_of_nonneg (mul_nonneg h2p.le hS1.le)] at h
      · have h2n : Real.sin g2 < 0 := by
          by_contra h2ge; push Not at h2ge; exact hsign ⟨h1np, h2ge⟩
        have hsq : (Real.sin g2 * Real.sqrt (1 - (t * Real.sin g1) ^ 2)) ^ 2 ≤
            (Real.sin g1 * Real.sqrt (1 - (t * Real.sin g2) ^ 2)) ^ 2 := by
          nlinarith [hsq_diff]
        have h := sq_le_sq.mp hsq
        rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h2n.le hS1.le),
            abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h1np hS2.le)] at h
        linarith
  exact hmono ⟨le_rfl, hcc⟩ ⟨hcc, le_rfl⟩ hcc

private lemma cos_div_sqrt_anti {c a b : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hca : 0 ≤ Real.cos a) (hcb : 0 ≤ Real.cos b) (hcos : Real.cos b ≤ Real.cos a) :
    c * Real.cos b / Real.sqrt (1 - (c * Real.sin b) ^ 2) ≤
      c * Real.cos a / Real.sqrt (1 - (c * Real.sin a) ^ 2) := by
  have hDa : 0 < 1 - (c * Real.sin a) ^ 2 := by
    have := sin_mul_abs_lt_one hc0 hc1 a; nlinarith [(abs_lt.mp this).1, (abs_lt.mp this).2]
  have hDb : 0 < 1 - (c * Real.sin b) ^ 2 := by
    have := sin_mul_abs_lt_one hc0 hc1 b; nlinarith [(abs_lt.mp this).1, (abs_lt.mp this).2]
  have hSa : 0 < Real.sqrt (1 - (c * Real.sin a) ^ 2) := Real.sqrt_pos.mpr hDa
  have hSb : 0 < Real.sqrt (1 - (c * Real.sin b) ^ 2) := Real.sqrt_pos.mpr hDb
  rw [div_le_div_iff₀ hSb hSa]
  have hsq : (c * Real.cos b * Real.sqrt (1 - (c * Real.sin a) ^ 2)) ^ 2 ≤
      (c * Real.cos a * Real.sqrt (1 - (c * Real.sin b) ^ 2)) ^ 2 := by
    rw [mul_sqrt_sq _ _ hDa.le, mul_sqrt_sq _ _ hDb.le]
    have h1 := Real.sin_sq_add_cos_sq a
    have h2 := Real.sin_sq_add_cos_sq b
    have hid : (c * Real.cos a) ^ 2 * (1 - (c * Real.sin b) ^ 2) -
        (c * Real.cos b) ^ 2 * (1 - (c * Real.sin a) ^ 2) =
        c ^ 2 * (1 - c ^ 2) * (Real.cos a ^ 2 - Real.cos b ^ 2) := by
      have hs1 : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := by linarith
      have hs2 : Real.sin b ^ 2 = 1 - Real.cos b ^ 2 := by linarith
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hs1, hs2]; ring
    have hdiff : 0 ≤ Real.cos a ^ 2 - Real.cos b ^ 2 := by nlinarith
    have h1c : 0 ≤ 1 - c ^ 2 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg c) h1c) hdiff]
  have h := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h

/-- Symmetrization: for fixed `β ∈ (0, π)` and `g1, g2 ∈ (-π/2, π/2)` with `g2 - g1 = β`,
`arcsin (c * sin g2) - arcsin (c * sin g1) ≤ 2 * arcsin (c * sin (β / 2))`. -/
theorem arcsin_sub_le_symm {c g1 g2 : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hg1 : -(Real.pi / 2) < g1) (hg2 : g2 < Real.pi / 2) (h12 : g1 < g2) :
    Real.arcsin (c * Real.sin g2) - Real.arcsin (c * Real.sin g1) ≤
      2 * Real.arcsin (c * Real.sin ((g2 - g1) / 2)) := by
  set β := g2 - g1
  have hβ0 : 0 < β := sub_pos.mpr h12
  have hβpi : β < Real.pi := by linarith
  let H : ℝ → ℝ := fun t => Real.arcsin (c * Real.sin (t + β)) - Real.arcsin (c * Real.sin t)
  have hderiv : ∀ t : ℝ, HasDerivAt H
      (c * Real.cos (t + β) / Real.sqrt (1 - (c * Real.sin (t + β)) ^ 2) -
        c * Real.cos t / Real.sqrt (1 - (c * Real.sin t) ^ 2)) t := fun t => by
    have hadd : HasDerivAt (fun x : ℝ => x + β) 1 t := by
      simpa using (hasDerivAt_id t).add_const β
    have h1 : HasDerivAt (fun x : ℝ => Real.arcsin (c * Real.sin (x + β)))
        (c * Real.cos (t + β) / Real.sqrt (1 - (c * Real.sin (t + β)) ^ 2)) t := by
      have hcomp := (deriv_arcsin_c_sin hc0 hc1 (t + β)).comp t hadd
      simpa only [Function.comp_def, mul_one] using hcomp
    exact h1.sub (deriv_arcsin_c_sin hc0 hc1 t)
  have hcmp : ∀ a b : ℝ, -(Real.pi / 2) < a → a < Real.pi / 2 →
      -(Real.pi / 2) < b → b < Real.pi / 2 → |a| ≤ |b| →
      c * Real.cos b / Real.sqrt (1 - (c * Real.sin b) ^ 2) ≤
        c * Real.cos a / Real.sqrt (1 - (c * Real.sin a) ^ 2) := fun a b ha1 ha2 hb1 hb2 hab =>
    cos_div_sqrt_anti hc0 hc1
      (Real.cos_pos_of_mem_Ioo ⟨ha1, ha2⟩).le (Real.cos_pos_of_mem_Ioo ⟨hb1, hb2⟩).le (by
        rw [← Real.cos_abs b, ← Real.cos_abs a]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg a, by linarith [abs_lt.mpr ⟨ha1, ha2⟩]⟩
          ⟨abs_nonneg b, by linarith [abs_lt.mpr ⟨hb1, hb2⟩]⟩ hab)
  have hmid_val : H (-(β / 2)) = 2 * Real.arcsin (c * Real.sin (β / 2)) := by
    simp only [H, show -(β / 2) + β = β / 2 by ring, Real.sin_neg, mul_neg, Real.arcsin_neg]; ring
  rw [← hmid_val, show Real.arcsin (c * Real.sin g2) - Real.arcsin (c * Real.sin g1) = H g1 by
    simp only [H, β, add_sub_cancel]]
  rcases le_total g1 (-(β / 2)) with hle | hge
  · have hmono : MonotoneOn H (Set.Icc g1 (-(β / 2))) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Icc g1 (-(β / 2)) := interior_subset ht
      rw [(hderiv t).deriv, sub_nonneg]
      refine hcmp (t + β) t (by linarith [ht'.1]) (by linarith [ht'.2])
        (by linarith [ht'.1]) (by linarith [ht'.2]) ?_
      rw [abs_of_nonpos (show t ≤ 0 by linarith [ht'.2]), abs_le]
      exact ⟨by linarith [ht'.2], by linarith [ht'.2]⟩
    exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · have hanti : AntitoneOn H (Set.Icc (-(β / 2)) g1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Icc (-(β / 2)) g1 := interior_subset ht
      rw [(hderiv t).deriv, sub_nonpos]
      refine hcmp t (t + β) (by linarith [ht'.1]) (by linarith [ht'.2])
        (by linarith [ht'.1]) (by linarith [ht'.2]) ?_
      rw [abs_of_nonneg (show 0 ≤ t + β by linarith [ht'.1]), abs_le]
      exact ⟨by linarith [ht'.1], by linarith [ht'.1]⟩
    exact hanti ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge

/-- Convexity of `f(β) = β - 2 * arcsin (c * sin (β / 2))` on `[0, π]` for `0 < c < 1`. -/
theorem convexOn_wedge_area {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ConvexOn ℝ (Set.Icc 0 Real.pi)
      (fun β => β - 2 * Real.arcsin (c * Real.sin (β / 2))) := by
  let f : ℝ → ℝ := fun β => β - 2 * Real.arcsin (c * Real.sin (β / 2))
  let f' : ℝ → ℝ := fun β => 1 - c * Real.cos (β / 2) / Real.sqrt (1 - (c * Real.sin (β / 2)) ^ 2)
  have hd1 : ∀ β : ℝ, HasDerivAt f (f' β) β := fun β => by
    have hdiv : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) β := by
      simpa using (hasDerivAt_id β).div_const 2
    have hcomp := (deriv_arcsin_c_sin hc0 hc1 (β / 2)).comp β hdiv
    have h2 := (hasDerivAt_id β).sub (hcomp.const_mul 2)
    refine h2.congr_deriv ?_; simp only [f']; ring
  have hmono' : MonotoneOn (deriv f) (interior (Set.Icc 0 Real.pi)) := by
    intro a ha b hb hab
    have ha' : a ∈ Set.Icc 0 Real.pi := interior_subset ha
    have hb' : b ∈ Set.Icc 0 Real.pi := interior_subset hb
    rw [(hd1 a).deriv, (hd1 b).deriv]; simp only [f']
    have hpi : 0 < Real.pi := Real.pi_pos
    have hle := cos_div_sqrt_anti (a := a / 2) (b := b / 2) hc0 hc1
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha'.1, hpi], by linarith [ha'.2, hpi]⟩)
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hb'.1, hpi], by linarith [hb'.2, hpi]⟩)
      (Real.strictAntiOn_cos.antitoneOn ⟨by linarith [ha'.1, hpi], by linarith [ha'.2, hpi]⟩
        ⟨by linarith [hb'.1, hpi], by linarith [hb'.2, hpi]⟩ (by linarith))
    linarith [hle]
  exact hmono'.convexOn_of_deriv (convex_Icc 0 Real.pi)
    (fun β _ => (hd1 β).continuousAt.continuousWithinAt)
    (fun β _ => (hd1 β).differentiableAt.differentiableWithinAt)

/-- Jensen lower bound: if `k ≥ 1` angles `β_i ∈ [0, π]` sum to `2π`, then
`∑ (β_i - 2 arcsin (c sin (β_i / 2))) ≥ regularSphericalPolygonAreaP22 c k`. -/
theorem jensen_rspa_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {k : ℕ} (hk : 1 ≤ k)
    (β : ℕ → ℝ) (hβ : ∀ i < k, β i ∈ Set.Icc 0 Real.pi)
    (hsum : ∑ i ∈ Finset.range k, β i = 2 * Real.pi) :
    regularSphericalPolygonAreaP22 c k ≤
      ∑ i ∈ Finset.range k, (β i - 2 * Real.arcsin (c * Real.sin (β i / 2))) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hconv := convexOn_wedge_area hc0 hc1
  have hw_nonneg : ∀ i ∈ Finset.range k, (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ) := fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ Finset.range k, ((1 : ℝ) / (k : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hj := hconv.map_sum_le hw_nonneg hw_sum (fun i hi => hβ i (Finset.mem_range.mp hi))
  have havg : ∑ i ∈ Finset.range k, ((1 : ℝ) / (k : ℝ)) • β i = 2 * Real.pi / (k : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum]; ring
  rw [havg] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hk0.le
  have hR : (k : ℝ) * ∑ i ∈ Finset.range k, ((1 : ℝ) / (k : ℝ)) •
      (β i - 2 * Real.arcsin (c * Real.sin (β i / 2))) =
      ∑ i ∈ Finset.range k, (β i - 2 * Real.arcsin (c * Real.sin (β i / 2))) := by
    simp only [smul_eq_mul, ← Finset.mul_sum]; field_simp
  have hL : (k : ℝ) * (2 * Real.pi / (k : ℝ) -
      2 * Real.arcsin (c * Real.sin (2 * Real.pi / (k : ℝ) / 2))) =
      regularSphericalPolygonAreaP22 c k := by
    unfold regularSphericalPolygonAreaP22 asn
    rw [show 2 * Real.pi / (k : ℝ) / 2 = Real.pi / (k : ℝ) by ring]
    field_simp
  linarith

/-! ## Part 2: Exact single-triangle solid-angle evaluation & lower bound -/

/-- 3D Cramer identity: `(a × b · c) • w = (b × c · w) • a + (c × a · w) • b + (a × b · w) • c`. -/
theorem cramer_3d (a b c w : V3) :
    dotV (crossV a b) c • w =
      dotV (crossV b c) w • a + dotV (crossV c a) w • b + dotV (crossV a b) w • c := by
  ext i; fin_cases i <;>
    simp [crossV, dotV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma dihV_zero_unit {a b c : V3} (ha : dotV a a = 1) :
    dihV 0 a b c = Real.arccos
      (dotV (b - dotV b a • a) (c - dotV c a • a) /
        (‖b - dotV b a • a‖ * ‖c - dotV c a • a‖)) := by
  unfold dihV arcV
  simp only [sub_zero, WithLp.ofLp_zero, dotV_eq_dotProduct, ha, one_smul, dist_zero_right]

private lemma dihV_zero_smul_right {a b c : V3} {k1 k2 : ℝ} (hk1 : 0 < k1) (hk2 : 0 < k2)
    (ha : dotV a a = 1) :
    dihV 0 a (k1 • b) (k2 • c) = dihV 0 a b c := by
  rw [dihV_zero_unit ha, dihV_zero_unit ha]
  congr 1
  set ba := b - dotV b a • a
  set ca := c - dotV c a • a
  have hb : k1 • b - dotV (k1 • b) a • a = k1 • ba := by
    simp only [ba, dotV_smul_left, smul_sub, smul_smul]
  have hc : k2 • c - dotV (k2 • c) a • a = k2 • ca := by
    simp only [ca, dotV_smul_left, smul_sub, smul_smul]
  rw [hb, hc, dotV_smul_left, dotV_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hk1, abs_of_pos hk2]
  by_cases h0 : ‖ba‖ * ‖ca‖ = 0
  · have h0' : k1 * ‖ba‖ * (k2 * ‖ca‖) = 0 := by
      rw [show k1 * ‖ba‖ * (k2 * ‖ca‖) = k1 * k2 * (‖ba‖ * ‖ca‖) by ring, h0, mul_zero]
    rw [h0, h0', div_zero, div_zero]
  · field_simp [hk1.ne', hk2.ne']

private lemma dihV_zero_smul_axis {a b c : V3} {k : ℝ} (hk : 0 < k) :
    dihV 0 (k • a) b c = dihV 0 a b c := by
  unfold dihV arcV
  simp only [sub_zero, WithLp.ofLp_zero, dotV_eq_dotProduct, dotV_smul_left, dotV_smul_right,
    smul_smul, dist_zero_right]
  have hk2 : 0 < k * k := mul_pos hk hk
  set va := dotV a a • b - dotV b a • a
  set vb := dotV a a • c - dotV c a • a
  have h1 : (k * (k * dotV a a)) • b - (k * dotV b a * k) • a = (k * k) • va := by
    simp only [va, smul_sub, smul_smul]; congr 1 <;> congr 1 <;> ring
  have h2 : (k * (k * dotV a a)) • c - (k * dotV c a * k) • a = (k * k) • vb := by
    simp only [vb, smul_sub, smul_smul]; congr 1 <;> congr 1 <;> ring
  rw [h1, h2, dotV_smul_left, dotV_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos hk2]
  congr 1
  by_cases h0 : ‖va‖ * ‖vb‖ = 0
  · have h0' : k * k * ‖va‖ * (k * k * ‖vb‖) = 0 := by
      rw [show k * k * ‖va‖ * (k * k * ‖vb‖) = (k * k) * (k * k) * (‖va‖ * ‖vb‖) by ring, h0, mul_zero]
    rw [h0, h0', div_zero, div_zero]
  · field_simp [hk2.ne']

/-- Pure scalar core of the spherical right-triangle angle identity: given `s, c > 0` with `s² + c² = 1`
and two unit `(x_i, y_i)` with `x_i > 0` and `x1 * y2 - y1 * x2 > 0`, produces `g1 < g2 ∈ (-π/2, π/2)`. -/
private lemma spherical_angles_core {s c x1 y1 x2 y2 : ℝ}
    (hs0 : 0 < s) (hc0 : 0 < c) (hsc : c ^ 2 = 1 - s ^ 2)
    (hxy1 : x1 ^ 2 + y1 ^ 2 = 1) (hxy2 : x2 ^ 2 + y2 ^ 2 = 1)
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hdet : 0 < x1 * y2 - y1 * x2) :
    let r1 := Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)
    let r2 := Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)
    let g1 := Real.arcsin (y1 / r1)
    let g2 := Real.arcsin (y2 / r2)
    0 < r1 ∧ 0 < r2 ∧
    -(Real.pi / 2) < g1 ∧ g1 < g2 ∧ g2 < Real.pi / 2 ∧
    Real.sin g1 = y1 / r1 ∧ Real.sin g2 = y2 / r2 ∧
    Real.cos (g2 - g1) = (s ^ 2 * x1 * x2 + y1 * y2) / (r1 * r2) ∧
    r1 ^ 2 = 1 - (c * x1) ^ 2 ∧ r2 ^ 2 = 1 - (c * x2) ^ 2 := by
  have hr1_nn : 0 < (s * x1) ^ 2 + y1 ^ 2 := by nlinarith [sq_pos_of_pos (mul_pos hs0 hx1), sq_nonneg y1]
  have hr2_nn : 0 < (s * x2) ^ 2 + y2 ^ 2 := by nlinarith [sq_pos_of_pos (mul_pos hs0 hx2), sq_nonneg y2]
  have hr1_pos : 0 < Real.sqrt ((s * x1) ^ 2 + y1 ^ 2) := Real.sqrt_pos.mpr hr1_nn
  have hr2_pos : 0 < Real.sqrt ((s * x2) ^ 2 + y2 ^ 2) := Real.sqrt_pos.mpr hr2_nn
  have hr1_2 : Real.sqrt ((s * x1) ^ 2 + y1 ^ 2) ^ 2 = (s * x1) ^ 2 + y1 ^ 2 := Real.sq_sqrt hr1_nn.le
  have hr2_2 : Real.sqrt ((s * x2) ^ 2 + y2 ^ 2) ^ 2 = (s * x2) ^ 2 + y2 ^ 2 := Real.sq_sqrt hr2_nn.le
  have hy1_lt : |y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hr1_pos, div_lt_one hr1_pos]
    have : |y1| ^ 2 < Real.sqrt ((s * x1) ^ 2 + y1 ^ 2) ^ 2 := by
      rw [sq_abs, hr1_2]; nlinarith [sq_pos_of_pos (mul_pos hs0 hx1)]
    nlinarith [abs_nonneg y1]
  have hy2_lt : |y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hr2_pos, div_lt_one hr2_pos]
    have : |y2| ^ 2 < Real.sqrt ((s * x2) ^ 2 + y2 ^ 2) ^ 2 := by
      rw [sq_abs, hr2_2]; nlinarith [sq_pos_of_pos (mul_pos hs0 hx2)]
    nlinarith [abs_nonneg y2]
  have hg1_lo : -(Real.pi / 2) < Real.arcsin (y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)) := by
    simpa [Real.arcsin_neg_one] using
      Real.arcsin_lt_arcsin (by norm_num) (abs_lt.mp hy1_lt).1 (by linarith [(abs_lt.mp hy1_lt).2])
  have hg1_hi : Real.arcsin (y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)) < Real.pi / 2 := by
    simpa [Real.arcsin_one] using
      Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hy1_lt).1]) (abs_lt.mp hy1_lt).2 (by norm_num)
  have hg2_lo : -(Real.pi / 2) < Real.arcsin (y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)) := by
    simpa [Real.arcsin_neg_one] using
      Real.arcsin_lt_arcsin (by norm_num) (abs_lt.mp hy2_lt).1 (by linarith [(abs_lt.mp hy2_lt).2])
  have hg2_hi : Real.arcsin (y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)) < Real.pi / 2 := by
    simpa [Real.arcsin_one] using
      Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hy2_lt).1]) (abs_lt.mp hy2_lt).2 (by norm_num)
  have hsing1 : Real.sin (Real.arcsin (y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2))) =
      y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2) :=
    Real.sin_arcsin (by linarith [(abs_lt.mp hy1_lt).1]) (by linarith [(abs_lt.mp hy1_lt).2])
  have hsing2 : Real.sin (Real.arcsin (y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2))) =
      y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2) :=
    Real.sin_arcsin (by linarith [(abs_lt.mp hy2_lt).1]) (by linarith [(abs_lt.mp hy2_lt).2])
  have hcosg1 : Real.cos (Real.arcsin (y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2))) =
      s * x1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2) := by
    rw [Real.cos_arcsin]
    have heq : 1 - (y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)) ^ 2 =
        (s * x1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, hr1_2]; field_simp [hr1_nn.ne']; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hcosg2 : Real.cos (Real.arcsin (y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2))) =
      s * x2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2) := by
    rw [Real.cos_arcsin]
    have heq : 1 - (y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)) ^ 2 =
        (s * x2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, hr2_2]; field_simp [hr2_nn.ne']; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hg12 : Real.arcsin (y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)) <
      Real.arcsin (y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)) := by
    have hsin_pos : 0 < Real.sin (Real.arcsin (y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)) -
        Real.arcsin (y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2))) := by
      rw [Real.sin_sub, hsing2, hcosg1, hcosg2, hsing1]
      rw [show y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2) * (s * x1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)) -
          s * x2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2) * (y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)) =
        s * (x1 * y2 - y1 * x2) / (Real.sqrt ((s * x1) ^ 2 + y1 ^ 2) * Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)) by ring]
      exact div_pos (mul_pos hs0 hdet) (mul_pos hr1_pos hr2_pos)
    by_contra hle; push Not at hle
    have h2 := Real.sin_nonneg_of_mem_Icc
      (show -(Real.arcsin (y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)) -
        Real.arcsin (y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2))) ∈ Set.Icc 0 Real.pi from
        ⟨by linarith, by linarith⟩)
    rw [Real.sin_neg] at h2; linarith
  refine ⟨hr1_pos, hr2_pos, hg1_lo, hg12, hg2_hi, hsing1, hsing2, ?_, ?_, ?_⟩
  · rw [Real.cos_sub, hcosg2, hcosg1, hsing2, hsing1]; ring
  · nlinarith [hr1_2, hxy1, hsc]
  · nlinarith [hr2_2, hxy2, hsc]

/-- Evaluate all 3 dihedral angles of a spherical triangle in an orthonormal frame without `let` unfolding. -/
private lemma dih_eval_in_frame
    (u' q1' q2' : V3) (s' c' x1' y1' x2' y2' r1' r2' g1' g2' : ℝ)
    (hu1 : dotV u' u' = 1) (h11 : dotV q1' q1' = 1) (h22 : dotV q2' q2' = 1)
    (h1u : dotV q1' u' = c' * x1') (h2u : dotV q2' u' = c' * x2')
    (h12 : dotV q1' q2' = x1' * x2' + y1' * y2')
    (hsc' : c' ^ 2 = 1 - s' ^ 2) (hxy1' : x1' ^ 2 + y1' ^ 2 = 1) (hxy2' : x2' ^ 2 + y2' ^ 2 = 1)
    (hr1p : 0 < r1') (hr2p : 0 < r2') (hr1q : r1' ^ 2 = 1 - (c' * x1') ^ 2)
    (hr2q : r2' ^ 2 = 1 - (c' * x2') ^ 2) (hd' : 0 < x1' * y2' - y1' * x2')
    (hg1l : -(Real.pi / 2) < g1') (h12g : g1' < g2') (hg2h : g2' < Real.pi / 2)
    (hs1 : Real.sin g1' = y1' / r1') (hs2 : Real.sin g2' = y2' / r2')
    (hcd : Real.cos (g2' - g1') = (s' ^ 2 * x1' * x2' + y1' * y2') / (r1' * r2')) :
    dihV 0 u' q1' q2' = g2' - g1' ∧
    dihV 0 q1' q2' u' = Real.pi / 2 + Real.arcsin (c' * Real.sin g1') ∧
    dihV 0 q2' u' q1' = Real.pi / 2 - Real.arcsin (c' * Real.sin g2') := by
  have h21 : dotV q2' q1' = x1' * x2' + y1' * y2' := by rw [dotV_comm]; exact h12
  have hu1' : dotV u' q1' = c' * x1' := by rw [dotV_comm]; exact h1u
  have hu2' : dotV u' q2' = c' * x2' := by rw [dotV_comm]; exact h2u
  refine ⟨?_, ?_, ?_⟩
  · rw [dihV_zero_unit hu1]
    have hbn : ‖q1' - dotV q1' u' • u'‖ = r1' := by
      apply (sq_eq_sq₀ (norm_nonneg _) hr1p.le).mp
      rw [← dotV_self_eq_norm_sq, hr1q]
      simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        hu1', h1u, h11, hu1]; ring
    have hcn : ‖q2' - dotV q2' u' • u'‖ = r2' := by
      apply (sq_eq_sq₀ (norm_nonneg _) hr2p.le).mp
      rw [← dotV_self_eq_norm_sq, hr2q]
      simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        hu2', h2u, h22, hu1]; ring
    have hdot : dotV (q1' - dotV q1' u' • u') (q2' - dotV q2' u' • u') =
        s' ^ 2 * x1' * x2' + y1' * y2' := by
      simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        hu2', h1u, h2u, hu1, h12]
      calc x1' * x2' + y1' * y2' - c' * x1' * (c' * x2') - c' * x2' * (c' * x1' - c' * x1' * 1)
          = (1 - c' ^ 2) * x1' * x2' + y1' * y2' := by ring
        _ = s' ^ 2 * x1' * x2' + y1' * y2' := by rw [hsc']; ring
    rw [hdot, hbn, hcn, ← hcd, Real.arccos_cos (by linarith) (by linarith)]
  · rw [dihV_zero_unit h11]
    have hbn : ‖q2' - dotV q2' q1' • q1'‖ = x1' * y2' - y1' * x2' := by
      apply (sq_eq_sq₀ (norm_nonneg _) hd'.le).mp
      rw [← dotV_self_eq_norm_sq]
      simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        h21, h12, h11, h22]
      have : (x1' ^ 2 + y1' ^ 2) * (x2' ^ 2 + y2' ^ 2) - (x1' * x2' + y1' * y2') ^ 2 =
          (x1' * y2' - y1' * x2') ^ 2 := by ring
      rw [hxy1', hxy2'] at this; linarith
    have hcn : ‖u' - dotV u' q1' • q1'‖ = r1' := by
      apply (sq_eq_sq₀ (norm_nonneg _) hr1p.le).mp
      rw [← dotV_self_eq_norm_sq, hr1q]
      simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        hu1', h1u, h11, hu1]; ring
    have hdot : dotV (q2' - dotV q2' q1' • q1') (u' - dotV u' q1' • q1') =
        -(c' * y1' * (x1' * y2' - y1' * x2')) := by
      simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        h21, h12, hu1', h1u, h2u, h11]
      have : c' * x2' * (x1' ^ 2 + y1' ^ 2) - (x1' * x2' + y1' * y2') * (c' * x1') =
          -(c' * y1' * (x1' * y2' - y1' * x2')) := by ring
      rw [hxy1'] at this; linarith
    rw [hdot, hbn, hcn,
      show -(c' * y1' * (x1' * y2' - y1' * x2')) / ((x1' * y2' - y1' * x2') * r1') =
        -(c' * Real.sin g1') by rw [hs1]; field_simp [hd'.ne', hr1p.ne'],
      Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin]; ring
  · rw [dihV_zero_unit h22]
    have hbn : ‖u' - dotV u' q2' • q2'‖ = r2' := by
      apply (sq_eq_sq₀ (norm_nonneg _) hr2p.le).mp
      rw [← dotV_self_eq_norm_sq, hr2q]
      simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        hu2', h2u, h22, hu1]; ring
    have hcn : ‖q1' - dotV q1' q2' • q2'‖ = x1' * y2' - y1' * x2' := by
      apply (sq_eq_sq₀ (norm_nonneg _) hd'.le).mp
      rw [← dotV_self_eq_norm_sq]
      simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        h21, h12, h11, h22]
      have : (x1' ^ 2 + y1' ^ 2) * (x2' ^ 2 + y2' ^ 2) - (x1' * x2' + y1' * y2') ^ 2 =
          (x1' * y2' - y1' * x2') ^ 2 := by ring
      rw [hxy1', hxy2'] at this; linarith
    have hdot : dotV (u' - dotV u' q2' • q2') (q1' - dotV q1' q2' • q2') =
        c' * y2' * (x1' * y2' - y1' * x2') := by
      simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        h21, h12, hu1', hu2', h2u, h22]
      have : c' * x1' * (x2' ^ 2 + y2' ^ 2) - (x1' * x2' + y1' * y2') * (c' * x2') =
          c' * y2' * (x1' * y2' - y1' * x2') := by ring
      rw [hxy2'] at this; linarith
    rw [hdot, hbn, hcn,
      show c' * y2' * (x1' * y2' - y1' * x2') / (r2' * (x1' * y2' - y1' * x2')) =
        c' * Real.sin g2' by rw [hs2, mul_div_mul_right _ _ hd'.ne']; ring,
      Real.arccos_eq_pi_div_two_sub_arcsin]

/-- Single spherical triangle lower bound: for unit `u`, unit normal `n` with `sin θ ≤ dotV n u < 1`
(where `θ ∈ (0, π/2)`), and `p1, p2` lying on `dotV n p = 0` with `dotV u p1 > 0`, `dotV u p2 > 0`,
and `0 < dotV (crossV u p1) p2`, the solid angle `sol 0 (affGt {0} {u, p1, p2})` is at least
`β - 2 * arcsin (cos θ * sin (β / 2))` where `β = dihV 0 u p1 p2 ∈ (0, π)`. -/
theorem sol_triangle_ge_symm {u n p1 p2 : V3} {θ : ℝ}
    (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2)
    (hs_ge : Real.sin θ ≤ dotV n u) (hs_lt : dotV n u < 1)
    (hp1n : dotV n p1 = 0) (hp2n : dotV n p2 = 0)
    (hp1u : 0 < dotV u p1) (hp2u : 0 < dotV u p2)
    (hdet : 0 < dotV (crossV u p1) p2) :
    let β := dihV 0 u p1 p2
    0 < β ∧ β < Real.pi ∧
      β - 2 * Real.arcsin (Real.cos θ * Real.sin (β / 2)) ≤
        sol 0 (affGt ({0} : Set V3) {u, p1, p2}) := by
  set s := dotV n u
  have hsinθ0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have hs0 : 0 < s := lt_of_lt_of_le hsinθ0 hs_ge
  set c := Real.sqrt (1 - s ^ 2)
  have h1s2 : 0 < 1 - s ^ 2 := by nlinarith
  have hc0 : 0 < c := Real.sqrt_pos.mpr h1s2
  have hc_sq : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s2.le
  have hcosθ0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hcosθ1 : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsinθ0]
  have hcc0 : c ≤ Real.cos θ := by
    have hsq : c ^ 2 ≤ Real.cos θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ, hs_ge, hsinθ0]
    have h := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hc0.le, abs_of_nonneg hcosθ0.le] at h
  -- Orthonormal frame `(m, e, n)` with `u = c • m + s • n`.
  set m : V3 := c⁻¹ • (u - s • n)
  have hdu : dotV u u = 1 := by rw [dotV_self_eq_norm_sq, hu]; norm_num
  have hdn : dotV n n = 1 := by rw [dotV_self_eq_norm_sq, hn]; norm_num
  have hmn : dotV m n = 0 := by
    simp only [m, dotV_smul_left, dotV_sub_left, dotV_comm u n, hdn]; ring
  have hmm : dotV m m = 1 := by
    simp only [m, dotV_smul_left, dotV_smul_right, dotV_sub_left, dotV_sub_right,
      hdu, hdn, dotV_comm u n]
    have hne : c ≠ 0 := hc0.ne'
    field_simp; nlinarith [hc_sq]
  have hu_eq : u = c • m + s • n := by
    simp only [m, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]; abel
  set e : V3 := crossV n m
  have hen : dotV e n = 0 := crossV_dot_self_left n m
  have hem : dotV e m = 0 := crossV_dot_self_right n m
  have hee : dotV e e = 1 := by
    rw [crossV_dot_lagrange, hdn, hmm, dotV_comm n m, hmn]; norm_num
  have hcr_me : crossV m e = n := by
    have h1 : dotV (crossV m e - n) (crossV m e - n) = 0 := by
      simp only [dotV_sub_left, dotV_sub_right, crossV_dot_lagrange, hmm, hee, hdn,
        dotV_comm m e, hem, dotV_comm n (crossV m e)]
      rw [crossV_dot_cycle m e n, crossV_dot_cycle e n m, show crossV n m = e from rfl, hee]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (dotV_self_eq_norm_sq _ ▸ h1)))
  have hcr_en : crossV e n = m := by
    have h1 : dotV (crossV e n - m) (crossV e n - m) = 0 := by
      simp only [dotV_sub_left, dotV_sub_right, crossV_dot_lagrange, hee, hdn, hmm,
        hen, dotV_comm m (crossV e n)]
      rw [crossV_dot_cycle e n m, show crossV n m = e from rfl, hee]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (dotV_self_eq_norm_sq _ ▸ h1)))
  have hdecomp : ∀ p : V3, dotV n p = 0 → p = dotV p m • m + dotV p e • e := by
    intro p hpn
    have hcram := cramer_3d m e n p
    rw [hcr_me, hcr_en, hdn, one_smul, show crossV n m = e from rfl, hpn, zero_smul, add_zero,
      dotV_comm m p, dotV_comm e p] at hcram
    exact hcram
  -- Normalize `p1, p2` to `q1, q2`.
  have hp1_ne : p1 ≠ 0 := fun h => by rw [h, dotV_zero_right] at hp1u; exact lt_irrefl 0 hp1u
  have hp2_ne : p2 ≠ 0 := fun h => by rw [h, dotV_zero_right] at hp2u; exact lt_irrefl 0 hp2u
  set q1 := ‖p1‖⁻¹ • p1
  set q2 := ‖p2‖⁻¹ • p2
  have hq1_norm : ‖q1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp1_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp1_ne)]
  have hq2_norm : ‖q2‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp2_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp2_ne)]
  have hq1q1 : dotV q1 q1 = 1 := by rw [dotV_self_eq_norm_sq, hq1_norm]; norm_num
  have hq2q2 : dotV q2 q2 = 1 := by rw [dotV_self_eq_norm_sq, hq2_norm]; norm_num
  set x1 := dotV q1 m; set y1 := dotV q1 e
  set x2 := dotV q2 m; set y2 := dotV q2 e
  have hq1_eq : q1 = x1 • m + y1 • e := hdecomp q1 (by simp [q1, dotV_smul_right, hp1n])
  have hq2_eq : q2 = x2 • m + y2 • e := hdecomp q2 (by simp [q2, dotV_smul_right, hp2n])
  have hxy1 : x1 ^ 2 + y1 ^ 2 = 1 := by
    have h := hq1q1; rw [hq1_eq] at h
    simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      hmm, hee, hem, dotV_comm m e] at h; linarith
  have hxy2 : x2 ^ 2 + y2 ^ 2 = 1 := by
    have h := hq2q2; rw [hq2_eq] at h
    simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      hmm, hee, hem, dotV_comm m e] at h; linarith
  have hq1u : dotV q1 u = c * x1 := by
    rw [hq1_eq, hu_eq]
    simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      hmm, hmn, hem, hen]; ring
  have hq2u : dotV q2 u = c * x2 := by
    rw [hq2_eq, hu_eq]
    simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      hmm, hmn, hem, hen]; ring
  have hq1q2 : dotV q1 q2 = x1 * x2 + y1 * y2 := by
    rw [hq1_eq, hq2_eq]
    simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      hmm, hee, hem, dotV_comm m e]; ring
  have hx1_pos : 0 < x1 := by
    have h : 0 < dotV q1 u := by
      rw [dotV_comm]; simp only [q1, dotV_smul_right]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hp1_ne)) hp1u
    nlinarith [hq1u]
  have hx2_pos : 0 < x2 := by
    have h : 0 < dotV q2 u := by
      rw [dotV_comm]; simp only [q2, dotV_smul_right]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hp2_ne)) hp2u
    nlinarith [hq2u]
  have hdet_q : 0 < dotV (crossV u q1) q2 := by
    have hscale : dotV (crossV u q1) q2 = ‖p1‖⁻¹ * ‖p2‖⁻¹ * dotV (crossV u p1) p2 := by
      simp only [q1, q2, crossV, dotV, PiLp.smul_apply, smul_eq_mul,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hscale]
    exact mul_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hp1_ne))
      (inv_pos.mpr (norm_pos_iff.mpr hp2_ne))) hdet
  have hcross_det : x1 * y2 - y1 * x2 > 0 := by
    have hval : dotV (crossV u q1) q2 = s * (x1 * y2 - y1 * x2) := by
      rw [crossV_dot_cycle u q1 q2, hq1_eq, hq2_eq, crossV_lin_comb, hcr_me,
        dotV_smul_left]
      ring
    nlinarith
  -- Invoke scalar core for `r1, r2, g1, g2`.
  obtain ⟨hr1_pos, hr2_pos, hg1_lo, hg12, hg2_hi, hsing1, hsing2, hcos_diff, hr1_sq, hr2_sq⟩ :=
    spherical_angles_core hs0 hc0 hc_sq hxy1 hxy2 hx1_pos hx2_pos hcross_det
  obtain ⟨hdih_uq, hdih_q1, hdih_q2⟩ := dih_eval_in_frame u q1 q2 s c x1 y1 x2 y2
    (Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)) (Real.sqrt ((s * x2) ^ 2 + y2 ^ 2))
    (Real.arcsin (y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)))
    (Real.arcsin (y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)))
    hdu hq1q1 hq2q2 hq1u hq2u hq1q2 hc_sq hxy1 hxy2 hr1_pos hr2_pos hr1_sq hr2_sq
    hcross_det hg1_lo hg12 hg2_hi hsing1 hsing2 hcos_diff
  have hp1_eq : p1 = ‖p1‖ • q1 := by
    simp only [q1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp1_ne), one_smul]
  have hp2_eq : p2 = ‖p2‖ • q2 := by
    simp only [q2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp2_ne), one_smul]
  have hdih_u : dihV 0 u p1 p2 =
      Real.arcsin (y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)) -
      Real.arcsin (y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)) := by
    conv_lhs => rw [hp1_eq, hp2_eq]
    rw [dihV_zero_smul_right (norm_pos_iff.mpr hp1_ne) (norm_pos_iff.mpr hp2_ne) hdu, hdih_uq]
  have hdih_p1 : dihV 0 p1 p2 u =
      Real.pi / 2 + Real.arcsin (c * Real.sin (Real.arcsin (y1 / Real.sqrt ((s * x1) ^ 2 + y1 ^ 2)))) := by
    conv_lhs => rw [hp1_eq, hp2_eq]
    rw [dihV_zero_smul_axis (norm_pos_iff.mpr hp1_ne), show u = (1 : ℝ) • u by simp,
      dihV_zero_smul_right (norm_pos_iff.mpr hp2_ne) zero_lt_one hq1q1, hdih_q1]
  have hdih_p2 : dihV 0 p2 u p1 =
      Real.pi / 2 - Real.arcsin (c * Real.sin (Real.arcsin (y2 / Real.sqrt ((s * x2) ^ 2 + y2 ^ 2)))) := by
    conv_lhs => rw [hp1_eq, hp2_eq]
    rw [dihV_zero_smul_axis (norm_pos_iff.mpr hp2_ne), show u = (1 : ℝ) • u by simp,
      dihV_zero_smul_right zero_lt_one (norm_pos_iff.mpr hp1_ne) hq2q2, hdih_q2]
  refine ⟨by rw [hdih_u]; linarith, by rw [hdih_u]; linarith, ?_⟩
  rw [sol_affGt_zero_triple hdet, hdih_u, hdih_p1, hdih_p2]
  have h1 := arcsin_sub_mono_c hc0 hcc0 hcosθ1 hg1_lo hg2_hi hg12
  have h2 := arcsin_sub_le_symm hcosθ0 hcosθ1 hg1_lo hg2_hi hg12
  linarith

end Kepler.Text.CountSpheres
