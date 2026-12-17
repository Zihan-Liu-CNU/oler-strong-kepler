module

public import Kepler.Text.Packing.Ox3q1h.MergedIneqs

/-!
# Kepler.Text.Packing.Ox3q1h.RealModel

Completes `IXPOTPA_MERGED`, `TXQTPVC_MERGED`, `TEWNSCJ_MERGED`, real
cell-cluster model assembly (`cc_real_model_data`), `CELL_CLUSTER_ESTIMATE_PROPS`,
and the Flyspeck `OXLZLEZ` cell-cluster inequality capstone.
-/

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

private theorem p25_arctan_ge_taylor6 (t : ℝ) (ht : 0 ≤ t) :
    t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11 ≤ Real.arctan t := by
  have h3 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 3).div_const 3
  have h5 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 5 / 5) (u ^ 4) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 5).div_const 5
  have h7 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 7 / 7) (u ^ 6) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 7).div_const 7
  have h9 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 9 / 9) (u ^ 8) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 9).div_const 9
  have h11 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 11 / 11) (u ^ 10) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 11).div_const 11
  have hpoly : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7
      + v ^ 9 / 9 - v ^ 11 / 11) (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10) u := by
    intro u
    have s1 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3) (1 - u ^ 2) u :=
      (hasDerivAt_id u).sub (h3 u)
    have s2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5)
        (1 - u ^ 2 + u ^ 4) u := s1.add (h5 u)
    have s3 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7)
        (1 - u ^ 2 + u ^ 4 - u ^ 6) u := s2.sub (h7 u)
    have s4 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7
        + v ^ 9 / 9) (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8) u := s3.add (h9 u)
    exact s4.sub (h11 u)
  have hf' : deriv (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11))
      = fun u => u ^ 12 / (1 + u ^ 2) := by
    funext u
    have hd : HasDerivAt (fun v : ℝ => Real.arctan v
        - (v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7 + v ^ 9 / 9 - v ^ 11 / 11))
        (1 / (1 + u ^ 2) - (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8 - u ^ 10)) u :=
      HasDerivAt.sub (Real.hasDerivAt_arctan u) (hpoly u)
    rw [hd.deriv]
    field_simp
    ring
  have hdiff : ∀ x ∈ uIcc (0:ℝ) t, DifferentiableAt ℝ (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11)) x := by
    intro x _
    have hp : DifferentiableAt ℝ (fun u : ℝ =>
        u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11) x := by fun_prop
    exact DifferentiableAt.sub (Real.differentiableAt_arctan x) hp
  have hcont : Continuous (fun u : ℝ => u ^ 12 / (1 + u ^ 2)) := by
    have hnum : Continuous (fun u : ℝ => u ^ 12) := by fun_prop
    have hden : Continuous (fun u : ℝ => 1 + u ^ 2) := by fun_prop
    exact Continuous.div hnum hden (fun u => ne_of_gt (by positivity : (0:ℝ) < 1 + u ^ 2))
  have hftc := intervalIntegral.integral_deriv_eq_sub'
    (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11)) hf' hdiff
    hcont.continuousOn
  have hint : ∫ y in (0:ℝ)..t, y ^ 12 / (1 + y ^ 2)
      = Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11) := by
    have hzero : (fun u => Real.arctan u
        - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9 - u ^ 11 / 11)) (0:ℝ) = 0 := by
      simp [Real.arctan_zero]
    simpa [hzero] using hftc
  have hnonneg : (0:ℝ) ≤ ∫ y in (0:ℝ)..t, y ^ 12 / (1 + y ^ 2) :=
    intervalIntegral.integral_nonneg ht
      (fun y (hy : y ∈ Icc (0:ℝ) t) => div_nonneg (pow_nonneg hy.1 12) (by positivity))
  linarith

private theorem p25_arctan_le_taylor5 (t : ℝ) (ht : 0 ≤ t) :
    Real.arctan t ≤ t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 := by
  have h3 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 3).div_const 3
  have h5 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 5 / 5) (u ^ 4) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 5).div_const 5
  have h7 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 7 / 7) (u ^ 6) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 7).div_const 7
  have h9 : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v ^ 9 / 9) (u ^ 8) u := by
    intro u; simpa using ((hasDerivAt_id u).pow 9).div_const 9
  have hpoly : ∀ u : ℝ, HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7
      + v ^ 9 / 9) (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8) u := by
    intro u
    have s1 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3) (1 - u ^ 2) u :=
      (hasDerivAt_id u).sub (h3 u)
    have s2 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5)
        (1 - u ^ 2 + u ^ 4) u := s1.add (h5 u)
    have s3 : HasDerivAt (fun v : ℝ => v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7)
        (1 - u ^ 2 + u ^ 4 - u ^ 6) u := s2.sub (h7 u)
    exact s3.add (h9 u)
  have hf' : deriv (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9))
      = fun u => -(u ^ 10 / (1 + u ^ 2)) := by
    funext u
    have hd : HasDerivAt (fun v : ℝ => Real.arctan v
        - (v - v ^ 3 / 3 + v ^ 5 / 5 - v ^ 7 / 7 + v ^ 9 / 9))
        (1 / (1 + u ^ 2) - (1 - u ^ 2 + u ^ 4 - u ^ 6 + u ^ 8)) u :=
      HasDerivAt.sub (Real.hasDerivAt_arctan u) (hpoly u)
    rw [hd.deriv]
    field_simp
    ring
  have hdiff : ∀ x ∈ uIcc (0:ℝ) t, DifferentiableAt ℝ (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9)) x := by
    intro x _
    have hp : DifferentiableAt ℝ (fun u : ℝ =>
        u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9) x := by fun_prop
    exact DifferentiableAt.sub (Real.differentiableAt_arctan x) hp
  have hcont : Continuous (fun u : ℝ => -(u ^ 10 / (1 + u ^ 2))) := by
    have hnum : Continuous (fun u : ℝ => u ^ 10) := by fun_prop
    have hden : Continuous (fun u : ℝ => 1 + u ^ 2) := by fun_prop
    exact (Continuous.div hnum hden (fun u => ne_of_gt (by positivity : (0:ℝ) < 1 + u ^ 2))).neg
  have hftc := intervalIntegral.integral_deriv_eq_sub'
    (fun u => Real.arctan u
      - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9)) hf' hdiff hcont.continuousOn
  have hint : ∫ y in (0:ℝ)..t, -(y ^ 10 / (1 + y ^ 2))
      = Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9) := by
    have hzero : (fun u => Real.arctan u
        - (u - u ^ 3 / 3 + u ^ 5 / 5 - u ^ 7 / 7 + u ^ 9 / 9)) (0:ℝ) = 0 := by
      simp [Real.arctan_zero]
    simpa [hzero] using hftc
  have hpos : (0:ℝ) ≤ ∫ y in (0:ℝ)..t, y ^ 10 / (1 + y ^ 2) :=
    intervalIntegral.integral_nonneg ht
      (fun y (hy : y ∈ Icc (0:ℝ) t) => div_nonneg (pow_nonneg hy.1 10) (by positivity))
  have hneg : (∫ y in (0:ℝ)..t, -(y ^ 10 / (1 + y ^ 2))) ≤ 0 := by
    have hne : (∫ y in (0:ℝ)..t, -(y ^ 10 / (1 + y ^ 2)))
        = -(∫ y in (0:ℝ)..t, y ^ 10 / (1 + y ^ 2)) :=
      intervalIntegral.integral_neg (f := fun y : ℝ => y ^ 10 / (1 + y ^ 2))
    linarith [hne, hpos]
  linarith

private theorem p25_arctan_add_arctan_inv (x : ℝ) (hx : 0 < x) :
    Real.arctan x + Real.arctan (x⁻¹) = Real.pi / 2 := by
  have hpos1 : (0:ℝ) < Real.arctan x := by
    have h := Real.arctan_lt_arctan_iff.2 hx
    rwa [Real.arctan_zero] at h
  have hpos2 : (0:ℝ) < Real.arctan (x⁻¹) := by
    have h := Real.arctan_lt_arctan_iff.2 (inv_pos.2 hx)
    rwa [Real.arctan_zero] at h
  have hcos : Real.cos (Real.arctan x + Real.arctan (x⁻¹)) = 0 := by
    rw [Real.cos_add]
    have e1 : Real.sin (Real.arctan x) * Real.sin (Real.arctan (x⁻¹))
        = Real.cos (Real.arctan x) * Real.cos (Real.arctan (x⁻¹)) := by
      rw [Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan]
      field_simp
    linarith
  have hrange1 : Real.arctan x + Real.arctan (x⁻¹) ∈ Icc (0:ℝ) Real.pi :=
    ⟨le_of_lt (by linarith),
      by linarith [Real.arctan_lt_pi_div_two x, Real.arctan_lt_pi_div_two (x⁻¹),
        Real.pi_pos]⟩
  have hrange2 : (Real.pi / 2 : ℝ) ∈ Icc (0:ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heq := Real.strictAntiOn_cos.injOn hrange1 hrange2
    (by rw [Real.cos_pi_div_two]; exact hcos)
  linarith

theorem c2089 : Real.arctan (Real.sqrt 3.07) < Real.pi - 2.089 := by
  have hcomp := p25_arctan_add_arctan_inv (Real.sqrt 3.07) (by positivity)
  have hz2 : (Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹ = 100 / 307 := by
    have hsq : Real.sqrt 3.07 * Real.sqrt 3.07 = 3.07 := Real.mul_self_sqrt (by norm_num)
    calc (Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹
        = (Real.sqrt 3.07 * Real.sqrt 3.07)⁻¹ := by field_simp
      _ = 100 / 307 := by rw [hsq]; norm_num
  have hfact : (Real.sqrt 3.07)⁻¹ - ((Real.sqrt 3.07)⁻¹) ^ 3 / 3
      + ((Real.sqrt 3.07)⁻¹) ^ 5 / 5 - ((Real.sqrt 3.07)⁻¹) ^ 7 / 7
      + ((Real.sqrt 3.07)⁻¹) ^ 9 / 9 - ((Real.sqrt 3.07)⁻¹) ^ 11 / 11
      = (Real.sqrt 3.07)⁻¹ * (1 - ((Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹) / 3
        + ((Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹) ^ 2 / 5
        - ((Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹) ^ 3 / 7
        + ((Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹) ^ 4 / 9
        - ((Real.sqrt 3.07)⁻¹ * (Real.sqrt 3.07)⁻¹) ^ 5 / 11) := by
    ring
  have hlow := p25_arctan_ge_taylor6 ((Real.sqrt 3.07)⁻¹)
    (inv_nonneg.2 (Real.sqrt_nonneg 3.07))
  rw [hfact, hz2] at hlow
  have hFpos : (0:ℝ) < 1 - (100:ℝ)/307/3 + ((100:ℝ)/307) ^ 2 / 5 - ((100:ℝ)/307) ^ 3 / 7
      + ((100:ℝ)/307) ^ 4 / 9 - ((100:ℝ)/307) ^ 5 / 11 := by norm_num
  have hzge : (190 / 333 : ℝ) ≤ (Real.sqrt 3.07)⁻¹ := by
    have h1 : Real.sqrt 3.07 ≤ 333 / 190 := by
      calc Real.sqrt 3.07 ≤ Real.sqrt ((333 / 190 : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by norm_num : (3.07:ℝ) ≤ (333 / 190) ^ 2)
        _ = 333 / 190 := Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 333 / 190)
    calc (190:ℝ) / 333 = (333 / 190)⁻¹ := by field_simp
      _ ≤ (Real.sqrt 3.07)⁻¹ :=
            (inv_le_inv₀ (by norm_num : (0:ℝ) < 333 / 190) (by positivity)).2 h1
  have hL0 : (190:ℝ) * 9086 / (333 * 10000) ≤ Real.arctan ((Real.sqrt 3.07)⁻¹) := by
    calc (190:ℝ) * 9086 / (333 * 10000)
        = (190 / 333) * (9086 / 10000) := by norm_num
      _ ≤ (190 / 333) * (1 - (100:ℝ)/307/3 + ((100:ℝ)/307) ^ 2 / 5 - ((100:ℝ)/307) ^ 3 / 7
            + ((100:ℝ)/307) ^ 4 / 9 - ((100:ℝ)/307) ^ 5 / 11) :=
            mul_le_mul_of_nonneg_left (by norm_num) (by norm_num)
      _ ≤ (Real.sqrt 3.07)⁻¹ * (1 - (100:ℝ)/307/3 + ((100:ℝ)/307) ^ 2 / 5
            - ((100:ℝ)/307) ^ 3 / 7 + ((100:ℝ)/307) ^ 4 / 9 - ((100:ℝ)/307) ^ 5 / 11) :=
            mul_le_mul_of_nonneg_right hzge hFpos.le
      _ ≤ Real.arctan ((Real.sqrt 3.07)⁻¹) := hlow
  have h1 : Real.arctan (Real.sqrt 3.07) = Real.pi / 2 - Real.arctan ((Real.sqrt 3.07)⁻¹) := by
    linarith
  rw [h1]
  linarith [hL0, Real.pi_gt_d6]

theorem c1946 : Real.pi - 1.946 < Real.arctan (Real.sqrt 6.45) := by
  have hcomp := p25_arctan_add_arctan_inv (Real.sqrt 6.45) (by positivity)
  have hz2 : (Real.sqrt 6.45)⁻¹ * (Real.sqrt 6.45)⁻¹ = 20 / 129 := by
    have hsq : Real.sqrt 6.45 * Real.sqrt 6.45 = 6.45 := Real.mul_self_sqrt (by norm_num)
    calc (Real.sqrt 6.45)⁻¹ * (Real.sqrt 6.45)⁻¹
        = (Real.sqrt 6.45 * Real.sqrt 6.45)⁻¹ := by field_simp
      _ = 20 / 129 := by rw [hsq]; norm_num
  have hfact : (Real.sqrt 6.45)⁻¹ - ((Real.sqrt 6.45)⁻¹) ^ 3 / 3
      + ((Real.sqrt 6.45)⁻¹) ^ 5 / 5 - ((Real.sqrt 6.45)⁻¹) ^ 7 / 7
      + ((Real.sqrt 6.45)⁻¹) ^ 9 / 9
      = (Real.sqrt 6.45)⁻¹ * (1 - ((Real.sqrt 6.45)⁻¹ * (Real.sqrt 6.45)⁻¹) / 3
        + ((Real.sqrt 6.45)⁻¹ * (Real.sqrt 6.45)⁻¹) ^ 2 / 5
        - ((Real.sqrt 6.45)⁻¹ * (Real.sqrt 6.45)⁻¹) ^ 3 / 7
        + ((Real.sqrt 6.45)⁻¹ * (Real.sqrt 6.45)⁻¹) ^ 4 / 9) := by
    ring
  have hupp := p25_arctan_le_taylor5 ((Real.sqrt 6.45)⁻¹)
    (inv_nonneg.2 (Real.sqrt_nonneg 6.45))
  rw [hfact, hz2] at hupp
  have hzle : (Real.sqrt 6.45)⁻¹ ≤ 1969 / 5000 := by
    have h1 : (5000:ℝ) / 1969 ≤ Real.sqrt 6.45 := Real.le_sqrt_of_sq_le (by norm_num)
    calc (Real.sqrt 6.45)⁻¹ ≤ (5000 / 1969)⁻¹ :=
          (inv_le_inv₀ (by positivity) (by norm_num : (0:ℝ) < 5000 / 1969)).2 h1
      _ = 1969 / 5000 := by field_simp
  have hgle : 1 - (20:ℝ)/129/3 + ((20:ℝ)/129) ^ 2 / 5 - ((20:ℝ)/129) ^ 3 / 7
      + ((20:ℝ)/129) ^ 4 / 9 ≤ 95266 / 100000 := by norm_num
  have hL0 : Real.arctan ((Real.sqrt 6.45)⁻¹)
      ≤ (1969:ℝ) * 95266 / (5000 * 100000) := by
    calc Real.arctan ((Real.sqrt 6.45)⁻¹)
        ≤ (Real.sqrt 6.45)⁻¹ * (1 - (20:ℝ)/129/3 + ((20:ℝ)/129) ^ 2 / 5
            - ((20:ℝ)/129) ^ 3 / 7 + ((20:ℝ)/129) ^ 4 / 9) := hupp
      _ ≤ (1969 / 5000) * (1 - (20:ℝ)/129/3 + ((20:ℝ)/129) ^ 2 / 5
            - ((20:ℝ)/129) ^ 3 / 7 + ((20:ℝ)/129) ^ 4 / 9) :=
            mul_le_mul_of_nonneg_right hzle (by positivity)
      _ ≤ (1969 / 5000) * (95266 / 100000) := mul_le_mul_of_nonneg_left hgle (by norm_num)
      _ = (1969:ℝ) * 95266 / (5000 * 100000) := by norm_num
  have h1 : Real.arctan (Real.sqrt 6.45) = Real.pi / 2 - Real.arctan ((Real.sqrt 6.45)⁻¹) := by
    linarith
  rw [h1]
  linarith [hL0, Real.pi_lt_d4]

private theorem p25_gamma23Full8X_yOfX_eq (y1 y2 y3 y4 y5 y6 : ℝ)
    (hy1 : criticalEdgeY y1) (hb2 : 2 ≤ y2) (hb2' : y2 ≤ 2 * hminus)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus)
    (hb6 : 2 ≤ y6) (hb6' : y6 ≤ 2 * hminus) :
    yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6
      = gamma3f y1 y2 y6 (Real.sqrt 2) lmfun
        + gamma3f y1 y3 y5 (Real.sqrt 2) lmfun
        + (dihY y1 y2 y3 y4 y5 y6
            - (dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
              + dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2)))
          * 0.008 := by
  have hsq2 : (Real.sqrt 2 * Real.sqrt 2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have he0 : dihY y1 y2 y3 y4 y5 y6
      = dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) := rfl
  have hd1 : dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
      = dihXf (y1 * y1) (y2 * y2) 2 2 2 (y6 * y6) := by
    show dihXf (y1 * y1) (y2 * y2) (Real.sqrt 2 * Real.sqrt 2)
      (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y6 * y6) = _
    rw [hsq2]
  have hd2 : dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2)
      = dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2 := by
    show dihXf (y1 * y1) (Real.sqrt 2 * Real.sqrt 2) (y3 * y3)
      (Real.sqrt 2 * Real.sqrt 2) (y5 * y5) (Real.sqrt 2 * Real.sqrt 2) = _
    rw [hsq2]
  rw [show yOfX (gamma23Full8X (h0cut y1)) y1 y2 y3 y4 y5 y6
      = gamma23Full8X (h0cut y1) (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
          (y5 * y5) (y6 * y6) from rfl,
    show gamma23Full8X (h0cut y1) (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
          (y5 * y5) (y6 * y6)
      = gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y2 * y2) (y6 * y6)
        + gamma3X (h0cut y1) 0 0 0 (y1 * y1) (y3 * y3) (y5 * y5)
        + (dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
            - (dihXf (y1 * y1) (y2 * y2) 2 2 2 (y6 * y6)
              + dihXf (y1 * y1) 2 (y3 * y3) 2 (y5 * y5) 2)) * 0.008 from rfl,
    mi_gamma3_x_gamma3f 0 0 0 y1 y2 y6 hy1.1 hb2 hb2' hb6 hb6',
    mi_gamma3_x_gamma3f 0 0 0 y1 y3 y5 hy1.1 hb3 hb3' hb5 hb5',
    ← he0, hd1, hd2]

/-- HOL `IXPOTPA`: merged 4-cell dihedral and `gamma4f` inequality on critical-edge clusters. -/
theorem IXPOTPA_MERGED (y1 y2 y3 y4 y5 y6 : ℝ) (hnl : pack_nonlinear_non_ox3q1h)
    (hcey : criticalEdgeY y1) (hb2 : 2 ≤ y2) (hb2' : y2 ≤ 2 * hminus)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb4 : Real.sqrt 8 ≤ y4) (hb4' : y4 ≤ y5 + y6)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) (hb6 : 2 ≤ y6) (hb6' : y6 ≤ 2 * hminus)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hdi1 : dihY y1 y2 y3 y4 y5 y6 ≤ 2.089)
    (hdi2 : 1.946 ≤ dihY y1 y2 y3 y4 y5 y6)
    (he1 : eta_y y1 y2 y6 ^ 2 ≤ 1.34 ^ 2) (he2 : eta_y y1 y3 y5 ^ 2 ≤ 1.34 ^ 2) :
    3 * 0.0057 ≤ gamma3f y1 y2 y6 (Real.sqrt 2) lmfun +
      gamma3f y1 y3 y5 (Real.sqrt 2) lmfun +
      (dihY y1 y2 y3 y4 y5 y6 -
          (dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 +
            dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2))) * 0.008 := by

  obtain ⟨hy1lo, hy1hi⟩ := id hcey
  have hy4ub : y4 ≤ 4 * hminus := by linarith
  have hy1pos : (0 : ℝ) < y1 := by
    have h12 := mi_hminus_prop.1
    linarith
  have hpi2 : Real.pi / 2 < dihY y1 y2 y3 y4 y5 y6 := by
    have hpi : Real.pi < (3.892 : ℝ) := by linarith [Real.pi_lt_d4]
    linarith
  have hd4neg : delta4Y y1 y2 y3 y4 y5 y6 < 0 :=
    mi_dih_gt_pi2 (x1 := y1 * y1) (by positivity)
      (show 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
        (y6 * y6) from hd)
      (show Real.pi / 2 < dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4)
        (y5 * y5) (y6 * y6) from hpi2)

  have hsq3 : Real.sqrt 3.07 ^ 2 = (3.07 : ℝ) := by
    rw [pow_two]; exact Real.mul_self_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6.45 ^ 2 = (6.45 : ℝ) := by
    rw [pow_two]; exact Real.mul_self_sqrt (by norm_num)
  have h307 : (3.07 : ℝ) * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6
      < 4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6 := by
    have hdihlt : dihY y1 y2 y3 y4 y5 y6
        < Real.pi - Real.arctan (Real.sqrt 3.07) := by
      linarith [hdi1, c2089]
    have hif := (mi_lindihpi_lt_y (a := Real.sqrt 3.07) hy1pos (by positivity) hd
      hd4neg).mp hdihlt
    rwa [hsq3] at hif
  have h645 : 4 * yOfX x1DeltaX y1 y2 y3 y4 y5 y6
      < (6.45 : ℝ) * yOfX delta4SquaredX y1 y2 y3 y4 y5 y6 := by
    have hdihgt : Real.pi - Real.arctan (Real.sqrt 6.45)
        < dihY y1 y2 y3 y4 y5 y6 := by
      linarith [hdi2, c1946]
    have hif := (mi_lindihpi_gt_y (a := Real.sqrt 6.45) hy1pos (by positivity) hd
      hd4neg).mp hdihgt
    rwa [hsq6] at hif

  have hbank := proj_bank_IXPOTPA hnl y1 y2 y3 y4 y5 y6 hcey.1 hcey.2 hb2 hb2' hb3
    hb3' hb4 hy4ub hb5 hb5' hb6 hb6'
  rcases hbank with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact absurd h1 (by linarith)
  · linarith
  · exact absurd h3 (by linarith)
  · linarith
  · exact absurd h5 (by linarith)
  · exact absurd h6 (by linarith)
  · have hbr := p25_gamma23Full8X_yOfX_eq y1 y2 y3 y4 y5 y6 hcey hb2 hb2' hb3 hb3'
      hb5 hb5' hb6 hb6'
    rw [hbr] at h7
    linarith

/-- HOL `TXQTPVC`: merged nonlinear bound for 4-cells with `rad2Y ≥ 2` and `y4 ≥ √8`. -/
theorem TXQTPVC_MERGED (y1 y2 y3 y4 y5 y6 : ℝ) (hnl : pack_nonlinear_non_ox3q1h)
    (hcey : criticalEdgeY y1) (hb2 : 2 ≤ y2) (hb2' : y2 ≤ 2 * hminus)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ y5 + y6)
    (hrad : 2 ≤ rad2YP25 y1 y2 y3 y4 y5 y6)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) (hb6 : 2 ≤ y6) (hb6' : y6 ≤ 2 * hminus)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hdi1 : dihY y1 y2 y3 y4 y5 y6 ≤ 2.089)
    (hdi2 : 1.946 ≤ dihY y1 y2 y3 y4 y5 y6)
    (he1 : eta_y y1 y2 y6 ^ 2 ≤ 1.34 ^ 2) (he2 : eta_y y1 y3 y5 ^ 2 ≤ 1.34 ^ 2) :
    3 * 0.0057 ≤ gamma3f y1 y2 y6 (Real.sqrt 2) lmfun +
      gamma3f y1 y3 y5 (Real.sqrt 2) lmfun +
      (dihY y1 y2 y3 y4 y5 y6 -
          (dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 +
            dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2))) * 0.008 := by
  rcases lt_trichotomy (Real.sqrt 8) y4 with hsup | heq | hsub
  ·
    exact IXPOTPA_MERGED y1 y2 y3 y4 y5 y6 hnl hcey hb2 hb2' hb3 hb3'
      (le_of_lt hsup) hb4' hb5 hb5' hb6 hb6' hd hdi1 hdi2 he1 he2
  ·
    exact IXPOTPA_MERGED y1 y2 y3 y4 y5 y6 hnl hcey hb2 hb2' hb3 hb3'
      (le_of_eq heq) hb4' hb5 hb5' hb6 hb6' hd hdi1 hdi2 he1 he2
  ·

    have hy4ub : y4 ≤ Real.sqrt 8 := le_of_lt hsub
    have hbank := proj_bank_TXQTPVC hnl y1 y2 y3 y4 y5 y6 hcey.1 hcey.2 hb2 hb2'
      hb3 hb3' hb4 (le_of_lt hsub) hb5 hb5' hb6 hb6'
    have hbr := p25_gamma23Full8X_yOfX_eq y1 y2 y3 y4 y5 y6 hcey hb2 hb2' hb3 hb3'
      hb5 hb5' hb6 hb6'
    have hrad2 : rad2YP25 y1 y2 y3 y4 y5 y6 = yOfX rad2X y1 y2 y3 y4 y5 y6 := rfl
    rcases hbank with h1 | h2 | h3 | h4 | h5 | h6
    · rw [hbr] at h1
      linarith
    · have hrad' : (2 : ℝ) ≤ yOfX rad2X y1 y2 y3 y4 y5 y6 := by
        rw [← hrad2]; exact hrad
      linarith
    · linarith
    · linarith
    · exact absurd h5 (by linarith)
    · exact absurd h6 (by linarith)

/-- HOL `TEWNSCJ`: merged nonlinear bound for 4-cells with `rad2Y ≥ 2` and `y4 ≤ √8`. -/
theorem TEWNSCJ_MERGED (y1 y2 y3 y4 y5 y6 : ℝ) (hnl : pack_nonlinear_non_ox3q1h)
    (hcey : criticalEdgeY y1) (hb2 : 2 ≤ y2) (hb2' : y2 ≤ 2 * hminus)
    (hb3 : 2 ≤ y3) (hb3' : y3 ≤ 2 * hminus)
    (hb4 : 2 ≤ y4) (hb4' : y4 ≤ Real.sqrt 8)
    (hrad : 2 ≤ rad2YP25 y1 y2 y3 y4 y5 y6)
    (hb5 : 2 ≤ y5) (hb5' : y5 ≤ 2 * hminus) (hb6 : 2 ≤ y6) (hb6' : y6 ≤ 2 * hminus)
    (he1 : eta_y y1 y2 y6 ^ 2 ≤ 1.34 ^ 2) (he2 : eta_y y1 y3 y5 ^ 2 ≤ 1.34 ^ 2) :
    a_spine5 + b_spine5 * dihY y1 y2 y3 y4 y5 y6 ≤
      gamma3f y1 y2 y6 (Real.sqrt 2) lmfun +
        gamma3f y1 y3 y5 (Real.sqrt 2) lmfun +
        (dihY y1 y2 y3 y4 y5 y6 -
            (dihY y1 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 +
              dihY y1 (Real.sqrt 2) y3 (Real.sqrt 2) y5 (Real.sqrt 2))) * 0.008 := by

  have hbank := proj_bank_TEWNSCJ hnl y1 y2 y3 y4 y5 y6 hcey.1 hcey.2 hb2 hb2'
    hb3 hb3' hb4 hb4' hb5 hb5' hb6 hb6'
  have hrad2 : rad2YP25 y1 y2 y3 y4 y5 y6 = yOfX rad2X y1 y2 y3 y4 y5 y6 := rfl
  rcases hbank with h1 | h2 | h3 | h4
  · have hbr := p25_gamma23Full8X_yOfX_eq y1 y2 y3 y4 y5 y6 hcey hb2 hb2' hb3 hb3'
      hb5 hb5' hb6 hb6'
    rw [hbr] at h1
    rw [show a_spine5 = aSpine5 from rfl, show b_spine5 = bSpine5 from rfl]
    linarith
  ·
    have hrad' : (2 : ℝ) ≤ yOfX rad2X y1 y2 y3 y4 y5 y6 := by
      rw [← hrad2]; exact hrad
    linarith
  · linarith
  · linarith

private theorem p25w3_cexp_sin_im (r : ℝ) :
    (Complex.exp ((r : ℂ) * Complex.I)).im = Real.sin r :=
  Complex.exp_ofReal_mul_I_im r

private theorem p25w3_exists_combo_of_mem_affineSpan3 {a b c z : V3}
    (hz : z ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3)) :
    ∃ d1 d2 : ℝ, z = a + d1 • (b - a) + d2 • (c - a) := by
  have h1 : z -ᵥ a ∈ vectorSpan ℝ ({a, b, c} : Set V3) :=
    vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan (SetLike.mem_coe.mp hz)
      (mem_affineSpan ℝ (by simp))
  rw [vectorSpan_eq_span_vsub_set_right ℝ
    (by simp : a ∈ ({a, b, c} : Set V3))] at h1
  have hle : Submodule.span ℝ ((· -ᵥ a) '' ({a, b, c} : Set V3)) ≤
      Submodule.span ℝ ({b - a, c - a} : Set V3) := by
    refine Submodule.span_le.mpr ?_
    rintro p ⟨z', hz'set, hp⟩
    dsimp only at hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'set
    rcases hz'set with hz' | hz' | hz'
    · rw [← hp, hz', vsub_self]
      exact Submodule.zero_mem _
    · rw [← hp, hz', vsub_eq_sub]
      exact Submodule.subset_span (by simp)
    · rw [← hp, hz', vsub_eq_sub]
      exact Submodule.subset_span (by simp)
  obtain ⟨d1, d2, hd⟩ := Submodule.mem_span_pair.mp (hle h1)
  have hd' : d1 • (b - a) + d2 • (c - a) = z - a := by
    rw [hd, vsub_eq_sub]
  refine ⟨d1, d2, ?_⟩
  calc z = a + (z - a) := by abel
    _ = a + (d1 • (b - a) + d2 • (c - a)) := by rw [hd']
    _ = a + d1 • (b - a) + d2 • (c - a) := by abel

private theorem p25w3_complex_mul_of_span_two {P Q zv zw : ℂ}
    {β1 β2 α1 α2 γ1 γ2 : ℝ}
    (hzu : ((β1 : ℝ) : ℂ) * P + ((β2 : ℝ) : ℂ) * Q = 0)
    (hzv : zv = ((α1 : ℝ) : ℂ) * P + ((α2 : ℝ) : ℂ) * Q)
    (hzw : zw = ((γ1 : ℝ) : ℂ) * P + ((γ2 : ℝ) : ℂ) * Q)
    (hβ : β1 ≠ 0 ∨ β2 ≠ 0) (hzw0 : zw ≠ 0) :
    ∃ μ : ℝ, zv = ((μ : ℝ) : ℂ) * zw := by
  by_cases hβ1 : β1 = 0
  · have hβ2 : β2 ≠ 0 := by
      rcases hβ with h | h
      · exact absurd hβ1 h
      · exact h
    have hβ2' : ((β2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβ2
    have h1 : ((β2 : ℝ) : ℂ) * Q = 0 := by
      have h1' := hzu
      rw [hβ1, Complex.ofReal_zero, zero_mul, zero_add] at h1'
      exact h1'
    have hQ : Q = 0 := by
      have h2 : Q = (((β2 : ℝ) : ℂ)⁻¹ * ((β2 : ℝ) : ℂ)) * Q := by
        rw [inv_mul_cancel₀ hβ2', one_mul]
      calc Q = (((β2 : ℝ) : ℂ)⁻¹ * ((β2 : ℝ) : ℂ)) * Q := h2
        _ = ((β2 : ℝ) : ℂ)⁻¹ * (((β2 : ℝ) : ℂ) * Q) := by ring
        _ = ((β2 : ℝ) : ℂ)⁻¹ * 0 := by rw [h1]
        _ = 0 := by rw [mul_zero]
    have hγ1 : γ1 ≠ 0 := by
      intro h0
      rw [hzw, h0, hQ] at hzw0
      simp at hzw0
    have hd1 : ((α1 / γ1 : ℝ) : ℂ) * ((γ1 : ℝ) : ℂ) = ((α1 : ℝ) : ℂ) := by
      exact_mod_cast div_mul_cancel₀ α1 hγ1
    refine ⟨α1 / γ1, ?_⟩
    rw [hzv, hzw, hQ, mul_add, ← mul_assoc, hd1]
    simp [mul_zero]
  · have hβ1' : ((β1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hβ1
    have hP : P = ((-(β2 / β1) : ℝ) : ℂ) * Q := by
      have h1 : ((β1 : ℝ) : ℂ) * P = -((β2 : ℝ) : ℂ) * Q := by
        linear_combination hzu
      have h2 : P = (((β1 : ℝ) : ℂ)⁻¹ * ((β1 : ℝ) : ℂ)) * P := by
        rw [inv_mul_cancel₀ hβ1', one_mul]
      calc P = (((β1 : ℝ) : ℂ)⁻¹ * ((β1 : ℝ) : ℂ)) * P := h2
        _ = ((β1 : ℝ) : ℂ)⁻¹ * (((β1 : ℝ) : ℂ) * P) := by ring
        _ = ((β1 : ℝ) : ℂ)⁻¹ * (-((β2 : ℝ) : ℂ) * Q) := by rw [h1]
        _ = ((-(β2 / β1) : ℝ) : ℂ) * Q := by
            push_cast
            field_simp [hβ1']
    have hzvQ : zv = ((α2 - α1 * β2 / β1 : ℝ) : ℂ) * Q := by
      rw [hzv, hP]; push_cast; ring
    have hzwQ : zw = ((γ2 - γ1 * β2 / β1 : ℝ) : ℂ) * Q := by
      rw [hzw, hP]; push_cast; ring
    have hκ : γ2 - γ1 * β2 / β1 ≠ 0 := by
      intro h0
      rw [hzwQ, h0] at hzw0
      simp at hzw0
    have hd2 : (((α2 - α1 * β2 / β1 : ℝ) / (γ2 - γ1 * β2 / β1 : ℝ) : ℝ) : ℂ)
        * ((γ2 - γ1 * β2 / β1 : ℝ) : ℂ) = ((α2 - α1 * β2 / β1 : ℝ) : ℂ) := by
      exact_mod_cast div_mul_cancel₀ _ hκ
    refine ⟨(α2 - α1 * β2 / β1) / (γ2 - γ1 * β2 / β1), ?_⟩
    rw [hzvQ, hzwQ, ← mul_assoc, hd2]

private theorem p25w3_azim_eq_0_or_pi_of_coplanar {x u v w : V3}
    (hncv : ¬ Collinear3 x u v) (hncw : ¬ Collinear3 x u w)
    (hcop : Coplanar ({x, u, v, w} : Set V3)) :
    azim x u w v = 0 ∨ azim x u w v = Real.pi := by
  have hux : u ≠ x := fun he => hncw (collinear3_of_eq he)
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (u - x) (sub_ne_zero.mpr hux)
  have hax : (u - x : V3) = dist u x • f3 := by rw [dist_eq_norm]; exact halign
  have hzwne : zOf f1 f2 (w - x) ≠ 0 := (zOf_ne_zero_iff hon hax hux w).mpr hncw
  obtain ⟨ψ, rb, ra, hrb, hra, hzwrep, hzvrep⟩ := azim_frame_spec hncw hncv hon hax hux

  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, zOf f1 f2 (v - x) = ((μ : ℝ) : ℂ) * zOf f1 f2 (w - x) := by
    obtain ⟨a, b, c, hsub⟩ := hcop
    have hxS : x ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
    have huS : u ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
    have hvS : v ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
    have hwS : w ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := hsub (by simp)
    obtain ⟨ξ1, ξ2, hξ⟩ := p25w3_exists_combo_of_mem_affineSpan3 hxS
    obtain ⟨β1, β2, hβ⟩ := p25w3_exists_combo_of_mem_affineSpan3 huS
    obtain ⟨α1, α2, hα⟩ := p25w3_exists_combo_of_mem_affineSpan3 hvS
    obtain ⟨γ1, γ2, hγ⟩ := p25w3_exists_combo_of_mem_affineSpan3 hwS
    have hvx : v - x = (α1 - ξ1) • (b - a) + (α2 - ξ2) • (c - a) := by
      rw [hα, hξ]; module
    have hwx : w - x = (γ1 - ξ1) • (b - a) + (γ2 - ξ2) • (c - a) := by
      rw [hγ, hξ]; module
    have huxc : u - x = (β1 - ξ1) • (b - a) + (β2 - ξ2) • (c - a) := by
      rw [hβ, hξ]; module
    have hzlin : ∀ p q : V3, ∀ d1 d2 : ℝ, p - q = d1 • (b - a) + d2 • (c - a) →
        zOf f1 f2 (p - q) = ((d1 : ℝ) : ℂ) * zOf f1 f2 (b - a)
          + ((d2 : ℝ) : ℂ) * zOf f1 f2 (c - a) := by
      intro p q d1 d2 hd
      rw [hd, zOf_add, zOf_smul, zOf_smul]
    have hzc := hzlin v x (α1 - ξ1) (α2 - ξ2) hvx
    have hzd := hzlin w x (γ1 - ξ1) (γ2 - ξ2) hwx
    have hzu0 := hzlin u x (β1 - ξ1) (β2 - ξ2) huxc
    have hf3z : zOf f1 f2 f3 = 0 := by
      obtain ⟨-, -, -, -, h13, h23, -⟩ := hon
      unfold zOf
      rw [dotProduct_comm f3 f1, dotProduct_comm f3 f2, h13, h23]
      norm_num
    rw [hax, zOf_smul, hf3z, mul_zero] at hzu0
    have hne2 : β1 - ξ1 ≠ 0 ∨ β2 - ξ2 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hux
      have hzero : u - x = 0 := by
        rw [huxc, hcon.1, hcon.2]
        module
      exact sub_eq_zero.mp hzero
    exact p25w3_complex_mul_of_span_two hzu0.symm hzc hzd hne2 hzwne

  have hkey : ((ra : ℝ) : ℂ) * Complex.exp (((azim x u w v : ℝ) : ℂ) * Complex.I)
      = ((μ * rb : ℝ) : ℂ) := by
    have h1 : ((ra : ℝ) : ℂ)
          * Complex.exp ((((ψ + azim x u w v : ℝ) : ℂ)) * Complex.I)
        = ((μ : ℝ) : ℂ) * (((rb : ℝ) : ℂ) * Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)) := by
      rw [← hzvrep, ← hzwrep]
      exact hμ
    have hexp : Complex.exp ((((ψ + azim x u w v : ℝ) : ℂ)) * Complex.I)
        = Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)
          * Complex.exp (((azim x u w v : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp] at h1
    have h2 : ((ra : ℝ) : ℂ) * Complex.exp (((azim x u w v : ℝ) : ℂ) * Complex.I)
          * Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)
        = ((μ * rb : ℝ) : ℂ) * Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) := by
      push_cast
      linear_combination h1
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h2
  have hsin : Real.sin (azim x u w v) = 0 := by
    have h := congrArg Complex.im hkey
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, p25w3_cexp_sin_im,
      mul_zero, add_zero, zero_mul] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (by exact_mod_cast (ne_of_gt hra))
    · exact h'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hn0 : (0:ℤ) ≤ n := by
    by_contra hcon
    push_neg at hcon
    have hnle : ((n:ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega)
    have hθn : azim x u w v < 0 := by rw [← hn]; nlinarith [hnle, hpi]
    exact absurd (azim_nonneg x u w v) (not_le.mpr hθn)
  have hn2 : n < 2 := by
    by_contra hcon
    push_neg at hcon
    have hnge : (2:ℝ) ≤ ((n:ℤ) : ℝ) := by exact_mod_cast (by omega)
    have hθbig : 2 * Real.pi ≤ azim x u w v := by rw [← hn]; nlinarith [hnge, hpi]
    exact absurd hθbig (not_le.mpr (azim_lt_two_pi x u w v))
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact Or.inl (by rw [← hn]; push_cast; norm_num)
  · exact Or.inr (by rw [← hn]; push_cast; norm_num)

theorem CC_3_AZIM_LT_PI_COPLANAR (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V)
    (h1 : u1 ∈ V) (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hno4 : ¬ cc_4 V u0 u1 f i)
    (hr : leaf_rank V [u0, u1] w0 n f)
    (hapi : azim u0 u1 (f i) (f (i + 1)) < Real.pi) :
    ¬ Coplanar ({u0, u1, f i, f (i + 1)} : Set V3) := by
  have _ := hnl
  have _ := hsize
  have _ := h0
  have _ := h1
  have _ := hper
  have _ := hcey
  have _ := hno4
  intro hcop
  have hnc1 : ¬ Collinear3 u0 u1 (f i) := by
    simpa [elV] using LEAF_RANK_COLLINEAR V [u0, u1] w0 n f i hp hs hr
  have hnc2 : ¬ Collinear3 u0 u1 (f (i + 1)) := by
    simpa [elV] using LEAF_RANK_COLLINEAR V [u0, u1] w0 n f (i + 1) hp hs hr
  have hset : ({u0, u1, f i, f (i + 1)} : Set V3) =
      ({u0, u1, f (i + 1), f i} : Set V3) := by
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset] at hcop
  rcases p25w3_azim_eq_0_or_pi_of_coplanar hnc2 hnc1 hcop with h | h
  · have hz := LEAF_RANK_AZIM_NZ V [u0, u1] w0 n f i hs hp hr hn hnc
    exact hz (by simpa [elV] using h)
  · linarith

theorem real_model_txq (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i ∧
        hl [u0, u1, f i] < 1.34 ∧ hl [u0, u1, f (i + 1)] < 1.34 ∧
        1.946 ≤ azim_mcell V f u0 u1 i ∧ azim_mcell V f u0 u1 i ≤ 2.089 →
      3.0 * 0.0057 ≤ gg_mcell V f u0 u1 i := by
  intro i h
  obtain ⟨hno4, hltA, hltB, hge, hle⟩ := h
  have hc23 := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper
    hnc hcey hr i hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, hd01, hd02,
    hd03, hd12, hd13, -, -, -, -, -, -, -, -, -, hazm, -⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4

  have hjA := JSP_BOUNDS u0 u1 (f i) hnl hcolA (le_of_lt hltA) hcey.1 hd02 hd12
  have hjB := JSP_BOUNDS u0 u1 (f (i + 1)) hnl hcolB (le_of_lt hltB) hcey.1 hd03 hd13
  obtain ⟨hj02, hj12⟩ := hjA
  obtain ⟨hj03, hj13⟩ := hjB

  have hpi : azim u0 u1 (f i) (f (i + 1)) < Real.pi := by
    rw [← hazm]
    linarith [hle, Real.pi_gt_three]
  have haz : azim_mcell V f u0 u1 i =
      dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
    rw [hazm, azim_dihv_same hcolA hcolB hpi]
    exact DIHV_EQ_DIH_Y_4PT_B u0 u1 (f i) (f (i + 1)) hcolA hcolB

  have hncop : ¬ Coplanar ({u0, u1, f i, f (i + 1)} : Set V3) :=
    CC_3_AZIM_LT_PI_COPLANAR V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
      hcey hno4 hr hpi
  have hd : 0 < deltaY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) :=
    (coplanar_delta_y u0 u1 (f i) (f (i + 1))).mp hncop

  have hradVle : Real.sqrt 2 ≤ radV ({u0, u1, f i, f (i + 1)} : Set V3) := by
    refine not_lt.mp ?_
    intro hlt
    obtain ⟨ul, hsub, hbar, hedge⟩ :=
      RAD_PI_IMP_WEDGE4 V f w0 n i u0 u1 hn hp hs hnc hr hpi hlt
    exact hno4 ⟨ul, hbar, hedge, hsub⟩
  have hrad2 : (2 : ℝ) ≤ rad2YP25 (dist u0 u1) (dist u0 (f i))
      (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1)))
      (dist u1 (f i)) := by
    have hG := GDRQXLGv3 u0 u1 (f i) (f (i + 1)) hncop
    have hY : rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
        = radV ({u0, u1, f i, f (i + 1)} : Set V3) ^ 2 := by
      show rad2XP25 (dist u0 u1 * dist u0 u1) (dist u0 (f i) * dist u0 (f i))
          (dist u0 (f (i + 1)) * dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1)) * dist (f i) (f (i + 1)))
          (dist u1 (f (i + 1)) * dist u1 (f (i + 1)))
          (dist u1 (f i) * dist u1 (f i)) = radV ({u0, u1, f i, f (i + 1)} : Set V3) ^ 2
      rw [hG]
      simp only [pow_two]
    rw [hY, pow_two]
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg 2) hradVle
    rwa [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hmul

  have he1 : eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) ^ 2 ≤ 1.34 ^ 2 :=
    ETA_Y_LEMMA_ALT u0 u1 (f i) 1.34 hcolA (le_of_lt hltA)
  have he2 : eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) ^ 2
      ≤ 1.34 ^ 2 :=
    ETA_Y_LEMMA_ALT u0 u1 (f (i + 1)) 1.34 hcolB (le_of_lt hltB)

  have hbank := TXQTPVC_MERGED (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
    (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) hnl hcey
    hd02 (le_of_lt hj02) hd03 (le_of_lt hj03)
    (DIST_I_SUCI V u0 u1 w0 n f i hnl hn hp hs hnc hr)
    (by
      have ht := dist_triangle (f i) u1 (f (i + 1))
      have h1 : dist (f i) u1 = dist u1 (f i) := dist_comm _ _
      linarith)
    hrad2 hd13 (le_of_lt hj13) hd12 (le_of_lt hj12) hd
    (by rw [← haz]; exact hle) (by rw [← haz]; exact hge) he1 he2

  have hcwA := critical_weight1a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 ⟨hj02, hj12⟩
  have hcwB := critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 ⟨hj03, hj13⟩
  have hgA := mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hgB := mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdA := mcell3_dihX_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdB := mcell3_dihXb_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdB' : dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1) =
      dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f (i + 1))) (Real.sqrt 2)
        (dist u1 (f (i + 1))) (Real.sqrt 2) := by
    rw [hdB]
    exact p25w4_dihY_sym23 _ _ _ _ _ _
  have hEq :
      gamma3f (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) (Real.sqrt 2) lmfun
        + gamma3f (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1)))
            (Real.sqrt 2) lmfun
        + (dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
              (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
            - (dihY (dist u0 u1) (dist u0 (f i)) (Real.sqrt 2) (Real.sqrt 2)
                  (Real.sqrt 2) (dist u1 (f i))
              + dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f (i + 1)))
                  (Real.sqrt 2) (dist u1 (f (i + 1))) (Real.sqrt 2))) * 0.008
      = (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * azim_mcell V f u0 u1 i := by
    rw [hgA, hgB, hdA, hdB', hcwA, hcwB, ← haz]
    ring
  have h3 : (3.0 : ℝ) * 0.0057 = 3 * 0.0057 := by norm_num
  rw [h3]
  linarith [hbank, hEq, hc23]

theorem real_model_tew (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ¬ cc_4 V u0 u1 f i ∧
        hl [u0, u1, f i] < 1.34 ∧ hl [u0, u1, f (i + 1)] < 1.34 →
      a_spine5 + b_spine5 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  intro i h
  obtain ⟨hno4, hltA, hltB⟩ := h
  have hc23 := real_model_cell23_008 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper
    hnc hcey hr i hno4
  obtain ⟨-, -, -, -, -, -, -, -, -, hcolA, hcolB, -, -, -, -, -, -, hd01, hd02,
    hd03, hd12, hd13, -, -, -, -, -, -, -, -, -, hazm, hy4⟩ :=
    CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hjA := JSP_BOUNDS u0 u1 (f i) hnl hcolA (le_of_lt hltA) hcey.1 hd02 hd12
  have hjB := JSP_BOUNDS u0 u1 (f (i + 1)) hnl hcolB (le_of_lt hltB) hcey.1 hd03 hd13
  obtain ⟨hj02, hj12⟩ := hjA
  obtain ⟨hj03, hj13⟩ := hjB
  obtain ⟨y4, hy4lo, hy4hi, hy4d, hy4dih, hy4rad2, hy4last⟩ := hy4
  have hy4ub : y4 ≤ Real.sqrt 8 := by
    rw [mi_sqrt8_eq]
    exact hy4hi
  have hbneg : b_spine5 ≤ 0 := by unfold b_spine5; norm_num
  have he1 : eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) ^ 2 ≤ 1.34 ^ 2 :=
    ETA_Y_LEMMA_ALT u0 u1 (f i) 1.34 hcolA (le_of_lt hltA)
  have he2 : eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) ^ 2
      ≤ 1.34 ^ 2 :=
    ETA_Y_LEMMA_ALT u0 u1 (f (i + 1)) 1.34 hcolB (le_of_lt hltB)
  have hbank := TEWNSCJ_MERGED (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
    y4 (dist u1 (f (i + 1))) (dist u1 (f i)) hnl hcey
    hd02 (le_of_lt hj02) hd03 (le_of_lt hj03) hy4lo hy4ub
    hy4rad2 hd13 (le_of_lt hj13) hd12 (le_of_lt hj12) he1 he2
  have hcwA := critical_weight1a V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 ⟨hj02, hj12⟩
  have hcwB := critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc
    hcey hr hno4 ⟨hj03, hj13⟩
  have hgA := mcell3_gammaX_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hgB := mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdA := mcell3_dihX_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdB := mcell3_dihXb_dih_y V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4
  have hdB' : dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1) =
      dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f (i + 1))) (Real.sqrt 2)
        (dist u1 (f (i + 1))) (Real.sqrt 2) := by
    rw [hdB]
    exact p25w4_dihY_sym23 _ _ _ _ _ _
  have hEq :
      gamma3f (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) (Real.sqrt 2) lmfun
        + gamma3f (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1)))
            (Real.sqrt 2) lmfun
        + (dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
              y4 (dist u1 (f (i + 1))) (dist u1 (f i))
            - (dihY (dist u0 u1) (dist u0 (f i)) (Real.sqrt 2) (Real.sqrt 2)
                  (Real.sqrt 2) (dist u1 (f i))
              + dihY (dist u0 u1) (Real.sqrt 2) (dist u0 (f (i + 1)))
                  (Real.sqrt 2) (dist u1 (f (i + 1))) (Real.sqrt 2))) * 0.008
      = (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          y4 (dist u1 (f (i + 1))) (dist u1 (f i)) := by
    rw [hgA, hgB, hdA, hdB', hcwA, hcwB]
    ring
  have hdyle : dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      y4 (dist u1 (f (i + 1))) (dist u1 (f i)) ≤ azim_mcell V f u0 u1 i := by
    rw [hazm]
    exact hy4dih
  have hgap : (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          y4 (dist u1 (f (i + 1))) (dist u1 (f i))
      ≤ (gammaX V (ccCell V [u0, u1, f i]) lmfun *
            criticalWeight V (ccCell V [u0, u1, f i]) -
          0.008 * dihX V (ccCell V [u0, u1, f i]) (u0, u1)) +
        (gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
            criticalWeight V (ccCell V [u1, u0, f (i + 1)]) -
          0.008 * dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1)) +
        0.008 * azim_mcell V f u0 u1 i := by
    linarith [hdyle]
  have hmul : b_spine5 * azim_mcell V f u0 u1 i ≤
      b_spine5 * dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        y4 (dist u1 (f (i + 1))) (dist u1 (f i)) :=
    mul_le_mul_of_nonpos_left hdyle hbneg
  linarith [hbank, hEq, hgap, hc23, hmul]

private theorem pk_card_eq (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) (n : ℕ)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) :
    cc_card_v11 (cc_data_v8 V f u0 u1) = n := by
  rw [cc_card_data]
  exact hsize.2

private theorem pk_qu_geometric (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) (i : ℕ) :
    cc_qu_v11 (cc_data_v8 V f u0 u1) i ↔
      cc_4 V u0 u1 f i ∧ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus := by
  rw [(cc_real_dat_def V f u0 u1).2.2.1]

private theorem pk_qx_geometric (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) (i : ℕ) :
    cc_qx_v11 (cc_data_v8 V f u0 u1) i ↔
      cc_4 V u0 u1 f i ∧
        ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus) := by
  rw [(cc_real_dat_def V f u0 u1).1]

private theorem pk_qy_geometric (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) (i : ℕ) :
    cc_qy_v11 (cc_data_v8 V f u0 u1) i ↔ ¬ cc_4 V u0 u1 f i := by
  rw [(cc_real_dat_def V f u0 u1).2.1]

private theorem pk_hassmall_geometric (V : Set V3) (f : ℕ → V3) (u0 u1 : V3)
    (i : ℕ) :
    cc_hassmall_v11 (cc_data_v8 V f u0 u1) i ↔
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus := by
  rw [(cc_real_dat_def V f u0 u1).2.2.2]

private theorem pk_three_eps : (3 : ℝ) * cc_eps = 3.0 * 0.0057 := by
  norm_num [cc_eps]

theorem cc_real_model_data (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (u0 u1 : V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hox : ox3q1hP25) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V)
    (h1 : u1 ∈ V) (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    cc_real_model_v11 (cc_data_v8 V f u0 u1) := by
  have hcard := pk_card_eq V f u0 u1 n hsize
  have hpd := real_periodic_data V u0 u1 f n hper
  have hquG := fun i hq => (pk_qu_geometric V f u0 u1 i).mp hq
  have hqxG := fun i hx => (pk_qx_geometric V f u0 u1 i).mp hx
  have hqyG := fun i hy => (pk_qy_geometric V f u0 u1 i).mp hy
  have hsmG := fun i hm => (pk_hassmall_geometric V f u0 u1 i).mp hm
  refine ⟨fun i => by rw [hcard]; exact hpd.1 i,
    fun i => by rw [hcard]; exact hpd.2.1 i,
    fun i => by rw [hcard]; exact hpd.2.2.2.2.1 i,
    fun i => by rw [hcard]; exact hpd.2.2.2.2.2 i,
    fun i => real_model_gckb V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i,
    fun i h4 => real_model_azim_c4 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4,
    by rw [hcard]; exact real_model_sum_azim V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h4n, i, hi4, hcrit, hq1, hq2, hq3⟩
    rw [hcard]
    exact real_model_ox3q1h_merge V u0 u1 w0 n f hnl hox hn hp hs hsize h0 h1 hper hnc hcey hr
      ⟨h4n, i, hi4, hcrit.1, hcrit.2,
        hq1.2.1, hq1.1.1, hq1.1.2.1, hq1.1.2.2, hq1.2.2,
        hq2.2.1, hq2.1.1, hq2.1.2.1, hq2.1.2.2, hq2.2.2,
        hq3.2.1, hq3.1.1, hq3.1.2.1, hq3.1.2.2, hq3.2.2⟩
  · intro i hq; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_gamma_qu V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 ⟨hp1, hp2, hp3, hp4⟩
  · rintro i ⟨hq, hse⟩; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_fhbv2_sym V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨⟨h4, hp1, hp2, hp3, hp4⟩, hse⟩
  · rintro i ⟨hq, hse⟩; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_fhbv2 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨⟨h4, hp1, hp2, hp3, hp4⟩, hse⟩
  · rintro i ⟨hq, hqy⟩; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_quqy V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨⟨h4, hp1, hp2, hp3, hp4⟩, hqyG (i + 1) hqy⟩
  · rintro i ⟨hq, hqy⟩; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG (i + 1) hq
    exact real_model_quqy_sym V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨⟨h4, hp1, hp2, hp3, hp4⟩, hqyG i hqy⟩
  · exact real_model_ztg4 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr
  · intro i hq; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_azim1 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 ⟨hp1, hp2, hp3, hp4⟩
  · intro i hq; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_gaz4 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 ⟨hp1, hp2, hp3, hp4⟩
  · intro i hq; obtain ⟨h4, hp1, hp2, hp3, hp4⟩ := hquG i hq
    exact real_model_gaz6 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 ⟨hp1, hp2, hp3, hp4⟩
  · intro i hx; obtain ⟨h4, hn5⟩ := hqxG i hx
    exact real_model_gamma_qx V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i h4 hn5
  · rintro i ⟨hx, haz⟩
    exact real_model_g_qxd V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqxG i hx) haz
  · rintro i ⟨hx, hsm, hqy⟩
    exact real_model_gamma10 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx, hsmG i hsm, hqyG (i + 1) hqy⟩
  · rintro i ⟨hx, hsm, hqy⟩
    exact real_model_gamma11 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG (i + 1) hx, hsmG (i + 1) hsm, hqyG i hqy⟩
  · rintro i ⟨hx, hsm1, hsm2⟩
    exact real_model_gamma8 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx, hsm1, hsm2⟩
  · rintro i ⟨hx, hsm1, hsm2⟩
    exact real_model_gamma8b V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx, hsm1, hsm2⟩
  · rintro i ⟨hx, hsm⟩
    exact real_model_gaz9 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx, hsmG i hsm⟩
  · rintro i ⟨hx, hsm, hsc⟩
    exact real_model_azim2 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqxG i hx, hsmG i hsm, hsc⟩
  · exact fun i hqy => real_model_cell23 V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqyG i hqy)
  · exact fun i hqy => real_model_3a V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqyG i hqy)
  · exact fun i hqy => real_model_3b V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqyG i hqy)
  · exact fun i hqy => real_model_gr V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i (hqyG i hqy)
  · rintro i ⟨hqy, hse1, hse2, haz⟩
    exact real_model_pema V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqyG i hqy, hse1, hse2, haz⟩
  · rintro i ⟨hqy, hse1, hse2, haz⟩
    exact real_model_pemb V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqyG i hqy, hse1, hse2, haz⟩
  · rintro i ⟨hqy, hse1, hse2⟩
    exact real_model_tew V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqyG i hqy, hse1, hse2⟩
  · rintro i ⟨hqy, hse1, hse2, haz1, haz2⟩
    rw [pk_three_eps]
    exact real_model_txq V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr i ⟨hqyG i hqy, hse1, hse2, haz1, haz2⟩

theorem CELL_CLUSTER_ESTIMATE_PROPS (V : Set V3) (hp : Packing V) (hs : saturated V)
    (hcc : ¬ cellClusterInequality V) (hnl : pack_nonlinear_non_ox3q1h)
    (hox : ox3q1hP25) :
    ∃ u0 u1 n f, 1 < n ∧
      ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i < 0 ∧
      n = cc_card_v11 (cc_data_v8 V f u0 u1) ∧
      cc_bool_model_v11 (cc_data_v8 V f u0 u1) ∧
      cc_bool_prep_v11 (cc_data_v8 V f u0 u1) ∧
      cc_real_model_v11 (cc_data_v8 V f u0 u1) := by
  obtain ⟨u0, u1, n, w0, f, hn, hsize, hu0ne, hlo, hhi, hnc, hr, h0, h1, hper,
    hleaf, hcey, hneg, -, -, hbm, hbp⟩ := LEAF_RANK_PROPS V hp hs hcc hnl
  refine ⟨u0, u1, n, f, hn, hneg, ?_, hbm, hbp, ?_⟩
  ·
    rw [cc_card_data]
    exact hsize.2.symm
  · exact cc_real_model_data V f w0 n u0 u1 hnl hox hn hp hs hsize h0 h1 hper
      hnc hcey hr

/-- HOL `OXLZLEZ`: the cell-cluster inequality `cellClusterInequality V` holds for every saturated packing `V`. -/
theorem OXLZLEZ (V : Set V3) (hnl : pack_nonlinear_non_ox3q1h) (hox : ox3q1hP25)
    (hp : Packing V) (hs : saturated V) : cellClusterInequality V := by
  by_contra hcc
  obtain ⟨u0, u1, n, f, hn, hneg, hcard, hbm, hprep, hr⟩ :=
    CELL_CLUSTER_ESTIMATE_PROPS V hp hs hcc hnl hox
  have hsum : ∑ i ∈ Finset.Icc 0 (cc_card_v11 (cc_data_v8 V f u0 u1) - 1),
      cc_gg_v11 (cc_data_v8 V f u0 u1) i < 0 := by
    rw [← hcard, (cc_real_data V f u0 u1).2.1]
    exact hneg
  exact GRHIDFA_concl _ hbm hprep hr hsum


end Kepler.Text
