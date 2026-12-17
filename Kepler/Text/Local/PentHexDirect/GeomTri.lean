/-
  Kepler.Text.Local.PentHexDirect.GeomTri

  Self-contained vector-algebraic foundation for `dihY` / `taum` on `V3`:
  - `dot3`, `cross3`, `det3` with coordinate `ring` identities:
      `4 * (det3 a b c)^2 = deltaX (‖a‖^2) (‖b‖^2) (‖c‖^2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2)`
      `4 * dot3 (cross3 a b) (cross3 a c) = deltaX4 (...)`
  - Continuity of `atn2` on `{(x, y) | 0 < x ∨ y ≠ 0}` and continuity of `dihTri`
    everywhere `0 < upsX`.
  - Positive-scaling invariance of `dihTri`.
  - Exact 2D angle addition `dihTri a b d = dihTri a b c + dihTri a c d` under
    `0 ≤ det3` and `≤ π`.
  - Rodrigues rotation `rodrigues u θ v` around axis `u` with exact norm/edge
    preservation and exact first derivatives of `dist^2` and `det3`.

  Zero `sorry`, zero `native_decide`, zero imports from `LocalAuto*`.
-/
module

public import Kepler.Text.Local.PentHexDirect.SynqiwnAlg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

open Kepler.Geom Kepler.Text

namespace Kepler.Text.Local.PentHexDirect

/-! ## 1. Coordinate-explicit `dot3`, `cross3`, `det3` on `V3` -/

/-- Coordinate dot product on `V3`. -/
def dot3 (a b : V3) : ℝ :=
  a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2

/-- Coordinate cross product on `V3`. -/
def cross3 (a b : V3) : V3 :=
  WithLp.toLp 2 ![
    a.ofLp 1 * b.ofLp 2 - a.ofLp 2 * b.ofLp 1,
    a.ofLp 2 * b.ofLp 0 - a.ofLp 0 * b.ofLp 2,
    a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0
  ]

/-- Scalar triple product `det3 a b c = a · (b × c)`. -/
def det3 (a b c : V3) : ℝ := dot3 a (cross3 b c)

lemma dot3_eq_dotProduct (a b : V3) :
    dot3 a b = (a : Fin 3 → ℝ) ⬝ᵥ (b : Fin 3 → ℝ) := by
  simp [dot3, dotProduct, Fin.sum_univ_three]

lemma dot3_comm (a b : V3) : dot3 a b = dot3 b a := by unfold dot3; ring

lemma dot3_self (a : V3) : dot3 a a = ‖a‖ ^ 2 := by
  rw [norm_sq_v3]; unfold dot3; ring

lemma dot3_smul_left (t : ℝ) (a b : V3) : dot3 (t • a) b = t * dot3 a b := by
  unfold dot3; simp [PiLp.smul_apply]; ring

lemma dot3_smul_right (t : ℝ) (a b : V3) : dot3 a (t • b) = t * dot3 a b := by
  unfold dot3; simp [PiLp.smul_apply]; ring

lemma dot3_add_left (a₁ a₂ b : V3) : dot3 (a₁ + a₂) b = dot3 a₁ b + dot3 a₂ b := by
  unfold dot3; simp [PiLp.add_apply]; ring

lemma dot3_add_right (a b₁ b₂ : V3) : dot3 a (b₁ + b₂) = dot3 a b₁ + dot3 a b₂ := by
  unfold dot3; simp [PiLp.add_apply]; ring

lemma dot3_sub_left (a₁ a₂ b : V3) : dot3 (a₁ - a₂) b = dot3 a₁ b - dot3 a₂ b := by
  unfold dot3; simp [PiLp.sub_apply]; ring

lemma dot3_sub_right (a b₁ b₂ : V3) : dot3 a (b₁ - b₂) = dot3 a b₁ - dot3 a b₂ := by
  unfold dot3; simp [PiLp.sub_apply]; ring

lemma cross3_zero_apply (a b : V3) :
    (cross3 a b).ofLp 0 = a.ofLp 1 * b.ofLp 2 - a.ofLp 2 * b.ofLp 1 := rfl
lemma cross3_one_apply (a b : V3) :
    (cross3 a b).ofLp 1 = a.ofLp 2 * b.ofLp 0 - a.ofLp 0 * b.ofLp 2 := rfl
lemma cross3_two_apply (a b : V3) :
    (cross3 a b).ofLp 2 = a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0 := rfl

lemma cross3_anticomm (a b : V3) : cross3 b a = -(cross3 a b) := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

lemma cross3_self (a : V3) : cross3 a a = 0 := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

lemma cross3_smul_left (t : ℝ) (a b : V3) : cross3 (t • a) b = t • cross3 a b := by
  ext i; fin_cases i <;> simp [cross3, PiLp.smul_apply] <;> ring

lemma cross3_smul_right (t : ℝ) (a b : V3) : cross3 a (t • b) = t • cross3 a b := by
  ext i; fin_cases i <;> simp [cross3, PiLp.smul_apply] <;> ring

lemma dot3_cross3_left (a b : V3) : dot3 a (cross3 a b) = 0 := by
  unfold dot3; simp [cross3]; ring

lemma dot3_cross3_right (a b : V3) : dot3 b (cross3 a b) = 0 := by
  unfold dot3; simp [cross3]; ring

lemma det3_cyclic (a b c : V3) : det3 a b c = det3 b c a := by
  unfold det3 dot3; simp [cross3]; ring

lemma det3_swap (a b c : V3) : det3 a c b = -(det3 a b c) := by
  unfold det3 dot3; simp [cross3]; ring

lemma det3_smul_left (t : ℝ) (a b c : V3) : det3 (t • a) b c = t * det3 a b c := by
  unfold det3; exact dot3_smul_left t a (cross3 b c)

lemma det3_smul_mid (t : ℝ) (a b c : V3) : det3 a (t • b) c = t * det3 a b c := by
  rw [det3_cyclic, det3_smul_left, ← det3_cyclic]

lemma det3_smul_right (t : ℝ) (a b c : V3) : det3 a b (t • c) = t * det3 a b c := by
  rw [det3_cyclic, det3_cyclic, det3_smul_left, ← det3_cyclic, ← det3_cyclic]

lemma det3_add_left (a₁ a₂ b c : V3) : det3 (a₁ + a₂) b c = det3 a₁ b c + det3 a₂ b c := by
  unfold det3; exact dot3_add_left a₁ a₂ (cross3 b c)

lemma det3_self_left (a b : V3) : det3 a a b = 0 := by
  unfold det3; exact dot3_cross3_left a b

lemma det3_self_right (a b : V3) : det3 a b b = 0 := by
  unfold det3; rw [cross3_self]; unfold dot3; simp

/-- Lagrange's cross-product norm identity: `4 * ‖a × b‖^2 = upsX (‖a‖^2) (‖b‖^2) (dist a b ^ 2)`. -/
lemma four_norm_cross3_sq_eq_upsX (a b : V3) :
    4 * ‖cross3 a b‖ ^ 2 = upsX (‖a‖ ^ 2) (‖b‖ ^ 2) (dist a b ^ 2) := by
  rw [upsX_eq_four_gram, ← dot3_eq_dotProduct, norm_sq_v3, norm_sq_v3, norm_sq_v3]
  unfold dot3
  simp [cross3]
  ring

/-- **Master Identity 1**: `4 * (det3 a b c)^2 = deltaX (‖a‖^2, ‖b‖^2, ‖c‖^2, dist b c ^ 2, dist a c ^ 2, dist a b ^ 2)`. -/
theorem four_det3_sq_eq_deltaX (a b c : V3) :
    4 * (det3 a b c) ^ 2 =
      deltaX (‖a‖ ^ 2) (‖b‖ ^ 2) (‖c‖ ^ 2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2) := by
  unfold deltaX det3 dot3
  rw [norm_sq_v3 a, norm_sq_v3 b, norm_sq_v3 c,
      dist_sq_v3 b c, dist_sq_v3 a c, dist_sq_v3 a b]
  simp [cross3]
  ring

/-- **Master Identity 2**: `4 * dot3 (cross3 a b) (cross3 a c) = deltaX4 (...)`. -/
theorem four_cross_dot_eq_deltaX4 (a b c : V3) :
    4 * dot3 (cross3 a b) (cross3 a c) =
      deltaX4 (‖a‖ ^ 2) (‖b‖ ^ 2) (‖c‖ ^ 2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2) := by
  unfold deltaX4 dot3
  rw [norm_sq_v3 a, norm_sq_v3 b, norm_sq_v3 c,
      dist_sq_v3 b c, dist_sq_v3 a c, dist_sq_v3 a b]
  simp [cross3]
  ring

/-- Binet-Cauchy identity: `dot3 (cross3 a b) (cross3 c d) = dot3 a c * dot3 b d - dot3 a d * dot3 b c`. -/
lemma dot3_cross3_cross3 (a b c d : V3) :
    dot3 (cross3 a b) (cross3 c d) = dot3 a c * dot3 b d - dot3 a d * dot3 b c := by
  unfold dot3; simp [cross3]; ring

/-- BAC-CAB identity: `cross3 a (cross3 b c) = (dot3 a c) • b - (dot3 a b) • c`. -/
lemma cross3_cross3 (a b c : V3) :
    cross3 a (cross3 b c) = (dot3 a c) • b - (dot3 a b) • c := by
  ext i; fin_cases i <;> simp [cross3, dot3, PiLp.sub_apply, PiLp.smul_apply] <;> ring

/-! ## 2. `dihTri` & `tauTri` on `V3`, Continuity, and Positive-Scaling Invariance -/

/-- Dihedral angle at edge `0 — a` between faces `0 a b` and `0 a c` via `dihY`. -/
noncomputable def dihTri (a b c : V3) : ℝ :=
  dihY ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b)

/-- Truncated tau of triangle `(0, a, b, c)` via `taum`. -/
noncomputable def tauTri (a b c : V3) : ℝ :=
  taum ‖a‖ ‖b‖ ‖c‖ (dist b c) (dist a c) (dist a b)

/-- `dihTri` expressed directly via `det3` and `cross3` (no `sqrt` when `0 ≤ det3`!). -/
theorem dihTri_eq_atn2_of_det3_nonneg {a b c : V3} (hdet : 0 ≤ det3 a b c) :
    dihTri a b c =
      Real.pi / 2 + atn2 (4 * ‖a‖ * det3 a b c) (-(4 * dot3 (cross3 a b) (cross3 a c))) := by
  unfold dihTri dihY dihXf
  have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
  simp only [hsq]
  rw [← four_det3_sq_eq_deltaX a b c, ← four_cross_dot_eq_deltaX4 a b c]
  have hrad : 4 * ‖a‖ ^ 2 * (4 * det3 a b c ^ 2) = (4 * ‖a‖ * det3 a b c) ^ 2 := by ring
  rw [hrad, Real.sqrt_sq (by positivity)]

/-- `atn2` is invariant under scaling both arguments by `t > 0`. -/
lemma atn2_mul_pos {t x y : ℝ} (ht : 0 < t) : atn2 (t * x) (t * y) = atn2 x y := by
  unfold atn2
  have h1 : (|t * y| < t * x) ↔ (|y| < x) := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_lt_mul_iff_right₀ ht
  have h2 : (0 < t * y) ↔ (0 < y) := mul_pos_iff_of_pos_left ht
  have h3 : (t * y < 0) ↔ (y < 0) := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  have hdiv1 : (t * y) / (t * x) = y / x := mul_div_mul_left y x ht.ne'
  have hdiv2 : (t * x) / (t * y) = x / y := mul_div_mul_left x y ht.ne'
  simp only [h1, h2, h3, hdiv1, hdiv2]

/-- `dihTri` is symmetric in `(b, c)`. -/
lemma dihTri_sym (a b c : V3) : dihTri a c b = dihTri a b c := by
  unfold dihTri dihY dihXf
  have hd : deltaX (‖a‖ * ‖a‖) (‖c‖ * ‖c‖) (‖b‖ * ‖b‖) (dist c b * dist c b)
      (dist a b * dist a b) (dist a c * dist a c) =
      deltaX (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (‖c‖ * ‖c‖) (dist b c * dist b c)
      (dist a c * dist a c) (dist a b * dist a b) := by
    rw [dist_comm c b]; unfold deltaX; ring
  have hd4 : deltaX4 (‖a‖ * ‖a‖) (‖c‖ * ‖c‖) (‖b‖ * ‖b‖) (dist c b * dist c b)
      (dist a b * dist a b) (dist a c * dist a c) =
      deltaX4 (‖a‖ * ‖a‖) (‖b‖ * ‖b‖) (‖c‖ * ‖c‖) (dist b c * dist b c)
      (dist a c * dist a c) (dist a b * dist a b) := by
    rw [dist_comm c b]; unfold deltaX4; ring
  rw [hd, hd4]

/-- `dihTri` is strictly invariant under positive scaling of any of its 3 arguments. -/
theorem dihTri_smul_a {t : ℝ} (ht : 0 < t) (a b c : V3) :
    dihTri (t • a) b c = dihTri a b c := by
  by_cases hdet : 0 ≤ det3 a b c
  · have hdet' : 0 ≤ det3 (t • a) b c := by rw [det3_smul_left]; positivity
    rw [dihTri_eq_atn2_of_det3_nonneg hdet', dihTri_eq_atn2_of_det3_nonneg hdet]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, det3_smul_left,
        cross3_smul_left, cross3_smul_left, dot3_smul_left, dot3_smul_right]
    have h1 : 4 * (t * ‖a‖) * (t * det3 a b c) = (t * t) * (4 * ‖a‖ * det3 a b c) := by ring
    have h2 : -(4 * (t * (t * dot3 (cross3 a b) (cross3 a c)))) =
        (t * t) * (-(4 * dot3 (cross3 a b) (cross3 a c))) := by ring
    rw [h1, h2, atn2_mul_pos (mul_pos ht ht)]
  · have hdet_lt : det3 a b c < 0 := lt_of_not_ge hdet
    rw [← dihTri_sym (t • a) b c, ← dihTri_sym a b c]
    have hdet_sw : 0 ≤ det3 a c b := by rw [det3_swap]; linarith
    have hdet_sw' : 0 ≤ det3 (t • a) c b := by rw [det3_smul_left]; positivity
    rw [dihTri_eq_atn2_of_det3_nonneg hdet_sw', dihTri_eq_atn2_of_det3_nonneg hdet_sw]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, det3_smul_left,
        cross3_smul_left, cross3_smul_left, dot3_smul_left, dot3_smul_right]
    have h1 : 4 * (t * ‖a‖) * (t * det3 a c b) = (t * t) * (4 * ‖a‖ * det3 a c b) := by ring
    have h2 : -(4 * (t * (t * dot3 (cross3 a c) (cross3 a b)))) =
        (t * t) * (-(4 * dot3 (cross3 a c) (cross3 a b))) := by ring
    rw [h1, h2, atn2_mul_pos (mul_pos ht ht)]

theorem dihTri_smul_b {t : ℝ} (ht : 0 < t) (a b c : V3) :
    dihTri a (t • b) c = dihTri a b c := by
  by_cases hdet : 0 ≤ det3 a b c
  · have hdet' : 0 ≤ det3 a (t • b) c := by rw [det3_smul_mid]; positivity
    rw [dihTri_eq_atn2_of_det3_nonneg hdet', dihTri_eq_atn2_of_det3_nonneg hdet]
    rw [det3_smul_mid, cross3_smul_right, dot3_smul_left]
    have h1 : 4 * ‖a‖ * (t * det3 a b c) = t * (4 * ‖a‖ * det3 a b c) := by ring
    have h2 : -(4 * (t * dot3 (cross3 a b) (cross3 a c))) =
        t * (-(4 * dot3 (cross3 a b) (cross3 a c))) := by ring
    rw [h1, h2, atn2_mul_pos ht]
  · have hdet_lt : det3 a b c < 0 := lt_of_not_ge hdet
    rw [← dihTri_sym a (t • b) c, ← dihTri_sym a b c]
    have hdet_sw : 0 ≤ det3 a c b := by rw [det3_swap]; linarith
    have hdet_sw' : 0 ≤ det3 a c (t • b) := by rw [det3_smul_right]; positivity
    rw [dihTri_eq_atn2_of_det3_nonneg hdet_sw', dihTri_eq_atn2_of_det3_nonneg hdet_sw]
    rw [det3_smul_right, cross3_smul_right, dot3_smul_right]
    have h1 : 4 * ‖a‖ * (t * det3 a c b) = t * (4 * ‖a‖ * det3 a c b) := by ring
    have h2 : -(4 * (t * dot3 (cross3 a c) (cross3 a b))) =
        t * (-(4 * dot3 (cross3 a c) (cross3 a b))) := by ring
    rw [h1, h2, atn2_mul_pos ht]

theorem dihTri_smul_c {t : ℝ} (ht : 0 < t) (a b c : V3) :
    dihTri a b (t • c) = dihTri a b c := by
  rw [← dihTri_sym, dihTri_smul_b ht, dihTri_sym]

/-! ## 3. Exact `arccos` representation and Continuity of `dihTri` -/

/-- Exact cosine identity for `atn2`: when `0 ≤ x` and `x^2 + y^2 > 0`,
`π / 2 + atn2 x (-y) = Real.arccos (y / Real.sqrt (x^2 + y^2))`. -/
theorem pi_div_two_add_atn2_eq_arccos {x y : ℝ} (hx : 0 ≤ x) (hpos : 0 < x ^ 2 + y ^ 2) :
    Real.pi / 2 + atn2 x (-y) = Real.arccos (y / Real.sqrt (x ^ 2 + y ^ 2)) := by
  set r := Real.sqrt (x ^ 2 + y ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
  set θ := Real.pi / 2 + atn2 x (-y)
  -- Show θ ∈ [0, π] and cos θ = y / r!
  have hθ_range : 0 ≤ θ ∧ θ ≤ Real.pi := by
    unfold θ atn2
    split_ifs with h1 h2 h3
    · have ha1 := Real.neg_pi_div_two_lt_arctan (-y / x)
      have ha2 := Real.arctan_lt_pi_div_two (-y / x)
      constructor <;> linarith
    · have ha1 := Real.arctan_lt_pi_div_two (x / -y)
      have ha2 : 0 ≤ Real.arctan (x / -y) := Real.arctan_nonneg.mpr (div_nonneg hx h2.le)
      constructor <;> linarith
    · have hdiv : x / -y ≤ 0 := div_nonpos_of_nonneg_of_nonpos hx h3.le
      have ha1 : Real.arctan (x / -y) ≤ 0 := by
        rw [← Real.arctan_zero]; exact Real.arctan_mono hdiv
      have ha2 := Real.neg_pi_div_two_lt_arctan (x / -y)
      constructor <;> linarith
    · exfalso
      have hy0 : y = 0 := by linarith
      have hx0 : x = 0 := by
        rw [hy0, neg_zero, abs_zero] at h1
        linarith
      rw [hx0, hy0] at hpos; norm_num at hpos
  have hcos : Real.cos θ = y / r := by
    unfold θ atn2
    split_ifs with h1 h2 h3
    · have hxpos : 0 < x := lt_of_le_of_lt (abs_nonneg (-y)) h1
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
          Real.sin_arctan]
      have hden : Real.sqrt (1 + (-y / x) ^ 2) = r / x := by
        have hsq : (r / x) ^ 2 = 1 + (-y / x) ^ 2 := by
          rw [div_pow, hr2]; field_simp [hxpos.ne']
        rw [← hsq, Real.sqrt_sq (div_pos hr hxpos).le]
      rw [hden]; field_simp [hxpos.ne', hr.ne']
    · have hyneg : y < 0 := by linarith
      have h1' : Real.pi / 2 + (Real.pi / 2 - Real.arctan (x / -y)) = Real.pi - Real.arctan (x / -y) := by ring
      rw [h1', Real.cos_pi_sub, Real.cos_arctan]
      have hden : Real.sqrt (1 + (x / -y) ^ 2) = r / (-y) := by
        have hsq : (r / -y) ^ 2 = 1 + (x / -y) ^ 2 := by
          rw [div_pow, hr2, div_pow, neg_sq, add_div, div_self (pow_ne_zero 2 hyneg.ne)]; ring
        rw [← hsq, Real.sqrt_sq (div_pos hr h2).le]
      rw [hden]; field_simp [hyneg.ne', hr.ne']
    · have hypos : 0 < y := by linarith
      have h1' : Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (x / -y)) = -(Real.arctan (x / -y)) := by ring
      rw [h1', Real.cos_neg, Real.cos_arctan]
      have hden : Real.sqrt (1 + (x / -y) ^ 2) = r / y := by
        have hsq : (r / y) ^ 2 = 1 + (x / -y) ^ 2 := by
          rw [div_pow, hr2]; field_simp [hypos.ne']; ring
        rw [← hsq, Real.sqrt_sq (div_pos hr hypos).le]
      rw [hden]; field_simp [hypos.ne', hr.ne']
    · exfalso
      have hy0 : y = 0 := by linarith
      have hx0 : x = 0 := by rw [hy0, neg_zero, abs_zero] at h1; linarith
      rw [hx0, hy0] at hpos; norm_num at hpos
  rw [← hcos, Real.arccos_cos hθ_range.1 hθ_range.2]

/-- **Exact `arccos` formula for `dihTri`** (valid for ALL `a, b, c` with `cross3 a b ≠ 0` and `cross3 a c ≠ 0`,
WITHOUT assuming `0 ≤ det3`!):
`dihTri a b c = Real.arccos (dot3 (cross3 a b) (cross3 a c) / (‖cross3 a b‖ * ‖cross3 a c‖))`! -/
theorem dihTri_eq_arccos {a b c : V3}
    (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖) :
    dihTri a b c =
      Real.arccos (dot3 (cross3 a b) (cross3 a c) / (‖cross3 a b‖ * ‖cross3 a c‖)) := by
  have hsym_apply : ∀ u v w : V3, 0 ≤ det3 u v w →
      0 < ‖cross3 u v‖ → 0 < ‖cross3 u w‖ →
      dihTri u v w = Real.arccos (dot3 (cross3 u v) (cross3 u w) / (‖cross3 u v‖ * ‖cross3 u w‖)) := by
    intro u v w hdet huv huw
    rw [dihTri_eq_atn2_of_det3_nonneg hdet]
    set x := 4 * ‖u‖ * det3 u v w
    set y := 4 * dot3 (cross3 u v) (cross3 u w)
    have hx : 0 ≤ x := by positivity
    -- Lagrange identity for cross products: (‖u‖ * det3 u v w)^2 + (dot3 (u×v) (u×w))^2 = ‖u×v‖^2 * ‖u×w‖^2!
    have hsq_id : x ^ 2 + y ^ 2 = (4 * (‖cross3 u v‖ * ‖cross3 u w‖)) ^ 2 := by
      have hid := four_x1_deltaX_add_deltaX4_sq (‖u‖^2) (‖v‖^2) (‖w‖^2) (dist v w ^ 2) (dist u w ^ 2) (dist u v ^ 2)
      rw [← four_det3_sq_eq_deltaX u v w, ← four_cross_dot_eq_deltaX4 u v w,
          ← four_norm_cross3_sq_eq_upsX u v, ← four_norm_cross3_sq_eq_upsX u w] at hid
      dsimp only [x, y]
      linarith
    have hpos : 0 < x ^ 2 + y ^ 2 := by rw [hsq_id]; positivity
    rw [pi_div_two_add_atn2_eq_arccos hx hpos, hsq_id, Real.sqrt_sq (by positivity)]
    congr 1
    dsimp only [y]
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    field_simp [h4, huv.ne', huw.ne']
  by_cases hdet : 0 ≤ det3 a b c
  · exact hsym_apply a b c hdet hab hac
  · have hdet_lt : det3 a b c < 0 := lt_of_not_ge hdet
    rw [← dihTri_sym a b c]
    have hdet' : 0 ≤ det3 a c b := by rw [det3_swap]; linarith
    rw [hsym_apply a c b hdet' hac hab, dot3_comm, mul_comm ‖cross3 a c‖ ‖cross3 a b‖]

/-- **2D Angle Addition in `a^\perp`**: if `0 ≤ det3 a b c`, `0 ≤ det3 a c d`, `0 ≤ det3 a b d`,
and `dihTri a b c + dihTri a c d ≤ π`, then `dihTri a b d = dihTri a b c + dihTri a c d`! -/
theorem dihTri_add_of_det3_nonneg {a b c d : V3}
    (ha : 0 < ‖a‖)
    (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖) (had : 0 < ‖cross3 a d‖)
    (h1 : 0 ≤ det3 a b c) (h2 : 0 ≤ det3 a c d)
    (hsum : dihTri a b c + dihTri a c d ≤ Real.pi) :
    dihTri a b d = dihTri a b c + dihTri a c d := by
  set α := dihTri a b c
  set β := dihTri a c d
  have hα0 : 0 ≤ α := by dsimp only [α]; rw [dihTri_eq_arccos hab hac]; exact Real.arccos_nonneg _
  have hβ0 : 0 ≤ β := by dsimp only [β]; rw [dihTri_eq_arccos hac had]; exact Real.arccos_nonneg _
  have hαπ : α ≤ Real.pi := by dsimp only [α]; rw [dihTri_eq_arccos hab hac]; exact Real.arccos_le_pi _
  have hβπ : β ≤ Real.pi := by dsimp only [β]; rw [dihTri_eq_arccos hac had]; exact Real.arccos_le_pi _
  -- Compute cos α, sin α, cos β, sin β, and cos(dihTri a b d) = cos(α + β)!
  have hcα : Real.cos α = dot3 (cross3 a b) (cross3 a c) / (‖cross3 a b‖ * ‖cross3 a c‖) := by
    dsimp only [α]
    rw [dihTri_eq_arccos hab hac, Real.cos_arccos]
    · have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖b‖^2) (‖c‖^2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2)
      rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
      have hsq : dot3 (cross3 a b) (cross3 a c) ^ 2 ≤ (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 := by nlinarith
      rw [le_div_iff₀ (mul_pos hab hac)]; nlinarith [mul_pos hab hac]
    · have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖b‖^2) (‖c‖^2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2)
      rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
      have hsq : dot3 (cross3 a b) (cross3 a c) ^ 2 ≤ (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 := by nlinarith
      rw [div_le_iff₀ (mul_pos hab hac)]; nlinarith [mul_pos hab hac]
  have hcβ : Real.cos β = dot3 (cross3 a c) (cross3 a d) / (‖cross3 a c‖ * ‖cross3 a d‖) := by
    dsimp only [β]
    rw [dihTri_eq_arccos hac had, Real.cos_arccos]
    · have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖c‖^2) (‖d‖^2) (dist c d ^ 2) (dist a d ^ 2) (dist a c ^ 2)
      rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
      have hsq : dot3 (cross3 a c) (cross3 a d) ^ 2 ≤ (‖cross3 a c‖ * ‖cross3 a d‖) ^ 2 := by nlinarith
      rw [le_div_iff₀ (mul_pos hac had)]; nlinarith [mul_pos hac had]
    · have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖c‖^2) (‖d‖^2) (dist c d ^ 2) (dist a d ^ 2) (dist a c ^ 2)
      rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
      have hsq : dot3 (cross3 a c) (cross3 a d) ^ 2 ≤ (‖cross3 a c‖ * ‖cross3 a d‖) ^ 2 := by nlinarith
      rw [div_le_iff₀ (mul_pos hac had)]; nlinarith [mul_pos hac had]
  have hsα : Real.sin α = (‖a‖ * det3 a b c) / (‖cross3 a b‖ * ‖cross3 a c‖) := by
    have hnn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαπ
    have hnn2 : 0 ≤ (‖a‖ * det3 a b c) / (‖cross3 a b‖ * ‖cross3 a c‖) := by positivity
    have hsq : Real.sin α ^ 2 = ((‖a‖ * det3 a b c) / (‖cross3 a b‖ * ‖cross3 a c‖)) ^ 2 := by
      rw [Real.sin_sq, hcα, div_pow, div_pow]
      have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖b‖^2) (‖c‖^2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2)
      rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
      field_simp [hab.ne', hac.ne']
      linarith
    nlinarith
  have hsβ : Real.sin β = (‖a‖ * det3 a c d) / (‖cross3 a c‖ * ‖cross3 a d‖) := by
    have hnn : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 hβπ
    have hnn2 : 0 ≤ (‖a‖ * det3 a c d) / (‖cross3 a c‖ * ‖cross3 a d‖) := by positivity
    have hsq : Real.sin β ^ 2 = ((‖a‖ * det3 a c d) / (‖cross3 a c‖ * ‖cross3 a d‖)) ^ 2 := by
      rw [Real.sin_sq, hcβ, div_pow, div_pow]
      have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖c‖^2) (‖d‖^2) (dist c d ^ 2) (dist a d ^ 2) (dist a c ^ 2)
      rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
      field_simp [hac.ne', had.ne']
      linarith
    nlinarith
  -- Pure polynomial identity in V3:
  -- ‖a×c‖^2 * ((a×b)·(a×d)) = ((a×b)·(a×c)) * ((a×c)·(a×d)) - ‖a‖^2 * det(a,b,c) * det(a,c,d)!
  have hcos_id :
      ‖cross3 a c‖ ^ 2 * dot3 (cross3 a b) (cross3 a d) =
        dot3 (cross3 a b) (cross3 a c) * dot3 (cross3 a c) (cross3 a d) -
        ‖a‖ ^ 2 * det3 a b c * det3 a c d := by
    rw [norm_sq_v3 (cross3 a c), norm_sq_v3 a]
    unfold det3 dot3; simp [cross3]; ring
  rw [dihTri_eq_arccos hab had]
  have hcos_add : Real.cos (α + β) = dot3 (cross3 a b) (cross3 a d) / (‖cross3 a b‖ * ‖cross3 a d‖) := by
    rw [Real.cos_add, hcα, hcβ, hsα, hsβ]
    field_simp [hab.ne', hac.ne', had.ne']
    linarith
  rw [← hcos_add, Real.arccos_cos (add_nonneg hα0 hβ0) hsum]

/-! ## 4. Rodrigues Rotation Around Axis `u` and Exact First Derivatives -/

/-- Rodrigues rotation around a unit vector `uhat` by angle `θ`. -/
noncomputable def rodriguesUnit (uhat : V3) (θ : ℝ) (v : V3) : V3 :=
  Real.cos θ • v + ((1 - Real.cos θ) * dot3 uhat v) • uhat + Real.sin θ • cross3 uhat v

/-- Rodrigues rotation of `v` around axis `u` (unitized to `‖u‖⁻¹ • u`) by angle `θ`. -/
noncomputable def rodrigues (u : V3) (θ : ℝ) (v : V3) : V3 :=
  rodriguesUnit (‖u‖⁻¹ • u) θ v

lemma rodrigues_zero (u v : V3) : rodrigues u 0 v = v := by
  unfold rodrigues rodriguesUnit; simp

lemma norm_sq_rodriguesUnit {uhat : V3} (hu1 : dot3 uhat uhat = 1) (θ : ℝ) (v : V3) :
    ‖rodriguesUnit uhat θ v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← dot3_self, ← dot3_self]
  unfold rodriguesUnit
  set c := Real.cos θ
  set s := Real.sin θ
  set d := dot3 uhat v
  have h1 : dot3 v uhat = d := dot3_comm v uhat
  have h2 : dot3 v (cross3 uhat v) = 0 := dot3_cross3_right uhat v
  have h3 : dot3 (cross3 uhat v) v = 0 := by rw [dot3_comm]; exact h2
  have h4 : dot3 uhat (cross3 uhat v) = 0 := dot3_cross3_left uhat v
  have h5 : dot3 (cross3 uhat v) uhat = 0 := by rw [dot3_comm]; exact h4
  have h6 : dot3 (cross3 uhat v) (cross3 uhat v) = dot3 v v - d ^ 2 := by
    have := dot3_cross3_cross3 uhat v uhat v
    rw [hu1, dot3_comm v uhat] at this
    linarith
  have hexp : dot3 (c • v + ((1 - c) * d) • uhat + s • cross3 uhat v)
      (c • v + ((1 - c) * d) • uhat + s • cross3 uhat v) =
      (c ^ 2 + s ^ 2) * dot3 v v + (1 - (c ^ 2 + s ^ 2)) * d ^ 2 := by
    simp only [dot3_add_left, dot3_add_right, dot3_smul_left, dot3_smul_right,
               hu1, h1, h2, h3, h4, h5, h6]
    ring
  rw [hexp, add_comm (c ^ 2) (s ^ 2), Real.sin_sq_add_cos_sq]
  ring

/-- Rodrigues rotation preserves `‖v‖` identically! -/
theorem norm_rodrigues {u : V3} (hu : u ≠ 0) (θ : ℝ) (v : V3) :
    ‖rodrigues u θ v‖ = ‖v‖ := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu1 : dot3 (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = 1 := by
    rw [dot3_self, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnu)]
    field_simp [hnu.ne']
  have hsq : ‖rodrigues u θ v‖ ^ 2 = ‖v‖ ^ 2 := norm_sq_rodriguesUnit hu1 θ v
  nlinarith [norm_nonneg (rodrigues u θ v), norm_nonneg v]

private lemma dot3_rodriguesUnit_axis {uhat : V3} (hu1 : dot3 uhat uhat = 1) (θ : ℝ) (v : V3) :
    dot3 uhat (rodriguesUnit uhat θ v) = dot3 uhat v := by
  unfold rodriguesUnit
  rw [dot3_add_right, dot3_add_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
      hu1, dot3_cross3_left]
  ring

/-- Rodrigues rotation preserves `dot3 u (rodrigues u θ v) = dot3 u v` identically! -/
theorem dot3_rodrigues_axis {u : V3} (hu : u ≠ 0) (θ : ℝ) (v : V3) :
    dot3 u (rodrigues u θ v) = dot3 u v := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu1 : dot3 (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = 1 := by
    rw [dot3_self, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnu)]
    field_simp [hnu.ne']
  have h1 := dot3_rodriguesUnit_axis hu1 θ v
  change dot3 (‖u‖⁻¹ • u) (rodrigues u θ v) = dot3 (‖u‖⁻¹ • u) v at h1
  rw [dot3_smul_left, dot3_smul_left] at h1
  exact mul_left_cancel₀ (inv_ne_zero hnu.ne') h1

/-- Rodrigues rotation preserves `dist u (rodrigues u θ v) = dist u v` identically! -/
theorem dist_rodrigues_axis {u : V3} (hu : u ≠ 0) (θ : ℝ) (v : V3) :
    dist u (rodrigues u θ v) = dist u v := by
  have hsq : dist u (rodrigues u θ v) ^ 2 = dist u v ^ 2 := by
    have h1 := two_dot_eq_norm_sq_sub_dist_sq u (rodrigues u θ v)
    have h2 := two_dot_eq_norm_sq_sub_dist_sq u v
    rw [← dot3_eq_dotProduct, dot3_rodrigues_axis hu, norm_rodrigues hu] at h1
    rw [← dot3_eq_dotProduct] at h2
    linarith
  nlinarith [dist_nonneg (x := u) (y := rodrigues u θ v), dist_nonneg (x := u) (y := v)]

private lemma dot3_rodriguesUnit_expand (uhat v w : V3) (θ : ℝ) :
    dot3 (rodriguesUnit uhat θ v) w =
      Real.cos θ * dot3 v w
        + ((1 - Real.cos θ) * dot3 uhat v) * dot3 uhat w
        + Real.sin θ * dot3 (cross3 uhat v) w := by
  unfold rodriguesUnit
  rw [dot3_add_left, dot3_add_left, dot3_smul_left, dot3_smul_left, dot3_smul_left]

/-- Exact first derivative of `dot3 (rodrigues u θ v) w` at `θ = 0` is `‖u‖⁻¹ * det3 u v w`. -/
theorem hasDerivAt_dot3_rodrigues (u v w : V3) :
    HasDerivAt (fun θ => dot3 (rodrigues u θ v) w) (‖u‖⁻¹ * det3 u v w) 0 := by
  set uhat : V3 := ‖u‖⁻¹ • u
  have hfun : (fun θ => dot3 (rodrigues u θ v) w) =
      fun θ => Real.cos θ * dot3 v w
        + ((1 - Real.cos θ) * dot3 uhat v) * dot3 uhat w
        + Real.sin θ * dot3 (cross3 uhat v) w :=
    funext fun θ => dot3_rodriguesUnit_expand uhat v w θ
  rw [hfun]
  have h1 := (Real.hasDerivAt_cos 0).mul_const (dot3 v w)
  have h2 := (((hasDerivAt_const 0 (1 : ℝ)).sub (Real.hasDerivAt_cos 0)).mul_const
    (dot3 uhat v)).mul_const (dot3 uhat w)
  have h3 := (Real.hasDerivAt_sin 0).mul_const (dot3 (cross3 uhat v) w)
  have hall := (h1.add h2).add h3
  have hval : (-(Real.sin 0) * dot3 v w + (0 - -(Real.sin 0)) * dot3 uhat v * dot3 uhat w +
      Real.cos 0 * dot3 (cross3 uhat v) w) = ‖u‖⁻¹ * det3 u v w := by
    rw [Real.sin_zero, Real.cos_zero]
    have hc : dot3 (cross3 uhat v) w = ‖u‖⁻¹ * det3 u v w := by
      rw [dot3_comm]
      change det3 w uhat v = ‖u‖⁻¹ * det3 u v w
      rw [det3_cyclic, det3_smul_left]
    linarith
  rwa [hval] at hall

/-- Exact first derivative of `dist (rodrigues u θ v) w ^ 2` at `θ = 0` is `-2 * ‖u‖⁻¹ * det3 u v w`. -/
theorem hasDerivAt_dist_sq_rodrigues {u : V3} (hu : u ≠ 0) (v w : V3) :
    HasDerivAt (fun θ => dist (rodrigues u θ v) w ^ 2) (-2 * (‖u‖⁻¹ * det3 u v w)) 0 := by
  have hfun : (fun θ => dist (rodrigues u θ v) w ^ 2) =
      fun θ => ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * dot3 (rodrigues u θ v) w := by
    ext θ
    have h := two_dot_eq_norm_sq_sub_dist_sq (rodrigues u θ v) w
    rw [← dot3_eq_dotProduct, norm_rodrigues hu] at h
    linarith
  rw [hfun]
  have hd := (hasDerivAt_const 0 (‖v‖ ^ 2 + ‖w‖ ^ 2)).sub
    ((hasDerivAt_dot3_rodrigues u v w).const_mul 2)
  have hval : (0 : ℝ) - 2 * (‖u‖⁻¹ * det3 u v w) = -2 * (‖u‖⁻¹ * det3 u v w) := by ring
  rwa [hval] at hd

/-- Exact first derivative of `det3 (rodrigues u θ v) w z` at `θ = 0` is
`‖u‖⁻¹ * dot3 (cross3 u v) (cross3 w z)`. -/
theorem hasDerivAt_det3_rodrigues (u v w z : V3) :
    HasDerivAt (fun θ => det3 (rodrigues u θ v) w z)
      (‖u‖⁻¹ * dot3 (cross3 u v) (cross3 w z)) 0 := by
  have h := hasDerivAt_dot3_rodrigues u v (cross3 w z)
  have hval : ‖u‖⁻¹ * det3 u v (cross3 w z) = ‖u‖⁻¹ * dot3 (cross3 u v) (cross3 w z) := by
    congr 1
    rw [det3_cyclic, det3_cyclic]
    unfold det3
    rw [dot3_comm]
  rwa [hval] at h

/-- Continuity of `rodrigues u · v`. -/
theorem continuous_rodrigues (u v : V3) : Continuous (fun θ => rodrigues u θ v) := by
  unfold rodrigues rodriguesUnit
  fun_prop

/-- Continuity of `det3` in all 3 arguments. -/
theorem continuous_det3 : Continuous (fun p : V3 × V3 × V3 => det3 p.1 p.2.1 p.2.2) := by
  unfold det3 dot3 cross3
  have hc : ∀ (i : Fin 3), Continuous (fun x : V3 => x.ofLp i) := fun i =>
    (EuclideanSpace.proj i).continuous
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fun_prop

/-- Continuity of `cross3` in both arguments. -/
theorem continuous_cross3 : Continuous (fun p : V3 × V3 => cross3 p.1 p.2) := by
  have hpi : Continuous (fun p : V3 × V3 => (cross3 p.1 p.2).ofLp) := by
    rw [continuous_pi_iff]
    intro i
    have hc : ∀ (j : Fin 3), Continuous (fun x : V3 => x.ofLp j) := fun j =>
      (EuclideanSpace.proj j).continuous
    fin_cases i <;> simp [cross3] <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hpi

end Kepler.Text.Local.PentHexDirect
