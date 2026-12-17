/-
  Kepler.Text.LP.GeoCore.LpRealConstBounds — High-precision (18-digit)
  kernel brackets for the transcendental LP constants `π`, `sol0`,
  `sol0 / π`, `rho(2.18)`, and `√8`, plus the monotone floor/ceil
  coincidence lemmas that dissolve U1 finding D1 without perturbing the
  geometric point (lane `lp-hlp-ck23-modelsat-w1`, 2026-12-08).

  Key theorems:
  * `sin_taylor_bounds` / `cos_taylor_bounds` — inductive alternating Taylor
    brackets for all degrees `n : ℕ` on `[0, ∞)`;
  * `arcsin_third_bounds_d18` — `arcsin(1/3) ∈ (0.339836909454121937, 0.339836909454121938)`;
  * `sol0_bounds_d18` — `sol0 ∈ (0.551285598432530805, 0.551285598432530811)`
    (and `sol0M_lt_sol0`, closing U1 TODO `SOL0M-LT`);
  * `lpConst1_bounds_d18` — `sol0 / π ∈ (0.175479656091821808, 0.175479656091821813)`;
  * `lpRho218_bounds_d18` — `1 + (sol0/π)*(9/26) ∈ (1.060742957877938318, 1.060742957877938320)`;
  * `sqrt8_bounds_d18` — `√8 ∈ (2.828427124746190097, 2.828427124746190098)`;
  * `floor_eq_rat_of_bounds` / `ceil_eq_rat_of_bounds` — monotone bracket
    transport for `Int.floor` / `Int.ceil`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoPoint
public import Kepler.LP.Model.RealSem

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.RealConst

open Kepler.Text Kepler.Text.LP.G5 Kepler.Text.LP.GeoCore.Point

/-! ## §1 Inductive alternating Taylor brackets for `sin` and `cos` on `[0, ∞)` -/

/-- Partial sum of the cosine Taylor series up to term `n` (degree `2n`). -/
noncomputable def cosPartial : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, t => cosPartial n t + (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)

/-- Partial sum of the sine Taylor series up to term `n` (degree `2n + 1`). -/
noncomputable def sinPartial : ℕ → ℝ → ℝ
  | 0, t => t
  | n + 1, t => sinPartial n t + (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ)

private theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hge : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) :
    f 0 ≤ f t := by
  have hC : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hD : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hC.continuousOn hD.differentiableOn
      (fun x hx => by
        rw [(hd x).deriv]
        exact hge x (le_of_lt (by simpa [interior_Ici, Set.mem_Ioi] using hx)))
  exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

private theorem le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hle : ∀ x : ℝ, 0 ≤ x → f' x ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ f 0 := by
  have hC : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hD : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have ha : AntitoneOn f (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ)) hC.continuousOn hD.differentiableOn
      (fun x hx => by
        rw [(hd x).deriv]
        exact hle x (le_of_lt (by simpa [interior_Ici, Set.mem_Ioi] using hx)))
  exact ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

private theorem hasDerivAt_sinPartial (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => sinPartial n t) (cosPartial n x) x := by
  induction n with
  | zero =>
    exact hasDerivAt_id' x
  | succ n ih =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * (n + 1) + 1))
        (((2 * (n + 1) + 1 : ℕ) : ℝ) * x ^ (2 * (n + 1))) x :=
      hasDerivAt_pow (2 * (n + 1) + 1) x
    have hterm : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ))
        ((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) x := by
      have h1 := (hpow.const_mul ((-1 : ℝ) ^ (n + 1))).div_const (((2 * (n + 1) + 1).factorial : ℝ))
      have hfac : ((2 * (n + 1) + 1).factorial : ℝ)
          = ((2 * (n + 1) + 1 : ℕ) : ℝ) * ((2 * (n + 1)).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hnz : (((2 * (n + 1) + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have heq : (-1 : ℝ) ^ (n + 1) * (↑(2 * (n + 1) + 1) * x ^ (2 * (n + 1))) /
            ↑(2 * (n + 1) + 1).factorial
          = (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / ↑(2 * (n + 1)).factorial := by
        rw [hfac]; field_simp [hnz]
      rw [heq] at h1
      exact h1
    exact ih.add hterm

private theorem hasDerivAt_cosPartial_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => cosPartial (n + 1) t) (-sinPartial n x) x := by
  induction n with
  | zero =>
    have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + (-1 : ℝ) ^ 1 * t ^ 2 / ((2 : ℕ).factorial : ℝ))
        (0 + (-1 : ℝ) ^ 1 * (2 * x ^ 1) / ((2 : ℕ).factorial : ℝ)) x :=
      (hasDerivAt_const x (1 : ℝ)).add (((hasDerivAt_pow 2 x).const_mul _).div_const _)
    have h2 : (0 + (-1 : ℝ) ^ 1 * (2 * x ^ 1) / ((2 : ℕ).factorial : ℝ)) = -x := by
      rw [show (2 : ℕ).factorial = 2 by rfl]; push_cast; ring
    rw [h2] at h1
    exact h1
  | succ n ih =>
    have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * (n + 2)))
        (((2 * (n + 2) : ℕ) : ℝ) * x ^ (2 * (n + 1) + 1)) x := by
      have := hasDerivAt_pow (2 * (n + 2)) x
      simpa [show 2 * (n + 2) - 1 = 2 * (n + 1) + 1 by omega] using this
    have hterm : HasDerivAt
        (fun t : ℝ => (-1 : ℝ) ^ (n + 2) * t ^ (2 * (n + 2)) / ((2 * (n + 2)).factorial : ℝ))
        (-((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ))) x := by
      have h1 := (hpow.const_mul ((-1 : ℝ) ^ (n + 2))).div_const (((2 * (n + 2)).factorial : ℝ))
      have hfac : ((2 * (n + 2)).factorial : ℝ)
          = ((2 * (n + 2) : ℕ) : ℝ) * ((2 * (n + 1) + 1).factorial : ℝ) := by
        have : 2 * (n + 2) = (2 * (n + 1) + 1) + 1 := by omega
        rw [this, Nat.factorial_succ]; push_cast; ring
      have hnz : (((2 * (n + 2) : ℕ) : ℝ)) ≠ 0 := by positivity
      have heq : (-1 : ℝ) ^ (n + 2) * (↑(2 * (n + 2)) * x ^ (2 * (n + 1) + 1)) /
            ↑(2 * (n + 2)).factorial
          = -((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ↑(2 * (n + 1) + 1).factorial) := by
        rw [hfac, pow_succ]; field_simp [hnz]
      rw [heq] at h1
      exact h1
    have hsum := ih.add hterm
    have heq2 : -sinPartial n x +
        -((-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ↑(2 * (n + 1) + 1).factorial)
        = -sinPartial (n + 1) x := by
      rw [sinPartial]; ring
    rw [heq2] at hsum
    exact hsum

private theorem cosPartial_zero (n : ℕ) : cosPartial n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold cosPartial
    rw [ih, zero_pow (by omega : 2 * (n + 1) ≠ 0)]
    ring

private theorem sinPartial_zero (n : ℕ) : sinPartial n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sinPartial
    rw [ih, zero_pow (by omega : 2 * (n + 1) + 1 ≠ 0)]
    ring

/-- Alternating Taylor bounds for `sin` and `cos` for all `k : ℕ` and `t ≥ 0`:
even index `2k` gives upper bounds, odd index `2k + 1` gives lower bounds. -/
theorem trig_taylor_bounds (k : ℕ) :
    ∀ t : ℝ, 0 ≤ t →
      Real.cos t ≤ cosPartial (2 * k) t ∧
      Real.sin t ≤ sinPartial (2 * k) t ∧
      cosPartial (2 * k + 1) t ≤ Real.cos t ∧
      sinPartial (2 * k + 1) t ≤ Real.sin t := by
  induction k with
  | zero =>
    have hc1 : ∀ t : ℝ, 0 ≤ t → cosPartial 1 t ≤ Real.cos t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonneg (f := fun s => Real.cos s - cosPartial 1 s)
        (fun x => (Real.hasDerivAt_cos x).sub (hasDerivAt_cosPartial_succ 0 x))
        (fun x hx => by have := Real.sin_le hx; simp only [sinPartial]; linarith) ht
      simp only [Real.cos_zero, cosPartial_zero, sub_self] at h0
      linarith
    have hs1 : ∀ t : ℝ, 0 ≤ t → sinPartial 1 t ≤ Real.sin t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonneg (f := fun s => Real.sin s - sinPartial 1 s)
        (fun x => (Real.hasDerivAt_sin x).sub (hasDerivAt_sinPartial 1 x))
        (fun x hx => by linarith [hc1 x hx]) ht
      simp only [Real.sin_zero, sinPartial_zero, sub_self] at h0
      linarith
    intro t ht
    exact ⟨by simpa [cosPartial] using Real.cos_le_one t,
           by simpa [sinPartial] using Real.sin_le ht,
           hc1 t ht, hs1 t ht⟩
  | succ k ih =>
    have hc_even : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ cosPartial (2 * (k + 1)) t := fun t ht => by
      have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hidx]
      have h0 := le_of_hasDerivAt_nonpos (f := fun s => Real.cos s - cosPartial ((2 * k + 1) + 1) s)
        (fun x => (Real.hasDerivAt_cos x).sub (hasDerivAt_cosPartial_succ (2 * k + 1) x))
        (fun x hx => by linarith [(ih x hx).2.2.2]) ht
      simp only [Real.cos_zero, cosPartial_zero, sub_self] at h0
      linarith
    have hs_even : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ sinPartial (2 * (k + 1)) t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonpos (f := fun s => Real.sin s - sinPartial (2 * (k + 1)) s)
        (fun x => (Real.hasDerivAt_sin x).sub (hasDerivAt_sinPartial (2 * (k + 1)) x))
        (fun x hx => by linarith [hc_even x hx]) ht
      simp only [Real.sin_zero, sinPartial_zero, sub_self] at h0
      linarith
    have hc_odd : ∀ t : ℝ, 0 ≤ t → cosPartial (2 * (k + 1) + 1) t ≤ Real.cos t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonneg (f := fun s => Real.cos s - cosPartial (2 * (k + 1) + 1) s)
        (fun x => (Real.hasDerivAt_cos x).sub (hasDerivAt_cosPartial_succ (2 * (k + 1)) x))
        (fun x hx => by linarith [hs_even x hx]) ht
      simp only [Real.cos_zero, cosPartial_zero, sub_self] at h0
      linarith
    have hs_odd : ∀ t : ℝ, 0 ≤ t → sinPartial (2 * (k + 1) + 1) t ≤ Real.sin t := fun t ht => by
      have h0 := le_of_hasDerivAt_nonneg (f := fun s => Real.sin s - sinPartial (2 * (k + 1) + 1) s)
        (fun x => (Real.hasDerivAt_sin x).sub (hasDerivAt_sinPartial (2 * (k + 1) + 1) x))
        (fun x hx => by linarith [hc_odd x hx]) ht
      simp only [Real.sin_zero, sinPartial_zero, sub_self] at h0
      linarith
    intro t ht
    exact ⟨hc_even t ht, hs_even t ht, hc_odd t ht, hs_odd t ht⟩

/-! ## §2 18-digit brackets for `π`, `arcsin(1/3)`, `sol0`, `sol0/π`, `rho218`, `√8` -/

/-- Exact rational endpoints (20-digit `π` from Mathlib, 18-digit derived). -/
def piLoQ : ℚ := 3.14159265358979323846
def piHiQ : ℚ := 3.14159265358979323847
def sol0LoQ : ℚ := 0.551285598432530805
def sol0HiQ : ℚ := 0.551285598432530811
def spiLoQ : ℚ := 0.175479656091821808
def spiHiQ : ℚ := 0.175479656091821813
def r218LoQ : ℚ := 1.060742957877938318
def r218HiQ : ℚ := 1.060742957877938320
def s8LoQ : ℚ := 2.828427124746190097
def s8HiQ : ℚ := 2.828427124746190098

/-- True real `rho(2.18) = 1 + (sol0 / π) * (9 / 26)`. -/
noncomputable def lpRho218 : ℝ := 1 + lpConst1 * (9 / 26 : ℝ)

theorem pi_bounds_d20 : (piLoQ : ℝ) < Real.pi ∧ Real.pi < (piHiQ : ℝ) := by
  have h1 : ((piLoQ : ℚ) : ℝ) = 3.14159265358979323846 := by unfold piLoQ; norm_num
  have h2 : ((piHiQ : ℚ) : ℝ) = 3.14159265358979323847 := by unfold piHiQ; norm_num
  rw [h1, h2]
  exact ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩

/-- 18-digit bracket for `arcsin(1/3)` via degree-17 upper / degree-15 lower
sine Taylor polynomials (`trig_taylor_bounds 4` / `trig_taylor_bounds 3`). -/
theorem arcsin_third_bounds_d18 :
    (0.339836909454121937 : ℝ) < Real.arcsin (1 / 3) ∧
      Real.arcsin (1 / 3) < (0.339836909454121938 : ℝ) := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  set a := Real.arcsin (1 / 3) with ha
  have hamem : a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have ht1 : (0.339836909454121937 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have ht2 : (0.339836909454121938 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have hsa : Real.sin a = 1 / 3 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hup := (trig_taylor_bounds 4 0.339836909454121937 (by norm_num)).2.1
  have hlo := (trig_taylor_bounds 3 0.339836909454121938 (by norm_num)).2.2.2
  have hnum_up : sinPartial (2 * 4) (0.339836909454121937 : ℝ) < 1 / 3 := by
    norm_num [sinPartial, Nat.factorial]
  have hnum_lo : (1 / 3 : ℝ) < sinPartial (2 * 3 + 1) (0.339836909454121938 : ℝ) := by
    norm_num [sinPartial, Nat.factorial]
  have hlt1 : Real.sin 0.339836909454121937 < Real.sin a := by rw [hsa]; linarith
  have hlt2 : Real.sin a < Real.sin 0.339836909454121938 := by rw [hsa]; linarith
  exact ⟨(Real.strictMonoOn_sin.lt_iff_lt ht1 hamem).mp hlt1,
    (Real.strictMonoOn_sin.lt_iff_lt hamem ht2).mp hlt2⟩

/-- 18-digit bracket for `sol0 = 3 * arccos(1/3) - π`. -/
theorem sol0_bounds_d18 : (sol0LoQ : ℝ) < sol0 ∧ sol0 < (sol0HiQ : ℝ) := by
  obtain ⟨ha1, ha2⟩ := arcsin_third_bounds_d18
  obtain ⟨hp1, hp2⟩ := pi_bounds_d20
  have heq : sol0 = Real.pi / 2 - 3 * Real.arcsin (1 / 3) := by
    unfold sol0
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    ring
  have h1 : ((piLoQ : ℚ) : ℝ) = 3.14159265358979323846 := by unfold piLoQ; norm_num
  have h2 : ((piHiQ : ℚ) : ℝ) = 3.14159265358979323847 := by unfold piHiQ; norm_num
  have h3 : ((sol0LoQ : ℚ) : ℝ) = 0.551285598432530805 := by unfold sol0LoQ; norm_num
  have h4 : ((sol0HiQ : ℚ) : ℝ) = 0.551285598432530811 := by unfold sol0HiQ; norm_num
  rw [heq, h3, h4]
  rw [h1] at hp1; rw [h2] at hp2
  constructor <;> linarith

/-- Closes U1 TODO `SOL0M-LT`: `(sol0M : ℝ) < sol0`. -/
theorem sol0M_lt_sol0 : ((sol0M : ℚ) : ℝ) < sol0 := by
  have h := sol0_bounds_d18.1
  have hcast : ((sol0M : ℚ) : ℝ) < ((sol0LoQ : ℚ) : ℝ) := by
    unfold sol0M sol0LoQ; norm_num
  linarith

/-- Clean proof that `0 < sol0` and `0 ≤ lpConst1`. -/
theorem sol0_pos_clean : (0 : ℝ) < sol0 := by
  have h := sol0_bounds_d18.1
  have h0 : (0 : ℝ) < ((sol0LoQ : ℚ) : ℝ) := by unfold sol0LoQ; norm_num
  linarith

theorem lpConst1_nonneg_clean : (0 : ℝ) ≤ lpConst1 :=
  div_nonneg (le_of_lt sol0_pos_clean) (le_of_lt Real.pi_pos)

/-- 18-digit bracket for `lpConst1 = sol0 / π`. -/
theorem lpConst1_bounds_d18 : (spiLoQ : ℝ) < lpConst1 ∧ lpConst1 < (spiHiQ : ℝ) := by
  obtain ⟨hs1, hs2⟩ := sol0_bounds_d18
  obtain ⟨hp1, hp2⟩ := pi_bounds_d20
  have hp_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  unfold lpConst1
  constructor
  · rw [lt_div_iff₀ hp_pos]
    have hmul : ((spiLoQ : ℚ) : ℝ) * Real.pi < ((spiLoQ : ℚ) : ℝ) * ((piHiQ : ℚ) : ℝ) :=
      mul_lt_mul_of_pos_left hp2 (by unfold spiLoQ; norm_num)
    have hrat : ((spiLoQ : ℚ) : ℝ) * ((piHiQ : ℚ) : ℝ) ≤ ((sol0LoQ : ℚ) : ℝ) := by
      unfold spiLoQ piHiQ sol0LoQ; norm_num
    linarith
  · rw [div_lt_iff₀ hp_pos]
    have hmul : ((spiHiQ : ℚ) : ℝ) * ((piLoQ : ℚ) : ℝ) < ((spiHiQ : ℚ) : ℝ) * Real.pi :=
      mul_lt_mul_of_pos_left hp1 (by unfold spiHiQ; norm_num)
    have hrat : ((sol0HiQ : ℚ) : ℝ) ≤ ((spiHiQ : ℚ) : ℝ) * ((piLoQ : ℚ) : ℝ) := by
      unfold sol0HiQ spiHiQ piLoQ; norm_num
    linarith

/-- 18-digit bracket for `lpRho218 = 1 + (sol0 / π) * (9 / 26)`. -/
theorem lpRho218_bounds_d18 : (r218LoQ : ℝ) < lpRho218 ∧ lpRho218 < (r218HiQ : ℝ) := by
  obtain ⟨h1, h2⟩ := lpConst1_bounds_d18
  unfold lpRho218
  have hlo : ((r218LoQ : ℚ) : ℝ) ≤ 1 + ((spiLoQ : ℚ) : ℝ) * (9 / 26 : ℝ) := by
    unfold r218LoQ spiLoQ; norm_num
  have hhi : 1 + ((spiHiQ : ℚ) : ℝ) * (9 / 26 : ℝ) ≤ ((r218HiQ : ℚ) : ℝ) := by
    unfold r218HiQ spiHiQ; norm_num
  constructor <;> linarith

/-- 18-digit bracket for `√8`. -/
theorem sqrt8_bounds_d18 : (s8LoQ : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < (s8HiQ : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by unfold s8LoQ; norm_num)]
    unfold s8LoQ; norm_num
  · rw [Real.sqrt_lt' (by unfold s8HiQ; norm_num)]
    unfold s8HiQ; norm_num

/-! ## §3 Monotone floor/ceil coincidence helpers -/

/-- If `a ≤ x ≤ b` with `a, b, q : ℚ` and `⌊a⌋ = ⌊q⌋ = ⌊b⌋`, then `⌊x⌋ = ⌊(q : ℝ)⌋`. -/
theorem floor_eq_rat_of_bounds {x : ℝ} {a b q : ℚ}
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hfa : Int.floor a = Int.floor q) (hfb : Int.floor b = Int.floor q) :
    Int.floor x = Int.floor (q : ℝ) := by
  rw [Rat.floor_cast]
  have h1 : Int.floor a ≤ Int.floor x := by
    have := Int.floor_mono hax; rwa [Rat.floor_cast] at this
  have h2 : Int.floor x ≤ Int.floor b := by
    have := Int.floor_mono hxb; rwa [Rat.floor_cast] at this
  omega

/-- If `a ≤ x ≤ b` with `a, b, q : ℚ` and `⌈a⌉ = ⌈q⌉ = ⌈b⌉`, then `⌈x⌉ = ⌈(q : ℝ)⌉`. -/
theorem ceil_eq_rat_of_bounds {x : ℝ} {a b q : ℚ}
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hca : Int.ceil a = Int.ceil q) (hcb : Int.ceil b = Int.ceil q) :
    Int.ceil x = Int.ceil (q : ℝ) := by
  rw [Rat.ceil_cast]
  have h1 : Int.ceil a ≤ Int.ceil x := by
    have := Int.ceil_mono hax; rwa [Rat.ceil_cast] at this
  have h2 : Int.ceil x ≤ Int.ceil b := by
    have := Int.ceil_mono hxb; rwa [Rat.ceil_cast] at this
  omega

/-- Scaled coefficient floor agreement across `p ∈ {3,4,5,6,7}`. -/
theorem floor_scale_eq_of_bounds {x : ℝ} {a b q : ℚ} {p : Nat}
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hfa : Int.floor (a * q10 p) = Int.floor (q * q10 p))
    (hfb : Int.floor (b * q10 p) = Int.floor (q * q10 p)) :
    Int.floor (x * q10R p) = Int.floor ((q : ℝ) * q10R p) := by
  have hq : q10R p = ((q10 p : ℚ) : ℝ) := by
    simp [q10R, q10, Rat.cast_pow, Rat.cast_ofNat]
  have hq0 : (0 : ℝ) ≤ q10R p := by unfold q10R; positivity
  rw [hq, ← Rat.cast_mul]
  exact floor_eq_rat_of_bounds
    (by rw [Rat.cast_mul, ← hq]; exact mul_le_mul_of_nonneg_right hax hq0)
    (by rw [Rat.cast_mul, ← hq]; exact mul_le_mul_of_nonneg_right hxb hq0)
    hfa hfb

/-- Scaled RHS ceil agreement across `p ∈ {3,4,5,6,7}`. -/
theorem ceil_scale_eq_of_bounds {x : ℝ} {a b q : ℚ} {mul p : Nat}
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hca : Int.ceil (a * q10 p * q10 (p * mul)) = Int.ceil (q * q10 p * q10 (p * mul)))
    (hcb : Int.ceil (b * q10 p * q10 (p * mul)) = Int.ceil (q * q10 p * q10 (p * mul))) :
    Int.ceil (x * q10R p * q10R (p * mul)) = Int.ceil ((q : ℝ) * q10R p * q10R (p * mul)) := by
  have hq1 : q10R p = ((q10 p : ℚ) : ℝ) := by
    simp [q10R, q10, Rat.cast_pow, Rat.cast_ofNat]
  have hq2 : q10R (p * mul) = ((q10 (p * mul) : ℚ) : ℝ) := by
    simp [q10R, q10, Rat.cast_pow, Rat.cast_ofNat]
  have h01 : (0 : ℝ) ≤ q10R p := by unfold q10R; positivity
  have h02 : (0 : ℝ) ≤ q10R (p * mul) := by unfold q10R; positivity
  rw [hq1, hq2, ← Rat.cast_mul, ← Rat.cast_mul]
  exact ceil_eq_rat_of_bounds
    (by
      rw [Rat.cast_mul, Rat.cast_mul, ← hq1, ← hq2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hax h01) h02)
    (by
      rw [Rat.cast_mul, Rat.cast_mul, ← hq1, ← hq2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxb h01) h02)
    hca hcb

/-! ## §4 Axiom probes -/


end Kepler.Text.LP.GeoCore.RealConst
