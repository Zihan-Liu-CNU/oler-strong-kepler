module

public import Oler.Base
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! Exact real inequalities for (2.2)–(2.3). The cosine bounds use
alternating Taylor polynomials proved in mathlib. No external oracle. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Oler
open Real

def rho := √2
def R := rho/2
def omega0 := 3 * arccos (1/3) - π
def b := (6*omega0 - π)/(3*(4*π - 20*omega0))
def tau := (rho*R^3/3 - (1+12*b)/(4*π))/R^2

theorem rho_bounds : 1414213/1000000 < rho ∧ rho < 1414214/1000000 := by
  unfold rho
  have hs := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor <;> nlinarith [sqrt_nonneg 2]
theorem rho_sq : rho^2 = 2 := sq_sqrt (by norm_num)
theorem R_eq : R = 1/√2 := by
  change rho / 2 = 1/rho
  have hh : 0 < rho := by linarith [rho_bounds.1]
  field_simp
  linarith [rho_sq]
theorem R_sq : R^2 = 1/2 := by unfold R; nlinarith [rho_sq]
theorem pi_bounds : 31415926/10000000 < π ∧ π < 31415927/10000000 := by
  have lo := pi_gt_d20
  have hi := pi_lt_d20
  norm_num at lo hi
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem dihedral_bounds :
    12309593/10000000 < arccos (1/3) ∧ arccos (1/3) < 12309595/10000000 := by
  have he : cos (arccos (1/3)) = 1/3 := cos_arccos (by norm_num) (by norm_num)
  constructor
  · have h := Real.sum_lt_cos (x := 12309593/10000000) (by norm_num) (n := 6)
      (by decide) (by decide)
    norm_num [Finset.sum_range_succ] at h
    by_contra! hn
    have hh := cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_gt_three]) hn
    linarith
  · have h := Real.cos_lt_sum (x := 12309595/10000000) (by norm_num) (n := 7)
      (by decide) (by decide)
    norm_num [Finset.sum_range_succ] at h
    by_contra! hn
    have hh := cos_le_cos_of_nonneg_of_le_pi (by norm_num) (arccos_le_pi _) hn
    linarith

theorem b_bounds : 3594/100000 < b ∧ b < 35943/1000000 := by
  obtain ⟨h1,h2⟩ := dihedral_bounds
  obtain ⟨h3,h4⟩ := pi_bounds
  unfold b omega0
  have h : 0 < 3 * (4*π - 20*(3*arccos (1/3)-π)) := by linarith
  rw [lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith

theorem tau_lower : 10553/100000 < tau := by
  have h : rho*R^3 = 1/2 := by
    calc
      _ = (rho*R) * R^2 := by ring
      _ = 1/2 := by rw [R_sq]; unfold R; nlinarith [rho_sq]
  unfold tau
  rw [h, R_sq]
  have hm : (1+12*b)/(4*π) < 1/6 - (10553/100000)/2 := by
    rw [div_lt_iff₀ (by positivity : 0 < 4*π)]
    linarith [b_bounds.2, pi_bounds.1]
  linarith

theorem contact_constant : 194076/1000000 < 27/5*b := by
  linarith [b_bounds.1]
end Oler
