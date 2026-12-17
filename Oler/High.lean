module

public import Oler.Low

/-! High branch in Lemma 5.1. Instead of rounding six endpoint tests,
we majorize the cap and the required amount by affine functions on an
entire interval. The final comparison only splits at z = 12/25. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open Real

def u : ℝ := 33/100
def g (t : ℝ) : ℝ := rho*t^3/3 + (10553/100000)*t^2
def cap (l : ℝ) : ℝ := (1-(l^2 + u^2 - R^2)/(2*l*u))/2
def base : ℝ := 4*π*(g u - 3*R*(rho*u+21106/100000)*(u-(1-R))^2)
def ray (z : ℝ) : ℝ :=
  if z < 391/1000 then base-2*π*g u else base-4*π*cap (2*z)*(g u-g (2*z-R))

theorem g_bounds : 28433/1000000 ≤ g u ∧ g u ≤ 28434/1000000 := by
  unfold g u
  constructor <;> linarith [rho_bounds.1,rho_bounds.2]

theorem base_lower : 3324/10000 ≤ base := by
  obtain ⟨hl,hu⟩ := rho_bounds
  have hr : 0 < rho := by linarith
  have h : 3*R*(rho*u+21106/100000)*(u-(1-R))^2 ≤ 198/100000 := by
    unfold R u
    have h1 : 0 ≤ 33/100 - (1-rho/2) := by linarith
    calc
      _ ≤ (3:ℝ)*(1414214/1000000/2)*((1414214/1000000)*(33/100)+21106/100000)*
          (33/100-(1-(1414214/1000000)/2))^2 := by gcongr
      _ ≤ _ := by norm_num
  have h2 := sub_le_sub g_bounds.1 h
  unfold base
  calc
    _ ≤ 4*(31415926/10000000)*(28433/1000000 - 198/100000) := by norm_num
    _ ≤ _ := mul_le_mul (by linarith [pi_bounds.1]) h2 (by norm_num) (by positivity)

theorem cap_affine {z : ℝ} (hl : 391/1000 ≤ z) (hu : z ≤ 1/2) :
    0 ≤ cap (2*z) ∧ cap (2*z) ≤ 39/1000 + 12/5*(1/2-z) := by
  unfold cap u
  rw [R_sq]
  have hd : 0 < 2*(2*z)*(33/100) := by linarith
  have h1 : ((2*z)^2+(33/100)^2-1/2)/(2*(2*z)*(33/100)) ≤ 1 := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have h2 : 1-2*(39/1000 + 12/5*(1/2-z)) ≤
      ((2*z)^2+(33/100)^2-1/2)/(2*(2*z)*(33/100)) := by
    rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  constructor <;> linarith

theorem need_affine {z : ℝ} (hl : 391/1000 ≤ z) (hu : z ≤ 1/2) :
    1-W z + z/10 - cstar ≤ 3241/10000 - 13/10*(1/2-z) := by
  have hs := sq_sqrt (show 0 ≤ 1-z^2 by nlinarith)
  have ht : √(1-z^2) ≤ 86603/100000 + 59/100*(1/2-z) := by
    rw [sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_nonneg (1/2-z)]
  have he : eta z ≤ 1 := min_le_left _ _
  unfold W radius cstar
  nlinarith only [hs, ht, he, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu), hu]

theorem loss_bound {z : ℝ} (hl : 391/1000 ≤ z) (hu : z ≤ 1/2) :
    4*π*cap (2*z)*(g u-g (2*z-R)) ≤ 3324/10000 - (3241/10000 - 13/10*(1/2-z)) := by
  obtain ⟨hc,hc'⟩ := cap_affine hl hu
  obtain ⟨hr,hr'⟩ := rho_bounds
  have ht : 0 ≤ 2*z-R := by unfold R; linarith
  have hp : 0 ≤ rho := by linarith
  have hg : 0 ≤ g (2*z-R) := by unfold g; positivity
  have hpi : π ≤ 31416/10000 := by linarith [pi_bounds.2]
  have aux : ∀ d : ℝ, 0 ≤ d → g u-g (2*z-R) ≤ d →
      4*(31416/10000)*(39/1000+12/5*(1/2-z))*d ≤
        3324/10000 - (3241/10000 - 13/10*(1/2-z)) →
      4*π*cap (2*z)*(g u-g (2*z-R)) ≤ 3324/10000 - (3241/10000 - 13/10*(1/2-z)) := by
    intro d hd hd' hh
    refine le_trans ?_ hh
    apply le_trans (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 4*π*cap (2*z)))
    gcongr
  rcases le_total z (12/25) with h|h
  · exact aux (28434/1000000) (by norm_num) (by linarith [g_bounds.2]) (by linarith)
  · have hmin : 2528/10000 ≤ 2*z - R := by unfold R; linarith
    have hgb : 143/10000 ≤ g (2*z-R) := by
      unfold g
      calc
        _ ≤ ((1414213:ℝ)/1000000)*(2528/10000)^3/3 + (10553/100000)*(2528/10000)^2 := by norm_num
        _ ≤ _ := by gcongr
    exact aux (14134/1000000) (by norm_num) (by linarith [g_bounds.2]) (by linarith)

theorem high_compensation {z C E : ℝ} (hl : 355/1000 ≤ z) (hu : z ≤ 1/2)
    (hc : contactMin z ≤ C) (he : ray z ≤ E) : 1-W z + z/10 ≤ C+E := by
  have hc' := (contact_flat (show 2938/10000 ≤ z by linarith)).trans hc
  unfold ray at he
  split at he
  · have h1 : 2*π*g u ≤ 18/100 := by
      calc
        _ ≤ (2:ℝ)*(31416/10000)*(28434/1000000) := by
          apply le_trans (mul_le_mul_of_nonneg_left g_bounds.2 (by positivity : 0 ≤ 2*π))
          gcongr; linarith [pi_bounds.2]
        _ ≤ _ := by norm_num
    have h2 := deficit_bound (show 0 ≤ z by linarith) (by linarith)
    unfold cstar at hc'
    nlinarith [base_lower, show 0 ≤ z^4 by positivity]
  · rename_i h
    linarith [base_lower, need_affine (le_of_not_gt h) hu, loss_bound (le_of_not_gt h) hu]

/-- Scalar conclusion of Lemma 5.1. The only inputs beyond height are
the contact bound, nonnegativity, and the geometric estimates (5.2), (5.6). -/
theorem compensation {z C E : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/2)
    (hc : contactMin z ≤ C) (he : 0 ≤ E)
    (hv : 23205/100000 ≤ z → z ≤ 355/1000 → lens z ≤ E)
    (hr : 355/1000 ≤ z → ray z ≤ E) :
    1-W z + z/10 ≤ C+E := by
  rcases le_total z (355/1000) with h|h
  · exact low_compensation hz h hc he (fun h1 => hv h1 h)
  · exact high_compensation h hu hc (hr h)
end Oler
