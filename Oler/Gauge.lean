module

public import Oler.Variation
public import Mathlib.Analysis.Convex.Gauge

/-! Convex gauge and its symmetric second difference, at arbitrary
boundary points including singular ones. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler

open MeasureTheory Real Set Metric

structure Round (K : Set Space) (r s : ℝ) where
  body : Body K
  center : Space
  pos : 0 < r
  lt : r < s
  inner : closedBall center r ⊆ K
  outer : K ⊆ closedBall center s

namespace Round
variable {K : Set Space} {r s : ℝ} (k : Round K r s)

def A := (fun x => k.center + x) ⁻¹' K
def j := gauge k.A

theorem inner_ball : ball (0:Space) r ⊆ k.A := by
  intro z hz
  exact k.inner (by simpa [mem_closedBall,dist_eq_norm] using (mem_ball.mp hz).le)

theorem zero_mem : k.A ∈ nhds 0 := Filter.mem_of_superset (ball_mem_nhds _ k.pos) k.inner_ball

theorem convex : Convex ℝ k.A := k.body.2.1.translate_preimage_right k.center

theorem lip (x y : Space) : |k.j x-k.j y| ≤ dist x y / r := by
  let a : NNReal := ⟨r,k.pos.le⟩
  have hl := k.convex.lipschitzWith_gauge (r := a) (show 0 < a from k.pos) k.inner_ball
  have hh := lipschitzWith_iff_dist_le_mul.mp hl x y
  rw [NNReal.coe_inv,Real.dist_eq] at hh
  rw [div_eq_inv_mul]
  exact hh

theorem continuous : Continuous k.j := continuous_gauge k.convex k.zero_mem
theorem add (x y : Space) : k.j (x+y) ≤ k.j x + k.j y :=
  gauge_add_le k.convex (absorbent_nhds_zero k.zero_mem) x y

theorem scale {a : ℝ} (ha : 0 ≤ a) (x) : k.j (a • x) = a * k.j x :=
  gauge_smul_of_nonneg ha x

theorem one {x} (hx : x ∈ frontier K) : k.j (x-k.center) = 1 := by
  apply (gauge_eq_one_iff_mem_frontier k.convex k.zero_mem).mpr
  change x-k.center ∈ frontier ((Homeomorph.addLeft k.center) ⁻¹' K)
  rw [← Homeomorph.preimage_frontier,mem_preimage]
  simpa using hx

theorem bounded {x} (hx : x ∈ frontier K) : ‖x-k.center‖ ≤ s := by
  rw [← dist_eq_norm]
  exact k.outer (k.body.1.isClosed.frontier_subset hx)

def second (x u : Space) := k.j (x+u) + k.j (x-u) - 2*k.j x

theorem second_nonneg (x u) : 0 ≤ k.second x u := by
  have hh := k.add (x+u) (x-u)
  rw [show x+u+(x-u) = (2:ℝ) • x by module,k.scale (by norm_num)] at hh
  exact sub_nonneg.mpr hh

theorem second_scale {a : ℝ} (ha : a ∈ Icc (1:ℝ) 2) (x u) :
    k.second x u ≤ k.second (a • x) ((2:ℝ) • u) := by
  have h₁ := k.add (a • x + (2:ℝ) • u) ((2-a) • x)
  have h₂ := k.add (a • x - (2:ℝ) • u) ((2-a) • x)
  rw [show a • x + (2:ℝ) • u + (2-a) • x = (2:ℝ) • (x+u) by module,
    k.scale (by norm_num),k.scale (sub_nonneg.mpr ha.2)] at h₁
  rw [show a • x - (2:ℝ) • u + (2-a) • x = (2:ℝ) • (x-u) by module,
    k.scale (by norm_num),k.scale (sub_nonneg.mpr ha.2)] at h₂
  rw [second,second,k.scale (by linarith [ha.1] : 0 ≤ a)]
  have h₃ := k.second_nonneg x u
  unfold second at h₃
  linarith only [h₁,h₂,h₃]

end Round
end Oler
