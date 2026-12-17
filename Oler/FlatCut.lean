module

public import Oler.Remainder

/-! Exact depth on trimmed prisms: the core begins at height 3B. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

theorem moved (x : Space) (a : ℝ) : ∃ y, level y = level x + a ∧ dist y x = |a| := by
  obtain ⟨p,rfl⟩ := Euclid.splitSpace.symm.surjective x
  refine ⟨loc (p.1+a,p.2),?_,?_⟩
  · rw [level_loc]; rfl
  change dist (loc (p.1+a,p.2)) (loc p) = _
  rw [dist_eq_norm,loc_dist,d2,add_sub_cancel_left,sub_self,norm_zero,zero_pow (by decide),
    add_zero,Real.sqrt_sq_eq_abs]

theorem inner_le {K : Set Space} {t : ℝ} {X : Finset Space}
    (c : CoreCut K t X) (h : ∀ y ∈ dilate K t, 0 ≤ level y)
    {x} (hx : x ∈ c.innerSet) : c.H ≤ level x := by
  by_contra! hn
  let r := (c.H+level x)/2
  have h₀ : 0 < r := by unfold r;linarith [h x (c.subset hx),c.positive]
  obtain ⟨y,he,hy⟩ := moved x (-r)
  rw [abs_neg,abs_of_pos h₀] at hy
  have hh : y ∉ interior (dilate K t) := by
    intro hm
    unfold r at he
    linarith [h y (interior_subset hm)]
  obtain ⟨z,hz,hf⟩ := cross_frontier c.compact.isClosed
    (convex_closedBall x r).isPreconnected (mem_closedBall_self h₀.le)
    (mem_closedBall.mpr hy.le) (c.subset hx) hh
  have h₁ := hx.2.trans (infDist_le_dist_of_mem hf)
  rw [dist_comm] at h₁
  have h₂ := mem_closedBall.mp hz
  unfold r at h₂
  linarith

theorem ball_inner {K : Set Space} {t : ℝ} {X : Finset Space}
    (c : CoreCut K t X) {x} (h : ball x c.H ⊆ dilate K t) : x ∈ c.innerSet := by
  refine ⟨h (mem_ball_self c.positive),?_⟩
  have hf : (frontier (dilate K t)).Nonempty := nonempty_frontier_iff.mpr
    ⟨(c.body.2.2.mono interior_subset).image _,c.compact.ne_univ⟩
  change c.H ≤ infDist x (frontier (dilate K t))
  apply le_of_not_gt
  intro hh'
  obtain ⟨y,hy,h'⟩ := (infDist_lt_iff hf).mp hh'
  rw [dist_comm] at h'
  exact hy.2 (interior_maximal h isOpen_ball (mem_ball.mpr h'))

namespace System
variable {K K' : Set Space} (D : System K) {i : Wall} {t B : ℝ}

theorem half (ht : 0 < t) (hi : i ∈ D.walls) {x}
    (hx : i.frame t x ∈ dilate K t) : 0 ≤ level x := by
  rw [← i.at_frame t];exact (D.scaled ht _).mp hx _ hi

theorem inside (ht : 0 < t) (hb : 1 ≤ B)
    (x) (hx : x ∈ prism (D.base B t i) B) (h : 0 ≤ level x) :
    i.frame t x ∈ dilate K t := by
  rw [D.scaled ht]
  intro j hj
  by_cases hn : i = j
  · rwa [← hn,i.at_frame]
  linarith [D.other hx.1 hj hn,hx.2]

theorem flat {t' : ℝ} {X : Finset Space} (c : CoreCut K' t' X)
    (ht : 0 < t) (hb : 1 ≤ B) (hi : i ∈ D.walls) (he : dilate K' t' = i.frame t ⁻¹' dilate K t)
    (hd : c.H = 3*B) : Flat c.innerSet (D.base B t i) B := by
  have hu {x} (hx : x ∈ c.innerSet) : 3*B ≤ level x := by
    rw [← hd]
    exact inner_le c (by rw [he];exact fun _ h => D.half ht hi h) hx
  refine ⟨fun _ h => lt_of_lt_of_le (by linarith) (hu h),?_⟩
  intro x hx hn
  refine ⟨hu,fun hz => ball_inner c ?_⟩
  rw [he]
  intro y hy
  rw [mem_ball,hd] at hy
  rw [Set.mem_preimage,D.scaled ht]
  intro j hj
  have h := abs_le.mp ((j.lip t (i.frame t y) (i.frame t x)).trans
    (by rw [(i.frame t).dist_eq];exact hy.le : dist (i.frame t y) (i.frame t x) ≤ 3*B))
  by_cases h' : i = j
  · rw [← h'] at h ⊢
    rw [i.at_frame t x] at h
    linarith
  linarith [D.other hx hj h']
end System
end Oler.Facets
