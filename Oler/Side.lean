module

public import Oler.Foot
public import Oler.Frame

/-! Local finiteness and the ordinary, untruncated common face. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace Oler
open Set Metric Filter Topology

theorem local_finite {X : Set Point} (hx : Packing X) (p : Point) (L : ℝ) :
    {q | q ∈ X ∧ d2 q p ≤ L^2}.Finite := by
  classical
  let S := {q | q ∈ X ∧ d2 q p ≤ L^2}
  let f := Euclid.splitSpace.symm
  have dis (a b : Point) : d2 a b = dist (f a) (f b)^2 := by
    rw [dist_eq_norm,← Euclid.split_sq]
    simp [f]
  obtain ⟨A,_,ha,hc⟩ := (isCompact_closedBall (f p) |L|).finite_cover_balls
    (show (0:ℝ) < 1/2 by norm_num)
  have hcov (x : Point) (h : x ∈ S) : ∃ a ∈ A, dist (f x) a < 1/2 := by
    have hh : f x ∈ closedBall (f p) |L| := by
      rw [mem_closedBall]
      have hd := h.2
      rw [dis] at hd
      nlinarith [sq_abs L,abs_nonneg L]
    obtain ⟨a,hi,hj⟩ := mem_iUnion₂.mp (hc hh)
    exact ⟨a,hi,mem_ball.mp hj⟩
  
  choose! g hg using hcov
  apply Set.Finite.of_injOn (f := g) (t := A) (fun x hx => (hg x hx).1) _ ha
  intro x hxs y hys he
  by_contra hn
  have hd : 1 ≤ d2 x y := hx hxs.1 hys.1 hn
  rw [dis] at hd
  have hy := (hg y hys).2
  rw [← he,dist_comm] at hy
  have ht : dist (f x) (f y) < 1 := by
    linarith only [hy,(hg x hxs).2,dist_triangle (f x) (g x) (f y)]
  nlinarith [dist_nonneg (x := f x) (y := f y)]

namespace Edge
variable (e : Edge)

def ordinary (X : Set Point) := {z : Plane | ∀ q ∈ X, 0 ≤ e.slack q z}

theorem face_iff (X : Set Point) (z : Plane) :
    z ∈ e.face X ↔ ‖z‖ ≤ e.m ∧ z ∈ e.ordinary X := by
  simp only [face,ordinary,mem_ofPred,slack_eq,sub_nonneg]

theorem ordinary_closed (X : Set Point) : IsClosed (e.ordinary X) := by
  have he : e.ordinary X = ⋂ p ∈ X, {z | 0 ≤ e.slack p z} := by
    ext; simp [ordinary]
  rw [he]
  exact isClosed_biInter fun p _ => isClosed_le continuous_const (by unfold slack; fun_prop)

theorem ordinary_bound {X : Set Point} (hx : Saturated X) {z : Plane}
    (hz : z ∈ e.ordinary X) : ‖z‖ < 1 := by
  by_contra! hn
  apply hx.2 (0,z)
  intro p hp
  have hh := hz p hp
  rw [slack_eq,d2_comm] at hh
  nlinarith [sq_nonneg e.a]

theorem ordinary_compact {X : Set Point} (hx : Saturated X) : IsCompact (e.ordinary X) := by
  refine (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset (e.ordinary_closed X) ?_
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact (e.ordinary_bound hx hz).le

theorem near_slack {q : Point} {z : Plane} (hz : ‖z‖ < 2) (hq : e.slack q z ≤ 0) :
    d2 q (0,0) ≤ 5^2 := by
  simp only [d2,sub_zero]
  unfold slack at hq
  have ht := norm_nonneg q.2
  nlinarith only [e.radii,sq_nonneg e.m, hq, real_inner_le_norm q.2 z,
    mul_le_mul_of_nonneg_left hz.le ht, sq_nonneg (‖q.2‖-4),sq_nonneg q.1]

/-- Only finitely many inequalities have to be checked even if X is infinite. -/
theorem ordinary_local {X : Set Point} ( _hx : Packing X) {z : Plane} (hz : ‖z‖ < 2) :
    z ∈ e.ordinary X ↔ z ∈ e.ordinary {p | p ∈ X ∧ d2 p (0,0) ≤ 5^2} := by
  refine ⟨fun h p hp => h p hp.1,?_⟩
  intro h p hp
  exact le_of_not_gt fun hn => hn.not_ge (h p ⟨hp,e.near_slack hz hn.le⟩)

theorem ordinary_between {X : Set Point} {z w : Plane} (hz : z ∈ e.ordinary X)
    (hw : w ∈ e.ordinary X) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    z + t • (w-z) ∈ e.ordinary X := by
  intro q hq
  have h₁ := mul_nonneg (sub_nonneg.mpr ht') (hz q hq)
  have h₂ := mul_nonneg ht (hw q hq)
  unfold slack at *
  rw [inner_add_right,inner_smul_right,inner_sub_right]
  linarith only [h₁,h₂]

/-- Strictness away from a fixed label gives a relative neighborhood
on its bisector line, even in a saturated packing. -/
theorem open_side {X : Set Point} (hx : Packing X) {p : Point}
    {f : ℝ → Plane} (hc : Continuous f) {s : ℝ} (hs : ‖f s‖ < 2)
    (ht : ∀ t, e.tight p (f t))
    (hn : ∀ q, e.extra X q → q ≠ p → 0 < e.slack q (f s)) :
    ∀ᶠ t in 𝓝 s, f t ∈ e.ordinary X := by
  let A := {q | q ∈ X ∧ d2 q (0,0) ≤ 5^2}
  have hA : A.Finite := local_finite hx (0,0) 5
  have h0 : ∀ᶠ t in 𝓝 s, ‖f t‖ < 2 := hc.norm.continuousAt.eventually_lt continuousAt_const hs
  have h₁ : ∀ᶠ t in 𝓝 s, ∀ q ∈ A, 0 ≤ e.slack q (f t) := by
    apply hA.eventually_all.mpr
    intro q hq
    by_cases hl : q = e.left
    · simp [hl,e.left_zero]
    by_cases hr : q = e.right
    · simp [hr,e.right_zero]
    by_cases he : q = p
    · subst q; exact Eventually.of_forall fun t => ((e.tight_iff _ _).mp (ht t)).ge
    have hq' := hn q ⟨hq.1,hl,hr⟩ he
    have hc' : Continuous (fun t => e.slack q (f t)) := by unfold slack; fun_prop
    exact (continuousAt_const.eventually_lt hc'.continuousAt hq').mono fun _ h => h.le
  exact (h0.and h₁).mono fun _ h => (e.ordinary_local hx h.1).mpr h.2
end Edge
end Oler
