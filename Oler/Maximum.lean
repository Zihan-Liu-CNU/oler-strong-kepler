module

public import Oler.Boundary

/-! The maximum in the statement exists. A single finite cover,
after recentering, deals uniformly with all bounded scales. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open Set Real Metric MeasureTheory

theorem round_of_body {K : Set Space} (hb : Body K) :
    ∃ r s : ℝ, 0 < r ∧ r < s ∧ Roundness r s K := by
  obtain ⟨x,hx⟩ := hb.2.2
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨s,hs⟩ := hb.1.isBounded.subset_closedBall x
  exact ⟨r,max r s + 1,hr,by linarith [le_max_left r s],x,hsub,
    hs.trans (closedBall_subset_closedBall (by linarith [le_max_right r s]))⟩

theorem bounded_count (r s T : ℝ) :
    ∃ N : ℕ, ∀ K, Roundness r s K → ∀ t : ℝ, 1 ≤ t → t ≤ T →
      ∀ X, Fits K t X → X.card ≤ N := by
  classical
  obtain ⟨A,_,hfin,hcov⟩ := (isCompact_closedBall (0 : Space) (T*s)).finite_cover_balls
    (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨hfin.toFinset.card,?_⟩
  rintro K ⟨c,_,hK⟩ t ht hT X ⟨hp,hX⟩
  have h0 : 0 ≤ t := by linarith
  have hh (x : ↥X) : ∃ a : ↥hfin.toFinset, dist (x.val - t • c) a.val < 1/2 := by
    have hx : x.val - t • c ∈ closedBall (0 : Space) (T*s) := by
      obtain ⟨z,hz,he⟩ := hX x.property
      rw [mem_closedBall, dist_zero_right,← he, ← smul_sub,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg h0,← dist_eq_norm]
      exact mul_le_mul hT (mem_closedBall.mp (hK hz)) dist_nonneg (h0.trans hT)
    obtain ⟨a,ha,hd⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨⟨a,hfin.mem_toFinset.mpr ha⟩,mem_ball.mp hd⟩
  choose f hf using hh
  refine Finset.card_le_card_of_injective (f := f) ?_
  intro x y he
  by_contra hn
  have hu := hp x.property y.property (fun h => hn (Subtype.ext h))
  have hx := hf x
  rw [he] at hx
  have hy := hf y
  have hh' := dist_triangle (x.val-t • c) (f y).val (y.val-t • c)
  rw [dist_sub_right,dist_comm (f y).val, dist_eq_norm x.val y.val] at hh'
  nlinarith [norm_nonneg (x.val-y.val)]

def sizes (K : Set Space) (t : ℝ) := {n : ℕ | ∃ X, Fits K t X ∧ X.card = n}
def NK (K : Set Space) (t : ℝ) := sSup (sizes K t)

theorem sizes_bounded {K : Set Space} (hb : Body K) {t : ℝ} (ht : 1 ≤ t) :
    BddAbove (sizes K t) := by
  obtain ⟨r,s,_,_,h⟩ := round_of_body hb
  obtain ⟨N,hN⟩ := bounded_count r s t
  exact ⟨N,by rintro n ⟨X,hx,rfl⟩; exact hN K h t ht le_rfl X hx⟩

theorem maximum_exists {K : Set Space} (hb : Body K) {t : ℝ} (ht : 1 ≤ t) :
    ∃ X, Fits K t X ∧ X.card = NK K t := by
  have h : (sizes K t).Nonempty := by
    refine ⟨0,∅,⟨?_,by simp⟩,rfl⟩
    intro x hx; simp at hx
  exact Nat.sSup_mem h (sizes_bounded hb ht)

theorem upper_iff_max {K : Set Space} (hb : Body K) (C : ℝ) (f : ℝ → ℝ) :
    Upper K C f ↔ ∀ t : ℝ, 1 ≤ t →
      (NK K t : ℝ) ≤ √2 * V K * t^3 + S K / √3 * t^2 + C * f t := by
  constructor
  · intro h t ht
    obtain ⟨X,hx,he⟩ := maximum_exists hb ht
    rw [← he]
    exact h t ht X hx
  · intro h t ht X hx
    have hn : X.card ≤ NK K t := le_csSup (sizes_bounded hb ht) ⟨X,hx,rfl⟩
    exact (Nat.cast_le.mpr hn).trans (h t ht)

/-- Absorb bounded t uniformly without assuming windows at small scales. -/
theorem extend_rate {r s T C : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 ≤ t → 1 ≤ f t) (Q : Set Space → Prop)
    (h : ∀ K, Q K → Roundness r s K → ∀ t : ℝ, 1 ≤ t → T ≤ t →
      ∀ X, Fits K t X → excess K t X ≤ S K / √3 * t^2 + C*f t) :
    ∃ D, 0 ≤ D ∧ ∀ K, Q K → Roundness r s K → Upper K D f := by
  obtain ⟨N,hN⟩ := bounded_count r s T
  refine ⟨C+N,by positivity,?_⟩
  intro K hK hr t ht X hx
  have h1 := hf t ht
  have h2 : 0 ≤ f t := by linarith
  rcases le_total T t with hT|hT
  · have hu := h K hK hr t ht hT X hx
    unfold excess rho at hu
    linarith only [hu,mul_nonneg (Nat.cast_nonneg (α := ℝ) N) h2]
  · have hx' : (X.card : ℝ) ≤ N := by exact_mod_cast hN K hr t ht hT X hx
    have hv : 0 ≤ V K := measureReal_nonneg
    have ha : 0 ≤ S K := measureReal_nonneg
    have h3 : 0 ≤ √2 * V K * t^3 + S K / √3 * t^2 := by
      have : 0 < t := by linarith
      positivity
    linarith only [hx',h3,mul_nonneg hc h2,
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) N)]

end Oler
