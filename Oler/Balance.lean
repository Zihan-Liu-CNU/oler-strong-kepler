module

public import Oler.Constants

/-! Finite algebra of (10.2) and (10.3). A cut is arbitrary. In particular
the beta correction must use the same value at the cell mark for each
incident edge. No limit or cancellation across an unbounded family is used. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler.Balance
open Finset
variable {C E : Type*} [DecidableEq E]

structure Incidence (C E : Type*) where
  cells : Finset C
  edges : Finset E
  crit : C → Finset E
  sub : ∀ c ∈ cells, crit c ⊆ edges
  beta : C → E → ℝ
  cancel : ∀ c ∈ cells, ∑ e ∈ crit c, beta c e = 0
  gamma : C → ℝ

variable (d : Incidence C E)

def cluster (e : E) : ℝ :=
  ∑ c ∈ d.cells, if e ∈ d.crit c then
    d.gamma c / (d.crit c).card + d.beta c e else 0

def share (P atCell : C → ℝ) (e : E) : ℝ :=
  ∑ c ∈ d.cells, if e ∈ d.crit c then
    P c / (d.crit c).card - d.beta c e * atCell c else 0

def edgeTerm (P atCell : C → ℝ) (atEdge : E → ℝ) (e : E) : ℝ :=
  share d P atCell e + cluster d e * atEdge e

theorem zero_mass (e : E) :
    edgeTerm d (fun c => -d.gamma c) (fun _ => 1) (fun _ => 1) e = 0 := by
  unfold edgeTerm share cluster
  rw [mul_one, ← sum_add_distrib]
  apply sum_eq_zero
  intro c _
  split <;> ring

omit [DecidableEq E] in
theorem distribute_one (c : C) (hc : c ∈ d.cells) (hn : (d.crit c).Nonempty) (P a : ℝ) :
    (∑ e ∈ d.crit c, (P / (d.crit c).card - d.beta c e * a)) = P := by
  rw [sum_sub_distrib, ← sum_mul, d.cancel c hc, sum_const, nsmul_eq_mul]
  have h : ((d.crit c).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hn).ne'
  field_simp
  ring

theorem sum_share (P atCell : C → ℝ) :
    (∑ e ∈ d.edges, share d P atCell e) =
    ∑ c ∈ d.cells, if (d.crit c).Nonempty then P c else 0 := by
  unfold share
  rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  rw [sum_ite_mem, inter_eq_right.mpr (d.sub c hc)]
  by_cases hn : (d.crit c).Nonempty
  · rw [ite_eq_left hn]
    exact distribute_one d c hc hn _ _
  · rw [ite_eq_right hn, not_nonempty_iff_eq_empty.mp hn, sum_empty]

/-- Equality on any test, not only on the full space. P is the list of
cell evaluations. atCell and atEdge evaluate the test on their marks. -/
theorem cut_identity (P atCell : C → ℝ) (atEdge : E → ℝ) :
    (∑ c ∈ d.cells, if (d.crit c).Nonempty then 0 else P c + d.gamma c * atCell c) +
    (∑ e ∈ d.edges, edgeTerm d P atCell atEdge e) =
    (∑ c ∈ d.cells, P c) +
    (∑ c ∈ d.cells, if (d.crit c).Nonempty then 0 else d.gamma c * atCell c) +
    (∑ e ∈ d.edges, cluster d e * atEdge e) := by
  unfold edgeTerm
  rw [sum_add_distrib, sum_share, ← add_assoc, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro c _
  split <;> ring

theorem residual_nonneg (atCell : C → ℝ) (atEdge : E → ℝ)
    (hp : ∀ c ∈ d.cells, 0 ≤ atCell c) (hq : ∀ e ∈ d.edges, 0 ≤ atEdge e)
    (h0 : ∀ c ∈ d.cells, d.crit c = ∅ → 0 ≤ d.gamma c)
    (h1 : ∀ e ∈ d.edges, 0 ≤ cluster d e) :
    0 ≤ (∑ c ∈ d.cells, if (d.crit c).Nonempty then 0 else d.gamma c * atCell c) +
      ∑ e ∈ d.edges, cluster d e * atEdge e := by
  apply add_nonneg
  · apply sum_nonneg
    intro c hc
    split
    · exact le_rfl
    · rename_i h
      exact mul_nonneg (h0 c hc (not_nonempty_iff_eq_empty.mp h)) (hp c hc)
  · exact sum_nonneg fun e he => mul_nonneg (h1 e he) (hq e he)

theorem exposed_score (A : ℝ) :
    rho*(R*A/3) - (1+12*b)/(4*Real.pi)*(A/R^2) = tau*A := by
  have hR : 0 < R := by unfold R; linarith [rho_bounds.1]
  unfold tau
  field_simp

theorem vertex_mass {ι : Type*} (I : Finset ι) (angle w : ι → ℝ) (solid : ℝ)
    (hs : solid = 4*Real.pi) (ha : ∀ i ∈ I, angle i = 2*Real.pi) :
    (1+12*b)/(4*Real.pi)*solid - b/(2*Real.pi)*(∑ i ∈ I, angle i * w i) =
    1 + b*(12 - ∑ i ∈ I, w i) := by
  have he : (∑ i ∈ I, angle i*w i) = 2*Real.pi * ∑ i ∈ I, w i := by
    rw [mul_sum]; exact sum_congr rfl (fun i hi => by rw [ha i hi])
  rw [hs,he]
  field_simp
  ring
end Oler.Balance
