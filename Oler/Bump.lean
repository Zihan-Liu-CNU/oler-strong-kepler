module

public import Oler.Balance
public import Oler.Tetrahedron

/-! The two opposite critical edges in Section 8.1 force all four cross
edges below hplus. This matters when the beta convention additionally
requires *all* remaining edges to be subcritical. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler.Bump
open Finset Real
open scoped RealInnerProductSpace

def hi : ℝ := 13254/10000
def bump (l : ℝ) := 5/1000 * (1-(l-63/50)^2/(hi-63/50)^2)
def critical (h d : ℝ) := h ≤ d ∧ d ≤ hi

theorem moment (a b c d : Space) :
    2*‖a-b‖^2 + 4*‖a-c‖^2 + 2*‖a-d‖^2 + 2*‖b-c‖^2 + ‖b-d‖^2 + 2*‖c-d‖^2 +
    ‖(a+a)+b+(c+c)+d‖^2 = 6*(2*‖a‖^2 + ‖b‖^2 + 2*‖c‖^2 + ‖d‖^2) := by
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_add_right,
    real_inner_self_eq_norm_sq]
  ring

theorem cross_bound {a b c d o : Space}
    (ha : ‖a-o‖^2 ≤ 1/2) (hb : ‖b-o‖^2 ≤ 1/2)
    (hc : ‖c-o‖^2 ≤ 1/2) (hd : ‖d-o‖^2 ≤ 1/2)
    (hab : 1231/1000 ≤ ‖a-b‖) (hcd : 1231/1000 ≤ ‖c-d‖)
    (had : 1 ≤ ‖a-d‖^2) (hbc : 1 ≤ ‖b-c‖^2) (hbd : 1 ≤ ‖b-d‖^2) :
    ‖a-c‖ < hi := by
  have h := moment (a-o) (b-o) (c-o) (d-o)
  simp only [sub_sub_sub_cancel_right] at h
  have hh : ‖a-c‖^2 < hi^2 := by
    unfold hi
    linarith only [ha,hb,hc,hd,had,hbc,hbd,h,
      pow_le_pow_left₀ (by norm_num) hab 2,pow_le_pow_left₀ (by norm_num) hcd 2,
      sq_nonneg ‖(a-o+(a-o))+(b-o)+(c-o+(c-o))+(d-o)‖]
  exact lt_of_not_ge fun hn => hh.not_ge (pow_le_pow_left₀ (by unfold hi; norm_num) hn 2)

/-- A tetrahedron specified by its two opposite pairs. The cutoff h is
a parameter. Its exact choice is not needed for the comparison. -/
theorem other_edges {a b c d o : Space} {h : ℝ} (hlo : 1231/1000 ≤ h)
    (ha : ‖a-o‖^2 ≤ 1/2) (hb : ‖b-o‖^2 ≤ 1/2)
    (hc : ‖c-o‖^2 ≤ 1/2) (hd : ‖d-o‖^2 ≤ 1/2)
    (hab : critical h ‖a-b‖) (hcd : critical h ‖c-d‖)
    (hac : 1 ≤ ‖a-c‖^2) (had : 1 ≤ ‖a-d‖^2) (hbc : 1 ≤ ‖b-c‖^2) (hbd : 1 ≤ ‖b-d‖^2) :
    (¬ critical h ‖a-c‖ ∧ ¬ critical h ‖a-d‖ ∧ ¬ critical h ‖b-c‖ ∧ ¬ critical h ‖b-d‖) ↔
    (‖a-c‖ < h ∧ ‖a-d‖ < h ∧ ‖b-c‖ < h ∧ ‖b-d‖ < h) := by
  have h1 := hlo.trans hab.1
  have h2 := hlo.trans hcd.1
  have h3 : 1231/1000 ≤ ‖b-a‖ := by rw [norm_sub_rev]; exact h1
  have h4 : 1231/1000 ≤ ‖d-c‖ := by rw [norm_sub_rev]; exact h2
  have u := cross_bound ha hb hc hd h1 h2 had hbc hbd
  have v := cross_bound ha hb hd hc h1 h4 hac hbd hbc
  have w := cross_bound hb ha hc hd h3 h2 hbd hac had
  have x := cross_bound hb ha hd hc h3 h4 hbc had hac
  simp only [critical,u.le,v.le,w.le,x.le,and_true,not_le]

/-- Use the same gate (four vertices and opposite edges) for the two
members of the critical pair. Singleton and larger families contribute zero. -/
def beta {E : Type*} (S : Finset E) (gate : Prop) (len : E → ℝ) (e : E) : ℝ := by
  classical
  exact if gate ∧ S.card = 2 then
    (rho/8)*(2*bump (len e) - ∑ f ∈ S, bump (len f)) else 0

theorem beta_pair {E : Type*} [DecidableEq E] (len : E → ℝ) {a b : E} (hne : a ≠ b)
    {gate : Prop} (hg : gate) :
    beta {a,b} gate len a = (rho/8)*(bump (len a) - bump (len b)) := by
  classical
  have hcard : ({a,b} : Finset E).card = 2 := by simp [hne]
  unfold beta
  rw [ite_eq_left ⟨hg,hcard⟩,sum_pair hne]; ring

theorem beta_cancel {E : Type*} (S : Finset E) (gate : Prop) (len : E → ℝ) :
    ∑ e ∈ S, beta S gate len e = 0 := by
  classical
  by_cases h : gate ∧ S.card = 2
  · simp only [beta,ite_eq_left h, ← mul_sum, sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [h.2]
    push_cast
    ring
  · simp [beta,h]

def incidence {C E : Type*} (cells : Finset C) (edges : Finset E) (crit : C → Finset E)
    (sub : ∀ c ∈ cells, crit c ⊆ edges) (gate : C → Prop) (len : E → ℝ) (gamma : C → ℝ) :
    Balance.Incidence C E where
  cells := cells
  edges := edges
  crit := crit
  sub := sub
  beta c := beta (crit c) (gate c) len
  cancel _ _ := beta_cancel _ _ _
  gamma := gamma

end Oler.Bump
