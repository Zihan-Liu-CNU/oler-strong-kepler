module

public import Oler.High
public import Oler.Shallow
public import Oler.Polygon

/-! The allocation inequality for finite sets of reflected sites. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open Finset Real
def originals (G : Finset Point) (p : Point) := ∑ q ∈ G, kiss (√(d2 p q))
def reflected (G : Finset Point) (p : Point) := ∑ q ∈ G, kiss (√(d2 p (mirror q)))
def contact (G : Finset Point) (H : Point → ℝ) (p : Point) :=
  b * (12 - H p - 2*reflected G p)

theorem contact_at {p : Point} {G : Finset Point} {H : Point → ℝ}
    (hp : 0 ≤ p.1) (hh : H p ≤ 33/5)
    (hg : ∀ q ∈ G, 1/2 ≤ q.1 ∧ 1 ≤ d2 p q)
    (hk : originals G p + reflected G p ≤ 12-H p) :
    contactMin p.1 ≤ contact G H p := by
  have h0 : 0 ≤ b := by linarith [b_bounds.1]
  have h1 : 0 ≤ factor p.1 := kiss_nonneg _
  have h2 : factor p.1 ≤ 1 := kiss_le_one (le_sqrt_of_sq_le (by linarith))
  have h3 : reflected G p ≤ factor p.1 * originals G p := contact_sum p G hp hg
  unfold contactMin contact
  linarith only [contact_bound h0 hh hk h1 h2 h3]

open scoped Classical

def shallowSum (S : Finset Point) (p : Point) := originals (S.erase p) p

theorem shallow_bound (S : Finset Point) (pack : Packing S)
    (ht : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ 1/2) {p : Point} (hp : p ∈ S) :
    shallowSum S p ≤ 33/5 := by
  apply shallow_kissing (S.erase p) (ht p hp)
  · exact fun _ hq _ hv => pack (mem_of_mem_erase hq) (mem_of_mem_erase hv)
  · intro q hq
    obtain ⟨hne,h⟩ := mem_erase.mp hq
    exact ⟨ht q h,pack hp h hne.symm⟩

/-- The part of the contact sum from the two deep copies, with the
center itself omitted. Reflection preserves this quantity. -/
def common (G : Finset Point) (q : Point) :=
  originals (G.erase q) q + reflected G q

def directDef (S G : Finset Point) (p : Point) :=
  b*(12-shallowSum S p-originals G p-reflected G p)
def deepDef (S G : Finset Point) (q : Point) :=
  b*(12-common G q-originals S q)
def copyDef (S G : Finset Point) (q : Point) :=
  b*(12-common G q-originals S (mirror q))
def diff (p q : Point) :=
  b*(kiss (√(d2 p q))-kiss (√(d2 p (mirror q))))

theorem pairing (S G : Finset Point) (q : Point) :
    copyDef S G q - deepDef S G q = ∑ p ∈ S, diff p q := by
  unfold copyDef deepDef originals diff
  rw [← mul_sum, sum_sub_distrib]
  have h (v : Point) : ∑ p ∈ S, kiss (√(d2 v p)) = ∑ p ∈ S, kiss (√(d2 p v)) :=
    sum_congr rfl fun p _ => by rw [d2_comm]
  rw [h q,h (mirror q)]; ring

theorem diff_nonneg {p q : Point} (hp : 0 ≤ p.1) (hq : 1/2 ≤ q.1) :
    0 ≤ diff p q := by
  apply mul_nonneg (by linarith [b_bounds.1] : 0 ≤ b)
  apply sub_nonneg.mpr
  apply kiss_anti
  apply sqrt_le_sqrt
  rw [mirror_formula]
  nlinarith

/-- P may be a proper subset of S. Only deep points in J are charged.
A reflected site whose original lies outside the contact range is free. -/
theorem allocate (S P G J : Finset Point) (hP : P ⊆ S) (hJ : J ⊆ G)
    (ht : ∀ p ∈ S, 0 ≤ p.1) (hg : ∀ q ∈ G, 1/2 ≤ q.1)
    (near : ∀ p ∈ P, ∀ q ∈ G, √(d2 p q) < 63/50 → q ∈ J)
    (hk : ∀ q ∈ J, 0 ≤ deepDef S G q) :
    (∑ p ∈ P, contact G (shallowSum S) p) ≤
      (∑ p ∈ P, directDef S G p) + ∑ q ∈ J, copyDef S G q := by
  have he (p) (hp : p ∈ P) : contact G (shallowSum S) p =
      directDef S G p + ∑ q ∈ J, diff p q := by
    have hm : ∑ q ∈ J, diff p q = ∑ q ∈ G, diff p q := by
      apply sum_subset hJ
      intro q hq hn
      have hd : 63/50 ≤ √(d2 p q) := le_of_not_gt (fun h => hn (near p hp q hq h))
      have hz : kiss (√(d2 p q)) = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
      have h0 := diff_nonneg (ht p (hP hp)) (hg q hq)
      refine le_antisymm ?_ h0
      unfold diff
      rw [hz]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [b_bounds.1])
        (sub_nonpos.mpr (kiss_nonneg _))
    rw [hm]
    unfold contact directDef diff originals reflected
    rw [← mul_sum,sum_sub_distrib]; ring
  rw [sum_congr rfl he,sum_add_distrib,sum_comm (s := P) (t := J)]
  apply add_le_add le_rfl
  refine sum_le_sum fun q hq => ?_
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun p => diff p q) hP
    (fun p hp _ => diff_nonneg (ht p hp) (hg q (hJ hq)))
  exact hh.trans ((pairing S G q).symm.le.trans (sub_le_self _ (hk q hq)))

end Oler
