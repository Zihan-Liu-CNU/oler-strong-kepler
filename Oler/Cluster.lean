module

public import Oler.Protection
public import Oler.Constants

/-! Data around an edge, and the algebraic part of Lemma 9.2.
The link from a Rogers flag in the external Hales theorem to these
records is NOT assumed globally. It appears as an explicit argument
of transfer_cluster. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Real Finset
namespace Oler.Edge
variable (e : Edge)

def tight (p : Point) (z : Plane) := d2 p (0,z) = e.a^2 + ‖z‖^2

/-- All sites tying at an interior point of the disk are protected,
apart from the two endpoints, which are always retained separately. -/
theorem interior_active {X : Set Point} (hX : Packing X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) {p : Point} (hp : p ∈ X) (hpl : p ≠ e.left) (hpr : p ≠ e.right)
    {z : Plane} (hi : ‖z‖ < e.m) (ht : e.tight p z) : p ∈ e.active := by
  have hn := e.near_end (hX hp hl hpl) (hX hp hr hpr)
  simp only [tight,d2,sub_zero,norm_sub_sq_real] at ht
  have h1 := real_inner_le_norm p.2 z
  have h2 := mul_le_mul_of_nonneg_left hi.le (norm_nonneg p.2)
  have hb : e.cost p ≤ 1/2 := by unfold cost; linarith only [e.radii,ht,h1,h2]
  have h3 := mul_lt_mul_of_pos_left hi (e.transverse_pos hb hn)
  change e.cost p < 1/2
  unfold cost
  linarith only [e.radii,ht,h1,h3]

/-- Each record stores the *unordered* extra labels and the cut point,
so permutations that describe the same piece do not duplicate a record. -/
abbrev Record := Set Point × Plane
def core (X : Set Point) : Set Record := {r | r.2 ∈ e.face X ∧
    ((‖r.2‖ = e.m ∧ ∃ p ∈ e.labels X, r.1 = {p} ∧ e.tight p r.2) ∨
     (‖r.2‖ < e.m ∧ ∃ p ∈ X, ∃ q ∈ X, p ≠ e.left ∧ p ≠ e.right ∧
       q ≠ e.left ∧ q ≠ e.right ∧ p ≠ q ∧ r.1 = {p,q} ∧ e.tight p r.2 ∧ e.tight q r.2))}

theorem core_mono {X Y : Set Point} (hX : Packing X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) (hf : e.face X = e.face Y) (hs : e.labels X = e.labels Y)
    (hc : ∀ p, e.cuts p → p ∈ X → p ∈ Y) : e.core X ⊆ e.core Y := by
  rintro r ⟨hf', h|⟨hi,p,hp,q,hq,hpl,hpr,hql,hqr,hne,he,ht,hu⟩⟩
  · rw [hs] at h
    exact ⟨hf ▸ hf', Or.inl h⟩
  · have hp' := hc p ((e.cuts_iff p).mpr (e.interior_active hX hl hr hp hpl hpr hi ht)) hp
    have hq' := hc q ((e.cuts_iff q).mpr (e.interior_active hX hl hr hq hql hqr hi hu)) hq
    exact ⟨hf ▸ hf', Or.inr ⟨hi,p,hp',q,hq',hpl,hpr,hql,hqr,hne,he,ht,hu⟩⟩

theorem protect_core (X : Set Point) (hX : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X) :
    ∃ Y, Saturated Y ∧ e.left ∈ Y ∧ e.right ∈ Y ∧ e.face X = e.face Y ∧
      e.core X = e.core Y := by
  obtain ⟨Y,hy,hyl,hyr,hc,hf,hs⟩ := e.protect X hX hl hr
  refine ⟨Y,hy,hyl,hyr,hf,Set.Subset.antisymm ?_ ?_⟩
  · exact e.core_mono hX hl hr hf hs (fun p h => (hc p h).mp)
  · exact e.core_mono hy.1 hyl hyr hf.symm hs.symm (fun p h => (hc p h).mpr)

/-- The weight is gamma / k + beta. The sector slope is fixed along e. -/
structure Rule where
  theta : Record → ℝ
  gamma : Record → ℝ
  k : Record → ℕ
  beta : Record → ℝ
  slope : ℝ

structure Split (e : Edge) (X : Set Point) (r : Rule) where
  cells : Finset Record
  exactCells : (cells : Set Record) = e.core X
  n : ℕ
  width : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ width i
  critical : ∀ c ∈ cells, 0 < r.k c
  angle : (∑ c ∈ cells, r.theta c) + ∑ i, width i = 2*π

def score {e : Edge} {X : Set Point} {r : Rule} (d : Split e X r) : ℝ :=
  (∑ c ∈ d.cells, (r.gamma c/(r.k c:ℝ) + r.beta c)) + ∑ i, r.slope * d.width i

theorem split_invariant {X Y : Set Point} {r : Rule} (hx : Split e X r)
    (hy : Split e Y r) (hxy : e.core X = e.core Y) : score hx = score hy := by
  have he : hx.cells = hy.cells := Finset.coe_injective
    (hx.exactCells.trans (hxy.trans hy.exactCells.symm))
  have hh := hx.angle
  rw [he] at hh
  have hw : ∑ i, hx.width i = ∑ i, hy.width i := by linarith [hy.angle]
  unfold score
  rw [he, ← Finset.mul_sum, ← Finset.mul_sum, hw]

/-- Conditional transfer. The premise includes the geometric identification
of the saturated cell family and a nonnegative score for that family. -/
theorem transfer_cluster {X : Set Point} (hX : Packing X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) (r : Rule)
    (sat : ∀ Y, Saturated Y → e.left ∈ Y → e.right ∈ Y →
      ∃ d : Split e Y r, 0 ≤ score d) (d : Split e X r) : 0 ≤ score d := by
  obtain ⟨Y,hy,hyl,hyr,_,hcore⟩ := e.protect_core X hX hl hr
  obtain ⟨d',h⟩ := sat Y hy hyl hyr
  rw [e.split_invariant d d' hcore]
  exact h
end Oler.Edge
