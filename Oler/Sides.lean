module

public import Oler.DiskCap

/-! A minimal list of half-planes for a bounded power cell. Each retained
inequality meets the exposed edge away from its endpoints. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Diagram
open MeasureTheory Real Metric Set

def gap (p q : Point) (x : Plane) := power q x - power p x

def region (p : Point) (S : Finset Point) := {x : Plane | ∀ q ∈ S, 0 ≤ gap p q x}

theorem shift (p q : Point) (x v : Plane) (a : ℝ) :
    gap p q (x+a • v) = gap p q x - 2*a*⟪v,q.2-p.2⟫ := by
  rw [gap,gap,power_gap,power_gap,show x+a • v-p.2 = x-p.2+a • v by abel,
    inner_add_left,real_inner_smul_left]
  ring

theorem diff (p q : Point) (x y : Plane) :
    gap p q x = gap p q y - 2*⟪x-y,q.2-p.2⟫ := by
  simpa only [one_smul,add_sub_cancel,mul_one] using shift p q y (x-y) 1

theorem region_all (Y : Finset Point) (p : Point) :
    region p (Y.erase p) = powerCell Y p := by
  ext x
  constructor
  · intro h q hq
    by_cases hh : q = p
    · rw [hh]
    exact sub_nonneg.mp (h _ (Finset.mem_erase.mpr ⟨hh,hq⟩))
  · exact fun h q hq => sub_nonneg.mpr (h q (Finset.mem_of_mem_erase hq))

theorem strict_center {p q : Point} (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2)
    (hq : 0 ≤ q.1 ∧ q.1 ≤ 1/2) (hd : 1 ≤ d2 p q) : 0 < gap p q p.2 := by
  have h := bisector hp.1 hp.2 hq.1 hq.2 (norm_nonneg (q.2-p.2)) (by rw [norm_sub_rev]; exact hd)
  have hr : 0 < radius p.1 := by
    change 0 < 2*d p.1-1
    linarith [(d_bounds hp.1 hp.2).1]
  rw [gap,power_gap,sub_self,inner_zero_left,mul_zero,sub_zero]
  exact (mul_pos (sep_proj hp hq hd) hr).trans_le h

structure System (Y : Finset Point) (p : Point) where
  S : Finset Point
  sub : S ⊆ Y.erase p
  equal : region p S = powerCell Y p
  strict : ∀ q ∈ Y.erase p, 0 < gap p q p.2
  bounded : Bornology.IsBounded (powerCell Y p)
  witness : ∀ q ∈ S, ∃ x, gap p q x = 0 ∧ ∀ r ∈ S, r ≠ q → 0 < gap p r x

theorem exists_system {Y : Finset Point} {p : Point} (hy : Packing Y) (hs : Slab Y)
    (hp : p ∈ Y) (hb : Bornology.IsBounded (powerCell Y p)) : Nonempty (System Y p) := by
  have h₀ (q) (hq : q ∈ Y.erase p) : 0 < gap p q p.2 := by
    obtain ⟨hne,h⟩ := Finset.mem_erase.mp hq
    exact strict_center (hs p hp) (hs q h) (hy hp h hne.symm)
  let A := (Y.erase p).powerset.filter (fun T => region p T = powerCell Y p)
  have ha : Y.erase p ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),region_all Y p⟩
  obtain ⟨S,hS,hmin⟩ := Finset.exists_minimal (show A.Nonempty from ⟨_,ha⟩)
  obtain ⟨hT,he⟩ := Finset.mem_filter.mp hS
  have ht := Finset.mem_powerset.mp hT
  refine ⟨S,ht,he,h₀,hb,?_⟩
  intro q hq
  have hex : ∃ y ∈ region p (S.erase q), gap p q y < 0 := by
    by_contra! h
    have he' : region p (S.erase q) = powerCell Y p := by
      rw [← he]
      ext x
      constructor
      · intro hx r hr
        by_cases hh : r = q
        · exact hh.symm ▸ h x hx
        exact hx r (Finset.mem_erase.mpr ⟨hh,hr⟩)
      · exact fun hx r hr => hx r (Finset.mem_of_mem_erase hr)
    have h' : S.erase q ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans ht),he'⟩
    exact Finset.notMem_erase q S ((show S ⊆ S.erase q from hmin h' (Finset.erase_subset _ _)) hq)
  obtain ⟨y,hy',hn⟩ := hex
  let a := gap p q p.2 / (gap p q p.2 - gap p q y)
  have hu := h₀ q (ht hq)
  have hd : 0 < gap p q p.2 - gap p q y := by linarith
  have ha₀ : 0 < a := div_pos hu hd
  have ha₁ : a < 1 := (div_lt_one hd).mpr (by linarith)
  have hi (r) : gap p r (p.2+a • (y-p.2)) =
      (1-a)*gap p r p.2 + a * gap p r y := by
    rw [shift,diff p r y p.2]
    ring
  refine ⟨p.2+a • (y-p.2),?_,?_⟩
  · rw [hi]
    linarith only [show a * (gap p q p.2 - gap p q y) = gap p q p.2 from div_mul_cancel₀ _ hd.ne']
  · intro r hr hn'
    rw [hi]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ha₁) (h₀ _ (ht hr)))
      (mul_nonneg ha₀.le (hy' _ (Finset.mem_erase.mpr ⟨hn',hr⟩)))

end Oler.Diagram
