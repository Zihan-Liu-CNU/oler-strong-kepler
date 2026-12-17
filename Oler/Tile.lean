module

public import Oler.Guards
public import Oler.Polygon

/-! Power cells cut off at unit radius. Use interiors to avoid assigning
any common boundaries twice. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Diagram
open MeasureTheory Real Metric Set

def tile (Y : Finset Point) (p : Point) :=
  closedBall p.2 1 ∩ interior (powerCell Y p)

def spread (P : Finset Point) := ⋃ p ∈ P, closedBall p.2 1

theorem compact_spread (P : Finset Point) : IsCompact (spread P) := by
  unfold spread
  apply Set.Finite.isCompact_biUnion P.finite_toSet
  intro i _
  exact isCompact_closedBall _ _

variable {Y : Finset Point} {p q : Point} {x : Plane}

theorem tile_meas (Y p) : MeasurableSet (tile Y p) :=
  measurableSet_closedBall.inter isOpen_interior.measurableSet

theorem tile_fin (Y p) : volume (tile Y p) ≠ ⊤ :=
  ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono inter_subset_left)

theorem disjoint_tile (hy : Packing Y) (hs : Slab Y) (hp : p ∈ Y) (hq : q ∈ Y)
    (hn : p ≠ q) : Disjoint (tile Y p) (tile Y q) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨_,hx⟩ ⟨_,hx'⟩
  have he : gap p q x = 0 := sub_eq_zero.mpr
    (le_antisymm (interior_subset hx' p hp) (interior_subset hx q hq))
  have hu := sep_proj (hs p hp) (hs q hq) (hy hp hq hn)
  obtain ⟨δ,hd,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let a := (δ/2)/‖q.2-p.2‖
  have ha : 0 < a := by unfold a; positivity
  have hw : x+a • (q.2-p.2) ∈ ball x δ := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
      show a*‖q.2-p.2‖ = δ/2 from div_mul_cancel₀ _ hu.ne']
    linarith
  have hh : 0 ≤ gap p q (x+a • (q.2-p.2)) := sub_nonneg.mpr (hsub hw q hq)
  rw [shift,real_inner_self_eq_norm_sq,he] at hh
  exact (show 0 < 2*a*‖q.2-p.2‖^2 by positivity).not_ge (sub_nonneg.mp hh)

theorem tile_sum (hy : Packing Y) (hs : Slab Y) {P : Finset Point} (hP : P ⊆ Y) :
    ∑ p ∈ P, volume.real (tile Y p) ≤ volume.real (spread P) := by
  have hdis : (P : Set Point).PairwiseDisjoint (tile Y) :=
    fun _ hp _ hq hn => disjoint_tile hy hs (hP hp) (hP hq) hn
  rw [← measureReal_biUnion_finset hdis (fun p _ => tile_meas _ _) (fun p _ => tile_fin _ _)]
  exact measureReal_mono (iUnion₂_mono fun _ _ => inter_subset_left) (compact_spread P).measure_lt_top.ne

namespace System
variable (d : System Y p)

theorem strict_in (h : ∀ q ∈ d.S, 0 < gap p q x) : x ∈ interior (powerCell Y p) := by
  rw [← d.equal]
  let A := ⋂ q ∈ d.S, {z : Plane | 0 < gap p q z}
  have ho : IsOpen A := isOpen_biInter_finset fun q _ =>
    isOpen_lt continuous_const (by unfold gap power; fun_prop)
  have hsub : A ⊆ region p d.S :=
    fun _ hz q hq => (show 0 < gap p q _ from mem_iInter₂.mp hz q hq).le
  exact interior_maximal hsub ho (mem_iInter₂.mpr h)

theorem disk_covered {R : ℝ} (hr : R ≤ 1) :
    closedBall p.2 R ⊆ tile Y p ∪
      ⋃ q ∈ d.S, (closedBall p.2 R ∩ {x | power q x ≤ power p x}) := by
  intro x hx
  by_cases h : ∀ q ∈ d.S, 0 < gap p q x
  · exact Or.inl ⟨closedBall_subset_closedBall hr hx,d.strict_in h⟩
  push Not at h
  obtain ⟨q,hq,h⟩ := h
  exact Or.inr (mem_iUnion₂.mpr ⟨q,hq,hx,sub_nonpos.mp h⟩)

theorem area_cap (hy : Packing Y) (hs : Slab Y) (hp : p ∈ Y)
    {R θ : ℝ} (hr : 0 < R) (hu : R ≤ 1) (ha : 0 ≤ θ) (hb : θ ≤ π)
    (ht : R*cos θ ≤ radius p.1/2) :
    π*R^2 ≤ volume.real (tile Y p) + d.S.card * (R^2*(θ-sin θ*cos θ)) := by
  let f (q : Point) := closedBall p.2 R ∩ {x | power q x ≤ power p x}
  have hf : (tile Y p ∪ ⋃ q ∈ d.S, f q) ⊆ closedBall p.2 1 := by
    apply union_subset inter_subset_left
    exact iUnion₂_subset fun _ _ => inter_subset_left.trans (closedBall_subset_closedBall hu)
  have hh := Slicing.closed_disk p.2 (R^2)
  rw [sqrt_sq hr.le,max_eq_left (sq_nonneg _)] at hh
  rw [← hh]
  have h₀ : volume (tile Y p ∪ ⋃ q ∈ d.S, f q) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hf)
  apply (measureReal_mono (d.disk_covered hu) h₀).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  apply (measureReal_biUnion_finset_le d.S f).trans
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro q hq
  obtain ⟨hn,h⟩ := Finset.mem_erase.mp (d.sub hq)
  exact boundary_cap (hs p hp) (hs q h) (hy hp h hn.symm) hr ha hb ht

end System
end Oler.Diagram
