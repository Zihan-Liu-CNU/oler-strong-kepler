module

public import Oler.Meridian

/-! Lemma 9.1 in the paper's axial coordinates. We prove it for arbitrary
packings. The two maximal choices are made separately, both by Zorn. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
namespace Oler.Edge
variable (e : Edge)

def face (X : Set Point) : Set Plane :=
  {z | ‖z‖ ≤ e.m ∧ ∀ p ∈ X, e.a^2 + ‖z‖^2 ≤ d2 p (0,z)}

def cuts (p : Point) : Prop :=
  ∃ z : Plane, ‖z‖ ≤ e.m ∧ d2 p (0,z) < e.a^2 + ‖z‖^2

/-- A label is an extra site tight at two distinct points on the face.
This records the label on the whole nontrivial straight side, ignoring tangencies. -/
def labels (X : Set Point) : Set Point := {p | p ∈ X ∧ p ≠ e.left ∧ p ≠ e.right ∧
  ∃ z ∈ e.face X, ∃ w ∈ e.face X, z ≠ w ∧
    d2 p (0,z) = e.a^2 + ‖z‖^2 ∧ d2 p (0,w) = e.a^2 + ‖w‖^2}

theorem inactive {p : Point} (hp : p ∉ e.active) {z : Plane} (hz : ‖z‖ ≤ e.m) :
    e.a^2 + ‖z‖^2 ≤ d2 p (0,z) := by
  have hh : 1/2 ≤ e.cost p := le_of_not_gt hp
  unfold cost at hh
  simp only [d2, sub_zero, norm_sub_sq_real]
  linarith only [e.radii, hh, real_inner_le_norm p.2 z,
    mul_le_mul_of_nonneg_left hz (norm_nonneg p.2)]

theorem cuts_iff (p : Point) : e.cuts p ↔ p ∈ e.active := by
  constructor
  · rintro ⟨z,hz,h⟩
    by_contra hn
    exact h.not_ge (e.inactive hn hz)
  · intro hp
    change p.1^2 + (‖p.2‖ - e.m)^2 < 1/2 at hp
    by_cases h : ‖p.2‖ = 0
    · refine ⟨0, by simpa using e.mpos.le, ?_⟩
      simp only [d2, sub_zero, norm_zero, h]
      rw [h] at hp
      linarith [e.radii]
    · let k := e.m / ‖p.2‖
      have hk : 0 ≤ k := div_nonneg e.mpos.le (norm_nonneg _)
      have hm : k * ‖p.2‖ = e.m := div_mul_cancel₀ _ h
      refine ⟨k • p.2, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk, hm]
      · simp only [d2, sub_zero, norm_sub_sq_real, real_inner_smul_self_right]
        rw [← mul_assoc k, hm]
        linarith [e.radii]

theorem label_active {X : Set Point} (hX : Packing X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) {p : Point} (hp : p ∈ e.labels X) : p ∈ e.active := by
  obtain ⟨hx, hpl, hpr, z, hz, w, hw, hzw, ht, hu⟩ := hp
  have hn := e.near_end (hX hx hl hpl) (hX hx hr hpr)
  have h1 : ‖z + w‖ < 2*e.m := by
    have hne := sq_pos_of_pos (norm_sub_pos_iff.mpr hzw)
    rw [norm_sub_sq_real] at hne
    have ha := pow_le_pow_left₀ (norm_nonneg _) hz.1 2
    have hb := pow_le_pow_left₀ (norm_nonneg _) hw.1 2
    nlinarith only [hne, ha, hb, norm_add_sq_real z w, norm_nonneg (z+w), e.mpos]
  simp only [d2, sub_zero, norm_sub_sq_real] at ht hu
  have h2 := real_inner_le_norm p.2 (z+w)
  rw [inner_add_right] at h2
  have h3 := mul_le_mul_of_nonneg_left h1.le (norm_nonneg p.2)
  have hcost : e.cost p ≤ 1/2 := by unfold cost; linarith only [h2,h3,ht,hu,e.radii]
  have h4 := mul_lt_mul_of_pos_left h1 (e.transverse_pos hcost hn)
  change e.cost p < 1/2
  unfold cost
  linarith only [h2,h4,ht,hu,e.radii]

theorem face_mono_active {X Y : Set Point} (h : ∀ p ∈ e.active, p ∈ X → p ∈ Y) :
    e.face Y ⊆ e.face X := by
  rintro z ⟨hz,hY⟩
  refine ⟨hz, fun p hp => ?_⟩
  by_cases ha : p ∈ e.active
  · exact hY p (h p ha hp)
  · exact e.inactive ha hz

theorem labels_mono {X Y : Set Point} (hX : Packing X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) (hf : e.face X = e.face Y)
    (h : ∀ p ∈ e.active, p ∈ X → p ∈ Y) : e.labels X ⊆ e.labels Y := by
  intro p hp
  have hy := h p (e.label_active hX hl hr hp) hp.1
  unfold labels
  rw [← hf]
  exact ⟨hy, hp.2⟩

/-- Lemma 9.1. No global completion preserving every edge is claimed. -/
theorem protect (X : Set Point) (hX : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X) :
    ∃ Y : Set Point, Saturated Y ∧ e.left ∈ Y ∧ e.right ∈ Y ∧
      (∀ p, e.cuts p → (p ∈ X ↔ p ∈ Y)) ∧
      e.face X = e.face Y ∧ e.labels X = e.labels Y := by
  let V := X ∩ (e.active ∪ e.rim)
  let D := V ∪ e.rim
  have hv : Packing V := Set.Pairwise.mono (Set.inter_subset_left) hX
  obtain ⟨Z, hvz, hzd, hz, hmax⟩ := maximal_extension V D hv Set.subset_union_left
  have zl : e.left ∈ Z := hvz ⟨hl, Or.inr e.left_rim⟩
  have zr : e.right ∈ Z := hvz ⟨hr, Or.inr e.right_rim⟩
  have bound : ∀ q ∈ Z, e.cost q ≤ 1/2 := by
    intro q hq
    rcases hzd hq with ⟨_,ha|ha⟩ | ha
    · exact le_of_lt ha
    · exact le_of_eq ha
    · exact le_of_eq ha
  obtain ⟨Y, hzy, hy⟩ := saturate hz
  have agree : ∀ p ∈ e.active, p ∈ X ↔ p ∈ Y := by
    intro p hp
    refine ⟨fun h => hzy (hvz ⟨h, Or.inl hp⟩), fun h => ?_⟩
    by_cases hZ : p ∈ Z
    · rcases hzd hZ with hV | hrim
      · exact hV.1
      · exact False.elim ((ne_of_lt (show e.cost p < 1/2 from hp)) hrim)
    · have hadd : CanAdd Z p := by
        intro q hq
        exact hy.1 h (hzy hq) (fun he => hZ (he ▸ hq))
      obtain ⟨w,hw,hw'⟩ := e.push_to_rim zl zr bound hp hadd
      exact (hmax w (Or.inr hw) hw').elim
  have fwd := fun p hp => (agree p hp).mp
  have rev := fun p hp => (agree p hp).mpr
  have hf := Set.Subset.antisymm (e.face_mono_active rev) (e.face_mono_active fwd)
  exact ⟨Y, hy, hzy zl, hzy zr, fun p hp => agree p ((e.cuts_iff p).mp hp), hf,
    Set.Subset.antisymm (e.labels_mono hX hl hr hf fwd)
      (e.labels_mono hy.1 (hzy zl) (hzy zr) hf.symm rev)⟩

end Oler.Edge
