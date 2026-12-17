module

public import Oler.Endpoints

/-! A generic sweep direction. At a multiple vertex all but the two extreme
sites charge a unique top or bottom point of their own cell. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Diagram
open MeasureTheory Real Metric Set

def X (c : ℝ) (p : Point) := p.2 0 + c*p.2 1
def H (c : ℝ) (z : Plane) := z 1 - c*z 0

variable {Y : Finset Point} {c : ℝ} {p q r : Point} {z : Plane}

theorem generic (hy : Packing Y) (hs : Slab Y) : ∃ c, InjOn (X c) ↑Y := by
  let f (w : Point × Point) := (w.2.2 0-w.1.2 0)/(w.1.2 1-w.2.2 1)
  obtain ⟨c,hc⟩ := ((Y ×ˢ Y).image f).exists_notMem
  refine ⟨c,?_⟩
  intro p hp q hq he
  unfold X at he
  by_contra hn
  have hh := sep_proj (hs p hp) (hs q hq) (hy hp hq hn)
  have hu : p.2 1 ≠ q.2 1 := by
    intro h
    rw [h] at he
    have h' : p.2 0 = q.2 0 := by linarith
    have he' : q.2 = p.2 := by apply PiLp.ext; intro i; fin_cases i <;> simp [h,h']
    rw [he',sub_self,norm_zero] at hh
    exact lt_irrefl _ hh
  apply hc
  refine Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,?_⟩
  exact (div_eq_iff (sub_ne_zero.mpr hu)).mpr (by linarith)

theorem sweep_identity (p q : Point) (c : ℝ) (z w : Plane) :
    ⟪w-z,q.2-p.2⟫ = (w 0-z 0)*(X c q-X c p)+(H c w-H c z)*(q.2 1-p.2 1) := by
  simp [X,H,PiLp.inner_apply,Fin.sum_univ_two]
  ring

theorem tied {p q : Point} (hp : p ∈ ties Y z) (hq : q ∈ ties Y z) : gap p q z = 0 := by
  obtain ⟨hm,hi⟩ := Finset.mem_filter.mp hp
  obtain ⟨hn,hj⟩ := Finset.mem_filter.mp hq
  exact sub_eq_zero.mpr (le_antisymm (hj _ hm) (hi _ hn))

def middle (Y : Finset Point) (c : ℝ) (z : Plane) (p : Point) : Prop :=
  p ∈ ties Y z ∧ (∃ q ∈ ties Y z, X c q < X c p) ∧ (∃ r ∈ ties Y z, X c p < X c r)

theorem extreme (hy : Packing Y) (hs : Slab Y) (h : middle Y c z p) :
    (∀ w ∈ powerCell Y p, w ≠ z → H c w < H c z) ∨
    (∀ w ∈ powerCell Y p, w ≠ z → H c z < H c w) := by
  obtain ⟨hp,⟨q,hq,hq'⟩,r,hr,hr'⟩ := h
  have h₀ := (Finset.mem_filter.mp hp).1
  have h₁ := (Finset.mem_filter.mp hq).1
  have h₂ := (Finset.mem_filter.mp hr).1
  let a := X c p-X c q
  let b := X c r-X c p
  let D := b*(q.2 1-p.2 1)+a*(r.2 1-p.2 1)
  have ha : 0 < a := sub_pos.mpr hq'
  have hb : 0 < b := sub_pos.mpr hr'
  have he (w : Plane) : b*gap p q w+a*gap p r w = -2*D*(H c w-H c z) := by
    rw [diff p q w z,diff p r w z,tied hp hq,tied hp hr,sweep_identity _ _ c,sweep_identity _ _ c]
    unfold D a b
    ring
  have hn : D ≠ 0 := by
    have h₃ := strict_center (hs p h₀) (hs q h₁) (hy h₀ h₁ (fun h => hq'.ne (by rw [h])))
    have h₄ := strict_center (hs p h₀) (hs r h₂) (hy h₀ h₂ (fun h => hr'.ne (by rw [h])))
    intro h
    have hh := he p.2
    rw [h,mul_zero,zero_mul] at hh
    exact (add_pos (mul_pos hb h₃) (mul_pos ha h₄)).ne' hh
  have hh (w : Plane) (hw : w ∈ powerCell Y p) (hne : w ≠ z) :
      0 < -2*D*(H c w-H c z) := by
    have hq₁ : 0 ≤ gap p q w := sub_nonneg.mpr (hw q h₁)
    have hr₁ : 0 ≤ gap p r w := sub_nonneg.mpr (hw r h₂)
    have hd : H c w ≠ H c z := by
      intro hh
      rw [diff _ _ w z,tied hp hq,sweep_identity _ _ c,hh,sub_self,zero_mul,add_zero] at hq₁
      rw [diff _ _ w z,tied hp hr,sweep_identity _ _ c,hh,sub_self,zero_mul,add_zero] at hr₁
      have hx : w 0 = z 0 := by
        rcases lt_trichotomy (w 0) (z 0) with h|h|h
        · nlinarith only [hq₁,mul_pos (sub_pos.mpr h) (sub_pos.mpr hq')]
        · exact h
        · nlinarith only [hr₁,mul_pos (sub_pos.mpr h) (sub_pos.mpr hr')]
      unfold H at hh
      rw [hx] at hh
      apply hne
      have hy' : w 1 = z 1 := by linarith
      apply PiLp.ext; intro i; fin_cases i <;> simp [hx,hy']
    exact lt_of_le_of_ne ((he w) ▸ add_nonneg (mul_nonneg hb.le hq₁) (mul_nonneg ha.le hr₁))
      (Ne.symm (mul_ne_zero (mul_ne_zero (by norm_num) hn) (sub_ne_zero.mpr hd)))
  rcases lt_or_gt_of_ne hn with hd|hd
  · right; intro w hw hne; exact sub_pos.mp (pos_of_mul_pos_right (hh w hw hne) (by linarith))
  · left; intro w hw hne; exact sub_neg.mp (neg_of_mul_pos_right (hh w hw hne) (by linarith))


theorem per_site (hy : Packing Y) (hs : Slab Y) (c : ℝ) (p : Point) (V : Finset Plane) :
    (V.filter (fun z => middle Y c z p)).card ≤ 2 := by
  let T := V.filter (fun z => middle Y c z p)
  rcases T.eq_empty_or_nonempty with he|hne
  · change T.card ≤ 2; simp [he]
  obtain ⟨l,hl,hmin⟩ := T.exists_min_image (H c) hne
  obtain ⟨r,hr,hmax⟩ := T.exists_max_image (H c) hne
  have hm {t} (ht : t ∈ T) : t ∈ powerCell Y p :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2.1).2
  have hsub : T ⊆ {l,r} := by
    intro z hz
    by_contra h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    rcases extreme hy hs (Finset.mem_filter.mp hz).2 with hd|hd
    · exact (hd r (hm hr) (Ne.symm h.2)).not_ge (hmax z hz)
    · exact (hd l (hm hl) (Ne.symm h.1)).not_ge (hmin z hz)
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

theorem per_vertex (hc : InjOn (X c) ↑Y) (hz : 3 ≤ (ties Y z).card) :
    (ties Y z).card ≤ 3*(Y.filter (middle Y c z)).card := by
  have hn := Finset.card_pos.mp (show 0 < (ties Y z).card by omega)
  obtain ⟨l,hl,hmin⟩ := (ties Y z).exists_min_image (X c) hn
  obtain ⟨r,hr,hmax⟩ := (ties Y z).exists_max_image (X c) hn
  have hsub : ties Y z ⊆ Y.filter (middle Y c z) ∪ {l,r} := by
    intro p hp
    have h₁ := (Finset.mem_filter.mp hp).1
    by_cases h : p ∈ ({l,r} : Finset Point)
    · exact Finset.mem_union_right _ h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h₁,hp,
      ⟨l,hl,(hmin _ hp).lt_of_ne fun h' => h.1 (hc h₁ (Finset.mem_filter.mp hl).1 h'.symm)⟩,
      ⟨r,hr,(hmax _ hp).lt_of_ne fun h' => h.2 (hc h₁ (Finset.mem_filter.mp hr).1 h')⟩⟩)
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have he : ({l,r} : Finset Point).card ≤ 2 := Finset.card_le_two
  omega

theorem total_incidence (hy : Packing Y) (hs : Slab Y) (V : Finset Plane)
    (hv : ∀ z ∈ V, 3 ≤ (ties Y z).card) :
    ∑ z ∈ V, (ties Y z).card ≤ 6*Y.card := by
  obtain ⟨c,hc⟩ := generic hy hs
  calc
    _ ≤ ∑ z ∈ V, 3*(Y.filter (middle Y c z)).card :=
      Finset.sum_le_sum fun z hz => per_vertex hc (hv z hz)
    _ = 3 * ∑ p ∈ Y, (V.filter (fun z => middle Y c z p)).card := by
      rw [← Finset.mul_sum]
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ 3 * ∑ _p ∈ Y, 2 := Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun p _ => per_site hy hs c p V))
    _ = _ := by simp; omega

theorem degree_bound {P : Finset Point} (hy : Packing Y) (hs : Slab Y) (hP : P ⊆ Y)
    (m : Point → ℕ) (hd : ∀ p ∈ P, ∃ d : System Y p, m p = d.S.card) :
    ∑ p ∈ P, m p ≤ 6*Y.card := by
  have h (p) (hp : p ∈ P) : ∃ V : Finset Plane, V.card = m p ∧
      ∀ z ∈ V, p ∈ ties Y z ∧ 3 ≤ (ties Y z).card := by
    obtain ⟨d,he⟩ := hd p hp
    rw [he]
    exact d.vertices (hP hp)
  choose! F hf hv using h
  let V := P.biUnion F
  have hz (z) (hz : z ∈ V) : 3 ≤ (ties Y z).card := by
    obtain ⟨p,hp,hh⟩ := Finset.mem_biUnion.mp hz
    exact (hv p hp z hh).2
  apply le_trans _ (total_incidence hy hs V hz)
  calc
    _ ≤ ∑ p ∈ P, (V.filter (fun z => p ∈ ties Y z)).card := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← hf p hp]
      exact Finset.card_le_card fun z h' => Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨p,hp,h'⟩,(hv p hp z h').1⟩
    _ = ∑ z ∈ V, (P.filter (fun p => p ∈ ties Y z)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun z _ => Finset.card_le_card fun _ h' => (Finset.mem_filter.mp h').2

end Oler.Diagram
