module

public import Oler.PowerCharge

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Local Finset
variable {Y X s : Finset Space} {p x z : Space} {d : ℝ} {a : Space → ℝ}

theorem Empty.transfer (h : Empty Y s z d) (hs : s ⊆ X)
    (hf : ∀ p ∈ X, p ∉ Y → ∀ q ∈ s, 2*R < dist p q) : Empty X s z d := by
  refine ⟨hs,h.nonempty,h.bound,h.on,?_⟩
  intro p hp
  by_cases hh : p ∈ Y
  · exact h.far _ hh
  obtain ⟨q,hq⟩ := h.nonempty
  have ht := hf p hp hh q hq
  have hd : dist z q ≤ R := mem_closedBall.mp (closed_iff.mpr ((h.on q hq).trans_le h.bound))
  have hu : R ≤ dist p z := by linarith only [ht,hd,dist_triangle p z q]
  rw [← dist_eq_norm]
  exact h.bound.trans (pow_le_pow_left₀ Rpos.le hu 2)

theorem Weights.transfer (ha : Weights Y x z a) (hs : supp Y a ⊆ X) (hn : (supp Y a).Nonempty)
    (hf : ∀ p ∈ X, p ∉ Y → ∀ q ∈ supp Y a, 2*R < dist p q) :
    ∃ b, Weights X x z b ∧ supp X b = supp Y a := by
  have he := (ha.empty hn).transfer hs hf
  let b := fun p => if p ∈ supp Y a then a p else 0
  have hb : ∀ p ∈ supp Y a, b p = a p := fun _ hp => ite_eq_left hp
  have h₀ : ∀ p ∉ supp Y a, b p = 0 := fun _ hp => ite_eq_right hp
  have hm : ∑ p ∈ X,b p = ∑ p ∈ Y,a p := by
    rw [← sum_subset hs (f := b) (fun p _ hp => h₀ p hp),sum_congr rfl hb,
      ha.restrict_sum _ (fun _ h => h)]
  refine ⟨b,⟨?_,hm.trans_le ha.mass,?_,?_,?_⟩,?_⟩
  · intro p _
    by_cases hp : p ∈ supp Y a
    · rw [hb p hp]; exact (Finset.mem_filter.mp hp).2.le
    exact (h₀ p hp).ge
  · intro hh
    rw [he.radius]
    exact ha.boundary fun hn => hh (hm.trans hn)
  · intro p _ hp
    exact (he.on _ (by_contra fun h => hp (h₀ _ h))).trans (he.radius _).symm
  · rw [← sum_subset hs (f := fun p => b p • (p-z)) (fun p _ hp => by simp [h₀ p hp]),
      sum_congr rfl (fun p hp => congrArg (· • (p-z)) (hb p hp)),
      ha.restrict_sum _ (fun _ e => by simp [e]),ha.repr]
  · ext p
    by_cases hp : p ∈ supp Y a
    · exact iff_of_true (Finset.mem_filter.mpr ⟨hs hp,
        (Finset.mem_filter.mp hp).2.trans_eq (hb p hp).symm⟩) hp
    exact iff_of_false (fun hh => (Finset.mem_filter.mp hh).2.ne' (h₀ p hp)) hp

theorem Weights.cover (ha : Weights Y x z a) (hn : (supp Y a).Nonempty) : x ∈ covered Y :=
  ha.covered_iff.mpr (hn.mono ha.supp_ties)

variable {k : Key}

theorem Valid.transfer (h : Valid Y k) (hs : k.1 ⊆ X)
    (hf : ∀ p ∈ X, p ∉ Y → ∀ q ∈ k.1, 2*R < dist p q) : Valid X k := by
  obtain ⟨s,_|z⟩ := k
  · change s ⊆ Y ∧ _ at h
    exact ⟨hs,h.2⟩
  change Cell Y s z at h
  rcases h with ⟨hh,he,hu⟩|⟨hh,d,hd,he⟩
  · exact Or.inl ⟨hh,he.transfer hs hf,hu⟩
  exact Or.inr ⟨hh,d,hd,he.transfer hs hf⟩

theorem Valid.body_mono (h : Valid Y k) (hx : UnitSet X) (hs : k.1 ⊆ X)
    (hf : ∀ p ∈ X, p ∉ Y → ∀ q ∈ k.1, 2*R < dist p q) :
    body Y k ⊆ body X k := by
  obtain ⟨s,_|z⟩ := k
  · change s ⊆ Y ∧ s.Nonempty ∧ s.card ≤ 2 ∧ Short s at h
    change region Y s ⊆ region X s
    rintro x ⟨_,z,a,ha,rfl⟩
    obtain ⟨b,hb,he⟩ := ha.1.transfer hs h.2.1 hf
    refine ⟨hb.cover (he.symm ▸ h.2.1),z,b,hb.lowest hx ?_ ?_,he⟩
    · rw [he]; exact h.2.2.1
    · rw [he]; exact h.2.2.2
  exact Set.Subset.rfl

theorem clear_mono (hf : ∀ q ∈ X, q ∉ Y → 2*R < dist q p) : clear Y p ⊆ clear X p := by
  intro x h
  refine ⟨h.1,fun q hq => ?_⟩
  by_cases he : q ∈ Y
  · exact h.2 _ he
  rw [dist_comm]
  linarith only [hf q hq he,dist_triangle q x p,mem_sphere.mp h.1]

end Oler.Power
