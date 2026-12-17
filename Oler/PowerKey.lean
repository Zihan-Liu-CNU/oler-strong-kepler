module

public import Oler.PowerDisjoint

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable {Y s : Finset Space} {z x p q : Space} {d : ℝ}

def Short (s : Finset Space) : Prop := ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ‖p-q‖ < 2*R

theorem Empty.short (h : Empty Y s z d) (hf : d = R^2 → Free s z) : Short s := by
  intro p hp q hq hn
  have hd : ‖p-q‖^2 + ‖(p-z)+(q-z)‖^2 = 4*d := by
    rw [← sub_sub_sub_cancel_right p q z,norm_sub_sq_real,norm_add_sq_real,h.on _ hp,h.on _ hq]
    ring
  by_contra! he
  have hs : (p-z)+(q-z) = 0 := by
    apply norm_eq_zero.mp
    nlinarith only [hd,h.bound,pow_le_pow_left₀ (by linarith [Rpos] : 0 ≤ 2*R) he 2]
  have hr : d = R^2 := by
    rw [hs,norm_zero] at hd
    exact h.bound.antisymm (by nlinarith only [hd,pow_le_pow_left₀ (by linarith [Rpos] : 0 ≤ 2*R) he 2])
  let i : ↥s := ⟨p,hp⟩
  let j : ↥s := ⟨q,hq⟩
  let g := fun u : ↥s => (if i = u then (1:ℝ) else 0) + (if j = u then 1 else 0)
  have hh : ∑ u : ↥s, g u • ((u:Space)-z) = 0 := by
    simp [g,add_smul,sum_add_distrib,ite_smul,i,j,hs]
  have hv := Fintype.linearIndependent_iff.mp (hf hr) g hh i
  simp [g,i,j,hn.symm] at hv

theorem Cell.short (h : Cell Y s z) : Short s := by
  rcases h with ⟨_,he,hf⟩|⟨_,_,hd,he⟩
  · exact he.short fun _ => hf
  exact he.short (fun h => (hd.ne h).elim)

abbrev Key := Finset Space × Option Space

def Valid (Y : Finset Space) (k : Key) : Prop :=
  match k.2 with
  | none => k.1 ⊆ Y ∧ k.1.Nonempty ∧ k.1.card ≤ 2 ∧ Short k.1
  | some w => Cell Y k.1 w

def body (Y : Finset Space) (k : Key) : Set Space :=
  match k.2 with
  | none => region Y k.1
  | some w => shape k.1 w

theorem keys_finite (hy : UnitSet Y) : {k | Valid Y k}.Finite := by
  have h₁ := Y.powerset.finite_toSet.image (fun s => (s,(none : Option Space)))
  have h₂ := (tiles_finite hy).image (fun r => (r.1,some r.2))
  refine (h₁.union h₂).subset ?_
  rintro ⟨s,_|z⟩ h
  · change s ⊆ Y ∧ _ at h
    exact Or.inl ⟨s,mem_powerset.mpr h.1,rfl⟩
  · exact Or.inr ⟨(s,z),h,rfl⟩

variable {k l : Key}
theorem Valid.data (h : Valid Y k) :
    k.1 ⊆ Y ∧ k.1.Nonempty ∧ k.1.card ≤ 4 ∧ Short k.1 := by
  obtain ⟨s,_|z⟩ := k
  · change s ⊆ Y ∧ _ at h
    exact ⟨h.1,h.2.1,h.2.2.1.trans (by decide),h.2.2.2⟩
  · change Cell Y s z at h
    obtain ⟨h₁,h₂,h₃⟩ := h.data
    exact ⟨h₁,card_pos.mp (by simpa using (show 0 < s.card by omega)),h₃,h.short⟩

theorem Valid.ae_region (h : Valid Y k) (hy : UnitSet Y) :
    ∀ᵐ x ∂volume, x ∈ body Y k → x ∈ region Y k.1 := by
  obtain ⟨s,_|z⟩ := k
  · exact Eventually.of_forall fun _ hx => hx
  exact Cell.ae_region h hy

theorem body_measurable (hy : UnitSet Y) (k : Key) : MeasurableSet (body Y k) := by
  obtain ⟨s,_|z⟩ := k
  · exact region_measurable hy _
  change MeasurableSet (shape s z)
  unfold shape
  split
  · exact ((s.finite_toSet.insert z).isCompact_convexHull ℝ).measurableSet
  exact (s.finite_toSet.isCompact_convexHull ℝ).measurableSet

theorem Valid.subset (h : Valid Y k) : body Y k ⊆ Local.covered Y := by
  obtain ⟨s,_|z⟩ := k
  · exact region_subset .. 
  exact Cell.covered h

theorem Valid.disjoint (hk : Valid Y k) (hl : Valid Y l) (hy : UnitSet Y) (hn : k ≠ l) :
    AEDisjoint volume (body Y k) (body Y l) := by
  by_cases he : k.1 = l.1
  · obtain ⟨s,v⟩ := k
    obtain ⟨t,w⟩ := l
    change s = t at he
    subst t
    cases v <;> cases w
    · exact (hn rfl).elim
    · change s ⊆ Y ∧ _ at hk
      exact False.elim ((show ¬ 3 ≤ (2:ℕ) by decide) ((Cell.data hl).2.1.trans hk.2.2.1))
    · change s ⊆ Y ∧ _ at hl
      exact False.elim ((show ¬ 3 ≤ (2:ℕ) by decide) ((Cell.data hk).2.1.trans hl.2.2.1))
    · exact Cell.disjoint hk hl hy (fun e => hn (congrArg
        (fun r : Finset Space × Space => (r.1,some r.2)) e))
  suffices hh : ∀ᵐ x ∂volume, x ∉ body Y k ∩ body Y l by
    change volume (body Y k ∩ body Y l) = 0
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hh
  filter_upwards [hk.ae_region hy,hl.ae_region hy] with x hx hx' h
  exact Set.disjoint_left.mp (regions_disjoint hy he) (hx h.1) (hx' h.2)

end Oler.Power
