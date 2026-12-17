module

public import Oler.Bridge

/-! Translate the annulus to the origin and discard zero-weight sites. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler.Rays
open Real Set

def shell (Y : Finset Space) (v : Space) :=
  ∀ p ∈ Y, 1 ≤ ‖p-v‖ ∧ ‖p-v‖ ≤ 63/50

def ShellBound : Prop :=
  ∀ Y : Finset Space, UnitSet Y → shell Y 0 → ∑ p ∈ Y, kiss ‖p‖ ≤ 12

theorem shell_bound {Y : Finset Space} {v : Space} (hy : UnitSet Y) (hs : shell Y v)
    (h : ShellBound) : ∑ p ∈ Y, kiss ‖p-v‖ ≤ 12 := by
  let f (p : Space) := p-v
  have hi : Function.Injective f := fun _ _ => sub_left_inj.mp
  have hy' : UnitSet (Y.image f) := by
    intro a ha b hb hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    simp only [f,sub_sub_sub_cancel_right]
    exact hy hp hq (mt (congrArg f) hn)
  have hs' : shell (Y.image f) 0 := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    simpa [f] using hs p hp
  have H := h _ hy' hs'
  rwa [Finset.sum_image hi.injOn] at H

theorem weighted_of_shell (h : ShellBound) : WeightedKissing := by
  intro Y hy v hv
  let P := Y.erase v
  let T := P.filter (fun p => ‖p-v‖ ≤ 63/50)
  have sub : T ⊆ Y := fun _ hp => Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have ht : UnitSet T := fun _ hp _ hq => hy (sub hp) (sub hq)
  have hs : shell T v := by
    intro p hp
    have he := Finset.mem_filter.mp hp
    have hd := hy (sub hp) hv (Finset.mem_erase.mp he.1).1
    exact ⟨by nlinarith [norm_nonneg (p-v)],he.2⟩
  rw [Local.kappa,sub_nonneg]
  have h₀ : ∑ p ∈ T, Local.value v p = ∑ p ∈ P, Local.value v p := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hn
    have hu : ¬ ‖p-v‖ ≤ 63/50 := fun hx => hn (Finset.mem_filter.mpr ⟨hp,hx⟩)
    rw [Local.value,norm_sub_rev,kiss,max_eq_left (by linarith : (63/50-‖p-v‖)/(13/50) ≤ 0)]
  change ∑ p ∈ P, Local.value v p ≤ 12
  rw [← h₀,Finset.sum_congr rfl (fun p _ => show Local.value v p = kiss ‖p-v‖ by
    rw [Local.value,norm_sub_rev])]
  exact shell_bound ht hs h

end Oler.Rays
