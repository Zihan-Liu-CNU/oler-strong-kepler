module

public import Oler.PowerPayment
public import Mathlib.Analysis.Normed.Affine.MazurUlam

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable (f : Space ≃ᵢ Space)
variable {Y s : Finset Space} {x p q z : Space} {d : ℝ} {a : Space → ℝ} {k : Key}

def lin := f.toRealAffineIsometryEquiv.linearIsometryEquiv

theorem diff (p q : Space) : lin f (p-q) = f p - f q := f.toRealAffineIsometryEquiv.map_vsub p q

theorem map_sq (p q : Space) : ‖f p-f q‖ = ‖p-q‖ := by rw [← diff,(lin f).norm_map]

theorem vol_iso : MeasurePreserving f volume volume := by
  have he : (fun v => v+f 0) ∘ lin f = (f : Space → Space) := by
    ext x
    have hx := diff f x 0
    rw [sub_zero] at hx
    simp only [Function.comp_apply,hx,sub_add_cancel]
  rw [← he]
  exact (measurePreserving_add_right volume (f 0)).comp (lin f).measurePreserving

theorem mem_image_iff : f p ∈ s.image f ↔ p ∈ s := by
  rw [Finset.mem_image]
  simp [f.injective.eq_iff]

theorem back_mem (hp : p ∈ s.image f) : f.symm p ∈ s := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  simpa

theorem back_image (s : Finset Space) : (s.image f).image f.symm = s := by
  simp [Finset.image_image,Function.comp_def]

theorem Empty.iso (h : Empty Y s z d) : Empty (Y.image f) (s.image f) (f z) d := by
  refine ⟨Finset.image_subset_image h.sub,h.nonempty.image _,h.bound,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [map_sq,h.on q hq]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  rw [map_sq]
  exact h.far _ hq

theorem Free.iso (h : Free s z) : Free (s.image f) (f z) := by
  let j : ↥(s.image f) → ↥s := fun p => ⟨f.symm p,back_mem f p.property⟩
  have hj : Function.Injective j := fun _ _ he => Subtype.ext
    (f.symm.injective (congrArg Subtype.val he))
  let L := (lin f).toLinearEquiv.toLinearMap
  have hl := (LinearIndependent.comp h j hj).map' L (LinearMap.ker_eq_bot.mpr (lin f).injective)
  unfold Free
  convert hl using 1
  funext p
  change (p:Space) - f z = lin f (f.symm p-z)
  rw [diff,f.apply_symm_apply]

theorem Weights.iso (h : Weights Y x z a) (hne : (supp Y a).Nonempty) :
    Weights (Y.image f) (f x) (f z) (a ∘ f.symm) := by
  have he := ((h.empty hne).iso f).radius (f x)
  have hm : ∑ p ∈ Y.image f, (a ∘ f.symm) p = ∑ p ∈ Y,a p := by
    rw [sum_image f.injective.injOn]; simp
  refine ⟨fun p hp => h.pos _ (back_mem f hp),hm.trans_le h.mass,
    fun hn => he.trans (h.boundary (fun hh => hn (hm.trans hh))),?_,?_⟩
  · intro p hp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [map_sq,he]
    exact h.tight q hq (by simpa using ha)
  rw [sum_image f.injective.injOn,← diff,← h.repr,map_sum]
  exact sum_congr rfl fun p _ => by simp [map_smul,diff]

theorem supp_iso (Y : Finset Space) (a : Space → ℝ) :
    supp (Y.image f) (a ∘ f.symm) = (supp Y a).image f := by
  ext p
  obtain ⟨q,rfl⟩ := f.surjective p
  rw [mem_image_iff f,supp,supp,Finset.mem_filter,Finset.mem_filter,mem_image_iff f]
  simp

def act (k : Key) : Key := (k.1.image f,k.2.map f)

theorem act_back (k : Key) : act f.symm (act f k) = k := by
  obtain ⟨s,_|z⟩ := k <;> simp [act,back_image]

theorem act_inj : Function.Injective (act f) :=
  Function.LeftInverse.injective (show Function.LeftInverse (act f.symm) (act f) from act_back f)

theorem Short.iso (h : Short s) : Short (s.image f) := by
  intro p hp q hq hn
  obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hq
  rw [map_sq]
  exact h p hp' q hq' (mt (congrArg f) hn)

theorem Valid.iso (h : Valid Y k) : Valid (Y.image f) (act f k) := by
  obtain ⟨s,_|z⟩ := k
  · change s ⊆ Y ∧ s.Nonempty ∧ s.card ≤ 2 ∧ Short s at h
    change s.image f ⊆ Y.image f ∧ _ 
    exact ⟨Finset.image_subset_image h.1,h.2.1.image _,Finset.card_image_le.trans h.2.2.1,
      h.2.2.2.iso f⟩
  change Cell Y s z at h
  change Cell (Y.image f) (s.image f) (f z)
  have hc := Finset.card_image_of_injective s f.injective
  rcases h with ⟨h,he,hf⟩|⟨h,d,hd,he⟩
  · exact Or.inl ⟨hc.trans h,he.iso f,hf.iso f⟩
  exact Or.inr ⟨hc.trans h,d,hd,he.iso f⟩

end Oler.Power
