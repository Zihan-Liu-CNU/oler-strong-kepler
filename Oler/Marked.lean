module

public import Oler.Frame

/-! Lemma 9.1 in the original Euclidean coordinates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler.Euclid
open Set Real

def disk (v w : Space) := {x | ‖v-x‖^2 = ‖w-x‖^2 ∧ ‖v-x‖^2 ≤ (1:ℝ)/2}
def face (v w : Space) (X : Set Space) :=
  {x | x ∈ disk v w ∧ ∀ p ∈ X, ‖v-x‖^2 ≤ ‖p-x‖^2}
def labels (v w : Space) (X : Set Space) := {p | p ∈ X ∧ p ≠ v ∧ p ≠ w ∧
  ∃ x ∈ face v w X, ∃ y ∈ face v w X, x ≠ y ∧
    ‖p-x‖^2 = ‖v-x‖^2 ∧ ‖p-y‖^2 = ‖v-y‖^2}
def cuts (v w p : Space) := ∃ x ∈ disk v w, ‖p-x‖^2 < ‖v-x‖^2
def separated (X : Set Space) := X.Pairwise fun x y => 1 ≤ ‖x-y‖^2
def full (X : Set Space) := separated X ∧ ∀ x : Space, ∃ y ∈ X, ‖x-y‖^2 < 1

namespace Frame
variable {v w : Space} (F : Frame v w)
def lift (z : Plane) : Space := F.f.symm (0,z)
@[simp] theorem lift_eq (z : Plane) : F.f (F.lift z) = (0,z) := F.f.apply_symm_apply _
theorem inj : Function.Injective F.lift := by
  intro z u h
  have hh := congrArg F.f h
  rw [lift_eq, lift_eq] at hh
  exact congrArg Prod.snd hh

theorem left_sq (z : Plane) : ‖v-F.lift z‖^2 = F.e.a^2 + ‖z‖^2 := by
  rw [← F.iso,F.l,lift_eq]
  simp [Edge.left,d2]
theorem sq (p : Space) (z : Plane) : ‖p-F.lift z‖^2 = d2 (F.f p) (0,z) := by
  rw [← F.iso,lift_eq]

theorem disk_lift (z : Plane) : F.lift z ∈ disk v w ↔ ‖z‖ ≤ F.e.m := by
  have hw : ‖w-F.lift z‖^2 = F.e.a^2 + ‖z‖^2 := by
    rw [← F.iso,F.r,lift_eq]
    simp [Edge.right,d2]
  unfold disk
  rw [mem_ofPred_eq,F.left_sq,hw,and_iff_right rfl]
  constructor <;> intro h <;> nlinarith [F.e.radii,F.e.mpos,norm_nonneg z]

theorem on_plane {x : Space} (hx : x ∈ disk v w) : ∃ z, x = F.lift z := by
  have hh := hx.1
  rw [← F.iso, ← F.iso, F.l, F.r] at hh
  simp only [Edge.left, Edge.right, d2] at hh
  have hu : F.e.a * (F.f x).1 = 0 := by linarith only [hh]
  have hz := (mul_eq_zero.mp hu).resolve_left (by linarith [F.e.amin])
  refine ⟨(F.f x).2,F.f.injective ?_⟩
  rw [lift_eq]
  exact Prod.ext hz rfl

theorem cuts_iff (p : Space) : cuts v w p ↔ F.e.cuts (F.f p) := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨z,rfl⟩ := F.on_plane hx
    rw [F.left_sq,F.sq] at h
    exact ⟨z,(F.disk_lift z).mp hx,h⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨F.lift z,(F.disk_lift z).mpr hz,by rw [F.left_sq,F.sq]; exact h⟩

theorem face_iff (X : Set Space) (z : Plane) :
    F.lift z ∈ face v w X ↔ z ∈ F.e.face (F.f '' X) := by
  constructor
  · rintro ⟨hz,h⟩
    refine ⟨(F.disk_lift z).mp hz,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    rw [← F.left_sq, ← F.sq]
    exact h p hp
  · rintro ⟨hz,h⟩
    refine ⟨(F.disk_lift z).mpr hz, fun p hp => ?_⟩
    rw [F.left_sq,F.sq]
    exact h _ (mem_image_of_mem _ hp)

theorem labels_iff (X : Set Space) (p : Space) :
    p ∈ labels v w X ↔ F.f p ∈ F.e.labels (F.f '' X) := by
  constructor
  · rintro ⟨hp,hv,hw,x,hx,y,hy,hne,h₁,h₂⟩
    obtain ⟨z,rfl⟩ := F.on_plane hx.1
    obtain ⟨u,rfl⟩ := F.on_plane hy.1
    rw [F.left_sq,F.sq] at h₁ h₂
    exact ⟨mem_image_of_mem _ hp,by rw [← F.l]; exact F.f.injective.ne hv,
      by rw [← F.r]; exact F.f.injective.ne hw,z,(F.face_iff X z).mp hx,
      u,(F.face_iff X u).mp hy,fun he => hne (congrArg _ he),h₁,h₂⟩
  · rintro ⟨hp,hv,hw,z,hz,u,hu,hne,h₁,h₂⟩
    rw [← F.l] at hv
    rw [← F.r] at hw
    refine ⟨(F.f.injective.mem_set_image).mp hp, fun he => hv (congrArg _ he),
      fun he => hw (congrArg _ he),F.lift z,(F.face_iff X z).mpr hz,F.lift u,
      (F.face_iff X u).mpr hu,F.inj.ne hne,?_,?_⟩
    · rw [F.left_sq,F.sq]; exact h₁
    · rw [F.left_sq,F.sq]; exact h₂

end Frame

/-- Lemma 9.1, including every strictly cutting constraint. The
construction is for one specified edge at a time. -/
theorem lemma91 {X : Set Space} (hp : separated X) {v w : Space} (hv : v ∈ X)
    (hw : w ∈ X) (hl : 1 ≤ ‖v-w‖) (hu : ‖v-w‖ < √2) :
    ∃ Y : Set Space, full Y ∧ v ∈ Y ∧ w ∈ Y ∧
      face v w X = face v w Y ∧ labels v w X = labels v w Y ∧
      ∀ p, cuts v w p → (p ∈ X ↔ p ∈ Y) := by
  obtain ⟨F⟩ := frame_exists hl hu
  have hX : Packing (F.f '' X) := by
    rintro _ ⟨p,hp',rfl⟩ _ ⟨q,hq,rfl⟩ hne
    rw [F.iso]
    exact hp hp' hq (fun h => hne (congrArg _ h))
  have h₁ : F.e.left ∈ F.f '' X := ⟨v,hv,F.l⟩
  have h₂ : F.e.right ∈ F.f '' X := ⟨w,hw,F.r⟩
  obtain ⟨Z,hz,hv',hw',hc,hf,hs⟩ := F.e.protect _ hX h₁ h₂
  let Y := F.f ⁻¹' Z
  have he : F.f '' Y = Z := image_preimage_eq _ F.f.surjective
  refine ⟨Y,⟨?_,?_⟩,show F.f v ∈ Z by rw [F.l]; exact hv',
    show F.f w ∈ Z by rw [F.r]; exact hw',?_,?_,?_⟩
  · intro p hp' q hq hn
    rw [← F.iso]
    exact hz.1 hp' hq (F.f.injective.ne hn)
  · intro x
    by_contra! h
    apply hz.2 (F.f x)
    intro p hp'
    obtain ⟨q,rfl⟩ := F.f.surjective p
    rw [F.iso]
    exact h q hp'
  · ext x
    by_cases hx : x ∈ disk v w
    · obtain ⟨z,rfl⟩ := F.on_plane hx
      rw [F.face_iff,F.face_iff,he,hf]
    · exact iff_of_false (fun h => hx h.1) (fun h => hx h.1)
  · ext p
    rw [F.labels_iff,F.labels_iff,he,hs]
  · intro p h
    exact (F.f.injective.mem_set_image).symm.trans (hc (F.f p) ((F.cuts_iff p).mp h))

end Oler.Euclid
