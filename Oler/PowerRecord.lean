module

public import Oler.PowerCut

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge
variable {v w p z : Space} {s Y : Finset Space} {r : Record}

theorem packed (F : Euclid.Frame v w) (hy : UnitSet Y) :
    Packing (F.f '' (Y : Set Space)) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hn
  rw [F.iso]
  exact hy hp hq (mt (congrArg _) hn)

def verts (F : Euclid.Frame v w) (r : Record) := (F.e.vertices r).image F.f.symm
def recKey (F : Euclid.Frame v w) (r : Record) : Key := (verts F r,some (F.lift r.2))

variable (F : Euclid.Frame v w)

theorem mem_verts : p ∈ verts F r ↔ F.f p ∈ F.e.vertices r := by
  rw [verts,Finset.mem_image]
  exact ⟨by rintro ⟨q,hq,rfl⟩; simpa, fun h => ⟨_,h,F.f.symm_apply_apply p⟩⟩

theorem rec_ends (r : Record) : ({v,w} : Finset Space) ⊆ verts F r := by
  intro p hp
  rw [mem_verts]
  apply Finset.mem_union_left
  rcases Finset.mem_insert.mp hp with rfl|hp
  · rw [F.l]; exact mem_insert_self ..
  rw [Finset.mem_singleton.mp hp,F.r]
  simp [ends]

theorem verts_card (r : Record) : (verts F r).card = (F.e.vertices r).card :=
  Finset.card_image_of_injective _ F.f.symm.injective

theorem aligned_verts (r : Record) :
    (verts F r).image (align F) = (F.e.vertices r).image loc := by
  rw [verts,Finset.image_image]
  simp [Function.comp_def,align_apply]

theorem aligned_shape (r : Record) :
    shape ((verts F r).image (align F)) (align F (F.lift r.2)) = F.e.shape r := by
  rw [shape,Finset.card_image_of_injective _ (align F).injective,verts_card,
    aligned_verts,align_lift,Finset.coe_image]
  rfl

theorem record_empty (hv : v ∈ Y) (hw : w ∈ Y)
    (h : r ∈ F.e.core (F.f '' (Y : Set Space))) :
    Empty Y (verts F r) (F.lift r.2) (F.e.a^2 + ‖r.2‖^2) := by
  have hl : F.e.left ∈ F.f '' (Y : Set Space) := ⟨_,hv,F.l⟩
  have hr : F.e.right ∈ F.f '' (Y : Set Space) := ⟨_,hw,F.r⟩
  have hd := (F.face_iff Y r.2).mpr h.1
  refine ⟨?_,⟨v,rec_ends F r (mem_insert_self ..)⟩,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,he⟩ := F.e.own_sites hl hr h ((mem_verts F).mp hp)
    exact (F.f.injective he) ▸ (show q ∈ Y from hq)
  · rw [← F.left_sq,R_sq]
    exact hd.1.2
  · intro p hp
    rw [F.sq]
    rcases Finset.mem_union.mp ((mem_verts F).mp hp) with hh|hh
    · rw [ends,Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with hh|hh <;> simp [hh,left,right,d2]
    · exact (F.e.labelled h (show F.f p ∈ r.1 from
        (listOf_coe (F.e.core_info h).1).subset hh)).2
  intro q hq
  rw [← F.left_sq]
  exact hd.2 q hq

theorem record_valid (hy : UnitSet Y) (hv : v ∈ Y) (hw : w ∈ Y)
    (h : r ∈ F.e.core (F.f '' (Y : Set Space))) : Valid Y (recKey F r) := by
  have hl : F.e.left ∈ F.f '' (Y : Set Space) := ⟨_,hv,F.l⟩
  have hr : F.e.right ∈ F.f '' (Y : Set Space) := ⟨_,hw,F.r⟩
  have he := record_empty F hv hw h
  have hlst := listOf_coe (F.e.core_info h).1
  change Cell Y (verts F r) (F.lift r.2)
  rcases h.2 with ⟨hd,p,hp,hs,_⟩|⟨hd,p,_,q,_,h₁,h₂,h₃,h₄,hn,hs,_⟩
  · have hc : (verts F r).card = 3 := by
      have ht : listOf r.1 = {p} := by apply Finset.coe_injective; rw [hlst,hs]; simp
      rw [verts_card,vertices,ht,Finset.union_comm,Finset.singleton_union,
        card_insert_of_notMem,ends,card_pair F.e.distinct]
      simp [ends,hp.2.1,hp.2.2.1]
    have hh := F.e.shape_span (packed F hy) hl hr h
    rw [← aligned_shape F r] at hh
    have hf := free_of_span ((Finset.card_image_of_injective _ (align F).injective).trans hc) hh
    have hb := hf.iso (align F).symm
    rw [back_image,IsometryEquiv.symm_apply_apply] at hb
    have ht : F.e.a^2 + ‖r.2‖^2 = R^2 := by rw [hd,R_sq]; exact F.e.radii
    exact Or.inl ⟨hc,ht ▸ he,hb⟩
  · have hc : (verts F r).card = 4 := by
      have ht : listOf r.1 = {p,q} := by apply Finset.coe_injective; rw [hlst,hs]; simp
      rw [verts_card,vertices,ht,Finset.union_comm,Finset.insert_union,Finset.singleton_union,
        card_insert_of_notMem,card_insert_of_notMem,ends,card_pair F.e.distinct]
      · simp [ends,h₃,h₄]
      · simp [ends,h₁,h₂,hn]
    exact Or.inr ⟨hc,_,by
      linarith only [pow_lt_pow_left₀ hd (norm_nonneg _) (show 2 ≠ 0 by decide),F.e.radii,R_sq],he⟩

end Oler.Power
