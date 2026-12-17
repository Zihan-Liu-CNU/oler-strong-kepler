module

public import Oler.PowerRecord

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge
variable {v w p z : Space} {s Y : Finset Space} {r t : Record}
variable (F : Euclid.Frame v w)

include F in
theorem frame_ne : v ≠ w := by
  intro he
  exact F.e.distinct (F.l.symm.trans ((congrArg F.f he).trans F.r))

theorem labels_eq (h : r ∈ F.e.core (F.f '' (Y : Set Space))) :
    r.1 = F.f '' ((↑(verts F r \ {v,w})) : Set Space) := by
  ext u
  obtain ⟨p,rfl⟩ := F.f.surjective u
  rw [F.f.injective.mem_set_image,Finset.mem_coe,Finset.mem_sdiff,
    mem_verts,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hp
    have hex := (F.e.labelled h hp).1
    exact ⟨Finset.mem_union_right _ ((listOf_coe (F.e.core_info h).1).symm.subset hp),
      not_or.mpr ⟨fun he => hex.2.1 ((congrArg F.f he).trans F.l),
        fun he => hex.2.2 ((congrArg F.f he).trans F.r)⟩⟩
  · rintro ⟨ht,hn⟩
    rcases Finset.mem_union.mp ht with hm|hm
    · rw [ends,Finset.mem_insert,Finset.mem_singleton,← F.l,← F.r,
        F.f.injective.eq_iff,F.f.injective.eq_iff] at hm
      exact (hn hm).elim
    exact (listOf_coe (F.e.core_info h).1).subset hm

theorem rec_inj (h : r ∈ F.e.core (F.f '' (Y : Set Space)))
    (h' : t ∈ F.e.core (F.f '' (Y : Set Space))) (he : recKey F r = recKey F t) : r = t := by
  have hm : verts F r = verts F t := congrArg Prod.fst he
  exact Prod.ext (by rw [labels_eq F h,labels_eq F h',hm])
    (F.inj (Option.some.inj (congrArg Prod.snd he)))

theorem read_verts (hs : ({v,w} : Finset Space) ⊆ s) (y : Plane) :
    verts F (F.f '' ((↑(s \ {v,w})) : Set Space),y) = s := by
  have hf := (s \ {v,w}).finite_toSet.image F.f
  ext p
  rw [mem_verts,vertices,Finset.mem_union,ends,← F.l,← F.r,Finset.mem_insert,
    Finset.mem_singleton,F.f.injective.eq_iff,F.f.injective.eq_iff]
  change _ ∨ F.f p ∈ listOf (F.f '' (↑(s \ {v,w}) : Set Space)) ↔ _
  have hiff : F.f p ∈ listOf (F.f '' (↑(s \ {v,w}) : Set Space)) ↔
      p ∈ s \ {v,w} := by
    rw [← Finset.mem_coe,listOf_coe hf,F.f.injective.mem_set_image]
    rfl
  rw [hiff,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  have h : p = v ∨ p = w → p ∈ s := fun hp => hs (by simpa using hp)
  tauto

theorem rec_back (hy : UnitSet Y) (h : Cell Y s z) (hs : ({v,w} : Finset Space) ⊆ s) :
    ∃ r ∈ F.e.core (F.f '' (Y : Set Space)), recKey F r = (s,some z) := by
  have hv : v ∈ s := hs (mem_insert_self ..)
  have hw : w ∈ s := hs (by simp)
  have hl : F.e.left ∈ F.f '' (Y : Set Space) := ⟨_,h.data.1 hv,F.l⟩
  have hr : F.e.right ∈ F.f '' (Y : Set Space) := ⟨_,h.data.1 hw,F.r⟩
  obtain ⟨d,he⟩ : ∃ d, Empty Y s z d := by
    rcases h with ⟨_,hh,_⟩|⟨_,_,_,hh⟩ <;> exact ⟨_,hh⟩
  have hd : z ∈ Euclid.disk v w :=
    ⟨(he.on _ hv).trans (he.on _ hw).symm,(he.on _ hv).trans_le (he.bound.trans_eq R_sq)⟩
  obtain ⟨y,rfl⟩ := F.on_plane hd
  have hf : y ∈ F.e.face (F.f '' (Y : Set Space)) :=
    (F.face_iff Y y).mp ⟨hd,fun q hq => (he.on v hv).trans_le (he.far _ hq)⟩
  have hu (p : Space) (hp : p ∈ s) : F.e.tight (F.f p) y := by
    rw [tight,← F.sq,← F.left_sq,he.on _ hp,he.on _ hv]
  let t := s \ {v,w}
  have hc : t.card = s.card - 2 := by
    rw [show t = s \ {v,w} from rfl,card_sdiff_of_subset hs,card_pair (frame_ne F)]
  have hex (p) (hp : p ∈ t) : F.e.extra (F.f '' (Y : Set Space)) (F.f p) := by
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hp
    refine ⟨⟨p,h.data.1 hm,rfl⟩,?_,?_⟩
    · intro hh
      exact hn (Finset.mem_insert.mpr (Or.inl (F.f.injective (hh.trans F.l.symm))))
    · intro hh
      exact hn (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_singleton.mpr (F.f.injective (hh.trans F.r.symm)))))
  refine ⟨(F.f '' (t : Set Space),y),⟨hf,?_⟩,Prod.ext (read_verts F hs y) rfl⟩
  rcases h with ⟨h₃,hem,hfree⟩|⟨h₄,d',hsmall,hem⟩
  · obtain ⟨p,hp⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
    have hpt : p ∈ t := hp.symm ▸ mem_singleton_self p
    have ⟨hps,hn⟩ := Finset.mem_sdiff.mp hpt
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    have hcut := (F.cuts_iff p).mp (hfree.cut h₃ hem hv hw hps hn.1 hn.2)
    have ha := F.e.regular_of_cut (packed F hy) hl hr (hex p hpt) ((F.e.cuts_iff _).mp hcut)
    have hy' : ‖y‖ = F.e.m := by
      have hh := hem.on v hv
      rw [F.left_sq,R_sq] at hh
      nlinarith only [hh,F.e.radii,norm_nonneg y,F.e.mpos]
    have hh := hex p hpt
    refine Or.inl ⟨hy',F.f p,⟨hh.1,hh.2.1,hh.2.2,y,hf,F.e.foot (F.f p),
      F.e.regular_face (packed F hy) hl hr ha,?_,hu p hps,ha.touch⟩,?_,hu p hps⟩
    · intro heq
      exact ha.inside.ne ((congrArg norm heq.symm).trans hy')
    · simp [hp]
  · obtain ⟨p,q,hn,hpq⟩ := Finset.card_eq_two.mp (show t.card = 2 by omega)
    have hp : p ∈ t := by simp [hpq]
    have hq : q ∈ t := by simp [hpq]
    have ep := hex p hp
    have eq := hex q hq
    have ht : ‖y‖ < F.e.m := by
      have hh := hem.on v hv
      rw [F.left_sq] at hh
      change ‖y‖ < F.e.m
      nlinarith only [hh,hsmall,R_sq,F.e.radii,norm_nonneg y,F.e.mpos]
    exact Or.inr ⟨ht,F.f p,ep.1,F.f q,eq.1,ep.2.1,ep.2.2,eq.2.1,eq.2.2,
      fun e => hn (F.f.injective e),by simp [hpq],hu _ (Finset.mem_sdiff.mp hp).1,
      hu _ (Finset.mem_sdiff.mp hq).1⟩

end Oler.Power
