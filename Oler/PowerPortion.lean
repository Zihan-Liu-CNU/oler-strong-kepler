module

public import Oler.PowerGamma

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge Local Local.Mesh
variable {Y : Finset Space} {v w : Space} {r : Record} (F : Euclid.Frame v w)

theorem length_back (E : Finset Point) : edgeLen (E.image F.f.symm) = lengthOf E := by
  rw [← length_iso (align F),Finset.image_image]
  simp only [Function.comp_def,align_apply,Equiv.apply_symm_apply,length_loc]

theorem axis_length : ‖v-w‖ = 2*F.e.a := by
  rw [← F.e.length_ends,← length_back F, image_ends F,length_pair (frame_ne F)]

theorem rec_critical (r : Record) :
    critical (verts F r) = (F.e.criticalSet Marchal.hminus r).image (Finset.image F.f.symm) := by
  unfold critical verts criticalSet pairs
  exact filtered_image F.f.symm.injective _ _ _ (fun E _ => by rw [length_back])

theorem rec_opposite (r : Record) : opposite (verts F r) ↔ F.e.oppositePair Marchal.hminus r := by
  change ((verts F r).card = 4 ∧ apart (critical (verts F r))) ↔ _
  rw [verts_card,rec_critical,apart_image F.f.symm.injective]
  rfl

theorem rec_beta (r : Record) :
    beta (verts F r) {v,w} = F.e.correction Marchal.hminus r F.e.ends := by
  rw [beta,rec_critical,propext (rec_opposite F r),← image_ends F,correction]
  exact beta_image F.f.symm.injective _ _ _ (fun _ _ => length_back F _) _ _ (length_back F _)

theorem rec_portion (hy : UnitSet Y) (i : Fin (keys Y).card) (hi : idx Y i = recKey F r) :
    (mesh Y hy).contribution {v,w} i = F.e.portion Marchal.hminus r := by
  have hv : Valid Y (recKey F r) := hi ▸ idx_valid hy i
  change (mesh Y hy).gamma i / (critical (idx Y i).1).card + beta (idx Y i).1 {v,w} = _
  rw [score_eq,hi,gamma_record F hy hv]
  change _ / (critical (verts F r)).card + beta (verts F r) {v,w} = _
  rw [rec_beta,rec_critical,Finset.card_image_of_injective _
    (Finset.image_injective F.f.symm.injective)]
  rfl

theorem critical_empty_iff (r : Record) :
    critical (verts F r) = ∅ ↔ F.e.criticalSet Marchal.hminus r = ∅ := by
  rw [rec_critical,Finset.image_eq_empty]

theorem cell_id_large (hy : UnitSet Y) (i : Fin (keys Y).card)
    (hh : 3 ≤ (idx Y i).1.card) (H : ∀ v ∈ Y, ∀ w ∈ Y, v ≠ w → ‖v-w‖ < 2*R →
      ∃ c : EdgeChart Y, c.v = v ∧ c.w = w) :
    (mesh Y hy).CellIdentification Marchal.hminus i := by
  right
  refine ⟨?_,?_⟩
  · rw [area_eq,area_zero (show 2 ≤ (idx Y i).1.card by omega),measureReal_empty]
  intro he
  have hv := idx_valid hy i
  generalize hi : idx Y i = k at hh hv
  obtain ⟨s,_|z⟩ := k
  · change s ⊆ Y ∧ s.Nonempty ∧ s.card ≤ 2 ∧ _ at hv
    change 3 ≤ s.card at hh
    have := hv.2.2.1
    omega
  change Cell Y s z at hv
  change 3 ≤ s.card at hh
  obtain ⟨p,hp,q,hq,hn⟩ := Finset.one_lt_card.mp (show 1 < s.card by omega)
  obtain ⟨a,rfl,rfl⟩ := H _ (hv.data.1 hp) _ (hv.data.1 hq) hn (hv.short _ hp _ hq hn)
  obtain ⟨r,hr,heq⟩ := rec_back a.frame hy hv (Finset.insert_subset hp
    (Finset.singleton_subset_iff.mpr hq))
  have hk := hi.trans heq.symm
  refine ⟨a,Or.inl ⟨r,hr,(critical_empty_iff a.frame r).mp ?_,?_⟩⟩
  · change critical (idx Y i).1 = ∅ at he
    rw [hk] at he
    exact he
  rw [score_eq,hk]
  exact gamma_record _ hy (hk ▸ idx_valid hy i)

end Oler.Power
