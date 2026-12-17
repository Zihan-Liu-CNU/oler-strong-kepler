module

public import Oler.PowerScore

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge Local Local.Mesh
variable {Y : Finset Space} {k : Key} {v w p : Space} {r : Record}

theorem solid_as_cone (Y : Finset Space) (hp : p ∈ k.1) :
    omega Y k p = Edge.solid (body Y k) p := by
  rw [omega,fan,ite_eq_left (Finset.singleton_subset_iff.mpr hp),Edge.solid,
    measureReal_congr (germ_part ..)]

theorem turn_as_cone (Y : Finset Space) {E : Finset Space} (he : E ⊆ k.1) :
    turn Y k E = 3/2 * volume.real (conePart (body Y k) (avg E)) := by
  rw [turn,fan,ite_eq_left he,measureReal_congr (germ_part ..)]

theorem loc_inj : Function.Injective loc := Euclid.splitSpace.symm.injective

theorem length_loc (E : Finset Point) : edgeLen (E.image loc) = lengthOf E := by
  simp only [edgeLen,lengthOf,sum_image loc_inj.injOn,← Edge.loc_sq,Real.sqrt_sq (norm_nonneg _)]

theorem avg_loc {E : Finset Point} (hc : E.card = 2) :
    avg (E.image loc) = Edge.middle E := by
  rw [avg,Finset.card_image_of_injective _ loc_inj,hc,sum_image loc_inj.injOn,Edge.middle]
  simp

theorem sum_solid_as_shape (Y : Finset Space) {e : Edge} (h : k.1 = (e.vertices r).image loc)
    (hb : body Y k = e.shape r) :
    ∑ p ∈ k.1, omega Y k p = ∑ p ∈ e.vertices r, Edge.solid (e.shape r) (loc p) := by
  rw [h,sum_image loc_inj.injOn]
  refine sum_congr rfl fun p hp => ?_
  rw [solid_as_cone Y (show loc p ∈ k.1 by rw [h]; exact Finset.mem_image_of_mem _ hp),hb]

theorem turn_as_dih (Y : Finset Space) {e : Edge} (h : k.1 = (e.vertices r).image loc)
    (hb : body Y k = e.shape r) {E : Finset Point} (he : E ∈ e.pairs r) :
    turn Y k (E.image loc) = Edge.dihedral (e.shape r) E := by
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp he
  rw [turn_as_cone Y (show E.image loc ⊆ k.1 by rw [h]; exact Finset.image_subset_image hs),
    hb,avg_loc hc]
  rfl

theorem sum_dih_as_shape (Y : Finset Space) {e : Edge} (h : k.1 = (e.vertices r).image loc)
    (hb : body Y k = e.shape r) :
    ∑ E ∈ k.1.powersetCard 2, turn Y k E * kiss (edgeLen E) =
      ∑ E ∈ e.pairs r, Edge.dihedral (e.shape r) E * kiss (lengthOf E) := by
  rw [h,pairs_image loc_inj,sum_image (Finset.image_injective loc_inj).injOn]
  exact sum_congr rfl fun E he => by rw [turn_as_dih Y h hb he,length_loc]

variable (F : Euclid.Frame v w)
theorem aligned_key (r : Record) :
    (act (align F) (recKey F r)).1 = (F.e.vertices r).image loc := aligned_verts F r

theorem aligned_body (Y : Finset Space) (r : Record) :
    body Y (act (align F) (recKey F r)) = F.e.shape r := aligned_shape F r

theorem gamma_record (hy : UnitSet Y) (h : Valid Y (recKey F r)) :
    score Y (recKey F r) = F.e.gamma r := by
  rw [← h.score_iso (align F) hy,score_expand (h.iso (align F)),
    sum_solid_as_shape _ (aligned_key F r) (aligned_body F _ _),
    sum_dih_as_shape _ (aligned_key F r) (aligned_body F _ _),aligned_body]
  rfl

theorem image_ends : F.e.ends.image F.f.symm = {v,w} := by
  rw [ends,← F.l,← F.r]
  simp

theorem rec_angle (hy : UnitSet Y) (h : Valid Y (recKey F r)) :
    theta Y (recKey F r) v w = Edge.dihedral (F.e.shape r) F.e.ends := by
  have hv : v ∈ (recKey F r).1 := rec_ends F r (mem_insert_self ..)
  have hw : w ∈ (recKey F r).1 := rec_ends F r (by simp)
  rw [← h.theta_iso (align F) hy hv hw (frame_ne F),← turn_as_dih _ (aligned_key F r)
    (aligned_body F (Y.image (align F)) _) (F.e.incident r)]
  unfold theta turn
  rw [align_left,align_right,ends,Finset.image_insert,Finset.image_singleton]

end Oler.Power
