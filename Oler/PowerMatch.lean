module

public import Oler.PowerWheel

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge Local Local.Mesh
variable {Y : Finset Space} {v w : Space} {k : Key}

def PairFormula : Prop :=
  ∀ {Y : Finset Space} {v w : Space} (D : Wheel Y v w),
    score Y (two v w) = D.F.e.sector (theta Y (two v w) v w)

namespace Wheel
variable (D : Wheel Y v w)

theorem axis_critical (s : Finset Space) : {v,w} ∈ critical s ↔
    ({v,w} : Finset Space) ⊆ s ∧ Bump.critical Marchal.hminus (2*D.F.e.a) := by
  rw [mem_critical,card_pair (frame_ne D.F),length_pair (frame_ne D.F),axis_length D.F]
  tauto

theorem pair_set : critical {v,w} =
    if Bump.critical Marchal.hminus (2*D.F.e.a) then {{v,w}} else ∅ := by
  have he : ({v,w} : Finset Space).powersetCard 2 = {{v,w}} := by
    rw [← Finset.card_pair (frame_ne D.F),Finset.powersetCard_self]
  rw [critical,he,Finset.filter_singleton,length_pair (frame_ne D.F),axis_length D.F]

theorem index (hh : Bump.critical Marchal.hminus (2*D.F.e.a)) :
    ∃ j : D.Items ≃ ↥((mesh Y D.unit).incidentCells {v,w}), ∀ a, idx Y (j a) = D.key a := by
  let m := mesh Y D.unit
  have hmem (i : Fin (keys Y).card) :
      i ∈ m.incidentCells {v,w} ↔ ({v,w} : Finset Space) ⊆ (idx Y i).1 := by
    rw [incidentCells,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    change {v,w} ∈ critical (idx Y i).1 ↔ _
    rw [D.axis_critical,and_iff_left hh]
  choose f hf using fun a => (D.valid a).index D.unit
  let g : D.Items → ↥(m.incidentCells {v,w}) := fun a => ⟨f a,
    (hmem _).mpr (by rw [hf]; exact D.includes a)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j he
      have hh : f i = f j := congrArg Subtype.val he
      exact D.inj ((hf i).symm.trans ((congrArg (idx Y) hh).trans (hf j)))
    · intro i
      obtain ⟨a,ha⟩ := D.onto (idx_valid D.unit i) ((hmem _).mp i.property)
      exact ⟨a,Subtype.ext (idx_inj Y ((hf a).trans ha))⟩
  exact ⟨Equiv.ofBijective g hg,hf⟩

theorem identification (hf : PairFormula) (hh : Bump.critical Marchal.hminus (2*D.F.e.a)) :
    Nonempty ((mesh Y D.unit).EdgeIdentification Marchal.hminus {v,w}) := by
  obtain ⟨j,hj⟩ := D.index hh
  refine ⟨⟨D.chart,rfl,hh,j,?_,?_⟩⟩
  · exact fun r => rec_portion D.F D.unit _ (hj (.inl r))
  · intro i
    let c := (j (.inr i)).val
    have he : idx Y c = two v w := hj (.inr i)
    have hc : critical (idx Y c).1 = {{v,w}} := by
      rw [he]
      exact D.pair_set.trans (ite_eq_left hh)
    change (mesh Y D.unit).gamma c / (critical (idx Y c).1).card +
      beta (idx Y c).1 {v,w} = D.F.e.sector (theta Y (two v w) v w)
    rw [beta,Bump.beta,hc,score_eq,he,hf D]
    simp

theorem small (hf : PairFormula) (i : Fin (keys Y).card) (hi : idx Y i = two v w)
    (D : Wheel Y v w) : (mesh Y D.unit).CellIdentification Marchal.hminus i := by
  right
  refine ⟨?_,?_⟩
  · rw [area_eq,area_zero (k := idx Y i),measureReal_empty]
    rw [hi]
    exact (card_pair (frame_ne D.F)).ge
  intro he
  change critical (idx Y i).1 = ∅ at he
  rw [hi] at he
  have hn : ¬ Bump.critical Marchal.hminus (2*D.F.e.a) := by
    intro hc
    have hh := (D.axis_critical {v,w}).mpr ⟨Finset.Subset.refl _,hc⟩
    exact Finset.notMem_empty _ (he ▸ hh)
  refine ⟨D.chart,Or.inr ⟨hn,(0 : Fin 1),?_⟩⟩
  rw [score_eq,hi]
  exact hf D

end Wheel

theorem match_edges (hf : PairFormula) (hy : UnitSet Y) {E : Finset Space}
    (he : E ∈ (mesh Y hy).edges) :
    Nonempty ((mesh Y hy).EdgeIdentification Marchal.hminus E) := by
  obtain ⟨hs,hc,hh⟩ := mem_critical.mp (show E ∈ critical Y from he)
  obtain ⟨p,q,hn,rfl⟩ := Finset.card_eq_two.mp hc
  rw [length_pair hn] at hh
  have hd : ‖p-q‖ < 2*R := by
    apply hh.2.trans_lt
    unfold Bump.hi R
    linarith [rho_bounds.1]
  obtain ⟨D⟩ := wheel_exists hy (hs (mem_insert_self ..)) (hs (by simp)) hn hd
  exact D.identification hf (by rw [← axis_length D.F]; exact hh)

theorem match_cells (hf : PairFormula) (hy : UnitSet Y) (i : Fin (keys Y).card) :
    (mesh Y hy).CellIdentification Marchal.hminus i := by
  have hv := idx_valid hy i
  by_cases hh : 3 ≤ (idx Y i).1.card
  · apply cell_id_large hy i hh
    intro p hp q hq hn hd
    obtain ⟨D⟩ := wheel_exists hy hp hq hn hd
    exact ⟨D.chart,rfl,rfl⟩
  have hp := card_pos.mpr hv.data.2.1
  rcases (show (idx Y i).1.card = 1 ∨ (idx Y i).1.card = 2 by omega) with hc|hc
  · obtain ⟨p,he⟩ := Finset.card_eq_one.mp hc
    exact site_id hy i (hv.single he)
  obtain ⟨p,q,hn,he⟩ := Finset.card_eq_two.mp hc
  have hp : p ∈ (idx Y i).1 := by simp [he]
  have hq : q ∈ (idx Y i).1 := by simp [he]
  obtain ⟨D⟩ := wheel_exists hy (hv.data.1 hp) (hv.data.1 hq) hn (hv.data.2.2.2 p hp q hq hn)
  refine Wheel.small hf i ?_ D
  generalize hi : idx Y i = k at hv he hc ⊢
  obtain ⟨s,_|z⟩ := k
  · exact congrArg (fun t => (t,none)) he
  · have ht := (Cell.data hv).2.1
    change 3 ≤ s.card at ht
    change s.card = 2 at hc
    omega

def family (hf : PairFormula) : Circular.GeometricMeshes where
  B := 32
  large := by norm_num
  n Y := (keys Y).card
  m := mesh
  cells _ := match_cells hf
  edges _ hy _ := match_edges hf hy
  regular _ := regular
  remove := remove
  move := move

end Oler.Power
