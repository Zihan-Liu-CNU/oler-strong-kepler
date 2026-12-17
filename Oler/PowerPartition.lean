module

public import Oler.PowerKey

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Local
variable {Y : Finset Space} {p x : Space} {k l : Key}

theorem one_valid (hp : p ∈ Y) : Valid Y ({p},none) := by
  refine ⟨singleton_subset_iff.mpr hp,singleton_nonempty _,by simp,?_⟩
  intro u hu v hv h
  exact (h ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)).elim

theorem Valid.single (h : Valid Y k) (he : k.1 = {p}) : k = ({p},none) := by
  obtain ⟨s,_|w⟩ := k
  · exact congrArg (fun s => (s,none)) he
  have ht := (Cell.data h).2.1
  change 3 ≤ s.card at ht
  change s = {p} at he
  simp [he] at ht

theorem Valid.surface_disjoint (hk : Valid Y k) (hl : Valid Y l) (hn : k ≠ l) :
    AEDisjoint (surface Y) (skin k.1) (skin l.1) := by
  by_cases hh : ∃ p, k.1 = {p}
  · obtain ⟨p,hp⟩ := hh
    exact skin_disjoint Y (fun he => hn ((hk.single hp).trans (hl.single (he.symm.trans hp)).symm))
  rw [skin_empty (not_exists.mp hh)]
  exact Disjoint.aedisjoint (by simp)

theorem Typical.hit (h : Typical Y x) (hy : UnitSet Y) (hx : x ∈ covered Y) :
    ∃ k, Valid Y k ∧ x ∈ body Y k := by
  obtain ⟨z,a,ha⟩ := exists_least hy x
  have hn := h.nonempty hx ha.1
  by_cases hs : 3 ≤ (supp Y a).card
  · exact ⟨(supp Y a,some z),ha.cell hy h hs⟩
  · exact ⟨(supp Y a,none),⟨supp_sub ..,hn,by change (supp Y a).card ≤ 2; omega,
      (ha.1.empty hn).short (ha.radius_independent hy)⟩,hx,z,a,ha,rfl⟩

def keys (Y : Finset Space) : Finset Key :=
  if hy : UnitSet Y then (keys_finite hy).toFinset else ∅

theorem mem_keys (hy : UnitSet Y) : k ∈ keys Y ↔ Valid Y k := by
  simp [keys,hy]

def idx (Y : Finset Space) (i : Fin (keys Y).card) : Key := (keys Y).equivFin.symm i

theorem idx_valid (hy : UnitSet Y) (i : Fin (keys Y).card) : Valid Y (idx Y i) :=
  (mem_keys hy).mp ((keys Y).equivFin.symm i).property

theorem idx_inj (Y : Finset Space) : Function.Injective (idx Y) :=
  fun _ _ h => (keys Y).equivFin.symm.injective (Subtype.ext h)

theorem Valid.index (h : Valid Y k) (hy : UnitSet Y) : ∃ i, idx Y i = k :=
  ⟨(keys Y).equivFin ⟨k,(mem_keys hy).mpr h⟩,by simp [idx]⟩

/-- Simultaneous finite volume and surface decompositions, with the
three-site cells separated by the choice of a circumsphere center. -/
def bulk (Y : Finset Space) (hy : UnitSet Y) :
    Pieces (keys Y).card volume (covered Y) where
  body i := body Y (idx Y i)
  measurable _ := body_measurable hy _
  finite i := ne_top_of_le_ne_top (covered_compact Y).measure_lt_top.ne
    (measure_mono (idx_valid hy i).subset)
  disjoint := fun i j hn => (idx_valid hy i).disjoint (idx_valid hy j) hy
    (fun h => hn (idx_inj Y h))
  cover := by
    filter_upwards [typical_ae Y] with x hx
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i,h⟩
      exact (idx_valid hy i).subset h
    · intro hc
      obtain ⟨k,hk,hm⟩ := hx.hit hy hc
      obtain ⟨i,rfl⟩ := hk.index hy
      exact ⟨i,hm⟩

def exposed (Y : Finset Space) (hy : UnitSet Y) :
    Pieces (keys Y).card (surface Y) Set.univ where
  body i := skin (idx Y i).1
  measurable _ := skin_measurable _
  finite _ := by
    let := Rays.covered_finite Y
    exact measure_ne_top _ _
  disjoint := fun i j hn => (idx_valid hy i).surface_disjoint (idx_valid hy j)
    (fun h => hn (idx_inj Y h))
  cover := by
    apply cover_surface
    intro x hx
    obtain ⟨p,hp,hs⟩ := Set.mem_iUnion₂.mp (Rays.covered_frontier Y hx)
    obtain ⟨i,hi⟩ := (one_valid hp).index hy
    exact Set.mem_iUnion.mpr ⟨i,⟨p,congrArg Prod.fst hi,hs⟩⟩

theorem area_zero (h : 2 ≤ k.1.card) : skin k.1 = ∅ := by
  apply skin_empty
  rintro p hp
  simp [hp] at h

theorem partition_volume (hy : UnitSet Y) :
    ∑ i : Fin (keys Y).card, volume.real (body Y (idx Y i)) = volume.real (covered Y) := by
  have he := (bulk Y hy).additivity MeasurableSet.univ
  simp only [Pieces.part,part_total,Set.univ_inter] at he
  exact he

theorem partition_area (hy : UnitSet Y) :
    ∑ i : Fin (keys Y).card, (surface Y).real (skin (idx Y i).1) = S (covered Y) := by
  have he := (exposed Y hy).additivity MeasurableSet.univ
  simp only [Pieces.part,part_total,Set.univ_inter] at he
  exact he

end Oler.Power
