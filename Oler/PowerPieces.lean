module

public import Oler.PowerCompact

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable {Y s : Finset Space} {x z p : Space} {a : Space → ℝ}

theorem Least.subset_iff (ha : Least Y x z a) (hy : UnitSet Y) (hx : x ∈ Local.covered Y) :
    x ∈ carrier Y s ↔ supp Y a ⊆ s := by
  refine ⟨?_,fun hs => ⟨hx,z,a,ha.1,hs⟩⟩
  rintro ⟨_,w,b,hb,hs⟩ p hp
  obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hp
  exact hs (Finset.mem_filter.mpr ⟨hp,ht.trans_le (ha.le hy hb hp)⟩)

theorem region_eq (hy : UnitSet Y) (s : Finset Space) :
    region Y s = carrier Y s \ ⋃ p ∈ s, carrier Y (s.erase p) := by
  ext x
  constructor
  · rintro ⟨hx,z,a,ha,rfl⟩
    refine ⟨(ha.subset_iff hy hx).mpr (Finset.Subset.refl _),?_⟩
    rw [Set.mem_iUnion₂]
    rintro ⟨p,hp,h⟩
    exact notMem_erase _ _ (((ha.subset_iff hy hx).mp h) hp)
  · rintro ⟨hc,hn⟩
    obtain ⟨z,a,ha⟩ := exists_least hy x
    refine ⟨hc.1,z,a,ha,?_⟩
    have hs := (ha.subset_iff hy hc.1).mp hc
    by_contra hne
    obtain ⟨p,hp,he⟩ := ssubset_iff_exists_subset_erase.mp (Finset.ssubset_iff_of_subset hs |>.mpr
      (Finset.not_subset.mp (fun h => hne (Finset.Subset.antisymm hs h))))
    exact hn (Set.mem_iUnion₂.mpr ⟨p,hp,(ha.subset_iff hy hc.1).mpr he⟩)

theorem region_measurable (hy : UnitSet Y) (s : Finset Space) : MeasurableSet (region Y s) := by
  rw [region_eq hy]
  exact (carrier_compact Y s).measurableSet.diff (s.finite_toSet.measurableSet_biUnion
    fun _ _ => (carrier_compact ..).measurableSet)

theorem region_subset (Y s : Finset Space) : region Y s ⊆ Local.covered Y := fun _ h => h.1

theorem region_finite (Y s : Finset Space) : volume (region Y s) ≠ ⊤ :=
  ne_top_of_le_ne_top (Local.covered_compact Y).measure_lt_top.ne
    (measure_mono (region_subset ..))

/-- Exact partition by positive support, before splitting the two sides
of three-site faces and assembling angle data. -/
def pieces (Y : Finset Space) (hy : UnitSet Y) :
    Local.Pieces Y.powerset.card volume (Local.covered Y) where
  body i := region Y (Y.powerset.equivFin.symm i)
  measurable _ := region_measurable hy _
  finite _ := region_finite _ _ 
  disjoint := fun _ _ hn => (regions_disjoint hy (fun he => hn
    (Y.powerset.equivFin.symm.injective (Subtype.ext he)))).aedisjoint
  cover := by
    suffices he : (⋃ i, region Y (Y.powerset.equivFin.symm i)) = Local.covered Y by rw [he]
    rw [← regions_cover hy]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨_,(Y.powerset.equivFin.symm i).property,h⟩
    · rintro ⟨s,hs,hx⟩
      exact ⟨Y.powerset.equivFin ⟨s,hs⟩,by simpa using hx⟩

theorem Weights.near (ha : Weights Y x z a) :
    dist x z ≤ R := by
  rcases (supp Y a).eq_empty_or_nonempty with he|he
  · obtain ⟨rfl,_⟩ := ha.zero_case he
    rw [dist_self]
    unfold R
    linarith [rho_bounds.1]
  obtain ⟨p,_,h⟩ := ha.vertex he
  rw [dist_comm]
  exact mem_closedBall.mp (closed_iff.mpr
    (by linarith only [h,small Y x z,sq_nonneg ‖p-x‖]))

theorem region_near (hx : x ∈ region Y s) (hp : p ∈ s) : dist x p ≤ 2*R := by
  obtain ⟨_,z,a,ha,rfl⟩ := hx
  have ht := (Finset.mem_filter.mp (ha.1.supp_ties hp)).2
  have hh : dist z p ≤ R := mem_closedBall.mp (closed_iff.mpr (ht.trans_le (small ..)))
  linarith only [dist_triangle x z p,ha.1.near,hh]

end Oler.Power
