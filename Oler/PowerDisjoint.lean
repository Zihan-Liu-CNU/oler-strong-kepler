module

public import Oler.PowerCenters

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable {Y s t : Finset Space} {z w x : Space}

theorem Cell.data (h : Cell Y s z) :
    s ⊆ Y ∧ 3 ≤ s.card ∧ s.card ≤ 4 := by
  rcases h with ⟨h,h',_⟩|⟨h,_,_,h'⟩ <;> exact ⟨h'.sub,by omega,by omega⟩

theorem Cell.tri (h : Cell Y s z) (hs : s.card = 3) :
    Empty Y s z (R^2) ∧ Free s z := by
  rcases h with ⟨_,hh⟩|⟨hn,_⟩
  · exact hh
  omega

theorem Cell.tet (h : Cell Y s z) (hs : s.card = 4) : ∃ d < R^2, Empty Y s z d := by
  rcases h with ⟨hn,_⟩|⟨_,hh⟩
  · omega
  exact hh

theorem Cell.unique (h : Cell Y s z) (h' : Cell Y s w) (hy : UnitSet Y) (hs : s.card = 4) :
    z = w := by
  obtain ⟨_,hd,he⟩ := h.tet hs
  obtain ⟨_,_,he'⟩ := h'.tet hs
  exact he.four hy hd hs he'

theorem centers_finite (hy : UnitSet Y) (s : Finset Space) : {z | Cell Y s z}.Finite := by
  let C := {z | Cell Y s z}
  rcases C.eq_empty_or_nonempty with he|⟨z,hz⟩
  · change C.Finite
    rw [he]; exact Set.finite_empty
  change Cell Y s z at hz
  by_cases h : ∃ w ∈ C, w ≠ z
  · obtain ⟨w,hw,hn⟩ := h
    have hs : s.card = 3 := by
      have := hz.data
      have hne : s.card ≠ 4 := fun hs => hn (hz.unique hw hy hs).symm
      omega
    obtain ⟨he,hf⟩ := hz.tri hs
    refine ((Set.finite_singleton w).insert z).subset ?_
    intro u hu
    by_cases hn' : u = z
    · exact Or.inl hn'
    exact Or.inr (he.three hs hf (Cell.tri hu hs).1 (Cell.tri hw hs).1 hn' hn)
  exact (Set.finite_singleton z).subset fun w hw => by_contra fun hn => h ⟨w,hw,hn⟩

def tiles (Y : Finset Space) := {r : Finset Space × Space | Cell Y r.1 r.2}

theorem tiles_finite (hy : UnitSet Y) : (tiles Y).Finite := by
  let T := fun s => Prod.mk s '' {z | Cell Y s z}
  have hf : (⋃ s ∈ Y.powerset, T s).Finite :=
    Y.powerset.finite_toSet.biUnion fun s _ => (centers_finite hy s).image _
  refine hf.subset ?_
  rintro ⟨s,z⟩ (h : Cell Y s z)
  exact Set.mem_iUnion₂.mpr ⟨s,mem_powerset.mpr h.data.1,z,h,rfl⟩

theorem Cell.cert (h : Cell Y s z) (hx : x ∈ shape s z) :
    ∃ a, Weights Y x z a ∧ supp Y a ⊆ s := by
  unfold shape at hx
  split at hx
  · rename_i hs
    exact (h.tri hs).1.cone hx
  · rename_i hn
    have := h.data
    obtain ⟨_,_,he⟩ := h.tet (by omega)
    exact he.hull hx

theorem Cell.covered (h : Cell Y s z) : shape s z ⊆ Local.covered Y := by
  intro x hx
  obtain ⟨a,ha,_⟩ := h.cert hx
  have he : ∃ d, Empty Y s z d := by
    rcases h with ⟨_,h,_⟩|⟨_,_,_,h⟩ <;> exact ⟨_,h⟩
  obtain ⟨d,hd⟩ := he
  obtain ⟨p,hp⟩ := hd.nonempty
  exact ha.covered_iff.mpr ⟨p,Finset.mem_filter.mpr
    ⟨hd.sub hp,(hd.on p hp).trans (hd.radius _).symm⟩⟩

theorem Cell.identify (h : Cell Y s z) (hy : UnitSet Y) (hx : x ∈ shape s z)
    (ht : Typical (insert z Y) x) : ∃ a, Least Y x z a ∧ supp Y a = s := by
  obtain ⟨a,ha,hs⟩ := h.cert hx
  obtain ⟨b,hb⟩ := ha.reduce hy
  have hsub : supp Y b ⊆ s := by
    intro p hp
    obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
    exact hs (Finset.mem_filter.mpr ⟨hp,hp'.trans_le (hb.le hy ha hp)⟩)
  refine ⟨b,hb,?_⟩
  by_contra hn
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hn⟩)
  rcases h with ⟨h₃,he,_⟩|⟨h₄,d,hd,he⟩
  · have hi : insert z (supp Y b) ⊆ insert z Y := Finset.insert_subset_insert z (supp_sub ..)
    apply ht.2 _ hi (by have := card_insert_le z (supp Y b); omega)
    rw [Finset.coe_insert]
    exact hb.1.with_center (he.radius _)
  · have hm : ∑ p ∈ Y, b p = 1 := by_contra fun hn' =>
      hd.ne ((he.radius _).symm.trans (hb.1.boundary hn'))
    exact ht.2 _ ((supp_sub ..).trans (Finset.subset_insert ..)) (by omega) (hb.1.convex hm)

theorem Cell.ae_region (h : Cell Y s z) (hy : UnitSet Y) :
    ∀ᵐ x ∂volume, x ∈ shape s z → x ∈ region Y s := by
  filter_upwards [typical_ae (insert z Y)] with x hx hm
  exact ⟨h.covered hm,z,h.identify hy hm hx⟩

theorem Cell.disjoint (h : Cell Y s z) (h' : Cell Y t w) (hy : UnitSet Y)
    (hn : (s,z) ≠ (t,w)) : AEDisjoint volume (shape s z) (shape t w) := by
  change volume (shape s z ∩ shape t w) = 0
  suffices he : ∀ᵐ x ∂volume, x ∉ shape s z ∩ shape t w by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using he
  filter_upwards [typical_ae Y,typical_ae (insert z Y),typical_ae (insert w Y)]
    with x hx hz hw
  intro hm
  obtain ⟨a,ha,rfl⟩ := h.identify hy hm.1 hz
  obtain ⟨b,hb,rfl⟩ := h'.identify hy hm.2 hw
  have he := ha.supp_unique hy hb
  rw [← he] at h' hn
  apply hn
  apply congrArg (Prod.mk (supp Y a))
  rcases h with ⟨h₃,he⟩|⟨h₄,he⟩
  · exact ha.center_unique hb.1 (hx.truncated ha.1 h₃.le).1.ne
  exact Cell.unique (Or.inr ⟨h₄,he⟩) h' hy h₄

end Oler.Power
