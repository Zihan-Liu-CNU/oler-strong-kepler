module

public import Oler.PowerStable
public import Oler.AngleBudget

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Local Finset
variable {Y s : Finset Space} {o : Space} {k l : Key}

structure Base (Y s : Finset Space) (o : Space) : Prop where
  inside : o ∈ interior (covered Y)
  convex : o ∈ convexHull ℝ (s : Set Space)
  label : ∃ z a, Least Y o z a ∧ supp Y a = s

def fan (Y s : Finset Space) (o : Space) (k : Key) :=
  if s ⊆ k.1 then germ o (body Y k) else ∅

theorem Base.stable (h : Base Y s o) (hy : UnitSet Y) (hk : Valid Y k) (hs : s ⊆ k.1) :
    Stable o (body Y k) :=
  hk.stable hy (convexHull_mono (Finset.coe_subset.mpr hs) h.convex)

theorem Base.measurable (h : Base Y s o) (hy : UnitSet Y) (hk : Valid Y k) :
    MeasurableSet (fan Y s o k) := by
  unfold fan
  split
  · exact (h.stable hy hk (by assumption)).measurable (body_measurable hy k)
  exact MeasurableSet.empty

theorem fan_finite (Y s : Finset Space) (o : Space) (k : Key) :
    volume (fan Y s o k) ≠ ⊤ := by
  unfold fan
  split
  · exact germ_finite _ _ 
  simp

theorem Base.disjoint (h : Base Y s o) (hy : UnitSet Y)
    (hk : Valid Y k) (hl : Valid Y l) (hne : k ≠ l) :
    AEDisjoint volume (fan Y s o k) (fan Y s o l) := by
  unfold fan
  split_ifs with hs ht
  · exact (h.stable hy hk hs).disjoint (h.stable hy hl ht) (hk.disjoint hl hy hne)
  all_goals exact Disjoint.aedisjoint (by simp)

theorem Base.locality (h : Base Y s o) (hy : UnitSet Y) (hk : Valid Y k) :
    ∀ᶠ y in 𝓝 o, y ∈ body Y k → s ⊆ k.1 := by
  by_cases hs : s ⊆ k.1
  · exact Eventually.of_forall fun _ _ => hs
  obtain ⟨z,a,ha,rfl⟩ := h.label
  have hn : o ∉ carrier Y k.1 := fun ho =>
    hs ((ha.subset_iff hy (interior_subset h.inside)).mp ho)
  filter_upwards [(carrier_compact Y k.1).isClosed.isOpen_compl.mem_nhds hn] with y hy' hm
  exact (hy' (hk.carrier hm)).elim

theorem Base.full (h : Base Y s o) (hy : UnitSet Y) :
    (⋃ k ∈ keys Y, fan Y s o k) =ᵐ[volume] closedBall 0 1 := by
  have hu : ∀ᶠ y in 𝓝 o, y ∈ covered Y ∧ ∀ k ∈ keys Y, y ∈ body Y k → s ⊆ k.1 :=
    Eventually.and (mem_interior_iff_mem_nhds.mp h.inside)
      ((eventually_all_finset _).mpr fun _ hk => h.locality hy ((mem_keys hy).mp hk))
  filter_upwards [step_ae o (typical_ae Y)] with x hx
  rw [Set.mem_iUnion₂,mem_closedBall,dist_zero_right]
  constructor
  · rintro ⟨k,_,hm⟩
    unfold fan at hm
    split at hm
    · exact hm.1
    contradiction
  · intro hb
    have ht : Tendsto (fun n => step n • x + o) atTop (𝓝 o) := by
      simpa using ((step_tends.smul_const x).add_const o)
    obtain ⟨n,hn,hh⟩ := (ht.eventually hu).exists
    obtain ⟨k,hk,hk'⟩ := (hx n).hit hy hn
    have hm := (mem_keys hy).mpr hk
    refine ⟨k,hm,?_⟩
    rw [fan,ite_eq_left (hh k hm hk')]
    exact ⟨hb,step n,step_pos n,hk'⟩

theorem Base.sum (h : Base Y s o) (hy : UnitSet Y) :
    (∑ k ∈ keys Y, volume.real (fan Y s o k)) = volume.real (closedBall (0:Space) 1) := by
  rw [← measureReal_congr (h.full hy)]
  symm
  exact measureReal_biUnion_finset₀
    (fun _ hk _ hl hn => h.disjoint hy ((mem_keys hy).mp hk) ((mem_keys hy).mp hl) hn)
    (fun _ hk => (h.measurable hy ((mem_keys hy).mp hk)).nullMeasurableSet)
    (fun k _ => fan_finite Y s o k)

end Oler.Power
