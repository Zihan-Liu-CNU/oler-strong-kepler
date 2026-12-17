module

public import Oler.ConeFan
public import Oler.Angular

/-! The total recorded angle fits inside a full turn. This uses separation alone. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Edge
open MeasureTheory Real Metric Set


theorem cone_meas {K : Set Space} (hc : IsCompact K) (p : Space) :
    MeasurableSet (conePart K p) := by
  let f (u : ℝ × Space) := u.1 • (u.2-p)
  have hf : Continuous f := by unfold f; fun_prop
  have he : conePart K p = closedBall 0 1 ∩ ⋃ n : ℕ, f '' ((Icc 0 (n:ℝ)) ×ˢ K) := by
    ext x
    constructor
    · rintro ⟨h,y,hy,t,ht,rfl⟩
      obtain ⟨n,hn⟩ := exists_nat_ge t
      exact ⟨by simpa [mem_closedBall] using h,mem_iUnion.mpr ⟨n,(t,y),⟨⟨ht,hn⟩,hy⟩,rfl⟩⟩
    · rintro ⟨h,hu⟩
      obtain ⟨n,⟨t,y⟩,⟨⟨ht,_⟩,hy⟩,rfl⟩ := mem_iUnion.mp hu
      exact ⟨by simpa [mem_closedBall] using h,y,hy,t,ht,rfl⟩
  rw [he]
  exact measurableSet_closedBall.inter (MeasurableSet.iUnion
    (fun n => ((isCompact_Icc.prod hc).image hf).measurableSet))

variable (e : Edge) {X : Set Point}

theorem wedge_meas (r : Record) : MeasurableSet (e.wedgeAt r) := by
  apply cone_meas
  have hf := (e.vertices r).finite_toSet.image loc
  apply Set.Finite.isCompact_convexHull
  split
  · exact hf.insert _
  · exact hf

theorem wedge_sub (r : Record) : e.wedgeAt r ⊆ closedBall 0 1 := by
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact hx.1

theorem full_ball : (3/2:ℝ) * volume.real (closedBall (0:Space) 1) = 2*π := by
  have h : Rays.angular.real univ = 1 := by
    rw [measureReal_def,Rays.angular_prob.measure_univ,ENNReal.toReal_one]
  rw [Rays.angular_real MeasurableSet.univ,preimage_univ,univ_inter] at h
  rw [measureReal_def,volume.addHaar_closedBall_eq_addHaar_ball,← measureReal_def]
  field_simp at h
  linarith only [h]

theorem angle_bound (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X) :
    e.angleSum (e.core X) ≤ 2*π := by
  let L := listOf (e.core X)
  have he : (L : Set Record) = e.core X := listOf_coe (e.core_finite hx hl hr)
  have hd : (L : Set Record).Pairwise (Function.onFun (AEDisjoint volume) e.wedgeAt) := by
    rw [he]
    exact fun _ h _ k => e.wedge_disjoint hx hl hr h k
  have hsum := measureReal_biUnion_finset₀ hd (fun r _ => (e.wedge_meas r).nullMeasurableSet)
    (fun r _ => ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono (e.wedge_sub r)))
  have hs : (⋃ r ∈ L, e.wedgeAt r) ⊆ closedBall 0 1 :=
    iUnion₂_subset fun r _ => e.wedge_sub r
  have hu := measureReal_mono (μ := volume) hs measure_closedBall_lt_top.ne
  rw [hsum] at hu
  change (∑ r ∈ L, 3/2 * volume.real (e.wedgeAt r)) ≤ 2*π
  rw [← Finset.mul_sum,← full_ball]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

end Oler.Edge
