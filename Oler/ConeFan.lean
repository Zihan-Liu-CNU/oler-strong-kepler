module

public import Oler.Fan

/-! Each recorded tangent cone lies on its prescribed side. Common boundaries have zero volume. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Edge
open MeasureTheory Real Metric Set


def axis (v : Plane) := loc (0,v)
theorem axis_inner (v : Plane) (p : Point) : ⟪axis v, loc p⟫ = ⟪p.2,v⟫ := by
  rw [real_inner_comm (loc p)]
  simp [axis,loc,Euclid.splitSpace,PiLp.inner_apply,Fin.sum_univ_two,Fin.sum_univ_three]

theorem axis_ne {v : Plane} (hv : v ≠ 0) : axis v ≠ 0 := by
  intro he
  have h := axis_inner v (0,v)
  rw [he,inner_zero_left,real_inner_self_eq_norm_sq] at h
  exact (pow_pos (norm_pos_iff.mpr hv) 2).ne h

theorem axis_neg (v : Plane) : axis (-v) = -axis v := by
  apply PiLp.ext
  simp [axis,loc,Euclid.splitSpace,Fin.forall_fin_succ]

variable (e : Edge) {X : Set Point} {r s : Record}

theorem core_info (h : r ∈ e.core X) :
    r.1.Finite ∧ ((e.vertices r).card = 3 → ‖r.2‖ = e.m) := by
  rcases h.2 with ⟨hd,p,_,he,_⟩|⟨_,p,_,q,_,h1,h2,h3,h4,hn,he,_⟩
  · exact ⟨he.symm ▸ (Set.finite_singleton p),fun _ => hd⟩
  · have hf : r.1.Finite := by rw [he]; exact (Set.finite_singleton q).insert _
    refine ⟨hf,fun h' => ?_⟩
    have hv : listOf r.1 = {p,q} := by
      apply Finset.coe_injective
      rw [listOf_coe hf,he]
      simp
    have hd : Disjoint e.ends ({p,q} : Finset Point) := by
      rw [Finset.disjoint_left]
      simp only [ends,Finset.mem_insert,Finset.mem_singleton]
      rintro a (rfl|rfl) (rfl|rfl) <;> contradiction
    rw [vertices,hv,Finset.card_union_of_disjoint hd,ends,Finset.card_pair e.distinct,
      Finset.card_pair hn] at h'
    norm_num at h'

theorem mid_inner (v : Plane) : ⟪axis v,middle e.ends⟫ = 0 := by
  rw [ends,middle_pair e.distinct,inner_smul_right,inner_add_right,axis_inner,axis_inner]
  simp [left,right]

theorem shape_half (h : r ∈ e.core X) {v : Plane} (hf : e.faces r v) :
    e.shape r ⊆ {x | 0 ≤ ⟪axis v,x⟫} := by
  have hc : Convex ℝ {x | 0 ≤ ⟪axis v,x⟫} := by
    intro x hx y hy a b ha hb _
    change 0 ≤ ⟪axis v,a • x + b • y⟫
    rw [inner_add_right,inner_smul_right,inner_smul_right]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have he : loc '' (e.vertices r : Set Point) ⊆ {x | 0 ≤ ⟪axis v,x⟫} := by
    rintro _ ⟨p,hp,rfl⟩
    change 0 ≤ ⟪axis v,loc p⟫
    rw [axis_inner]
    rcases Finset.mem_union.mp hp with hp|hp
    · simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl <;> simp [left,right]
    · exact hf.1 p (by rw [← listOf_coe (e.core_info h).1]; exact hp)
  apply convexHull_min _ hc
  split
  · rename_i h3
    apply Set.insert_subset _ he
    change 0 ≤ ⟪axis v,loc (0,r.2)⟫
    rw [axis_inner]
    exact hf.2 ((e.core_info h).2 h3)
  · exact he

def wedgeAt (r : Record) := conePart (e.shape r) (middle e.ends)

theorem wedge_half (h : r ∈ e.core X) {v : Plane} (hf : e.faces r v)
    {x : Space} (hx : x ∈ e.wedgeAt r) : 0 ≤ ⟪axis v,x⟫ := by
  obtain ⟨_,y,hy,t,ht,rfl⟩ := hx
  rw [inner_smul_right,inner_sub_right,mid_inner,sub_zero]
  exact mul_nonneg ht (e.shape_half h hf hy)

theorem wedge_disjoint (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (k : s ∈ e.core X) (hn : r ≠ s) :
    AEDisjoint volume (e.wedgeAt r) (e.wedgeAt s) := by
  obtain ⟨v,hv,h₁,h₂⟩ := e.fan_separate hx hl hr h k hn
  let L := innerₗ Space (axis v)
  have hnL : L.ker ≠ ⊤ := by
    intro he
    have he' : axis v ∈ L.ker := he.symm ▸ Submodule.mem_top
    have ha : ⟪axis v,axis v⟫ = 0 := LinearMap.mem_ker.mp he'
    rw [real_inner_self_eq_norm_sq] at ha
    exact (pow_pos (norm_pos_iff.mpr (axis_ne hv)) 2).ne' ha
  refine measure_mono_null ?_ (volume.addHaar_submodule _ hnL)
  intro x hm
  have h₃ := e.wedge_half h h₁ hm.1
  have h₄ := e.wedge_half k h₂ hm.2
  rw [axis_neg,inner_neg_left] at h₄
  exact LinearMap.mem_ker.mpr (show ⟪axis v,x⟫ = 0 by linarith)

end Oler.Edge
