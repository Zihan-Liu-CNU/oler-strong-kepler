module

public import Oler.AngleBudget

/-! No additional site of the packing can enter a recorded convex hull. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Edge
open MeasureTheory Real Metric Set


variable (e : Edge) {X : Set Point} {r : Record} {p : Point}

theorem own_sites (hl : e.left ∈ X) (hr : e.right ∈ X) (h : r ∈ e.core X) :
    (e.vertices r : Set Point) ⊆ X := by
  rw [vertices,Finset.coe_union,listOf_coe (e.core_info h).1,ends,
    Finset.coe_insert,Finset.coe_singleton]
  exact Set.union_subset (Set.insert_subset hl (Set.singleton_subset_iff.mpr hr))
    (fun _ hp => (e.labelled h hp).1.1)

theorem vertex_mem (hp : p ∈ e.vertices r) : loc p ∈ e.shape r := by
  apply subset_convexHull ℝ
  have h := Set.mem_image_of_mem loc (show p ∈ (e.vertices r : Set Point) from hp)
  split
  · exact Set.mem_insert_of_mem _ h
  · exact h

theorem vertex_ball (h : r ∈ e.core X) (hp : p ∈ e.vertices r) :
    ‖loc p - loc (0,r.2)‖^2 ≤ 1/2 := by
  have hu : e.a^2 + ‖r.2‖^2 ≤ 1/2 := by
    linarith only [e.radii,pow_le_pow_left₀ (norm_nonneg _) h.1.1 2]
  rw [loc_sq]
  rcases Finset.mem_union.mp hp with hp|hp
  · simp only [ends,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> simpa [d2,left,right] using hu
  have hm : p ∈ r.1 := by rw [← listOf_coe (e.core_info h).1]; exact hp
  exact (e.labelled h hm).2.le.trans hu

theorem hull_sites (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (hp : p ∈ X) : loc p ∈ e.shape r ↔ p ∈ e.vertices r := by
  refine ⟨fun hin => ?_,fun hv => e.vertex_mem hv⟩
  by_contra hn
  let z := loc (0,r.2)
  let d := loc p - z
  let U := {y : Space | ⟪d,y-z⟫ < ‖d‖^2}
  have hd : 0 < ‖d‖^2 := by
    unfold d z
    rw [loc_sq]
    have hc := h.1.2 p hp
    nlinarith only [e.amin,hc,sq_nonneg ‖r.2‖]
  have hc : Convex ℝ U := by
    intro u hu v hv a b ha hb hab
    change ⟪d,a • u + b • v - z⟫ < ‖d‖^2
    change ⟪d,u-z⟫ < ‖d‖^2 at hu
    change ⟪d,v-z⟫ < ‖d‖^2 at hv
    have he : a • u + b • v - z = a • (u-z) + b • (v-z) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
    rw [he,inner_add_right,inner_smul_right,inner_smul_right]
    let m := max ⟪d,u-z⟫ ⟪d,v-z⟫
    have h1 := mul_le_mul_of_nonneg_left (show ⟪d,u-z⟫ ≤ m from le_max_left _ _) ha
    have h2 := mul_le_mul_of_nonneg_left (show ⟪d,v-z⟫ ≤ m from le_max_right _ _) hb
    apply (add_le_add h1 h2).trans_lt
    rw [← add_mul,hab,one_mul]
    exact max_lt hu hv
  have ha : loc '' (e.vertices r : Set Point) ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    have ht : 1 ≤ d2 p q := hx hp (e.own_sites hl hr h hq) (fun he => hn (he.symm ▸ hq))
    rw [← loc_sq,← sub_sub_sub_cancel_right (loc p) (loc q) z,norm_sub_sq_real] at ht
    have hu : ‖loc q-z‖^2 ≤ 1/2 := e.vertex_ball h hq
    change ⟪loc p-z,loc q-z⟫ < ‖loc p-z‖^2
    change 0 < ‖loc p-z‖^2 at hd
    linarith only [hd,ht,hu]
  have hs : e.shape r ⊆ U := by
    apply convexHull_min _ hc
    split
    · apply Set.insert_subset _ ha
      change ⟪d,z-z⟫ < ‖d‖^2
      rwa [sub_self,inner_zero_right]
    · exact ha
  have hbad : ⟪d,d⟫ < ‖d‖^2 := hs hin
  rw [real_inner_self_eq_norm_sq] at hbad
  exact lt_irrefl _ hbad

end Oler.Edge
