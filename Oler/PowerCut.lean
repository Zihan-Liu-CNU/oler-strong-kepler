module

public import Oler.PowerIsoPay
public import Oler.Marked
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable {v w z p : Space} {Y s : Finset Space}

theorem free_of_span (hs : s.card = 3) (h : affineSpan ℝ (shape s z) = ⊤) : Free s z := by
  rw [shape,ite_eq_left hs,affineSpan_convexHull] at h
  have hd := congrArg AffineSubspace.direction h
  rw [direction_affineSpan,AffineSubspace.direction_top,
    vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert z (s : Set Space))] at hd
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simpa [Space] using hs)
  rw [← hd]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with rfl|hx
  · simp
  exact Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩

theorem Free.dual (hf : Free s z) (hs : s.card = 3) (g : Space → ℝ) :
    ∃ d : Space, ∀ p ∈ s, ⟪d,p-z⟫ = g p := by
  let L : Space →ₗ[ℝ] (↥s → ℝ) :=
    LinearMap.pi fun p => innerₗ Space ((p:Space)-z)
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    exact hf.total hs (fun p hp => congrFun hu ⟨p,hp⟩)
  have hd : Module.finrank ℝ Space = Module.finrank ℝ (↥s → ℝ) := by
    simp [Space,hs]
  obtain ⟨d,he⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
    (fun p => g p)
  exact ⟨d,fun p hp => (real_inner_comm ..).trans (congrFun he ⟨p,hp⟩)⟩

theorem Free.cut (hf : Free s z) (hs : s.card = 3) (he : Empty Y s z (R^2))
    (hv : v ∈ s) (hw : w ∈ s) (hp : p ∈ s) (hpv : p ≠ v) (hpw : p ≠ w) :
    Euclid.cuts v w p := by
  obtain ⟨d,hd⟩ := hf.dual hs (fun q => if p = q then 2 else 1)
  obtain ⟨t,ht,hl⟩ : ∃ t : ℝ, 0 < t ∧ t*‖d‖^2 < 2 := by
    have hc : Continuous (fun t : ℝ => t*‖d‖^2) := by fun_prop
    have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, t*‖d‖^2 < 2 :=
      eventually_nhdsWithin_of_eventually_nhds
        (hc.continuousAt.eventually (gt_mem_nhds (by simp)))
    obtain ⟨t,h,ht⟩ := (hh.and self_mem_nhdsWithin).exists
    exact ⟨t,ht,h⟩
  refine ⟨z+t • d,⟨?_,?_⟩,?_⟩
  · rw [shift v z d t ht,shift w z d t ht,he.on _ hv,he.on _ hw,hd _ hv,hd _ hw,
      ite_eq_right hpv,ite_eq_right hpw]
  · rw [shift v z d t ht,he.on _ hv,hd _ hv,ite_eq_right hpv,R_sq]
    linarith only [mul_lt_mul_of_pos_left hl ht]
  · rw [shift p z d t ht,shift v z d t ht,he.on _ hp,he.on _ hv,hd _ hp,hd _ hv,
      ite_eq_right hpv,ite_eq_left rfl]
    linarith only [ht]

def align {v w : Space} (F : Euclid.Frame v w) : Space ≃ᵢ Space where
  toEquiv := F.f.trans Euclid.splitSpace.symm
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro p q
    rw [dist_eq_norm,dist_eq_norm,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact (Edge.loc_sq _ _).trans (F.iso p q)

theorem align_apply (F : Euclid.Frame v w) (x : Space) : align F x = Edge.loc (F.f x) := rfl

theorem align_lift (F : Euclid.Frame v w) (y : Plane) :
    align F (F.lift y) = Edge.loc (0,y) := by rw [align_apply,F.lift_eq]

theorem align_left (F : Euclid.Frame v w) : align F v = Edge.loc F.e.left :=
  congrArg Edge.loc F.l
theorem align_right (F : Euclid.Frame v w) : align F w = Edge.loc F.e.right :=
  congrArg Edge.loc F.r

end Oler.Power
