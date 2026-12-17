module

public import Verified.Lune

/-! Translate the ball at the midpoint to the first endpoint. Rescale the signed affine coefficients to obtain a convex combination. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text Kepler.Geom
variable {u v a b : Space}

theorem tangent_lune (h : ¬Kepler.Geom.Coplanar {u,v,a,b}) :
    (fun x => u+x) '' (conePart (convexHull ℝ ({u,v,a,b} : Set Space))
      ((1/2:ℝ) • (u+v)) ∩ ball 0 1) = ball u 1 ∩ affGe {u,v} {a,b} := by
  rw [AFF_GE_2_2 _ _ _ _ (disjoint_lune h),CONVEX_HULL_4]
  ext x
  constructor
  · rintro ⟨y,⟨⟨_,w,⟨A,B,C,D,_,_,hC,hD,hs,rfl⟩,t,ht,hy⟩,hb⟩,rfl⟩
    refine ⟨by simpa [mem_ball] using hb,1+t*(A-1/2),t*(B-1/2),t*C,t*D,
      mul_nonneg ht hC,mul_nonneg ht hD,?_,?_⟩
    · nlinarith only [congrArg (fun s => t*s) hs]
    · rw [hy]
      module
  · rintro ⟨hx,A,B,C,D,hC,hD,hs,he⟩
    have hm : x-u ∈ ball (0:Space) 1 := by simpa [mem_ball,dist_eq_norm] using hx
    let t := 3 + 2*|A| + 2*|B|
    have ht : 0 < t := by unfold t; positivity
    let P := A-1+t/2
    let Q := B+t/2
    have hP : 0 ≤ P := by unfold P t; linarith [neg_abs_le A,abs_nonneg B]
    have hQ : 0 ≤ Q := by unfold Q t; linarith [neg_abs_le B,abs_nonneg A]
    let w := P • u + Q • v + C • a + D • b
    refine ⟨x-u,⟨⟨(show ‖x-u‖ < 1 by simpa [mem_ball] using hm).le,t⁻¹ • w,
      ⟨t⁻¹*P,t⁻¹*Q,t⁻¹*C,t⁻¹*D,by positivity,by positivity,by positivity,by positivity,?_,?_⟩,
      t,ht.le,?_⟩,hm⟩,add_sub_cancel _ _⟩
    · rw [← mul_add,← mul_add,← mul_add,show P + Q + C + D = t by unfold P Q; linarith only [hs],
        inv_mul_cancel₀ ht.ne']
    · simp only [w,smul_add,smul_smul]
    · rw [smul_sub,smul_inv_smul₀ ht.ne',he]
      unfold w P Q
      module

theorem dihedral_hull (hn : ¬nullSet (convexHull ℝ ({u,v,a,b} : Set Space)))
    (hd : 0 ≤ dihV u v a b) :
    3/2 * volume.real (conePart (convexHull ℝ ({u,v,a,b} : Set Space))
      ((1/2:ℝ) • (u+v))) = dihV u v a b := by
  have h := no_plane hn
  rw [← inner_ball,← volume_real_add_left u,tangent_lune h,lune_vol h hd]

end Oler.KeplerLink
