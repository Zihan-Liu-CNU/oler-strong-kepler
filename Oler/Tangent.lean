module

public import Oler.PlaneMeasure

/-! Orthogonal coordinates and support normals for convex bodies. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler
open MeasureTheory Real Set Metric Edge

theorem normal_vector (n : Space →L[ℝ] ℝ) (hn : ‖n‖ = 1) :
    ∃ u : Space, ‖u‖ = 1 ∧ ∀ v, ⟪v,u⟫ = n v := by
  let u : Space := !₂[n (Round.axis 0), n (Round.axis 1), n (Round.axis 2)]
  have he (v : Space) : ⟪v,u⟫ = n v := by
    conv_rhs => rw [← Round.axial v,map_add,map_add,map_smul,map_smul,map_smul]
    simp [u,PiLp.inner_apply,Fin.sum_univ_three,mul_comm]
  refine ⟨u,le_antisymm ?_ ?_,he⟩
  · have h := n.le_opNorm u
    rw [← he,real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hn] at h
    nlinarith [norm_nonneg u]
  · rw [← hn]
    apply n.opNorm_le_bound (norm_nonneg _)
    intro v
    rw [← he,mul_comm]
    exact norm_inner_le_norm _ _

structure Tangent (x u : Space) where
  T : Space ≃ₗᵢ[ℝ] Space
  axis : T u = loc (1,0)

namespace Tangent
variable {x u : Space} (g : Tangent x u)
def make (x : Space) (hu : ‖u‖ = 1) : Tangent x u :=
  ⟨(ℝ ∙ (u-loc (1,0)))ᗮ.reflection,
    Submodule.reflection_sub (hu.trans (Rays.axis_norm zero_le_one).symm)⟩

def P := Transverse.project g.T x
def lift (w : Plane) := x + g.T.symm (loc (0,w))

theorem proj_le (y z) : dist (g.P y) (g.P z) ≤ dist y z := by
  simpa only [NNReal.coe_one,one_mul,P] using
    (lipschitzWith_iff_dist_le_mul.mp (Transverse.lip g.T x) y z)

theorem dist_lift (v w : Plane) : dist (g.lift v) (g.lift w) = dist v w := by
  rw [lift,lift,dist_add_left,g.T.symm.isometry.dist_eq,dist_eq_norm,loc_dist,d2,
    sub_self,zero_pow (by decide),zero_add,Real.sqrt_sq (norm_nonneg _),dist_eq_norm]

theorem lift_lip : LipschitzWith 1 g.lift :=
  lipschitzWith_iff_dist_le_mul.mpr fun v w => by rw [g.dist_lift,NNReal.coe_one,one_mul]

theorem recover (w : Plane) (a : ℝ) : g.P (g.lift w + a • u) = w := by
  rw [P,Transverse.project,lift,show x + g.T.symm (loc (0,w)) + a • u - x =
    g.T.symm (loc (0,w)) + a • u by abel,map_add,map_smul,g.axis,g.T.apply_symm_apply,
    Transverse.transverse]
  simp [loc]

theorem height (w : Plane) (a : ℝ) : ⟪g.lift w + a • u-x,u⟫ = a := by
  rw [← g.T.inner_map_map,g.axis,lift,show x + g.T.symm (loc (0,w)) + a • u - x =
    g.T.symm (loc (0,w)) + a • u by abel,map_add,map_smul,g.axis,g.T.apply_symm_apply,
    Transverse.transverse,Rays.axis_inner,mul_one,mul_one]

theorem decompose (y : Space) : g.lift (g.P y) + ⟪y-x,u⟫ • u = y := by
  obtain ⟨⟨a,v⟩,he⟩ := Euclid.splitSpace.symm.surjective (g.T (y-x))
  change loc (a,v) = _ at he
  have hy : y = g.lift v + a • u := by
    suffices y-x = g.lift v + a • u - x from sub_left_inj.mp this
    apply g.T.injective
    rw [← he,lift,show x + g.T.symm (loc (0,v)) + a • u - x =
          g.T.symm (loc (0,v)) + a • u by abel,map_add,map_smul,g.axis,g.T.apply_symm_apply,
          Transverse.transverse,mul_one]
  rw [hy,g.recover,g.height]

theorem gap (hu : ‖u‖ = 1) (v : Plane) (a : ℝ) :
    dist (g.lift v + a • u) (g.lift v) = |a| := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs]

end Tangent
end Oler
