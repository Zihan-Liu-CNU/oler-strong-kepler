module

public import Oler.Protection
public import Oler.Tetrahedron
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Converting arbitrary marked Euclidean edges to axial coordinates.
Strict cutting of a disk is equivalent to removal of positive area. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open MeasureTheory Metric Set Real
open scoped RealInnerProductSpace

def Edge.removed (e : Edge) (p : Point) :=
  {z : Plane | ‖z‖ ≤ e.m ∧ d2 p (0,z) < e.a^2 + ‖z‖^2}

theorem Edge.cuts_area (e : Edge) (p : Point) : e.cuts p ↔ 0 < volume (e.removed p) := by
  constructor
  · rintro ⟨z,hz,h⟩
    let U := {w : Plane | d2 p (0,w) < e.a^2 + ‖w‖^2}
    have hu : IsOpen U := by
      have hc : Continuous (fun w : Plane => d2 p (0,w)) := by unfold d2; fun_prop
      exact isOpen_lt hc (by fun_prop)
    have hz' : z ∈ closure (ball (0:Plane) e.m) := by
      rw [closure_ball _ e.mpos.ne', mem_closedBall,dist_zero_right]
      exact hz
    obtain ⟨ε,hε,hU⟩ := Metric.isOpen_iff.mp hu z h
    obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp hz' ε hε
    have hne : (ball (0:Plane) e.m ∩ U).Nonempty :=
      ⟨w,hw,hU (mem_ball.mpr ((dist_comm w z).trans_lt hw'))⟩
    refine lt_of_lt_of_le ((isOpen_ball.inter hu).measure_pos volume hne) (measure_mono ?_)
    intro y hy
    have hh := mem_ball.mp hy.1
    rw [dist_zero_right] at hh
    exact ⟨hh.le,hy.2⟩
  · intro h
    obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero h.ne'
    exact ⟨z,hz⟩

namespace Euclid

def splitSpace : Space ≃ Point where
  toFun x := (x 0,!₂[x 1,x 2])
  invFun p := !₂[p.1,p.2 0,p.2 1]
  left_inv x := by
    apply PiLp.ext
    simp [Fin.forall_fin_succ]
  right_inv p := by
    apply Prod.ext
    · rfl
    apply PiLp.ext
    simp [Fin.forall_fin_two]

theorem split_sq (x y : Space) : d2 (splitSpace x) (splitSpace y) = ‖x-y‖^2 := by
  simp [d2,splitSpace,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_three,
    PiLp.sub_apply,Real.norm_eq_abs,sq_abs,add_assoc]

structure Frame (v w : Space) where
  e : Edge
  f : Space ≃ Point
  iso : ∀ x y, d2 (f x) (f y) = ‖x-y‖^2
  l : f v = e.left
  r : f w = e.right

theorem frame_exists {v w : Space} (h : 1 ≤ ‖v-w‖) (h' : ‖v-w‖ < √2) :
    Nonempty (Frame v w) := by
  let e := edgeOfLength ‖v-w‖ h h'
  let L := splitSpace.symm e.left
  let R := splitSpace.symm e.right
  have he : ‖w-v‖ = ‖R-L‖ := by
    rw [norm_sub_rev,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← split_sq R L]
    simp only [R,L,Equiv.apply_symm_apply,Edge.left,Edge.right,d2,sub_self,norm_zero]
    change _ = (‖v-w‖/2 - -(‖v-w‖/2))^2 + (0:ℝ)^2
    ring
  let g := (ℝ ∙ ((w-v)-(R-L)))ᗮ.reflection
  have hg : g (w-v) = R-L := Submodule.reflection_sub he
  let F : Space ≃ Space := {
    toFun := fun x => g (x-v) + L
    invFun := fun z => g.symm (z-L) + v
    left_inv := by intro x; simp
    right_inv := by intro z; simp }
  refine ⟨⟨e,F.trans splitSpace,?_,?_,?_⟩⟩
  · intro x y
    change d2 (splitSpace (g (x-v)+L)) (splitSpace (g (y-v)+L)) = _
    rw [split_sq,add_sub_add_right_eq_sub,← map_sub,sub_sub_sub_cancel_right,g.norm_map]
  · change splitSpace (g (v-v)+L) = e.left
    simp [L]
  · change splitSpace (g (w-v)+L) = e.right
    simp [hg,R]

end Euclid
end Oler
