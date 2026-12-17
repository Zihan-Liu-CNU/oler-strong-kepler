module

public import Oler.Thin

/-! The simultaneous fixed-width neighborhoods of two distinct walls admit linear covers. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

def strip (i j : Wall) (B R t : ℝ) :=
  {x : Space | ‖x‖ ≤ R*t ∧ |i.h t x| ≤ B ∧ |j.h t x| ≤ B}

theorem Wall.axis_eval (i : Wall) (x : Space) : i.n x = -(i.T.symm x) 0 := by
  have h := i.axis (i.T.symm x)
  rw [i.T.apply_symm_apply] at h
  change -i.n x = (i.T.symm x) 0 at h
  linarith

theorem coeffs (i j : Wall) : ∃ a b c : ℝ, ∀ x, j.n x =
    a*i.T.symm x 0 + b*i.T.symm x 1 + c*i.T.symm x 2 := by
  refine ⟨j.n (i.T (Round.axis 0)),j.n (i.T (Round.axis 1)),j.n (i.T (Round.axis 2)),?_⟩
  intro x
  have h := congrArg (fun y => j.n (i.T y)) (Round.axial (i.T.symm x))
  simp only [map_add,map_smul,smul_eq_mul,LinearIsometryEquiv.apply_symm_apply] at h
  linarith

theorem coord_bound (x : Space) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x k

theorem norm_three (v : Space) : ‖v‖ ≤ |v 0|+|v 1|+|v 2| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ |v 0|+|v 1|+|v 2|)]
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  nlinarith [sq_abs (v 0),sq_abs (v 1),sq_abs (v 2),mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)),
    mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
    mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]

theorem solve_coord {a b c x y z B : ℝ} (hc : c ≠ 0) (hx : |x| ≤ B)
    (hy : |y| ≤ 1) (hu : |a*x+b*y+c*z| ≤ B) :
    |z| ≤ (B+|a| *B+|b|)/|c| := by
  have h := abs_sub (a*x+b*y+c*z) (a*x+b*y)
  rw [add_sub_cancel_left,abs_mul,mul_comm |c|] at h
  have hv := abs_add_le (a*x) (b*y)
  rw [abs_mul,abs_mul] at hv
  rw [le_div_iff₀ (abs_pos.mpr hc)]
  linarith only [h,hv,hu,mul_le_mul_of_nonneg_left hx (abs_nonneg a),
    mul_le_mul_of_nonneg_left hy (abs_nonneg b)]

theorem strip_thin (i j : Wall) (hd : ∃ x, i.h 1 x = 0 ∧ j.h 1 x ≠ 0)
    {B R : ℝ} (hR : 0 ≤ R) : Thin (strip i j B R) := by
  obtain ⟨a,b,c,h⟩ := coeffs i j
  have hbound (k : Fin 3) (t : ℝ) (_ : 1 ≤ t) (x) (hx : x ∈ strip i j B R t) :
      |i.T.symm x k| ≤ R*t := (coord_bound _ _).trans (by rw [i.T.symm.norm_map]; exact hx.1)
  have hclose (t : ℝ) (x) (hx : x ∈ strip i j B R t) (y) (hy : y ∈ strip i j B R t) (k : Fin 3)
      (he : |i.T.symm x k - i.T.symm y k| ≤ 1) :
      let v := i.T.symm (x-y)
      |v 0| ≤ 2*B ∧ |v k| ≤ 1 ∧ |a*v 0+b*v 1+c*v 2| ≤ 2*B ∧
        dist x y ≤ |v 0| + |v 1| + |v 2| := by
    have ht (w : Wall) (h₁ : |w.h t x| ≤ B) (h₂ : |w.h t y| ≤ B) : |w.n (x-y)| ≤ 2*B := by
      rw [Wall.h] at h₁ h₂
      rw [map_sub]; exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂])
    have h₀ := ht i hx.2.1 hy.2.1
    rw [i.axis_eval,abs_neg] at h₀
    have h₃ := ht j hx.2.2 hy.2.2
    rw [h] at h₃
    exact ⟨h₀,by simpa only [map_sub,PiLp.sub_apply] using he,h₃,
      by simpa only [dist_eq_norm,LinearIsometryEquiv.norm_map] using norm_three (i.T.symm (x-y))⟩
  by_cases hc : c ≠ 0
  · apply thin_parameter _ hR (hbound 1) (2*B+1+(2*B+|a| *(2*B)+|b|)/|c|)
    intro t _ x hx y hy he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hclose t x hx y hy 1 he
    linarith only [h₁,h₂,h₄,solve_coord hc h₁ h₂ h₃]
  by_cases hb : b ≠ 0
  · apply thin_parameter _ hR (hbound 2) (2*B+1+(2*B+|a| *(2*B)+|c|)/|b|)
    intro t _ x hx y hy he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hclose t x hx y hy 2 he
    rw [add_right_comm] at h₃
    linarith only [h₁,h₂,h₄,solve_coord hb h₁ h₂ h₃]
  have hj (x) : j.n x = -a*i.n x := by
    rw [h,i.axis_eval,not_not.mp hc,not_not.mp hb];ring
  have hh (t x) : j.h t x + a*i.h t x = t*j.h 1 i.o := by
    simp only [Wall.h,hj];ring
  have hn : j.h 1 i.o ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := hd
    intro he
    have hu := hh 1 x
    rw [hx,he] at hu
    exact hx' (by linarith)
  have ht' (t) (ht : 1 ≤ t) (x) (hx : x ∈ strip i j B R t) :
      ‖x‖ ≤ R*((B+|a| *B)/|j.h 1 i.o|) := by
    apply hx.1.trans
    apply mul_le_mul_of_nonneg_left _ hR
    rw [le_div_iff₀ (abs_pos.mpr hn),← abs_of_pos (show 0 < t by linarith),
      ← abs_mul,← hh t x]
    exact (abs_add_le _ _).trans (add_le_add hx.2.2
      (by rw [abs_mul];exact mul_le_mul_of_nonneg_left hx.2.1 (abs_nonneg _)))
  apply thin_parameter _ hR (hbound 0) (2*(R*((B+|a| *B)/|j.h 1 i.o|)))
  intro t ht x hx y hy _
  rw [dist_eq_norm]
  linarith [norm_sub_le x y,ht' t ht x hx,ht' t ht y hy]

end Oler.Facets
