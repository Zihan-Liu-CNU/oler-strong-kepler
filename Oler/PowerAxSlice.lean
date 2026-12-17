module

public import Oler.PowerAxDisk

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge
namespace Axial
variable {Y : Finset Space} {e : Edge} {u : ℝ} {y : Plane}

open Slicing

theorem ar_K (g : Good e Y) (hu : |u| ≤ e.a) :
    area (K e Y) u = N e Y * (e.m*(1-|u|/e.a))^2 := by
  refine ar (mul_nonneg e.mpos.le (sub_nonneg.mpr ((div_le_one (ap e)).mpr hu))) ?_
  intro y hy _
  rw [mem_K g hy,mul_comm e.m,← div_lt_iff₀ e.mpos,lt_sub_iff_add_lt,add_comm (‖y‖/e.m)]

theorem out_K (g : Good e Y) (u : ℝ) (hu : u ∉ Icc (-e.a) e.a) : area (K e Y) u = 0 := by
  refine void fun y hy hh => hu ?_
  obtain ⟨_,h⟩ := (mem_K g hy).mp hh
  exact abs_le.mp ((div_le_one (ap e)).mp
    (by linarith only [h,div_nonneg (norm_nonneg y) e.mpos.le]))

theorem ar_mid (g : Good e Y) (hu : u ∈ Icc (-1:ℝ) 1) :
    area (germ 0 (K e Y)) u = N e Y * (1-u^2) := by
  have hp : 0 ≤ 1-u^2 := by nlinarith [hu.1,hu.2]
  conv_rhs => rw [← sq_sqrt hp]
  refine ar (sqrt_nonneg _) fun y hy hn => ?_
  rw [mem_mid g hy,and_comm]
  refine and_congr_right fun _ => ?_
  rw [lt_iff_le_and_ne,and_iff_left hn,Real.le_sqrt (norm_nonneg _) hp]
  constructor <;> intro h <;> linarith only [h]

theorem out_mid (g : Good e Y) (u : ℝ) (hu : u ∉ Icc (-1:ℝ) 1) :
    area (germ 0 (K e Y)) u = 0 := by
  refine void fun y hy hh => hu ?_
  have h := ((mem_mid g hy).mp hh).1
  exact ⟨by nlinarith [sq_nonneg ‖y‖],by nlinarith [sq_nonneg ‖y‖]⟩

def cut (e : Edge) := e.a/R

theorem cut_pos (e : Edge) : 0 < cut e := div_pos (ap e) Rpos

theorem cut_one (e : Edge) : cut e ≤ 1 :=
  (div_le_one Rpos).mpr (by nlinarith only [Rpos,e.radii,R_sq,sq_nonneg e.m])

theorem slope (e : Edge) (u : ℝ) :
    u^2+(e.m/e.a*u)^2 = (u/cut e)^2 := by
  have hp := ap e
  have hr := Rpos
  have hm : e.a^2+e.m^2 = R^2 := e.radii.trans R_sq.symm
  unfold cut
  field_simp
  nlinarith only [congrArg (fun z => u^2*z) hm]

theorem ar_small (g : Good e Y) (hu : u ∈ Icc 0 (cut e)) :
    area (germ (L e) (K e Y)) u = N e Y * (e.m/e.a*u)^2 := by
  refine ar (mul_nonneg (div_pos e.mpos (ap e)).le hu.1) fun y hy _ => ?_
  rw [mem_end g hy]
  refine and_iff_right_of_imp fun h => ?_
  have he := pow_le_pow_left₀ (norm_nonneg _) h.2.le 2
  have hh := pow_le_pow_left₀ (div_nonneg hu.1 (cut_pos e).le)
    ((div_le_one (cut_pos e)).mpr hu.2) 2
  linarith only [he,hh,slope e u]

theorem ar_big (g : Good e Y) (hu : u ∈ Icc (cut e) 1) :
    area (germ (L e) (K e Y)) u = N e Y * (1-u^2) := by
  have h0 := (cut_pos e).le.trans hu.1
  have hp : 0 ≤ 1-u^2 := by nlinarith [hu.2]
  conv_rhs => rw [← sq_sqrt hp]
  refine ar (sqrt_nonneg _) fun y hy hn => ?_
  rw [mem_end g hy]
  have hq : u^2+‖y‖^2 ≤ 1 ↔ ‖y‖ < √(1-u^2) := by
    rw [lt_iff_le_and_ne,and_iff_left hn,Real.le_sqrt (norm_nonneg _) hp]
    constructor <;> intro h <;> linarith only [h]
  rw [hq,and_left_comm]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  apply (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg (div_pos e.mpos (ap e)).le h0)).mp
  have he := (Real.lt_sqrt (norm_nonneg _)).mp h.2
  have hh := pow_le_pow_left₀ zero_le_one ((one_le_div (cut_pos e)).mpr hu.1) 2
  linarith only [he,hh,slope e u]

theorem out_end (g : Good e Y) (u : ℝ) (hu : u ∉ Icc (0:ℝ) 1) :
    area (germ (L e) (K e Y)) u = 0 := by
  refine void fun y hy hh => hu ?_
  have h := (mem_end g hy).mp hh
  have ht := (norm_nonneg _).trans_lt h.2.2
  exact ⟨(pos_of_mul_pos_right ht (div_pos e.mpos (ap e)).le).le,
    by nlinarith only [h.1,sq_nonneg ‖y‖,sq_nonneg (u-1)]⟩

end Axial

end Oler.Power
