module

public import Oler.PowerAxGerm

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge
namespace Axial
variable {Y : Finset Space} {e : Edge} {u : ℝ} {y : Plane}

open scoped Pointwise
open Slicing

def N (e : Edge) (Y : Finset Space) : ℝ := volume.real (C e Y ∩ ball 0 1)

theorem cone_disk (e : Edge) (Y : Finset Space) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (C e Y ∩ ball 0 r) = N e Y * r^2 := by
  rcases hr.eq_or_lt with h|h
  · simp [← h]
  have he : C e Y ∩ ball 0 r = r • (C e Y ∩ ball 0 1) := by
    ext y
    constructor
    · rintro ⟨hc,hb⟩
      refine ⟨r⁻¹ • y,⟨(scaled (inv_pos.mpr h)).mpr hc,?_⟩,smul_inv_smul₀ h.ne' y⟩
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
        inv_mul_lt_iff₀ h,mul_one]
      rwa [mem_ball,dist_zero_right] at hb
    · rintro ⟨w,⟨hc,hb⟩,rfl⟩
      refine ⟨(scaled h).mpr hc,?_⟩
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos h]
      rw [mem_ball,dist_zero_right] at hb
      exact (mul_lt_mul_of_pos_left hb h).trans_eq (mul_one _)
  rw [he,measureReal_def,Measure.addHaar_smul_of_nonneg _ hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _),N,measureReal_def,mul_comm]

theorem nz : ∀ᵐ y : Plane ∂volume, y ≠ 0 := by rw [ae_iff]; simp

theorem ar {A : Set Space} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ y : Plane, y ≠ 0 → ‖y‖ ≠ r → (loc (u,y) ∈ A ↔ y ∈ C e Y ∧ ‖y‖ < r)) :
    area A u = N e Y * r^2 := by
  rw [← cone_disk e Y hr,area]
  apply measureReal_congr
  have hs : ∀ᵐ y : Plane ∂volume, y ∉ sphere (0:Plane) r := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere volume (0:Plane) r
  filter_upwards [nz,hs] with y hy hh
  rw [mem_sphere,dist_zero_right] at hh
  change loc (u,y) ∈ A ↔ y ∈ C e Y ∩ ball 0 r
  rw [Set.mem_inter_iff,mem_ball,dist_zero_right,h y hy hh]

theorem void {A : Set Space} (h : ∀ y : Plane, y ≠ 0 → loc (u,y) ∉ A) : area A u = 0 := by
  have he : slice A u =ᵐ[volume] (∅ : Set Plane) := by
    filter_upwards [nz] with y hy
    exact iff_of_false (h y hy) (Set.notMem_empty y)
  rw [area,measureReal_congr he,measureReal_empty]

theorem reflected (g : Good e Y) (u : ℝ) :
    area (germ (H e) (K e Y)) u = area (germ (L e) (K e Y)) (-u) := by
  apply measureReal_congr
  filter_upwards [nz] with y hy
  change loc (u,y) ∈ germ _ _ ↔ loc (-u,y) ∈ germ _ _
  have hn : ‖loc (u,y)‖ = ‖loc (-u,y)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Rays.loc_norm,Rays.loc_norm,neg_sq]
  simp only [germ,Set.mem_ofPred_eq,hn]
  refine and_congr_right fun _ => exists_congr fun t => and_congr_right fun ht => ?_
  rw [lm,lm,H,L,left,right,la,la,add_zero,mem_K g (smul_ne_zero ht.ne' hy),
    mem_K g (smul_ne_zero ht.ne' hy),show t*(-u)+ -e.a = -(t*u+e.a) by ring,abs_neg]

end Axial

end Oler.Power
