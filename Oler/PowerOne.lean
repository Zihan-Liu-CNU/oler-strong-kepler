module

public import Oler.PowerRay

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open scoped Pointwise
open Rays Local
variable {Y : Finset Space} {p : Space}

theorem one_ae (hy : UnitSet Y) (hp : p ∈ Y) :
    (fun x => x+p) ⁻¹' region Y {p} =ᵐ[volume]
    R • (direction ⁻¹' sky Y p ∩ ball (0:Space) 1) := by
  have hn : ∀ᵐ x : Space ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with x hx
  change x+p ∈ region Y {p} ↔ _
  constructor
  · intro h
    have ⟨hb,hd⟩ := ray_forward h (by simpa using hx)
    rw [add_sub_cancel_right] at hd
    rw [mem_ball,dist_eq_norm,add_sub_cancel_right] at hb
    refine ⟨R⁻¹ • x,⟨?_,?_⟩,smul_inv_smul₀ Rpos.ne' x⟩
    · change direction _ ∈ sky Y p
      rwa [direction_smul _ (inv_pos.mpr Rpos)]
    · rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Rpos),
        inv_mul_lt_iff₀ Rpos,mul_one]
      exact hb
  · rintro ⟨u,⟨hu,hb⟩,rfl⟩
    apply ray_reverse hy hp
    · rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos Rpos]
      rw [mem_ball,dist_zero_right] at hb
      exact (mul_lt_mul_of_pos_left hb Rpos).trans_eq (mul_one R)
    · rw [add_sub_cancel_right,direction_smul _ Rpos]
      exact hu

theorem one_volume (hy : UnitSet Y) (hp : p ∈ Y) :
    volume.real (region Y {p}) = R*(surface Y).real (skin {p})/3 := by
  have he := measure_congr (one_ae hy hp)
  rw [measure_preimage_add_right,Measure.addHaar_smul_of_nonneg _ Rpos.le,
    finrank_euclideanSpace_fin] at he
  rw [surface_area hp,angular_real (sky_meas ..),measureReal_def,he,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg Rpos.le _),measureReal_def]
  field_simp

def star (Y : Finset Space) (p : Space) := 4*π*angular.real (sky Y p)

theorem one_angle (hp : p ∈ Y) : star Y p = (surface Y).real (skin {p})/R^2 := by
  rw [star,surface_area hp]
  have hr := Rpos
  field_simp

theorem one_score (hy : UnitSet Y) (hp : p ∈ Y) :
    rho * volume.real (region Y {p}) - (1+12*b)/(4*π) * star Y p =
    tau * (surface Y).real (skin {p}) := by
  rw [one_volume hy hp,one_angle hp,tau]
  have hr := Rpos
  field_simp

end Oler.Power
