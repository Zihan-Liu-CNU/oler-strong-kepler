module

public import Oler.Cone

/-! Solid angle as the pushforward of normalized volume in the unit ball.
The bound is proved for every direction and cutoff. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric

def direction (x : Space) := ‖x‖⁻¹ • x
def angular : Measure Space :=
  ENNReal.ofReal (3/(4*π)) • (volume.restrict (ball (0:Space) 1)).map direction

theorem direction_meas : Measurable direction := measurable_norm.inv.smul measurable_id

theorem angular_real {A : Set Space} (ha : MeasurableSet A) :
    angular.real A = 3/(4*π) * volume.real ((direction ⁻¹' A) ∩ ball (0:Space) 1) := by
  rw [angular,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity),
    measureReal_def,Measure.map_apply direction_meas ha,Measure.restrict_apply (direction_meas ha)]
  rfl

theorem angular_prob : IsProbabilityMeasure angular := by
  refine ⟨(ENNReal.toReal_eq_one_iff _).mp ?_⟩
  change angular.real univ = 1
  have he : Gamma (3/2+1) = 3/2*(1/2*√π) := by
    rw [Gamma_add_one (by norm_num : (3/2:ℝ) ≠ 0)]
    have hg : Gamma (3/2) = 1/2*√π := by
      rw [show (3/2:ℝ) = 1/2+1 by norm_num,Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),
        Gamma_one_half_eq]
    rw [hg]
  rw [angular_real MeasurableSet.univ,preimage_univ,univ_inter,measureReal_def,
    EuclideanSpace.volume_ball,Fintype.card_fin,Nat.cast_ofNat,he,ENNReal.ofReal_one,
    one_pow,one_mul,ENNReal.toReal_ofReal (by positivity),pow_succ,Real.sq_sqrt pi_pos.le]
  field_simp
  ring

theorem angular_cap : CapLaw angular := by
  intro d hd c hc
  have hm : MeasurableSet (polarCap d c) :=
    (isClosed_eq (continuous_norm (E := Space)) (continuous_const (y := (1:ℝ)))).measurableSet.inter
      (isClosed_le (continuous_const (y := c*‖d‖)) (continuous_id.inner
        (continuous_const (y := d)))).measurableSet
  have hs : (direction ⁻¹' polarCap d c) ∩ ball (0:Space) 1 ⊆ wedge d (min c 1) := by
    rintro x ⟨⟨hn,h⟩,hx⟩
    refine ⟨hx,?_⟩
    change c*‖d‖ ≤ ⟪direction x,d⟫ at h
    rw [direction,real_inner_smul_left] at h
    change min c 1*‖x‖*‖d‖ ≤ ⟪x,d⟫
    by_cases he : x = 0
    · simp [he]
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr he
    rw [le_inv_mul_iff₀ hx'] at h
    calc
      _ ≤ c*‖x‖*‖d‖ := by gcongr; exact min_le_left _ _
      _ = ‖x‖*(c*‖d‖) := by ring
      _ ≤ _ := h
  have hw := (measureReal_mono hs (wedge_finite _ _)).trans
    (wedge_bound hd (le_min hc zero_le_one) (min_le_right _ _))
  rw [angular_real hm]
  apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 3/(4*π))).trans
  rw [show 3/(4*π)*(2*π*(1-min c 1)/3) = (1-min c 1)/2 by field_simp; ring]
  rcases le_total c 1 with h|h
  · rw [min_eq_left h]; exact le_max_right _ _
  · rw [min_eq_right h,sub_self,zero_div]; exact le_max_left _ _

/-- The exact remaining first-hit comparison uses this one fixed measure. -/
theorem high_bound (law : WeightedKissing) (w : ReflectedMesh) {p} (hp : p ∈ w.S)
    (hl : 355/1000 ≤ p.1) (hf : FirstHit angular w p) : ray p.1 ≤ w.E p := by
  let := angular_prob
  exact ray_bound law angular_cap w hp hl hf

end Oler.Rays
