module

public import Oler.ReflectedMesh
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Slicing three-dimensional volume perpendicular to the normal.
The coordinate change uses the Euclidean norm and preserves volume. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler.Slicing
open MeasureTheory Real Metric Edge Set

def chart : WithLp 2 Point ≃ₗᵢ[ℝ] Space where
  toFun u := loc u.ofLp
  invFun v := WithLp.toLp 2 (Euclid.splitSpace v)
  left_inv u := by simp [loc]
  right_inv v := by simp [loc]
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  norm_map' x := by
    have h0 : loc (0,0) = 0 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    have he := loc_sq x.ofLp (0,0)
    rw [h0,sub_zero,d2,sub_zero,sub_zero] at he
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
    exact he

theorem loc_preserving : MeasurePreserving loc volume volume :=
  chart.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ Plane)

def slice (A : Set Space) (x : ℝ) := {y : Plane | loc (x,y) ∈ A}
def area (A : Set Space) (x : ℝ) := volume.real (slice A x)

theorem integrate {A : Set Space} (ha : MeasurableSet A) (hf : volume A ≠ ⊤) :
    Integrable (area A) ∧ (∫ x, area A x) = volume.real A := by
  have hm := loc_preserving.measurable ha
  have he := loc_preserving.measure_preimage ha.nullMeasurableSet
  rw [Measure.volume_eq_prod ℝ Plane] at he
  have hi : Integrable ((loc ⁻¹' A).indicator (1 : Point → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure Plane)) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (he ▸ hf))
  have h (x : ℝ) : (∫ y : Plane, (loc ⁻¹' A).indicator (1 : Point → ℝ) (x,y)) = area A x := by
    have hs : MeasurableSet (slice A x) := (measurable_const.prodMk measurable_id) hm
    exact integral_indicator_one hs
  have hi' := hi.integral_prod_left
  have hv := integral_prod _ hi
  simp only [h] at hi' hv
  rw [integral_indicator_one hm,measureReal_def,he] at hv
  exact ⟨hi',hv.symm⟩

theorem disk (v : Plane) (a : ℝ) :
    volume.real (ball v (√a)) = π * max a 0 := by
  have he : Gamma (2/2+1) = 1 := by
    convert Gamma_nat_eq_factorial 1 using 1 <;> norm_num
  rw [measureReal_def,EuclideanSpace.volume_ball,Fintype.card_fin,Nat.cast_ofNat,he,
    Real.sq_sqrt pi_pos.le,div_one,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sqrt_nonneg _),ENNReal.toReal_ofReal pi_pos.le,Real.sq_sqrt',mul_comm]

theorem closed_disk (v : Plane) (a : ℝ) :
    volume.real (closedBall v (√a)) = π * max a 0 := by
  rw [measureReal_def,Measure.addHaar_closedBall_eq_addHaar_ball]
  exact disk v a

theorem section_ball (q : Point) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    slice (ball (loc q) r) x = ball q.2 (√(r^2 - (x-q.1)^2)) := by
  ext y
  change dist (loc (x,y)) (loc q) < r ↔ dist y q.2 < _
  rw [dist_eq_norm,dist_eq_norm,Real.lt_sqrt (norm_nonneg _)]
  have he := loc_sq (x,y) q
  simp only [d2] at he
  constructor <;> intro h <;> nlinarith [norm_nonneg (loc (x,y) - loc q)]

theorem section_closed (q : Point) (r x : ℝ) :
    slice (closedBall (loc q) r) x ⊆ closedBall q.2 (√(r^2 - (x-q.1)^2)) := by
  intro y hy
  change dist (loc (x,y)) (loc q) ≤ r at hy
  rw [dist_eq_norm] at hy
  rw [mem_closedBall,dist_eq_norm]
  apply le_sqrt_of_sq_le
  have he := loc_sq (x,y) q
  simp only [d2] at he
  nlinarith [norm_nonneg (loc (x,y) - loc q)]

end Oler.Slicing
