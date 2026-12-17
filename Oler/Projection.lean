module

public import Oler.Low

/-! Section 4. The disk inside each weighted Voronoi cell is proved
directly, with no differentiability or generic-position assumptions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace Oler
def d (z : ℝ) : ℝ := Real.sqrt (1-z^2)
def weight (z : ℝ) : ℝ := d z * (1 - d z)
def power (p : Point) (y : Plane) := ‖y-p.2‖^2 + weight p.1

theorem d_bounds {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/2) :
    4/5 ≤ d z ∧ d z ≤ 1 ∧ (d z)^2 = 1-z^2 := by
  unfold d
  have h := Real.sq_sqrt (show 0 ≤ 1-z^2 by nlinarith)
  exact ⟨by nlinarith [Real.sqrt_nonneg (1-z^2)], by nlinarith, h⟩

theorem weight_superadd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y ≤ 1/2) :
    weight x + weight y ≤ weight (x+y) := by
  obtain ⟨ax,bx,cx⟩ := d_bounds hx (by linarith)
  obtain ⟨ay,by',cy⟩ := d_bounds hy (by linarith)
  obtain ⟨az,bz,cz⟩ := d_bounds (add_nonneg hx hy) hs
  have h1 : 1-d x ≤ x^2 := by nlinarith
  have h2 : 1-d y ≤ y := by nlinarith
  have h3 : d (x+y) ≤ d y := by nlinarith
  have h4 : d y - d (x+y) ≤ 2*x*y + x^2 := by
    nlinarith only [cy,cz,mul_nonneg (sub_nonneg.mpr h3)
      (show 0 ≤ d y + d (x+y) - 1 by linarith)]
  have h5 : 1+d y-(d x+d (x+y)) ≤ x := by
    nlinarith only [h1,h4,mul_le_mul_of_nonneg_left hs hx]
  have h6 : (1-d y)*(1+d y-(d x+d (x+y))) ≤ y*x :=
    mul_le_mul h2 h5 (by linarith) hy
  have h7 := mul_le_mul_of_nonneg_left (show 1 ≤ 2*(d x+d (x+y)-1) by linarith)
    (mul_nonneg hx hy)
  have h8 : d x - d (x+y) ≤ 2*x*y+1-d y := by
    apply le_of_mul_le_mul_right _ (show 0 < d x+d (x+y) by linarith)
    nlinarith only [cx,cy,cz,h6,h7]
  unfold weight
  nlinarith only [cx,cy,cz,h8]

/-- Twice the signed distance in (4.4), with the denominator cleared. -/
theorem bisector {z v l : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1/2)
    (hv : 0 ≤ v) (hv' : v ≤ 1/2) (hl : 0 ≤ l) (hs : 1 ≤ (z-v)^2+l^2) :
    l * radius z ≤ l^2 + weight v - weight z := by
  obtain ⟨az,bz,cz⟩ := d_bounds hz hz'
  change l * (2*d z-1) ≤ _
  rcases le_total v z with h|h
  · have hd : d z ≤ l := by nlinarith
    obtain ⟨av,bv,_⟩ := d_bounds hv hv'
    have hw : 0 ≤ weight v := mul_nonneg (by linarith) (by linarith)
    unfold weight at *
    nlinarith [sq_nonneg (l-d z)]
  · obtain ⟨aa,_,ca⟩ := d_bounds (sub_nonneg.mpr h) (by linarith)
    have hw := weight_superadd hz (sub_nonneg.mpr h) (by linarith)
    rw [add_sub_cancel] at hw
    have hd : d (v-z) ≤ l := by nlinarith
    have hg : 0 ≤ (l-d (v-z))*(l+d (v-z)-1) := mul_nonneg (by linarith) (by linarith)
    unfold weight at *
    nlinarith only [hw,hg,mul_le_mul_of_nonneg_left bz hl]

theorem disk_inside {p q : Point} (hp : 0 ≤ p.1) (hp' : p.1 ≤ 1/2)
    (hq : 0 ≤ q.1) (hq' : q.1 ≤ 1/2) (hs : 1 ≤ d2 p q)
    {y : Plane} (hy : ‖y-p.2‖ ≤ radius p.1/2) :
    power p y ≤ power q y := by
  have h := bisector hp hp' hq hq' (norm_nonneg (p.2-q.2)) hs
  rw [norm_sub_rev] at h
  have h1 := real_inner_le_norm (y-p.2) (q.2-p.2)
  have h2 := mul_le_mul_of_nonneg_right hy (norm_nonneg (q.2-p.2))
  unfold power
  rw [show y-q.2 = (y-p.2)-(q.2-p.2) by abel, norm_sub_sq_real (y-p.2) (q.2-p.2)]
  linarith only [h,h1,h2]

/-- Summing (4.5) once area, degree and boundary errors are supplied. -/
theorem projection_sum {ι : Type*} (I : Finset ι) (z A sides : ι → ℝ)
    (area err degErr : ℝ)
    (localArea : ∀ i ∈ I, 2*Real.sqrt 3*W (z i) + (94/1000)*(6-sides i) ≤ 4*A i)
    (degree : (∑ i ∈ I, sides i) ≤ 6*I.card + degErr)
    (cover : (∑ i ∈ I, A i) ≤ area + err) :
    (∑ i ∈ I, W (z i)) ≤ 2/Real.sqrt 3 * (area + err + 94/4000*degErr) := by
  have h := Finset.sum_le_sum localArea
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < Real.sqrt 3)]
  linarith only [h,degree,cover]
end Oler
