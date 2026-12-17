module

public import Oler.Cluster

/-! Strict interior vertices. In the bisector plane, two additional
tight sites must lie on opposite sides of the radial line. This rules
out a fifth center, with no general-position assumption. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace Oler.Edge
variable (e : Edge)

def extra (X : Set Point) (p : Point) : Prop := p ∈ X ∧ p ≠ e.left ∧ p ≠ e.right

def slack (p : Point) (z : Plane) := p.1^2 + ‖p.2‖^2 - e.a^2 - 2*⟪p.2,z⟫

theorem slack_eq (p : Point) (z : Plane) :
    e.slack p z = d2 p (0,z) - (e.a^2 + ‖z‖^2) := by
  simp only [slack,d2,sub_zero,norm_sub_sq_real]; ring

theorem tight_iff (p : Point) (z : Plane) : e.tight p z ↔ e.slack p z = 0 := by
  rw [slack_eq,sub_eq_zero]; rfl

theorem left_zero (z : Plane) : e.slack e.left z = 0 := by simp [slack,left]
theorem right_zero (z : Plane) : e.slack e.right z = 0 := by simp [slack,right]

theorem near {X : Set Point} (hX : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    {p : Point} (hp : e.extra X p) :
    1 + 2 * e.a * |p.1| ≤ p.1^2 + ‖p.2‖^2 + e.a^2 := by
  have h := e.near_end (hX hp.1 hl hp.2.1) (hX hp.1 hr hp.2.2)
  nlinarith only [h,sq_abs p.1]

theorem center_strict {X : Set Point} (hX : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    {p : Point} (hp : e.extra X p) : 0 < e.slack p 0 := by
  simp only [slack,inner_zero_right]
  nlinarith only [e.near hX hl hr hp, e.radii, sq_pos_of_pos e.mpos,
    mul_nonneg (show 0 ≤ e.a by linarith [e.amin]) (abs_nonneg p.1)]

def det (u v : Plane) := u 0*v 1 - u 1*v 0

theorem lagrange (u v z : Plane) :
    det u z * det v z = ⟪u,v⟫ * ‖z‖^2 - ⟪u,z⟫ * ⟪v,z⟫ := by

  simp [det,PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  ring

theorem radial_pos {X : Set Point} (hX : Packing X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) {p : Point} (hp : e.extra X p)
    {z : Plane} (hz : ‖z‖ < e.m) (ht : e.tight p z) :
    e.a * |p.1| < ⟪p.2,z⟫ - ‖z‖^2 := by
  rw [tight_iff] at ht
  unfold slack at ht
  nlinarith only [e.near hX hl hr hp,e.radii,ht,
    mul_pos (sub_pos.mpr hz) (add_pos_of_pos_of_nonneg e.mpos (norm_nonneg z))]

theorem opposite {X : Set Point} (hX : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    {p q : Point} (hp : e.extra X p) (hq : e.extra X q) (hne : p ≠ q)
    {z : Plane} (hz : ‖z‖ < e.m) (ht : e.tight p z) (hu : e.tight q z) :
    det p.2 z * det q.2 z < 0 := by
  have h1 := e.radial_pos hX hl hr hp hz ht
  have h2 := e.radial_pos hX hl hr hq hz hu
  have ha : 0 ≤ e.a := by linarith [e.amin]
  have hm := (mul_le_mul_of_nonneg_right h1.le (mul_nonneg ha (abs_nonneg q.1))).trans_lt
    (mul_lt_mul_of_pos_left h2 ((mul_nonneg ha (abs_nonneg p.1)).trans_lt h1))
  have hh : ‖z‖^2 ≤ e.a^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [e.m_le,e.amin]) 2
  have hb := mul_le_mul_of_nonneg_right hh (mul_nonneg (abs_nonneg p.1) (abs_nonneg q.1))
  have hd := hX hp.1 hq.1 hne
  simp only [d2,norm_sub_sq_real] at hd
  rw [tight_iff] at ht hu
  unfold slack at ht hu
  have hv : ⟪p.2,q.2⟫ - ⟪p.2,z⟫ - ⟪q.2,z⟫ + ‖z‖^2 ≤ |p.1| * |q.1| := by
    have hj := neg_le_abs (p.1*q.1)
    rw [abs_mul] at hj
    nlinarith only [hj,hd,ht,hu,e.radii,pow_le_pow_left₀ (norm_nonneg _) hz.le 2]
  rw [lagrange]
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg ‖z‖),hm,hb]

theorem no_fifth {X : Set Point} (hX : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    {p q : Point} (hp : e.extra X p) (hq : e.extra X q) (hne : p ≠ q)
    {z : Plane} (hz : ‖z‖ < e.m) (ht : e.tight p z) (hu : e.tight q z)
    {r : Point} (hr' : r ∈ X) (hv : e.tight r z) :
    r = e.left ∨ r = e.right ∨ r = p ∨ r = q := by
  by_contra! h
  have hh : e.extra X r := ⟨hr',h.1,h.2.1⟩
  have h1 := e.opposite hX hl hr hp hq hne hz ht hu
  have h2 := e.opposite hX hl hr hh hp h.2.2.1 hz hv ht
  have h3 := e.opposite hX hl hr hh hq h.2.2.2 hz hv hu
  linarith only [mul_pos_of_neg_of_neg h2 h3,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (det r.2 z)) h1.le]

end Oler.Edge
