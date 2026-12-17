module

public import Oler.Base

/-! Lemma 9.1, meridian part. R² = 1/2. The Cauchy estimate (9.3) can
be replaced by two applications of (u + v)² ≤ 2u² + 2v². -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
namespace Oler

structure Edge where
  a : ℝ
  m : ℝ
  amin : 1/2 ≤ a
  mpos : 0 < m
  radii : a^2 + m^2 = 1/2

def edgeOfLength (l : ℝ) (h : 1 ≤ l) (h' : l < Real.sqrt 2) : Edge where
  a := l/2
  m := Real.sqrt (1/2 - (l/2)^2)
  amin := by linarith
  mpos := by
    apply Real.sqrt_pos.2
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  radii := by
    rw [Real.sq_sqrt (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)])]
    ring

namespace Edge
variable (e : Edge)

def left : Point := (-e.a, 0)
def right : Point := (e.a, 0)
def cost (p : Point) : ℝ := p.1^2 + (‖p.2‖ - e.m)^2
def active : Set Point := {p | e.cost p < 1/2}
def rim : Set Point := {p | e.cost p = 1/2}

theorem left_rim : e.left ∈ e.rim := by simpa [rim, left, cost] using e.radii
theorem right_rim : e.right ∈ e.rim := by simpa [rim, right, cost] using e.radii

theorem m_le : e.m ≤ 1/2 := by
  nlinarith [e.radii, e.amin]

theorem near_end {p : Point} (hl : 1 ≤ d2 p e.left) (hr : 1 ≤ d2 p e.right) :
    1 ≤ (e.a - |p.1|)^2 + ‖p.2‖^2 := by
  simp only [d2, left, right, sub_zero] at hl hr
  rcases le_total 0 p.1 with h | h
  · rw [abs_of_nonneg h, sub_sq_comm]; exact hr
  · rw [abs_of_nonpos h]; linarith

/-- The axial restriction in (9.2) including a tangent constraint. -/
theorem axial {p : Point} (hp : e.cost p ≤ 1/2)
    (hn : 1 ≤ (e.a - |p.1|)^2 + ‖p.2‖^2) : |p.1| ≤ e.m := by
  have ha := e.amin
  have hm := e.mpos
  have hs := e.radii
  unfold cost at hp
  have hi : e.a * |p.1| ≤ e.m * (‖p.2‖ - e.m) := by
    nlinarith only [hs, hp, hn, sq_abs p.1]
  have hk := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ e.a by linarith) (abs_nonneg p.1)) hi 2
  rw [mul_pow, mul_pow, sq_abs] at hk
  have hj := mul_le_mul_of_nonneg_left hp (sq_nonneg e.m)
  have ht : p.1 ^ 2 ≤ e.m ^ 2 := by
    nlinarith only [hk, hj, congrArg (fun t : ℝ => t * p.1^2) hs]
  nlinarith [sq_abs p.1, abs_nonneg p.1]

theorem transverse_pos {p : Point} (hp : e.cost p ≤ 1/2)
    (hn : 1 ≤ (e.a - |p.1|)^2 + ‖p.2‖^2) : 0 < ‖p.2‖ := by
  have hx := e.axial hp hn
  have ha := e.amin
  have hm := e.m_le
  nlinarith [e.radii, sq_nonneg e.m, norm_nonneg p.2,
    mul_nonneg (abs_nonneg p.1) (show 0 ≤ 2*e.a - |p.1| by linarith)]

/-- Inequality (9.3). The endpoint constraints also qualify as q. -/
theorem meridian {p q : Point} (hp : e.cost p ≤ 1/2)
    (hn : 1 ≤ (e.a - |p.1|)^2 + ‖p.2‖^2) (hq : e.cost q ≤ 1/2) :
    (p.1 - q.1)^2 + ‖q.2‖^2 ≤ 1 + ‖p.2‖^2 := by
  have hx := e.axial hp hn
  have hm := e.m_le
  have ha := e.amin
  have hsq : p.1^2 ≤ e.m^2 := by nlinarith [sq_abs p.1, abs_nonneg p.1]
  have h1 : 2*(p.1^2 + e.m^2) ≤ ‖p.2‖^2 := by
    nlinarith [e.radii, sq_abs p.1, e.mpos,
      mul_nonneg (abs_nonneg p.1) (show 0 ≤ e.a - |p.1| by linarith)]
  unfold cost at hq
  nlinarith only [hq, h1, sq_nonneg (p.1 + q.1), sq_nonneg (‖q.2‖ - 2*e.m)]

theorem push_distance {p q : Point} (hp : e.cost p ≤ 1/2)
    (hn : 1 ≤ (e.a - |p.1|)^2 + ‖p.2‖^2) (hq : e.cost q ≤ 1/2)
    (hd : 1 ≤ d2 p q) {k : ℝ} (hk : 1 ≤ k) :
    1 ≤ d2 (p.1, k • p.2) q := by
  have hb := e.meridian hp hn hq
  simp only [d2, norm_sub_sq_real] at hd ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ k by linarith), real_inner_smul_left]
  have hi : ⟪p.2, q.2⟫ ≤ ‖p.2‖^2 := by linarith only [hd,hb]
  nlinarith only [hd, mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hi),
    sq_nonneg ((k - 1) * ‖p.2‖)]

theorem push_to_rim {X : Set Point} (hl : e.left ∈ X) (hr : e.right ∈ X)
    (hX : ∀ q ∈ X, e.cost q ≤ 1/2) {p : Point} (hp : p ∈ e.active) (h : CanAdd X p) :
    ∃ w ∈ e.rim, CanAdd X w := by
  have hn := e.near_end (h _ hl) (h _ hr)
  change e.cost p < 1/2 at hp
  have hy := e.transverse_pos hp.le hn
  unfold cost at hp
  let t := Real.sqrt (1/2 - p.1^2)
  have ht : t^2 = 1/2 - p.1^2 := Real.sq_sqrt (by linarith [sq_nonneg (‖p.2‖ - e.m)])
  have hu : ‖p.2‖ ≤ e.m + t := by
    have hv : ‖p.2‖ - e.m ≤ t := Real.le_sqrt_of_sq_le (by linarith)
    linarith
  let k := (e.m + t) / ‖p.2‖
  have hk : 1 ≤ k := (one_le_div hy).2 hu
  refine ⟨(p.1, k • p.2), ?_, fun q hq => e.push_distance (p := p) hp.le hn (hX q hq) (h q hq) hk⟩
  change p.1^2 + (‖k • p.2‖ - e.m)^2 = 1/2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ k by linarith),
    show k * ‖p.2‖ = e.m + t from div_mul_cancel₀ _ hy.ne']
  linarith

end Edge
end Oler
