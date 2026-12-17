module

public import Oler.Sections

/-! Lower bound (5.2) on actual exposed volume. In a normal slice
the omitted region contains either a disk or a concentric annulus.
The transition planes are atoms of neither one-dimensional integral. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler.Slicing
open MeasureTheory Real Metric Edge Set Local Finset

def crescent (p : Point) := ball (loc (mirror p)) (1-R) \ closedBall (loc p) R

theorem crescent_meas (p : Point) : MeasurableSet (crescent p) :=
  measurableSet_ball.diff measurableSet_closedBall

theorem crescent_finite (p : Point) : volume (crescent p) ≠ ⊤ :=
  ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)

theorem annulus (p : Point) (x : ℝ) :
    π*((1-R)^2 - (x+p.1)^2) - π*max (R^2 - (x-p.1)^2) 0 ≤ area (crescent p) x := by
  let A := ball p.2 (√((1-R)^2-(x+p.1)^2))
  let B := closedBall p.2 (√(R^2-(x-p.1)^2))
  have hs : slice (ball (loc (mirror p)) (1-R)) x = A := by
    simpa only [mirror,sub_neg_eq_add,A] using section_ball (mirror p)
      (show 0 < 1-R by unfold R; linarith [rho_bounds.2]) x
  have hf : volume A ≠ ⊤ := measure_ball_lt_top.ne
  have h : A \ B ⊆ slice (crescent p) x := by
    rintro y ⟨hy,hn⟩
    exact ⟨show y ∈ slice (ball (loc (mirror p)) (1-R)) x from hs.symm ▸ hy,
      fun hh => hn (section_closed p R x hh)⟩
  have he := measureReal_inter_add_sdiff (μ := volume) (s := A)
    (show MeasurableSet B from measurableSet_closedBall) hf
  have ht := measureReal_mono (μ := volume) (Set.inter_subset_right (s := A) (t := B))
    measure_closedBall_lt_top.ne
  have hl : π*((1-R)^2 - (x+p.1)^2) ≤ volume.real A := by
    unfold A
    rw [disk]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) pi_pos.le
  have hb : volume.real B = _ := closed_disk p.2 (R^2-(x-p.1)^2)
  refine le_trans ?_ (measureReal_mono h (ne_top_of_le_ne_top hf (measure_mono ?_)))
  · linarith only [he,ht,hl,hb]
  · rw [← hs]
    exact fun _ hy => hy.1

def first (z x : ℝ) := π*((1-R)^2 - (x+z)^2)
def second (z x : ℝ) := π*((1-R)^2 - R^2 - 4*z*x)
def dividing (z : ℝ) := ((1-R)^2 - R^2)/(4*z)

theorem range {z : ℝ} (hl : 23205/100000 ≤ z) (hu : z ≤ 355/1000) :
    -z-(1-R) ≤ z-R ∧ z-R ≤ dividing z ∧ dividing z ≤ z := by
  have h₁ : 0 < 4*z := by linarith
  have hr : 707/1000 < R ∧ R < 708/1000 := by
    unfold R; constructor <;> linarith [rho_bounds.1,rho_bounds.2]
  unfold dividing
  rw [le_div_iff₀ h₁,div_le_iff₀ h₁]
  refine ⟨by linarith,?_,?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ 1-2*z by linarith) (show 0 ≤ 1+2*z-2*R by linarith)]
  · nlinarith

theorem lower_first (p : Point) {x : ℝ} (hx : x ≤ p.1-R) :
    first p.1 x ≤ area (crescent p) x := by
  have he : R^2-(x-p.1)^2 ≤ 0 := by
    have hr : 0 < R := by unfold R; linarith [rho_bounds.1]
    nlinarith
  simpa only [first,max_eq_right he,mul_zero,sub_zero] using annulus p x

theorem lower_second (p : Point) {x : ℝ} (hl : p.1-R ≤ x) (hu : x ≤ p.1) :
    second p.1 x ≤ area (crescent p) x := by
  have he : 0 ≤ R^2-(x-p.1)^2 := by nlinarith
  have h := annulus p x
  rw [max_eq_left he] at h
  unfold second
  linarith only [h]

theorem first_integral (z a b : ℝ) :
    (∫ x in a..b, first z x) = π*((b-a)*(1-R)^2-((b+z)^3-(a+z)^3)/3) := by
  unfold first
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => (x+z)^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_comp_add_right
      (fun x : ℝ => x^2) z,integral_pow,smul_eq_mul]
  norm_num

theorem second_integral (z a b : ℝ) :
    (∫ x in a..b, second z x) = π*((b-a)*((1-R)^2-R^2) - 4*z*((b^2-a^2)/2)) := by
  unfold second
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => 4*z*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id,smul_eq_mul]

theorem integral_formula {z : ℝ} (hz : 0 < z) :
    rho*((∫ x in (-z-(1-R))..(z-R), first z x) +
        ∫ x in (z-R)..(dividing z), second z x) = lens z := by
  rw [first_integral,second_integral,dividing,lens]
  field_simp
  ring

theorem interval_lower {f : ℝ → ℝ} {a b : ℝ} (p : Point)
    (hf : Continuous f) (hab : a ≤ b) (hle : ∀ x ∈ Ioc a b, f x ≤ area (crescent p) x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, area (crescent p) x := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  exact setIntegral_mono_on (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (integrate (crescent_meas p) (crescent_finite p)).1.integrableOn measurableSet_Ioc hle

theorem crescent_volume (p : Point) (hl : 23205/100000 ≤ p.1) (hu : p.1 ≤ 355/1000) :
    lens p.1 ≤ rho * volume.real (crescent p) := by
  obtain ⟨ha,hb,hc⟩ := range hl hu
  obtain ⟨hi,he⟩ := integrate (crescent_meas p) (crescent_finite p)
  have h₁ := interval_lower (f := first p.1) p (by unfold first; fun_prop) ha
    (fun _ hx => lower_first p hx.2)
  have h₂ := interval_lower (f := second p.1) p (by unfold second; fun_prop) hb
    (fun _ hx => lower_second p hx.1.le (hx.2.trans hc))
  have h := add_le_add h₁ h₂
  rw [intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
    intervalIntegral.integral_of_le (ha.trans hb)] at h
  rw [← integral_formula (show 0 < p.1 by linarith),← he]
  exact mul_le_mul_of_nonneg_left (h.trans (setIntegral_le_integral hi
    (Filter.Eventually.of_forall fun _ => measureReal_nonneg))) (by linarith [rho_bounds.1])

theorem clearance (a : HalfPacking) {p} (hp : p ∈ a.S) {u} (hu : u ∈ a.Y)
    (hne : u ≠ loc p) : 1 ≤ dist (loc (mirror p)) u := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
  have hm : q ∈ doubled ↑(a.S ∪ a.G : Finset Point) := by
    rcases mem_union.mp hq with h|h
    · exact Or.inl h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    exact Or.inr ⟨r,⟨mem_union_right _ hr,a.far _ hr⟩,rfl⟩
  rw [dist_eq_norm,loc_dist]
  apply le_sqrt_of_sq_le
  rw [one_pow]
  exact omitted_clearance a.sep a.heights (mem_union_left _ hp) (a.low _ hp).2 q
    ⟨hm,fun h => hne (congrArg loc h)⟩

theorem free (a : HalfPacking) {p} (hp : p ∈ a.S) :
    crescent p ⊆ omittedBall p \ covered a.Y := by
  rintro x ⟨hx,hout⟩
  have hx' := mem_ball.mp hx
  constructor
  · exact mem_ball.mpr (hx'.trans (by unfold R; linarith [rho_bounds.1]))
  · intro h
    obtain ⟨u,hu,hux⟩ := Set.mem_iUnion₂.mp h
    by_cases he : u = loc p
    · exact hout (he ▸ hux)
    have h₁ := clearance a hp hu he
    have h₂ := dist_triangle (loc (mirror p)) x u
    rw [dist_comm _ x] at h₂
    linarith only [h₁,h₂,hx',mem_closedBall.mp hux]

end Oler.Slicing

namespace Oler.ReflectedMesh
open Slicing MeasureTheory Metric Local

/-- The lower branch (5.2) with the true volume, for every shallow site.
The mesh laws and the window hypotheses are not used in this estimate. -/
theorem lens_bound (w : ReflectedMesh) {p} (hp : p ∈ w.S)
    (hl : 23205/100000 ≤ p.1) (hu : p.1 ≤ 355/1000) : lens p.1 ≤ w.E p := by
  have hb : volume (omittedBall p) ≠ ⊤ := measure_ball_lt_top.ne
  exact (crescent_volume p hl hu).trans ((mul_le_mul_of_nonneg_left
    (measureReal_mono (free w.toHalfPacking hp) (ne_top_of_le_ne_top hb
      (measure_mono Set.sdiff_subset))) (by linarith [rho_bounds.1] : 0 ≤ rho)).trans
        (le_add_of_nonneg_right (mul_nonneg (by linarith [tau_lower]) measureReal_nonneg)))

end Oler.ReflectedMesh
