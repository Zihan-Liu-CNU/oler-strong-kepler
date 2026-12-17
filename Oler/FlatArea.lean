module

public import Oler.Slab

/-! Sharp leading term for good patches in Lemma 6.2. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler
open MeasureTheory Real Set Metric

theorem disk_pair {U : Set Space} {v : Plane} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    {f : Plane → Space} {g : Space → Plane} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g)
    (hi : ball v r ⊆ g '' U) (ho : U ⊆ f '' closedBall v R) :
    π*r^2 ≤ π/4 * (μH[2] : Measure Space).real U ∧
    π/4 * (μH[2] : Measure Space).real U ≤ π*R^2 := by
  have hu := hf.hausdorffMeasure_image_le (d := 2) (by norm_num) (closedBall v R)
  rw [ENNReal.rpow_two,ENNReal.coe_one,one_pow,one_mul] at hu
  have hn : (μH[2] : Measure Plane) (closedBall v R) ≠ ⊤ := by
    rw [plane_equal,smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  have ht := (measure_mono ho).trans hu
  constructor
  · let G := fun w => g w - v
    have hG : LipschitzWith 1 G := by
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro w z
      rw [show G w = g w - v from rfl,show G z = g z - v from rfl,dist_sub_right]
      exact lipschitzWith_iff_dist_le_mul.mp hg w z
    apply Transverse.project_area hG hr _ (ne_top_of_le_ne_top hn ht)
    intro w hw
    have hh : w + v ∈ ball v r := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_right,← dist_zero_right]
      exact hw
    obtain ⟨z,hz,he⟩ := hi hh
    exact ⟨z,hz,by simp [G,he]⟩
  · have hh : (μH[2] : Measure Space).real U ≤
        (μH[2] : Measure Plane).real (closedBall v R) := ENNReal.toReal_mono hn ht
    rw [plane_disk _ hR] at hh
    linarith only [mul_le_mul_of_nonneg_left hh pi_pos.le]

namespace SupportSlab
variable {K : Set Space} {x y : Space} {a e b : ℝ} (d : SupportSlab K x a e)

include d in
theorem sandwich (hy : dist y x ≤ a) {z : Space} (hf : z ∈ frontier K)
    (hz : dist y z ≤ b) (hb : b ≤ a/2) :
    π * (a-b-2*e)^2 ≤ (surfaceMeasure K).real (closedBall y a) ∧
    (surfaceMeasure K).real (closedBall y a) ≤ π * (a+2*e)^2 := by
  have ha := d.pos
  have he := d.lo
  obtain ⟨p⟩ := nearest_exists d.body
  have hl : LipschitzWith 1 (p.f ∘ d.g.lift) := by
    simpa only [one_mul] using p.lip.comp d.g.lift_lip
  have hg : LipschitzWith 1 d.g.P := Transverse.lip d.g.T x
  rw [surfaceMeasure,measureReal_ennreal_smul_apply,
    measureReal_restrict_apply measurableSet_closedBall,ENNReal.toReal_ofReal (by positivity)]
  exact disk_pair (by linarith [d.hi]) (by positivity) hl hg (d.cover_lower hy hf hz hb)
    (d.cover_upper hy p)
end SupportSlab

namespace Round
variable {K : Set Space} {r s t L B : ℝ} (k : Round K r s)

theorem slab {x} (hx : x ∈ frontier K) (hl : 1 ≤ L) (ht : 0 < t)
    (he : k.deviation t L x ≤ 1/10) : Nonempty (SupportSlab K x (L/t) (k.deviation t L x/t)) := by
  obtain ⟨p⟩ := k.support_exists hx
  obtain ⟨u,hu,hu'⟩ := normal_vector (-p.n) (by rw [norm_neg,p.unit])
  have hl' : 0 < L := by linarith
  refine ⟨k.body,u,hu,div_pos hl' ht,div_nonneg (k.deviation_nonneg ht.le L x) ht.le,
    ?_,?_,?_⟩
  · field_simp
    linarith
  · intro y hy
    rw [hu',show (-p.n) (y-x) = -p.n (y-x) from rfl,neg_nonneg]
    exact p.outside y hy
  · intro y hy hh
    rw [hu',show (-p.n) (y-x) = -p.n (y-x) from rfl,div_le_iff₀ ht] at hh
    have hw : ‖t • (y-x)‖ ≤ 6*L := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,← dist_eq_norm]
      field_simp at hy
      linarith
    have hz : k.deviation t L x ≤ -p.n (t • (y-x)) := by rw [map_smul,smul_eq_mul]; linarith
    obtain ⟨z,hz',he'⟩ := p.cap_inside hx ht hl' hw hz
    change t • z = t • x + t • (y-x) at he'
    rw [smul_sub,add_sub_cancel] at he'
    exact (smul_right_injective _ ht.ne' he') ▸ hz'

theorem flat_estimate {x y z : Space} (hx : x ∈ frontier K) (hl : 1 ≤ L) (ht : 0 < t)
    (he : k.deviation t L x ≤ 1/10) (hy : y ∈ nearby t L x)
    (hb : B ≤ L) (hz : z ∈ frontier K) (hd : dist y (t • z) ≤ B/2) :
    |patchArea (surfaceMeasure K) t L y - area₀ t L| ≤
      (B+5)*area₀ t L*rate L (k.deviation t L x) := by
  obtain ⟨d⟩ := k.slab hx hl ht he
  have h₁ : x ∈ patch t L y := hy
  have h₂ : z ∈ patch t (B/2) y := hd
  rw [patch_ball ht,mem_closedBall,dist_comm] at h₁ h₂
  have h₃ : B/2/t ≤ L/t/2 := by field_simp; linarith
  obtain ⟨hlo,hhi⟩ := d.sandwich h₁ hz h₂ h₃
  rw [patchArea,patch_ball ht]
  have h₀ : 0 ≤ B := by linarith [dist_nonneg (x := y) (y := t • z)]
  have hp := k.deviation_nonneg ht.le L x
  have hl' : 0 < L := by linarith
  let e := k.deviation t L x
  have hd' : 0 ≤ e := hp
  have h₄ : 4*L*e+4*e^2 ≤ 5*L^2*e := by
    change e ≤ 1/10 at he
    nlinarith [mul_nonneg hd' (show 0 ≤ L^2-L by nlinarith),mul_nonneg hd' (sub_nonneg.mpr he)]
  have h₅ : (B+5)*L^2*(1/L+e) = (B+5)*L+(B+5)*L^2*e := by field_simp
  have h₆ : B*L + 5*L^2*e ≤ (B+5)*L^2*(1/L+e) := by
    rw [h₅]
    linarith [show 0 ≤ B*L^2*e by positivity]
  have hh : (B+5)*area₀ t L*rate L e = π/t^2*((B+5)*L^2*(1/L+e)) := by
    unfold area₀ rate
    ring
  change |_-_| ≤ (B+5)*area₀ t L*rate L e
  rw [hh,abs_le]
  have hu := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ π/t^2)
  have h₇ : 4*L*e ≤ 5*L^2*e := by linarith [sq_nonneg e]
  constructor
  · have hh' : π/t^2 * (B*L+5*L^2*e) + π*(L/t-B/2/t-2*(e/t))^2 ≥ area₀ t L := by
      unfold area₀
      field_simp
      nlinarith only [h₇,sq_nonneg (B+4*e)]
    change π*(L/t-B/2/t-2*(e/t))^2 ≤ _ at hlo
    linarith only [hu,hh',hlo]
  · have hh' : π*(L/t+2*(e/t))^2 ≤ area₀ t L + π/t^2 * (B*L+5*L^2*e) := by
      unfold area₀
      field_simp
      linarith only [h₄,mul_nonneg h₀ hl'.le]
    change _ ≤ π*(L/t+2*(e/t))^2 at hhi
    linarith only [hu,hh',hhi]

end Round
end Oler
