module

public import Oler.Support

/-! Lemma 6.1. Six axial test increments suffice by convexity. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler
open MeasureTheory Real Set Metric

def devCoeff (r s : ℝ) := 972*s*meanCoeff r s
namespace Round

variable {K : Set Space} {r s : ℝ} (k : Round K r s)

def axis (i : Fin 3) : Space := PiLp.single 2 i (1:ℝ)
def step (t L : ℝ) (i : Fin 3) := (18*L/t) • axis i
def deviation (t L : ℝ) (x : Space) := s*t * ∑ i : Fin 3, k.defect (step t L i) x

theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by
  simp [axis,PiLp.norm_single]

theorem axial (v : Space) : v 0 • axis 0 + v 1 • axis 1 + v 2 • axis 2 = v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [axis]

theorem deviation_nonneg {t : ℝ} (ht : 0 ≤ t) (L : ℝ) (x) : 0 ≤ k.deviation t L x :=
  mul_nonneg (mul_nonneg (k.pos.trans k.lt).le ht)
    (Finset.sum_nonneg fun _ _ => k.second_nonneg _ _)

theorem deviation_int (t L) : Integrable (k.deviation t L) (surfaceMeasure K) :=
  (integrable_finsetSum _ (fun _ _ => k.defect_int _)).const_mul _

theorem deviation_mean {t L : ℝ} (hl : 0 < L) (hu : L ≤ t) :
    (∫ x, k.deviation t L x ∂surfaceMeasure K) ≤ devCoeff r s * L^2/t := by
  have ht := hl.trans_le hu
  have h (i : Fin 3) : (∫ x, k.defect (step t L i) x ∂surfaceMeasure K) ≤
      meanCoeff r s * (18*L/t)^2 := by
    have he : ‖step t L i‖ = 18*L/t := by
      rw [step,norm_smul,axis_norm,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
    rw [← he]
    apply k.mean_defect
    rw [he,div_le_iff₀ ht]
    linarith
  unfold deviation
  rw [integral_const_mul,integral_finsetSum _ (fun _ _ => k.defect_int _)]
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))
    (mul_nonneg (k.pos.trans k.lt).le ht.le)).trans_eq
  rw [Fin.sum_univ_three,devCoeff]
  field_simp
  ring

namespace Support
variable {k} {x : Space} (p : k.Support x)

theorem rem_three (a b c : Space) :
    3*p.rem ((1/3:ℝ) • (a+b+c)) ≤ p.rem a + p.rem b + p.rem c := by
  let z := x-k.center
  have hh := (k.add (z+a+(z+b)) (z+c)).trans (add_le_add (k.add (z+a) (z+b)) le_rfl)
  rw [show z+a+(z+b)+(z+c) = (3:ℝ) • (z+(1/3:ℝ) • (a+b+c)) by module,
    k.scale (by norm_num)] at hh
  unfold rem
  rw [map_smul,smul_eq_mul,map_add,map_add,mul_div_assoc,add_div,add_div]
  unfold z at hh
  linarith only [hh]

theorem rem_ball (hx : x ∈ frontier K) {t L : ℝ} (ht : 0 < t) (hl : 0 < L)
    {w : Space} (hw : ‖w‖ ≤ 6*L) :
    p.rem (t⁻¹ • w) ≤ ∑ i : Fin 3, k.defect (step t L i) x := by
  let v (i : Fin 3) := (3/t*w i) • axis i
  have hh (i : Fin 3) : p.rem (v i) ≤ k.defect (step t L i) x := by
    have he : |w i/(6*L)| ≤ 1 := by
      rw [abs_div,abs_of_pos (by positivity : 0 < 6*L),div_le_iff₀ (by positivity),one_mul,
        ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le w i).trans hw
    have hb := p.rem_segment hx he (step t L i)
    rw [step,smul_smul,show w i/(6*L)*(18*L/t) = 3/t*w i by field_simp; ring] at hb
    exact hb
  have hi := p.rem_three (v 0) (v 1) (v 2)
  have he : (1/3:ℝ) • (v 0+v 1+v 2) = t⁻¹ • w := by
    calc
      _ = t⁻¹ • (w 0 • axis 0 + w 1 • axis 1 + w 2 • axis 2) := by
        unfold v
        simp only [div_eq_mul_inv]
        module
      _ = _ := by rw [axial]
  rw [he] at hi
  rw [Fin.sum_univ_three]
  linarith only [hi,hh 0,hh 1,hh 2,p.rem_nonneg (t⁻¹ • w)]

theorem cap_inside (hx : x ∈ frontier K) {t L : ℝ} (ht : 0 < t) (hl : 0 < L)
    {w : Space} (hw : ‖w‖ ≤ 6*L) (hz : k.deviation t L x ≤ -p.n w) :
    t • x + w ∈ dilate K t := by
  let y := t⁻¹ • w
  have h₁ : p.n (x-k.center)*t*p.rem y ≤ k.deviation t L x :=
    mul_le_mul (mul_le_mul_of_nonneg_right (p.height_le hx) ht.le)
      (p.rem_ball hx ht hl hw) (p.rem_nonneg _) (mul_nonneg (k.pos.trans k.lt).le ht.le)
  have h₂ : k.j (x-k.center+y) ≤ 1 := by
    have hy : t*p.n y = p.n w := by
      unfold y
      rw [map_smul,smul_eq_mul,mul_inv_cancel_left₀ ht.ne']
    have hh := div_mul_cancel₀ (p.n y) p.pos.ne'
    apply le_of_mul_le_mul_left _ (mul_pos p.pos ht)
    unfold rem at h₁
    linarith only [h₁,hz,hy,congrArg (fun a => t*a) hh]
  refine ⟨x+y,?_,?_⟩
  · simpa only [← add_assoc,add_sub_cancel] using (k.member _).mp h₂
  · change t • (x+y) = _
    rw [smul_add,show y = t⁻¹ • w from rfl,smul_inv_smul₀ ht.ne']


theorem cap_outside {t : ℝ} (ht : 0 < t) {w : Space} (hw : t • x+w ∈ dilate K t) :
    0 ≤ -p.n w := by
  obtain ⟨y,hy,he⟩ := hw
  change t • y = t • x + w at he
  have h : w = t • (y-x) := by rw [smul_sub,he,add_sub_cancel_left]
  rw [h,map_smul,smul_eq_mul,neg_nonneg]
  exact mul_nonpos_of_nonneg_of_nonpos ht.le (p.outside y hy)

end Support
end Round

theorem devCoeff_nonneg {r s : ℝ} (hr : 0 < r) (hrs : r < s) : 0 ≤ devCoeff r s := by
  have hs := hr.trans hrs
  have hc := shellCoeff_pos hr s
  unfold devCoeff meanCoeff
  positivity

/-- (6.4) and (6.5) on the entire frontier. The inward normal coordinate
of a displacement w is -n w. -/
theorem lemma61 {K : Set Space} {r s L t : ℝ} (hk : Body K) (hr : 0 < r)
    (hrs : r < s) (h : Roundness r s K) (hl : 1 ≤ L) (hu : L ≤ t) :
    ∃ e : Space → ℝ, (∀ x, 0 ≤ e x) ∧ Integrable e (surfaceMeasure K) ∧
      (∫ x, e x ∂surfaceMeasure K) ≤ devCoeff r s * L^2/t ∧
      ∀ x ∈ frontier K, ∃ n : Space →L[ℝ] ℝ, ‖n‖ = 1 ∧
        (∀ w, t • x+w ∈ dilate K t → 0 ≤ -n w) ∧
        (∀ w, ‖w‖ ≤ 6*L → e x ≤ -n w → t • x+w ∈ dilate K t) := by
  obtain ⟨c,h₁,h₂⟩ := h
  let k : Round K r s := ⟨hk,c,hr,hrs,h₁,h₂⟩
  have hl' : 0 < L := by linarith
  have ht := hl'.trans_le hu
  refine ⟨k.deviation t L,k.deviation_nonneg ht.le L,k.deviation_int _ _,
    k.deviation_mean hl' hu,?_⟩
  intro x hx
  obtain ⟨p⟩ := k.support_exists hx
  exact ⟨p.n,p.unit,fun _ => p.cap_outside ht,fun _ => p.cap_inside hx ht hl'⟩

end Oler
