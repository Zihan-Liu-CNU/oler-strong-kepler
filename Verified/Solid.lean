module

public import Verified.Rescale

/-! Identification of the two conventions for solid angle on convex cells. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Kepler.Geom Edge
open scoped Pointwise

variable {K : Set Space} {p : Space} {r : ℝ}

theorem reach (hc : Convex ℝ K) (hp : p ∈ K) (hr : 0 < r)
    (hd : radialNorm r p (K ∩ ball p r))
    {y : Space} (hy : y ∈ K) {t : ℝ} (ht : 0 ≤ t) (hn : t * ‖y-p‖ < r) :
    p + t • (y-p) ∈ K ∩ ball p r := by
  rcases ht.eq_or_lt with he|ht
  · simpa [← he] using (show p ∈ K ∩ ball p r from ⟨hp,mem_ball_self hr⟩)
  let c := r / (r + ‖y-p‖)
  have h0 : 0 < c := by unfold c; positivity
  have h1 : c ≤ 1 := (div_le_one (by positivity : 0 < r + ‖y-p‖)).mpr
    (le_add_of_nonneg_right (norm_nonneg _))
  have ha : p + c • (y-p) ∈ K ∩ ball p r := by
    refine ⟨hc.add_smul_sub_mem hp hy ⟨h0.le,h1⟩,?_⟩
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos h0]
    unfold c
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < r + ‖y-p‖)]
    nlinarith
  have h := hd.2 (c • (y-p)) ha (t/c) (by positivity) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos h0,← mul_assoc,div_mul_cancel₀ _ h0.ne']
    exact hn)
  rwa [smul_smul,div_mul_cancel₀ _ h0.ne'] at h

theorem truncated (hc : Convex ℝ K) (hp : p ∈ K) (hr : 0 < r)
    (hd : radialNorm r p (K ∩ ball p r)) :
    K ∩ ball p r = (fun z => p + z) '' (r • (conePart K p ∩ ball 0 1)) := by
  ext x
  constructor
  · intro hx
    have ht : ‖r⁻¹ • (x-p)‖ < 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r⁻¹),
        inv_mul_lt_iff₀ hr,mul_one,← dist_eq_norm]
      exact mem_ball.mp hx.2
    refine ⟨x-p,⟨r⁻¹ • (x-p),⟨⟨ht.le,x,hx.1,r⁻¹,by positivity,rfl⟩,?_⟩,
      smul_inv_smul₀ hr.ne' _⟩,by simp⟩
    rwa [mem_ball,dist_zero_right]
  · rintro ⟨_,⟨z,⟨⟨_,y,hy,t,ht,rfl⟩,hz⟩,rfl⟩,rfl⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hz
    change p + r • t • (y-p) ∈ K ∩ ball p r
    rw [smul_smul]
    apply reach hc hp hr hd hy (mul_nonneg hr.le ht)
    rw [mul_assoc]
    exact mul_lt_of_lt_one_right hr hz

theorem inner_ball (K : Set Space) (p : Space) :
    volume.real (conePart K p ∩ ball 0 1) = volume.real (conePart K p) := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  have h : ∀ᵐ z ∂(volume : Measure Space), z ∉ sphere 0 1 :=
    ae_iff.mpr (by simp only [not_not, ofPred_mem_eq]; exact volume.addHaar_sphere (0:Space) 1)
  filter_upwards [h] with z hz
  exact ⟨fun hx => hx.1,fun hx => ⟨hx,mem_ball.mpr (by
    rw [dist_zero_right]; exact lt_of_le_of_ne hx.1 (fun he => hz (by simpa [mem_sphere] using he)))⟩⟩

theorem solid_eq (hc : Convex ℝ K) (hp : p ∈ K) (hm : MeasurableSet K)
    (hd : EventuallyRadial p K) : sol p K = Edge.solid K p := by
  obtain ⟨r,hr,h⟩ := hd
  rw [sol_spec hr (hm.inter measurableSet_ball) h,truncated hc hp hr h,volume_real_add_left,
    volume_real_smul,inner_ball,abs_of_pos hr,Edge.solid]
  field_simp


theorem cone_twice (K : Set Space) (p : Space) :
    conePart (twice '' K) (twice p) = conePart K p := by
  ext z
  constructor
  · rintro ⟨hn,_,⟨y,hy,rfl⟩,t,ht,rfl⟩
    exact ⟨hn,y,hy,t*2,by positivity,by rw [twice,twice,← smul_sub,smul_smul]⟩
  · rintro ⟨hn,y,hy,t,ht,rfl⟩
    refine ⟨hn,twice y,⟨y,hy,rfl⟩,t/2,by positivity,?_⟩
    rw [twice,twice,← smul_sub,smul_smul,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

open Kepler.Text

theorem sol_cell {V : Set Space} (hv : Kepler.Packing V) (hs : saturated V)
    (hm : twice '' K ∈ mcellSet V) (hc : Convex ℝ K) (hp : p ∈ K) (hu : twice p ∈ V) :
    sol (twice p) (twice '' K) = Edge.solid K p := by
  obtain ⟨k,l,he,hb⟩ := hm
  have h₁ : EventuallyRadial (twice p) (twice '' K) := he.symm ▸ URRPHBZ2 V l k _ hs hv hb hu
  have h₂ : MeasurableSet (twice '' K) := he.symm ▸ URRPHBZ1 V l k hs hv hb
  rw [solid_eq (show Convex ℝ (twice '' K) from hc.smul (2:ℝ)) (mem_image_of_mem twice hp)
    h₂ h₁,Edge.solid,cone_twice]
  rfl

theorem volume_double (K : Set Space) : volume.real (twice '' K) = 8 * volume.real K := by
  change volume.real ((2:ℝ) • K) = _
  rw [volume_real_smul]
  norm_num

end Oler.KeplerLink
