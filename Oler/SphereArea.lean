module

public import Oler.CloseShadow

/-! Finite Hausdorff measure of the actual unit sphere via finitely many Lipschitz charts. No surface area normalization theorem is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric Edge Slicing

open Isodiametric Local

def tangent (p : ℝ × ℝ) := loc (1, xy p)
def square := closedBall (0:ℝ × ℝ) 2

theorem tangent_lip : LipschitzWith 2 tangent := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  rintro ⟨x,y⟩ ⟨x',y'⟩
  have h₁ : dist x x' ≤ dist (x,y) (x',y') := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h₂ : dist y y' ≤ dist (x,y) (x',y') := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hx := pow_le_pow_left₀ dist_nonneg h₁ 2
  have hy := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [Real.dist_eq,sq_abs] at hx hy
  rw [← sq_le_sq₀ dist_nonneg (by positivity),tangent,tangent,dist_eq_norm,loc_sq,d2]
  simp only [sub_self,ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add,
    ← dist_eq_norm,pair_sq,NNReal.coe_ofNat]
  nlinarith [sq_nonneg (dist (x,y) (x',y'))]

theorem tangent_large (p) : 1 ≤ ‖tangent p - 0‖ := by
  rw [sub_zero,tangent,← sq_le_sq₀ zero_le_one (norm_nonneg _),loc_norm]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem north_finite : μH[2] ((radial 0 ∘ tangent) '' square) ≠ ⊤ := by
  have hl := radial_lip (h := 0) (S := tangent '' square) (by norm_num : (0:ℝ) < 1)
    (by rintro _ ⟨p,_,rfl⟩; exact tangent_large p)
  have hi := hl.comp (tangent_lip.lipschitzOnWith (s := square)) (mapsTo_image _ _)
  have he := hi.hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [ENNReal.rpow_two,hausdorffMeasure_prod_real] at he
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    measure_closedBall_lt_top.ne) he

theorem north_chart : unit ∩ ball pole (1/2) ⊆ (radial 0 ∘ tangent) '' square := by
  intro z hz
  obtain ⟨⟨x,y⟩,rfl⟩ := Euclid.splitSpace.symm.surjective z
  have hn : ‖loc (x,y)‖ = 1 := by simpa [unit,mem_sphere,loc] using hz.1
  have hh : ‖loc (x,y)-pole‖ < 1/2 := by simpa [mem_ball,dist_eq_norm,loc] using hz.2
  have ht := loc_norm x y
  rw [hn] at ht
  have hx : 1/2 < x := by
    have h := real_inner_le_norm (pole-loc (x,y)) pole
    rw [inner_sub_left,axis_coord,real_inner_self_eq_norm_sq,pole_norm,norm_sub_rev] at h
    linarith
  have hp : 0 < x := by linarith
  let q : ℝ × ℝ := (y 0 / x,y 1 / x)
  have hq : xy q = x⁻¹ • y := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [xy,q,div_eq_mul_inv,mul_comm]
  have he : x • tangent q = loc (x,y) := by
    rw [tangent,hq]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [loc,Euclid.splitSpace,hp.ne']
  refine ⟨q,?_,?_⟩
  · have hy : ‖y‖ ≤ 1 := by nlinarith [sq_nonneg x]
    have h (i : Fin 2) : |y i / x| ≤ 2 := by
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
      have h₀ : ‖y i‖ ≤ ‖y‖ := PiLp.norm_apply_le y i
      rw [Real.norm_eq_abs] at h₀
      linarith
    rw [square,mem_closedBall,Prod.dist_eq]
    exact max_le (by simpa [q,Real.dist_eq,abs_div] using h 0) (by simpa [q,Real.dist_eq,abs_div] using h 1)
  · change direction (tangent q - 0) = loc (x,y)
    rw [sub_zero,← direction_smul (tangent q) hp,he,direction,hn,inv_one,one_smul]

theorem chart_bound {x : Space} (hx : x ∈ unit) : μH[2] (unit ∩ ball x (1/2)) ≠ ⊤ := by
  have h : ‖x‖ = 1 := by simpa [unit,mem_sphere] using hx
  let T := (ℝ ∙ (pole-x))ᗮ.reflection
  have ht : T pole = x := Submodule.reflection_sub (pole_norm.trans h.symm)
  have hs : unit ∩ ball x (1/2) ⊆ T '' (unit ∩ ball pole (1/2)) := by
    intro y hy
    obtain ⟨z,rfl⟩ := T.surjective y
    refine ⟨z,⟨?_,?_⟩,rfl⟩
    · simpa [unit,mem_sphere] using hy.1
    · rw [mem_ball,← T.dist_map,ht]; exact hy.2
  apply ne_top_of_le_ne_top _ (measure_mono hs)
  rw [T.isometry.hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ) ≤ 2))]
  exact ne_top_of_le_ne_top north_finite (measure_mono north_chart)

theorem unit_finite : μH[2] unit ≠ ⊤ := by
  have hc : IsCompact unit := isCompact_sphere _ _
  obtain ⟨A,ha,hf,hs⟩ := hc.finite_cover_balls (by norm_num : (0:ℝ) < 1/2)
  have hu : unit ⊆ ⋃ a ∈ A, unit ∩ ball a (1/2) := by
    simp only [← Set.inter_iUnion,subset_inter_iff,subset_refl,true_and]
    exact hs
  exact ne_top_of_le_ne_top (measure_biUnion_lt_top hf
    (fun _ hx => lt_top_iff_ne_top.mpr (chart_bound (ha hx)))).ne (measure_mono hu)

def onSphere (c : Space) (r : ℝ) (x : Space) := r • x + c

theorem sphere_lip (c : Space) {r : ℝ} (hr : 0 ≤ r) :
    LipschitzWith ⟨r,hr⟩ (onSphere c r) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [onSphere,onSphere,dist_eq_norm,add_sub_add_right_eq_sub,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hr,dist_eq_norm]
  exact le_rfl

theorem sphere_hausdorff (c : Space) {r : ℝ} (hr : 0 < r) :
    μH[2] (sphere c r) ≤ ENNReal.ofReal r ^ (2:ℕ) * μH[2] unit := by
  have hs : sphere c r ⊆ onSphere c r '' unit := by
    intro x hx
    have he : ‖x-c‖ = r := by rwa [mem_sphere,dist_eq_norm] at hx
    refine ⟨direction (x-c),unit_mem (norm_pos_iff.mp (he.trans_gt hr)),?_⟩
    rw [onSphere,← he,radial_id,sub_add_cancel]
  have hl := (sphere_lip c hr.le).hausdorffMeasure_image_le (d := 2) (by norm_num) unit
  rw [ENNReal.rpow_two] at hl
  rw [ENNReal.ofReal,Real.toNNReal_of_nonneg hr.le]
  exact (measure_mono hs).trans hl

theorem sphere_finite (c : Space) {r : ℝ} (hr : 0 < r) : μH[2] (sphere c r) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    unit_finite) (sphere_hausdorff c hr)

theorem covered_frontier (Y : Finset Space) : frontier (covered Y) ⊆ ⋃ c ∈ Y, sphere c R := by
  intro x hx
  have hc : x ∈ covered Y := (covered_compact Y).isClosed.frontier_subset hx
  obtain ⟨c,hy,hd⟩ := Set.mem_iUnion₂.mp hc
  apply Set.mem_iUnion₂.mpr
  refine ⟨c,hy,mem_sphere.mpr (le_antisymm (mem_closedBall.mp hd) (le_of_not_gt ?_))⟩
  intro h
  have hs : ball c R ⊆ covered Y := fun _ ht =>
    Set.mem_iUnion₂.mpr ⟨c,hy,ball_subset_closedBall ht⟩
  exact hx.2 (interior_maximal hs isOpen_ball (mem_ball.mpr h))

theorem covered_finite (Y : Finset Space) : IsFiniteMeasure (surface Y) := by
  have h := (measure_biUnion_lt_top (μ := μH[2]) (f := fun c : Space => sphere c R)
    Y.finite_toSet (fun x _ => lt_top_iff_ne_top.mpr (sphere_finite x scales.2.2.2))).ne
  have hf := ne_top_of_le_ne_top h (measure_mono (covered_frontier Y))
  refine ⟨lt_top_iff_ne_top.mpr ?_⟩
  rw [surface,surfaceMeasure,smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
    univ_inter]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf

end Oler.Rays
