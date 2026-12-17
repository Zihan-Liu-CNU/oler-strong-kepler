module

public import Oler.Nearest
public import Oler.Averaging

/-! Uniform area lower bound by projecting a boundary piece onto
a transverse disk. No boundary regularity is used. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler
open MeasureTheory Real Set Metric Edge

theorem cross_frontier {K A : Set Space} (hc : IsClosed K) (ha : IsPreconnected A)
    {x y : Space} (hx : x ∈ A) (hy : y ∈ A) (hi : x ∈ K) (ho : y ∉ interior K) :
    ∃ z ∈ A, z ∈ frontier K := by
  by_contra! h
  have h₁ : ∀ z ∈ A, z ∈ K → z ∈ interior K := by
    intro z hz hk
    by_contra hh
    exact h z hz ⟨subset_closure hk,hh⟩
  have h₂ : A ⊆ interior K ∪ Kᶜ := by
    intro z hz
    by_cases h' : z ∈ K
    · exact Or.inl (h₁ z hz h')
    · exact Or.inr h'
  obtain ⟨z,_,hz,hz'⟩ := ha _ _ isOpen_interior hc.isOpen_compl h₂
    ⟨x,hx,h₁ _ hx hi⟩ ⟨y,hy,fun h' => ho (h₁ y hy h')⟩
  exact hz' (interior_subset hz)

namespace Transverse

variable {K : Set Space} {c x : Space} {r s a : ℝ}

theorem cone (hk : Body K) (hi : closedBall c r ⊆ K) (hx : x ∈ frontier K)
    (ha : 0 < a) (hu : a ≤ 1) {w : Space} (hw : ‖w‖ ≤ a*r) :
    x+w+a • (c-x) ∈ K := by
  have h : c + a⁻¹ • w ∈ K := by
    apply hi
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),inv_mul_le_iff₀ ha]
    exact hw
  have hh := hk.2.1 (hk.1.isClosed.frontier_subset hx) h
    (sub_nonneg.mpr hu) ha.le (by ring)
  rw [smul_add,smul_inv_smul₀ ha.ne'] at hh
  convert hh using 1
  module

theorem line (hk : Body K) (hi : closedBall c r ⊆ K) (hx : x ∈ frontier K)
    (ha : 0 < a) (hu : a ≤ 1) {w : Space} (hw : ‖w‖ ≤ a*r) :
    ∃ b ∈ Icc (-a) a, x+w+b • (c-x) ∈ frontier K := by
  let f (b : ℝ) := x+w+b • (c-x)
  have ho : f (-a) ∉ interior K := by
    intro h
    have h' := cone hk hi hx ha hu (w := -w) (by rwa [norm_neg])
    have hm := hk.2.1.combo_interior_self_mem_interior h h'
      (show (0:ℝ) < 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    have he : (1/2:ℝ) • f (-a) + (1/2:ℝ) • (x + -w + a • (c-x)) = x := by
      unfold f
      module
    exact hx.2 (he ▸ hm)
  have hc : IsPreconnected (f '' Icc (-a) a) :=
    isPreconnected_Icc.image f (by unfold f; fun_prop)
  have hh : -a ≤ a := by linarith
  obtain ⟨_,⟨b,hb,rfl⟩,hz⟩ := cross_frontier hk.1.isClosed hc
    (mem_image_of_mem f (right_mem_Icc.mpr hh)) (mem_image_of_mem f (left_mem_Icc.mpr hh))
    (cone hk hi hx ha hu hw) ho
  exact ⟨b,hb,hz⟩

def project (T : Space ≃ₗᵢ[ℝ] Space) (x y : Space) : Plane :=
  (Euclid.splitSpace (T (y-x))).2

theorem lip (T : Space ≃ₗᵢ[ℝ] Space) (x : Space) : LipschitzWith 1 (project T x) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro y z
  have h := Euclid.split_sq (T (y-x)) (T (z-x))
  rw [d2,← map_sub,T.norm_map,sub_sub_sub_cancel_right] at h
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  unfold project
  nlinarith [norm_nonneg (y-z),sq_nonneg ((Euclid.splitSpace (T (y-x))).1 -
    (Euclid.splitSpace (T (z-x))).1)]

theorem transverse (v : Plane) (b l : ℝ) :
    loc (0,v)+b • loc (l,0) = loc (b*l,v) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [loc,Euclid.splitSpace]

theorem disk_image (hk : Body K) (hi : closedBall c r ⊆ K) (ho : K ⊆ closedBall c s)
    (hx : x ∈ frontier K) (ha : 0 < a) (hu : a ≤ 1) :
    ∃ P : Space → Plane, LipschitzWith 1 P ∧ ball 0 (a*r) ⊆
      P '' (closedBall x (a*(r+s)) ∩ frontier K) := by
  let d := c-x
  let u := loc (‖d‖,0)
  let T := (ℝ ∙ (d-u))ᗮ.reflection
  have ht : T (c-x) = loc (‖d‖,0) := Submodule.reflection_sub (Rays.axis_norm (norm_nonneg d)).symm
  have hc : ‖c-x‖ ≤ s := by
    rw [← dist_eq_norm,dist_comm]
    exact ho (hk.1.isClosed.frontier_subset hx)
  refine ⟨_,lip T x,?_⟩
  intro v hv
  rw [mem_ball,dist_zero_right] at hv
  let w := T.symm (loc (0,v))
  have hw : ‖w‖ ≤ a*r := by
    unfold w
    rw [T.symm.norm_map]
    nlinarith [Rays.loc_norm 0 v,norm_nonneg v]
  obtain ⟨b,hb,hx'⟩ := line hk hi hx ha hu hw
  refine ⟨_,⟨?_,hx'⟩,?_⟩
  · rw [mem_closedBall,dist_eq_norm,show x+w+b • (c-x)-x = w+b • (c-x) by abel,mul_add]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add hw (mul_le_mul (abs_le.mpr hb) hc (norm_nonneg _) ha.le)
  · rw [project,show x+w+b • (c-x)-x = w+b • (c-x) by abel,map_add,map_smul,ht]
    simp only [w,T.apply_symm_apply,transverse]
    simp [loc]

theorem plane_measure : ENNReal.ofReal (4/π) • (volume : Measure Plane) ≤ μH[2] := by
  apply Measure.le_hausdorffMeasure 2 _ 1 (by norm_num)
  intro U hu
  have hn := ne_top_of_le_ne_top ENNReal.one_ne_top hu
  have hb : Bornology.IsBounded U := isBounded_iff_ediam_ne_top.mpr hn
  have hh := Isodiametric.planar (S := U) diam_nonneg
    (fun _ hp _ hq => dist_le_diam_of_mem' hn hp hq)
  rw [smul_apply,smul_eq_mul,ENNReal.rpow_two,
    ← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.measure_lt_top.ne)
      (ENNReal.pow_ne_top hn),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_pow]
  change 4/π * volume.real U ≤ (diam U)^2
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos]
  linarith

theorem project_area {U : Set Space} {P : Space → Plane} (hp : LipschitzWith 1 P)
    {a : ℝ} (ha : 0 ≤ a) (hi : ball 0 a ⊆ P '' U) (hf : μH[2] U ≠ ⊤) :
    π*a^2 ≤ π/4 * (μH[2] : Measure Space).real U := by
  have h := hp.hausdorffMeasure_image_le (d := 2) (by norm_num) U
  rw [ENNReal.rpow_two,ENNReal.coe_one,one_pow,one_mul] at h
  have hh := ENNReal.toReal_mono hf ((plane_measure (ball 0 a)).trans ((measure_mono hi).trans h))
  rw [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hh
  have hd := Slicing.disk 0 (a^2)
  rw [Real.sqrt_sq ha,max_eq_left (sq_nonneg _)] at hd
  change 4/π * volume.real (ball (0 : Plane) a) ≤ (μH[2] : Measure Space).real U at hh
  rw [hd,div_mul_eq_mul_div,div_le_iff₀ pi_pos] at hh
  linarith

end Transverse
def patchCoeff (r s : ℝ) := (2*(1+r+s)/r)^2

/-- Quantitative, uniform lower bound, including patches near nonsmooth points. -/
theorem patch_lower {K : Set Space} {r s t L : ℝ} (hk : Body K)
    (hr : 0 < r) (hrs : r < s) (h : Roundness r s K)
    (ht : 0 < t) (hl : 0 < L) (hl' : L ≤ t) {y x : Space}
    (hx : x ∈ frontier K) (hy : dist y (t • x) ≤ L/2) :
    area₀ t L ≤ patchCoeff r s * patchArea (surfaceMeasure K) t L y := by
  obtain ⟨c,hi,ho⟩ := h
  have hs := hr.trans hrs
  let a := L/(2*t*(1+r+s))
  have ha : 0 < a := by unfold a; positivity
  have hu : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos ht (add_pos hr hs)]
  obtain ⟨P,hp,he⟩ := Transverse.disk_image hk hi ho hx ha hu
  have hsub : closedBall x (a*(r+s)) ⊆ patch t L y := by
    intro z hz
    have h' : dist (t • x) (t • z) ≤ L/2 := by
      rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
        ← dist_eq_norm,dist_comm]
      apply (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) ht.le).trans
      unfold a
      field_simp
      linarith
    exact (dist_triangle _ _ _).trans ((add_le_add hy h').trans (by linarith))
  have hf : μH[2] (patch t L y ∩ frontier K) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) Rays.unit_finite)
      ((measure_mono inter_subset_right).trans (frontier_bound hk hs ho))
  have hi' := Transverse.project_area hp (mul_nonneg ha.le hr.le)
    (he.trans (image_mono (inter_subset_inter hsub (Subset.refl _)))) hf
  rw [patchArea,surfaceMeasure,measureReal_ennreal_smul_apply,
    measureReal_restrict_apply (patch_measurable _ _ _),ENNReal.toReal_ofReal (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hi' (show 0 ≤ patchCoeff r s from sq_nonneg _))
  apply le_of_eq
  unfold patchCoeff area₀ a
  field_simp

end Oler
