module

public import Oler.Angular

/-! Planar isodiametric inequality. Pair vertical slices at opposite
abscissas relative to the midpoint of the horizontal projection. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler.Isodiametric
open MeasureTheory Real Metric Set

def xy (p : ℝ × ℝ) : Plane := !₂[p.1,p.2]

theorem preserving : MeasurePreserving xy volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

theorem pair_sq (x y u v : ℝ) :
    dist (xy (x,y)) (xy (u,v)) ^ 2 = (x-u)^2 + (y-v)^2 := by
  simp [xy,dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]

def fiber (K : Set Plane) (x : ℝ) := {y : ℝ | xy (x,y) ∈ K}
def width (K : Set Plane) (x : ℝ) := volume.real (fiber K x)

theorem compact {K : Set Plane} (hk : IsCompact K) (x) : IsCompact (fiber K x) := by
  have hi : Isometry (fun y => xy (x,y)) := by
    apply Isometry.of_dist_eq
    intro y v
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp [pair_sq,Real.dist_eq,sq_abs]
  exact hi.isClosedEmbedding.isCompact_preimage hk

theorem integrate {K : Set Plane} (hk : IsCompact K) :
    Integrable (width K) ∧ (∫ x, width K x) = volume.real K := by
  have hm := preserving.measurable hk.measurableSet
  have he := preserving.measure_preimage hk.measurableSet.nullMeasurableSet
  rw [Measure.volume_eq_prod ℝ ℝ] at he
  have hi : Integrable ((xy ⁻¹' K).indicator (1 : ℝ × ℝ → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (he ▸ hk.measure_lt_top.ne))
  have h (x : ℝ) : (∫ y : ℝ, (xy ⁻¹' K).indicator (1 : ℝ × ℝ → ℝ) (x,y)) = width K x :=
    integral_indicator_one (compact hk x).measurableSet
  have hi' := hi.integral_prod_left
  have hv := integral_prod _ hi
  simp only [h] at hi' hv
  rw [integral_indicator_one hm,measureReal_def,he] at hv
  exact ⟨hi',hv.symm⟩

theorem endpoints {K : Set Plane} (hk : IsCompact K) {x} (he : (fiber K x).Nonempty) :
    ∃ a ∈ fiber K x, ∃ b ∈ fiber K x, width K x ≤ b-a := by
  have h := compact hk x
  obtain ⟨a,ha,h₁⟩ := h.exists_isMinOn he continuous_id.continuousOn
  obtain ⟨b,hb,h₂⟩ := h.exists_isMaxOn he continuous_id.continuousOn
  refine ⟨a,ha,b,hb,?_⟩
  have hs : fiber K x ⊆ Icc a b := fun _ hy => ⟨h₁ hy,h₂ hy⟩
  exact (measureReal_mono hs (isCompact_Icc.measure_lt_top.ne)).trans
    (by rw [volume_real_Icc,max_eq_left (sub_nonneg.mpr (show a ≤ b from h₁ hb))])

theorem symmetrical {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) : ∃ m : ℝ, ∀ x, (fiber K x).Nonempty ↔ (fiber K (2*m-x)).Nonempty := by
  let f : Plane →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
  have h : IsCompact (f '' K) := hk.image f.continuous_of_finiteDimensional
  have h₀ := hne.image f
  obtain ⟨a,ha,h₁⟩ := h.exists_isMinOn h₀ continuous_id.continuousOn
  obtain ⟨b,hb,h₂⟩ := h.exists_isMaxOn h₀ continuous_id.continuousOn
  have eq (x : ℝ) : (fiber K x).Nonempty ↔ x ∈ Icc a b := by
    constructor
    · rintro ⟨y,hy⟩
      have ht : x ∈ f '' K := ⟨xy (x,y),hy,rfl⟩
      exact ⟨h₁ ht,h₂ ht⟩
    · intro hx
      obtain ⟨v,hv,rfl⟩ := (hc.linear_image f).ordConnected.out ha hb hx
      refine ⟨v 1,?_⟩
      change xy (f v,v 1) ∈ K
      have hxy : xy (f v,v 1) = v := by apply PiLp.ext; intro i; fin_cases i <;> rfl
      rwa [hxy]
  refine ⟨(a+b)/2,fun x => ?_⟩
  rw [eq,eq,mem_Icc,mem_Icc]
  constructor <;> intro ht <;> constructor <;> linarith

theorem disk_width (m x D : ℝ) (hd : 0 ≤ D) :
    width (closedBall (xy (m,0)) (D/2)) x = 2 * √((D/2)^2 - (x-m)^2) := by
  let s := (D/2)^2 - (x-m)^2
  have hi (y) : y ∈ fiber (closedBall (xy (m,0)) (D/2)) x ↔ y^2 ≤ s := by
    change dist (xy (x,y)) (xy (m,0)) ≤ D/2 ↔ _
    rw [← sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ D/2),pair_sq,sub_zero]
    unfold s
    constructor <;> intro h <;> linarith
  rcases le_or_gt 0 s with h|h
  · have he : fiber (closedBall (xy (m,0)) (D/2)) x = Icc (-√s) (√s) := by
      ext y
      rw [hi,mem_Icc,← abs_le,← Real.sqrt_sq_eq_abs y,Real.sqrt_le_sqrt_iff h]
    rw [width,he,volume_real_Icc,max_eq_left (by linarith [sqrt_nonneg s])]
    unfold s
    ring
  · have he : fiber (closedBall (xy (m,0)) (D/2)) x = ∅ := by
      ext y
      rw [hi]
      exact iff_of_false (by nlinarith) id
    rw [width,he,measureReal_empty,Real.sqrt_eq_zero_of_nonpos h.le,mul_zero]

theorem paired {K : Set Plane} {D m : ℝ} (hk : IsCompact K) (hd : 0 ≤ D)
    (diam : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ D)
    (symm : ∀ x, (fiber K x).Nonempty ↔ (fiber K (2*m-x)).Nonempty) (x : ℝ) :
    width K x + width K (2*m-x) ≤ 2*width (closedBall (xy (m,0)) (D/2)) x := by
  by_cases he : (fiber K x).Nonempty
  · obtain ⟨a,ha,b,hb,h₁⟩ := endpoints hk he
    obtain ⟨c,hc,d,hd',h₂⟩ := endpoints hk ((symm x).mp he)
    have h₃ := pow_le_pow_left₀ dist_nonneg (diam (xy (x,b)) hb (xy (2*m-x,c)) hc) 2
    have h₄ := pow_le_pow_left₀ dist_nonneg (diam (xy (x,a)) ha (xy (2*m-x,d)) hd') 2
    rw [pair_sq] at h₃ h₄
    have h₅ : (b-c)/2 ≤ √((D/2)^2 - (x-m)^2) := Real.le_sqrt_of_sq_le (by linarith only [h₃])
    have h₆ : (d-a)/2 ≤ √((D/2)^2 - (x-m)^2) := Real.le_sqrt_of_sq_le (by linarith only [h₄])
    rw [disk_width m x D hd]
    linarith only [h₁,h₂,h₅,h₆]
  · rw [width,width,Set.not_nonempty_iff_eq_empty.mp he,
      Set.not_nonempty_iff_eq_empty.mp (mt (symm x).mpr he),measureReal_empty,add_zero]
    exact mul_nonneg (by norm_num) measureReal_nonneg

theorem planar {S : Set Plane} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ D) :
    volume.real S ≤ π/4*D^2 := by
  rcases S.eq_empty_or_nonempty with he|⟨p,hp⟩
  · rw [he,measureReal_empty]; positivity
  let K := closedConvexHull ℝ S
  have hb (q) (hq : q ∈ S) : K ⊆ closedBall q D :=
    closedConvexHull_min (fun x hx => h x hx q hq) (convex_closedBall _ _) isClosed_closedBall
  have hc : IsCompact K :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closedConvexHull (hb p hp)
  have hh (x) (hx : x ∈ K) (y) (hy : y ∈ K) : dist x y ≤ D := by
    have hs : S ⊆ closedBall y D := by
      intro z hz
      rw [mem_closedBall,dist_comm]
      exact hb z hz hy
    exact closedConvexHull_min hs (convex_closedBall _ _) isClosed_closedBall hx
  obtain ⟨m,hm⟩ := symmetrical hc convex_closedConvexHull ⟨p,subset_closedConvexHull hp⟩
  obtain ⟨hi,hi'⟩ := integrate hc
  obtain ⟨hj,hj'⟩ := integrate (isCompact_closedBall (xy (m,0)) (D/2))
  have hu := integral_mono (hi.add (hi.comp_sub_left (2*m))) (hj.const_mul 2) (paired hc hd hh hm)
  simp only [Pi.add_apply] at hu
  rw [integral_add hi (hi.comp_sub_left _),integral_sub_left_eq_self,hi',
    integral_const_mul,hj'] at hu
  have he : volume.real (closedBall (xy (m,0)) (D/2)) = π*((D/2)^2) := by
    have eq := Slicing.closed_disk (xy (m,0)) ((D/2)^2)
    rw [Real.sqrt_sq (by positivity : 0 ≤ D/2),max_eq_left (sq_nonneg _)] at eq
    exact eq
  exact (measureReal_mono subset_closedConvexHull hc.measure_lt_top.ne).trans
    (by linarith only [he,hu])

end Oler.Isodiametric
