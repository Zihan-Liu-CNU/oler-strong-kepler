module

public import Oler.Tangent
public import Oler.Maximum

/-! Use (6.5) to sandwich the area, without choosing a differentiable
graph or invoking an area formula. Lengths in this file are on K. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler
open MeasureTheory Real Set Metric

structure SupportSlab (K : Set Space) (x : Space) (a e : ℝ) where
  body : Body K
  u : Space
  unit : ‖u‖ = 1
  pos : 0 < a
  lo : 0 ≤ e
  hi : e ≤ a/10
  over : ∀ y ∈ K, 0 ≤ ⟪y-x,u⟫
  under : ∀ y, dist y x ≤ 6*a → e ≤ ⟪y-x,u⟫ → y ∈ K

namespace SupportSlab
variable {K : Set Space} {x y : Space} {a e b : ℝ} (d : SupportSlab K x a e)

theorem height {z} (hz : z ∈ frontier K) (hd : dist z x ≤ 2*a) :
    ⟪z-x,d.u⟫ ≤ e := by
  by_contra! h
  have ho : IsOpen {w | dist w x < 6*a ∧ e < ⟪w-x,d.u⟫} :=
    (isOpen_lt (show Continuous (fun w => dist w x) by fun_prop) (continuous_const (y := 6*a))).inter
      (isOpen_lt (continuous_const (y := e)) (show Continuous (fun w : Space => ⟪w-x,d.u⟫) by fun_prop))
  have hsub : {w | dist w x < 6*a ∧ e < ⟪w-x,d.u⟫} ⊆ K := fun w hw => d.under w hw.1.le hw.2.le
  exact hz.2 (interior_maximal hsub ho (show z ∈ _ from ⟨by linarith [d.pos],h⟩))

theorem shadow {z} (hz : z ∈ frontier K) (hd : dist z x ≤ 2*a) (p : Nearest K) :
    ∃ q, ⟪q-x,d.u⟫ = 0 ∧ dist q z ≤ 2*e ∧ p.f q = z := by
  obtain ⟨r,s,hr,hrs,c,hi,ho⟩ := round_of_body d.body
  let k : Round K r s := ⟨d.body,c,hr,hrs,hi,ho⟩
  obtain ⟨n⟩ := k.support_exists hz
  obtain ⟨v,hv,hv'⟩ := normal_vector n.n n.unit
  have ha := d.pos
  have he := d.lo
  have hu := d.hi
  have hz' := d.body.1.isClosed.frontier_subset hz
  have h₀ := d.over z hz'
  have h₁ := d.height hz hd
  let w := z+a • v+(a+e) • d.u
  have hw : w ∈ K := by
    apply d.under
    · rw [dist_eq_norm,show w-x = (z-x)+a • v+(a+e) • d.u by unfold w; abel]
      apply (norm_add_le _ _).trans
      apply (add_le_add (norm_add_le _ _) le_rfl).trans
      rw [norm_smul,norm_smul,hv,d.unit,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos ha,abs_of_pos (by positivity),← dist_eq_norm]
      linarith
    · have h := real_inner_le_norm (-v) d.u
      rw [inner_neg_left,norm_neg,hv,d.unit] at h
      rw [show w-x = (z-x)+a • v+(a+e) • d.u by unfold w; abel,
        inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
        real_inner_self_eq_norm_sq,d.unit]
      nlinarith
  have hs := n.outside w hw
  rw [← hv',show w-z = a • v+(a+e) • d.u by unfold w; abel,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv,
    real_inner_comm v] at hs
  have hc : 1/2 ≤ -⟪v,d.u⟫ := by
    apply le_of_mul_le_mul_left _ (show 0 < a+e by positivity)
    linarith
  have hc' : 0 < -⟪v,d.u⟫ := by linarith
  let t := ⟪z-x,d.u⟫ / -⟪v,d.u⟫
  have ht : 0 ≤ t := div_nonneg h₀ hc'.le
  refine ⟨z+t • v,?_,?_,?_⟩
  · rw [show z+t • v-x = (z-x)+t • v by abel,inner_add_left,real_inner_smul_left]
    have hh : t * -⟪v,d.u⟫ = ⟪z-x,d.u⟫ := div_mul_cancel₀ _ hc'.ne'
    linarith
  · rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs,
      abs_of_nonneg ht]
    exact (div_le_iff₀ hc').mpr (by nlinarith)
  · apply p.fix_of_normal hz'
    intro y hy
    rw [add_sub_cancel_left,real_inner_smul_left,real_inner_comm,hv']
    exact mul_nonpos_of_nonneg_of_nonpos ht (n.outside y hy)

def g : Tangent x d.u := Tangent.make x d.unit

theorem cover_upper (hy : dist y x ≤ a) (p : Nearest K) :
    closedBall y a ∩ frontier K ⊆
      (p.f ∘ d.g.lift) '' closedBall (d.g.P y) (a+2*e) := by
  rintro z ⟨hz,hf⟩
  have hd := mem_closedBall.mp hz
  obtain ⟨q,hq,hh,hp⟩ := d.shadow hf ((dist_triangle z y x).trans (by linarith)) p
  refine ⟨d.g.P q,mem_closedBall.mpr ((d.g.proj_le _ _).trans
    ((dist_triangle q z y).trans (by linarith))),?_⟩
  have he := d.g.decompose q
  rw [hq,zero_smul,add_zero] at he
  rw [Function.comp_apply,he,hp]

theorem cover_lower (hy : dist y x ≤ a) {z : Space} (hf : z ∈ frontier K)
    (hz : dist y z ≤ b) (hb : b ≤ a/2) :
    ball (d.g.P y) (a-b-2*e) ⊆ d.g.P '' (closedBall y a ∩ frontier K) := by
  have h₁ := d.height hf ((dist_triangle_left z x y).trans (by
    linarith [d.pos]))
  have h₂ := d.over z (d.body.1.isClosed.frontier_subset hf)
  have hh := norm_inner_le_norm (𝕜 := ℝ) (y-z) d.u
  rw [d.unit,mul_one,← dist_eq_norm,Real.norm_eq_abs,
    show y-z = (y-x)-(z-x) by abel,inner_sub_left] at hh
  have h₃ : |⟪y-x,d.u⟫| ≤ b+e := by
    obtain ⟨l,r⟩ := abs_le.mp hh
    exact abs_le.mpr ⟨by linarith [d.lo],by linarith⟩
  intro v hv
  rw [mem_ball] at hv
  have hh' := d.g.gap d.unit (d.g.P y) ⟪y-x,d.u⟫
  rw [d.g.decompose,dist_comm] at hh'
  have h₄ : dist (d.g.lift v) y ≤ a-e := by
    apply (dist_triangle _ (d.g.lift (d.g.P y)) _).trans
    rw [d.g.dist_lift,hh']
    linarith
  let f (t : ℝ) := d.g.lift v + t • d.u
  have h₅ (t : ℝ) (ht : t ∈ Icc 0 e) : dist (f t) y ≤ a := by
    apply (dist_triangle _ (d.g.lift v) _).trans
    unfold f
    rw [d.g.gap d.unit,abs_of_nonneg ht.1]
    linarith [ht.2]
  have h₆ : f e ∈ K := d.under _ ((dist_triangle _ y x).trans
    (by linarith [h₅ e (right_mem_Icc.mpr d.lo),d.pos])) (d.g.height _ _).ge
  have h₇ : f 0 ∉ interior K := by
    intro h
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have h' : f (-δ/2) ∈ ball (f 0) δ := by
      unfold f
      rw [mem_ball,zero_smul,add_zero,d.g.gap d.unit,abs_of_neg (by linarith)]
      linarith
    have hh'' := d.over _ (hsub h')
    unfold f at hh''
    rw [d.g.height] at hh''
    linarith
  have hi : IsPreconnected (f '' Icc 0 e) := isPreconnected_Icc.image f (by unfold f; fun_prop)
  obtain ⟨_,⟨t,ht,rfl⟩,hfr⟩ := cross_frontier d.body.1.isClosed hi
    (mem_image_of_mem _ (right_mem_Icc.mpr d.lo)) (mem_image_of_mem _ (left_mem_Icc.mpr d.lo)) h₆ h₇
  exact ⟨f t,⟨mem_closedBall.mpr (h₅ t ht),hfr⟩,d.g.recover _ _⟩

end SupportSlab
end Oler
