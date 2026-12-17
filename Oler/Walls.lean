module

public import Oler.FromFamily

/-! Finite supporting walls from a vertex presentation. Keep just maximal contact sets. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

structure Wall where
  o : Space
  n : Space →L[ℝ] ℝ
  unit : ‖n‖ = 1
  T : Space ≃ₗᵢ[ℝ] Space
  axis : ∀ y, -n (T y) = level y

namespace Wall
variable (i : Wall)
def h (t : ℝ) (y : Space) := t*i.n i.o - i.n y
def frame (t : ℝ) := shift (t • i.o) i.T
theorem at_frame (t : ℝ) (y : Space) : i.h t (i.frame t y) = level y := by
  change t*i.n i.o - i.n (t • i.o + i.T y) = _
  rw [map_add,map_smul,smul_eq_mul,← i.axis]
  ring

theorem lip (t : ℝ) (x y : Space) : |i.h t x - i.h t y| ≤ dist x y := by
  have he := i.n.le_opNorm (y-x)
  rw [i.unit,one_mul,map_sub,Real.norm_eq_abs,← dist_eq_norm,dist_comm] at he
  simpa only [h,sub_sub_sub_cancel_left] using he

theorem cont (t : ℝ) : Continuous (i.h t) := by unfold h; fun_prop

theorem combo (t a b : ℝ) (hab : a+b=1) (x y) :
    i.h t (a • x + b • y) = a*i.h t x + b*i.h t y := by
  simp only [h,map_add,map_smul,smul_eq_mul]
  linear_combination -(t*i.n i.o)*hab

theorem scale (t : ℝ) (y) : i.h t (t • y) = t*i.h 1 y := by
  rw [h,h,map_smul,smul_eq_mul];ring

def active (A : Finset Space) := {x | x ∈ A ∧ i.h 1 x = 0}

theorem propagate (j : Wall) (A : Finset Space)
    (hp : ∀ x ∈ A, 0 ≤ i.h 1 x) (hs : i.active A ⊆ j.active A)
    {x} (hx : x ∈ convexHull ℝ (A : Set Space)) (hz : i.h 1 x = 0) : j.h 1 x ≤ 0 := by
  obtain ⟨M,hM⟩ := (A.finite_toSet.image (fun y => j.h 1 y / i.h 1 y)).bddAbove
  let H := {y | j.h 1 y ≤ M * i.h 1 y}
  have ha : (A : Set Space) ⊆ H := by
    intro y hy
    rcases (hp y hy).eq_or_lt with h|h
    · show j.h 1 y ≤ M * i.h 1 y
      rw [(hs (show y ∈ i.active A from ⟨hy,h.symm⟩)).2,← h,mul_zero]
    exact (div_le_iff₀ h).mp (hM (mem_image_of_mem _ hy))
  have hc : Convex ℝ H := by
    intro y hy z hz' a b ha hb hab
    change j.h 1 _ ≤ M*i.h 1 _
    rw [j.combo _ _ _ hab,i.combo _ _ _ hab]
    change j.h 1 y ≤ M*i.h 1 y at hy
    change j.h 1 z ≤ M*i.h 1 z at hz'
    linarith only [mul_le_mul_of_nonneg_left hy ha,mul_le_mul_of_nonneg_left hz' hb]
  have he : j.h 1 x ≤ M*i.h 1 x := convexHull_min ha hc hx
  rwa [hz,mul_zero] at he

end Wall

structure System (K : Set Space) where
  body : Body K
  walls : Finset Wall
  valid : ∀ i ∈ walls, ∀ x ∈ K, 0 ≤ i.h 1 x
  cover : ∀ x ∈ frontier K, ∃ i ∈ walls, i.h 1 x = 0
  distinct : ∀ i ∈ walls, ∀ j ∈ walls, i ≠ j → ∃ x, i.h 1 x = 0 ∧ j.h 1 x ≠ 0


theorem walls_exist {K : Set Space} (hk : Body K) (hp : Polytope K) : Nonempty (System K) := by
  obtain ⟨r,s,hr,hrs,c,hi,ho⟩ := round_of_body hk
  let k : Round K r s := ⟨hk,c,hr,hrs,hi,ho⟩
  obtain ⟨A,hA⟩ := hp
  let S := {U : Set Space | ∃ i : Wall, (∀ y ∈ K, 0 ≤ i.h 1 y) ∧ i.active A = U}
  have hf : S.Finite := A.finite_toSet.powerset.subset (by
    rintro _ ⟨i,_,rfl⟩ y hy
    exact hy.1)
  let M := {U : Set Space | Maximal (fun u => u ∈ S) U}
  have hM : M.Finite := hf.subset (fun _ h => h.1)
  let f (u : M) : Wall := (show u.val ∈ S from u.2.1).choose
  have h (u : M) : (∀ y ∈ K, 0 ≤ (f u).h 1 y) ∧ (f u).active A = u.val :=
    (show u.val ∈ S from u.2.1).choose_spec
  let : Fintype M := hM.fintype
  let W := Finset.univ.image f
  refine ⟨hk,W,?_,?_,?_⟩
  · intro i hi'
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi'
    exact (h u).1
  · intro x hx
    obtain ⟨p⟩ := k.support_exists hx
    obtain ⟨T,ht⟩ := aligned_frame p
    let i : Wall := ⟨x,p.n,p.unit,T,ht⟩
    have hv (y) (hy : y ∈ K) : 0 ≤ i.h 1 y := by
      have hl := p.outside y hy
      rw [map_sub] at hl
      change 0 ≤ 1*p.n x - p.n y
      linarith
    obtain ⟨u,hs,hu⟩ := hf.exists_le_maximal (show i.active A ∈ S from ⟨i,hv,rfl⟩)
    let v : M := ⟨u,hu⟩
    have h₁ : x ∈ K := hk.1.isClosed.frontier_subset hx
    have h₂ : (A : Set Space) ⊆ K := hA.symm ▸ subset_convexHull ℝ (A : Set Space)
    have h₃ : i.active A ⊆ (f v).active A := by rw [(h v).2];exact hs
    exact ⟨f v,Finset.mem_image_of_mem f (Finset.mem_univ _),le_antisymm
      (i.propagate (f v) A (fun y hy => hv y (h₂ hy)) h₃ (hA ▸ h₁)
        (by simp [Wall.h,i])) ((h v).1 x h₁)⟩
  · intro i hi' j hj hn
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi'
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hj
    by_contra! h'
    have hs : u.val ⊆ v.val := by
      rw [← (h u).2,← (h v).2]
      exact fun y hy => ⟨hy.1,h' y hy.2⟩
    exact hn (congrArg f (Subtype.ext (Set.Subset.antisymm hs (u.2.le_of_ge v.2.1 hs))))

namespace System
variable {K : Set Space} (D : System K)

theorem strict {i : Wall} (hi : i ∈ D.walls) {y} (hy : y ∈ interior K) : 0 < i.h 1 y := by
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨u,hu,hn⟩ := normal_vector i.n i.unit
  have hm : y+r • u ∈ closedBall y r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  have ha := D.valid i hi _ (hsub hm)
  rw [Wall.h,map_add,map_smul,smul_eq_mul,← hn u,real_inner_self_eq_norm_sq,hu] at ha
  rw [Wall.h];linarith

theorem member (y) : y ∈ K ↔ ∀ i ∈ D.walls, 0 ≤ i.h 1 y := by
  refine ⟨fun hy i hi => D.valid i hi y hy,?_⟩
  intro h
  by_contra hn
  obtain ⟨x,hx⟩ := D.body.2.2
  obtain ⟨z,⟨a,b,ha,hb,hab,he⟩,hz⟩ := cross_frontier D.body.1.isClosed
    (convex_segment x y).isPreconnected (left_mem_segment ℝ x y)
      (right_mem_segment ℝ x y) (interior_subset hx) (fun hy => hn (interior_subset hy))
  obtain ⟨i,hi,hz'⟩ := D.cover z hz
  have h₁ : a ≠ 0 := by
    intro ho
    have hb' : b = 1 := by linarith
    rw [ho,hb',zero_smul,one_smul,zero_add] at he
    exact hn (he.symm ▸ D.body.1.isClosed.frontier_subset hz)
  have hu := add_pos_of_pos_of_nonneg (mul_pos (ha.lt_of_ne (Ne.symm h₁)) (D.strict hi hx))
    (mul_nonneg hb (h i hi))
  rw [← i.combo 1 a b hab,he,hz'] at hu
  exact lt_irrefl _ hu

theorem scaled {t : ℝ} (ht : 0 < t) (y) :
    y ∈ dilate K t ↔ ∀ i ∈ D.walls, 0 ≤ i.h t y := by
  constructor
  · rintro ⟨x,hx,rfl⟩ i hi
    rw [Wall.scale]
    exact mul_nonneg ht.le (D.valid _ hi _ hx)
  · intro h
    refine ⟨t⁻¹ • y,(D.member _).mpr (fun i hi => ?_),smul_inv_smul₀ ht.ne' _⟩
    have he := i.scale t (t⁻¹ • y)
    rw [smul_inv_smul₀ ht.ne'] at he
    exact nonneg_of_mul_nonneg_right (he ▸ h i hi) ht

theorem boundary {t : ℝ} (ht : 0 < t) {y} (hy : y ∈ frontier (dilate K t)) :
    (∀ i ∈ D.walls, 0 ≤ i.h t y) ∧ ∃ i ∈ D.walls, i.h t y = 0 := by
  have he : (fun x : Space => t • x) '' frontier K = frontier (dilate K t) :=
    (Homeomorph.smulOfNeZero t ht.ne').image_frontier K
  rw [← he] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨i,hi,h⟩ := D.cover _ hx
  exact ⟨(D.scaled ht _).mp ⟨x,D.body.1.isClosed.frontier_subset hx,rfl⟩,
    i,hi,by rw [Wall.scale,h,mul_zero]⟩
end System
end Oler.Facets
