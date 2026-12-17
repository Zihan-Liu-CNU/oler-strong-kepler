module

public import Oler.Base

/-! Example 1.2. The index (s,t,u) encodes the barycentric coefficients
(s-t,t-u,u). This makes the stars-and-bars calculation a direct nested sum. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
abbrev Space := EuclideanSpace ℝ (Fin 3)
def UnitSet (X : Finset Space) : Prop :=
  (X : Set Space).Pairwise fun p q => 1 ≤ ‖p - q‖ ^ 2

namespace Tetra
open Finset

def place (x y z : ℝ) : Space :=
  !₂[(Real.sqrt 2 / 2) * (y+z), (Real.sqrt 2 / 2) * (x+z), (Real.sqrt 2 / 2) * (x+y)]

def region (m : ℝ) : Set Space :=
  {p | ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z ≤ m ∧ p = place x y z}

theorem gram (x y z u v w : ℝ) :
    ‖place x y z - place u v w‖^2 =
      ((x-u)^2+(y-v)^2+(z-w)^2+((x-u)+(y-v)+(z-w))^2)/2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [place, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have ha := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  generalize Real.sqrt 2 = r at *
  linear_combination ((y+z-v-w)^2+(x+z-u-w)^2+(x+y-u-v)^2)/4 * ha

theorem regular :
    let a := place 0 0 0
    let b := place 1 0 0
    let c := place 0 1 0
    let d := place 0 0 1
    ‖a-b‖^2 = 1 ∧ ‖a-c‖^2 = 1 ∧ ‖a-d‖^2 = 1 ∧
    ‖b-c‖^2 = 1 ∧ ‖b-d‖^2 = 1 ∧ ‖c-d‖^2 = 1 := by
  norm_num [gram]

abbrev Index := Σ _ : ℕ, Σ _ : ℕ, ℕ
def indices (m : ℕ) : Finset Index :=
  (range (m+1)).sigma fun s => (range (s+1)).sigma fun t => range (t+1)
def site (i : Index) := place ((i.1:ℝ)-i.2.1) ((i.2.1:ℝ)-i.2.2) i.2.2

theorem sep_int (x y z : ℤ) (h : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    2 ≤ x^2+y^2+z^2+(x+y+z)^2 := by
  have hp : 0 < x^2+y^2+z^2+(x+y+z)^2 := by
    rcases h with hx | hy | hz
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg (x+y+z)]
    · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (x+y+z)]
    · nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (x+y+z)]
  have he : x^2+y^2+z^2+(x+y+z)^2 = 2*(x*x+y*y+z*z+x*y+y*z+z*x) := by ring
  omega

theorem separated (i j : Index) (h : i ≠ j) : 1 ≤ ‖site i - site j‖^2 := by
  obtain ⟨a,b,c⟩ := i
  obtain ⟨d,f,g⟩ := j
  have hh : (a:ℤ)-b-(d-f) ≠ 0 ∨ (b:ℤ)-c-(f-g) ≠ 0 ∨ (c:ℤ)-g ≠ 0 := by
    by_contra! h'
    have h1 : a = d := by omega
    have h2 : b = f := by omega
    have h3 : c = g := by omega
    subst d f g
    exact h rfl
  have hint := sep_int _ _ _ hh
  simp only [site, gram]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), one_mul]
  exact_mod_cast hint

theorem site_injective : Function.Injective site := by
  intro i j h
  by_contra hne
  have hi := separated i j hne
  rw [h] at hi
  norm_num at hi

open Classical in
def array (m : ℕ) : Finset Space := (indices m).image site

theorem array_in (m : ℕ) : (array m : Set Space) ⊆ region m := by
  intro p hp
  obtain ⟨⟨s,t,u⟩,h,rfl⟩ := mem_image.mp hp
  simp only [indices, mem_sigma, mem_range, Nat.lt_succ_iff] at h
  obtain ⟨hs,ht,hu⟩ := h
  refine ⟨s-t, t-u, u, sub_nonneg.mpr (Nat.cast_le.mpr ht),
    sub_nonneg.mpr (Nat.cast_le.mpr hu), Nat.cast_nonneg _, ?_, rfl⟩
  linarith [show (s:ℝ) ≤ m from Nat.cast_le.mpr hs]

theorem array_pack (m : ℕ) : UnitSet (array m) := by
  intro p hp q hq h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  exact separated i j (fun hij => h (congrArg _ hij))

theorem triangle_count (n : ℕ) :
    (∑ j ∈ range (n+1), ((j:ℝ)+1)) = (n+1:ℝ)*(n+2)/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem array_count (m : ℕ) :
    ((array m).card:ℝ) = (m:ℝ)^3/6 + (m:ℝ)^2 + 11*(m:ℝ)/6 + 1 := by
  classical
  unfold array indices
  rw [card_image_of_injective _ site_injective, card_sigma]
  simp only [card_sigma, card_range, Nat.cast_sum, Nat.cast_add, Nat.cast_one, triangle_count]
  induction m with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem example12 (m : ℕ) :
    ∃ X : Finset Space, (X : Set Space) ⊆ region m ∧ UnitSet X ∧
      (X.card:ℝ) = (m:ℝ)^3/6 + (m:ℝ)^2 + 11*(m:ℝ)/6 + 1 :=
  ⟨array m, array_in m, array_pack m, array_count m⟩

/-- Any universal upper estimate on this tetrahedron with a linear residual
forces the coefficient of m² to be at least one. -/
theorem quadratic_sharp {b C : ℝ}
    (h : ∀ (m : ℕ) (X : Finset Space), (X : Set Space) ⊆ region m → UnitSet X →
      (X.card:ℝ) ≤ (m:ℝ)^3/6 + b*(m:ℝ)^2 + C*m) : 1 ≤ b := by
  by_contra! hb
  obtain ⟨m,hm⟩ := exists_nat_gt (C/(1-b))
  have ht := (div_lt_iff₀ (by linarith : 0 < 1-b)).mp hm
  have hu := h m (array m) (array_in m) (array_pack m)
  rw [array_count] at hu
  nlinarith [mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α := ℝ) m)]

theorem linear_residual (m : ℕ) :
    11*(m:ℝ)/6 < ((array m).card:ℝ) - ((m:ℝ)^3/6 + (m:ℝ)^2) := by
  rw [array_count]; linarith
end Tetra
end Oler
