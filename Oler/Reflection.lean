module

public import Oler.Base

/-! Half-space reflection and the contact comparison from Section 3. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Oler

def mirror (p : Point) : Point := (-p.1, p.2)
def doubled (X : Set Point) : Set Point :=
  X ∪ mirror '' {p | p ∈ X ∧ 1/2 ≤ p.1}

theorem mirror_iso (p q : Point) : d2 (mirror p) (mirror q) = d2 p q := by
  simp only [mirror,d2]; ring

theorem mirror_formula (p q : Point) : d2 p (mirror q) = d2 p q + 4 * p.1 * q.1 := by
  simp only [mirror,d2]; ring

theorem cross {X : Set Point} (hx : Packing X) (hh : ∀ p ∈ X, 0 ≤ p.1)
    {p q : Point} (hp : p ∈ X) (hq : q ∈ X) (hd : 1/2 ≤ q.1) :
    1 ≤ d2 p (mirror q) := by
  rw [mirror_formula]
  by_cases he : p = q
  · subst p; rw [d2_self]; nlinarith
  · have := hh p hp
    have : 0 ≤ q.1 := by linarith
    exact le_add_of_le_of_nonneg (hx hp hq he) (by positivity)

theorem reflected_packing {X : Set Point} (hx : Packing X) (hh : ∀ p ∈ X, 0 ≤ p.1) :
    Packing (doubled X) := by
  unfold doubled Packing
  refine Set.pairwise_union.mpr ⟨hx, ?_, ?_⟩
  · rintro _ ⟨p, ⟨hp,_⟩, rfl⟩ _ ⟨q, ⟨hq,_⟩, rfl⟩ hne
    rw [mirror_iso]
    exact hx hp hq (fun he => hne (congrArg mirror he))
  · rintro p hp _ ⟨q, ⟨hq, hd⟩, rfl⟩ _
    exact ⟨cross hx hh hp hq hd, by rw [d2_comm]; exact cross hx hh hp hq hd⟩

/-- Each omitted copy can replace its original without violating separation. -/
theorem omitted_clearance {X : Set Point} (hx : Packing X) (hh : ∀ p ∈ X, 0 ≤ p.1)
    {p : Point} (hp : p ∈ X) (hs : p.1 < 1/2) :
    CanAdd (doubled X \ {p}) (mirror p) := by
  rintro q ⟨hq,hne⟩
  rcases hq with hq | ⟨q, ⟨hq,hd⟩,rfl⟩
  · rw [d2_comm, mirror_formula]
    have a := hh q hq
    have b := hh p hp
    exact le_add_of_le_of_nonneg (hx hq hp hne) (by positivity)
  · rw [mirror_iso]
    exact hx hp hq (by intro h; subst p; linarith)

theorem slab_separation {p q : Point} (h : 1 ≤ d2 p q)
    (hp : 0 ≤ p.1) (hp' : p.1 ≤ 1/2) (hq : 0 ≤ q.1) (hq' : q.1 ≤ 1/2) :
    3/4 ≤ ‖p.2 - q.2‖^2 := by
  unfold d2 at h
  nlinarith [mul_nonneg (show 0 ≤ 1/2 - (p.1-q.1) by linarith)
    (show 0 ≤ 1/2 + (p.1-q.1) by linarith)]

def kiss (l : ℝ) := max 0 (((63/50) - l) / (13/50))
def factor (z : ℝ) := kiss (Real.sqrt (1 + 2*z))

theorem kiss_nonneg (l : ℝ) : 0 ≤ kiss l := le_max_left _ _
theorem kiss_le_one {l : ℝ} (h : 1 ≤ l) : kiss l ≤ 1 := by
  unfold kiss; exact max_le (by norm_num) (by linarith)
theorem kiss_anti {l v : ℝ} (h : l ≤ v) : kiss v ≤ kiss l :=
  max_le_max le_rfl (by linarith)

/-- Algebraic proof of the ratio estimate in Lemma 3.3. -/
theorem kiss_ratio {l v a : ℝ} (hl : 1 ≤ l) (ha : 1 ≤ a) (hv : 0 ≤ v)
    (hsq : v^2 = l^2 + a^2 - 1) : kiss v ≤ kiss a * kiss l := by
  have hvl : l ≤ v := by nlinarith
  have hva : a ≤ v := by nlinarith
  by_cases h : (63/50) ≤ v
  · have hz : kiss v = 0 := max_eq_left (by linarith)
    rw [hz]; exact mul_nonneg (kiss_nonneg _) (kiss_nonneg _)
  have hd : v ≤ l*a := by
    have h1 : 0 ≤ l*a := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ l^2-1 by nlinarith) (show 0 ≤ a^2-1 by nlinarith)]
  have h2 : a-1 ≤ l*(v-l) := by
    apply le_of_mul_le_mul_right _ (show 0 < v+l by linarith)
    nlinarith only [congrArg (fun x : ℝ => l*x) hsq,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd)]
  have h3 : l*((63/50)-l) ≤ (13/50) := by nlinarith
  unfold kiss
  rw [max_eq_right (by linarith : 0 ≤ ((63/50)-v)/(13/50)),
      max_eq_right (by linarith : 0 ≤ ((63/50)-a)/(13/50)),
      max_eq_right (by linarith : 0 ≤ ((63/50)-l)/(13/50))]
  nlinarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (63/50)-l by linarith),
    mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hvl)]

theorem reflected_weight {p q : Point} (hp : 0 ≤ p.1) (hq : 1/2 ≤ q.1)
    (hd : 1 ≤ d2 p q) :
    kiss (Real.sqrt (d2 p (mirror q))) ≤ factor p.1 * kiss (Real.sqrt (d2 p q)) := by
  rw [mirror_formula]
  have h1 : 1 ≤ Real.sqrt (d2 p q) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : 1 ≤ Real.sqrt (1+2*p.1) := Real.le_sqrt_of_sq_le (by linarith)
  refine le_trans (kiss_anti (Real.sqrt_le_sqrt
    (show d2 p q + 2*p.1 ≤ d2 p q + 4*p.1*q.1 by nlinarith))) ?_
  apply kiss_ratio h1 h2 (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  ring

/-- The kissing bound and the shallow-neighbour bound are visible premises. -/
theorem contact_bound {b H U V F : ℝ} (hb : 0 ≤ b) (hH : H ≤ (33/5))
    (hk : U+V ≤ 12-H) (hf : 0 ≤ F) (hf' : F ≤ 1) (hV : V ≤ F*U) :
    (27/5)*b*(1-F)/(1+F) ≤ b*((12-H-U-V) + U-V) := by
  rw [div_le_iff₀ (by linarith : 0 < 1+F)]
  have h1 : (27/5)*(1-F) ≤ (12-H-2*V)*(1+F) := by
    nlinarith only [hV, mul_le_mul_of_nonneg_left hk hf,
      mul_le_mul_of_nonneg_right hH (sub_nonneg.mpr hf')]
  nlinarith only [mul_le_mul_of_nonneg_left h1 hb]

theorem contact_sum (p : Point) (G : Finset Point) (hp : 0 ≤ p.1)
    (hG : ∀ q ∈ G, 1/2 ≤ q.1 ∧ 1 ≤ d2 p q) :
    (∑ q ∈ G, kiss (Real.sqrt (d2 p (mirror q)))) ≤
      factor p.1 * ∑ q ∈ G, kiss (Real.sqrt (d2 p q)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q hq => reflected_weight hp (hG q hq).1 (hG q hq).2
end Oler
