module

public import Oler.Angles
public import Oler.Reflection

/-! Lemma 3.2 for a finite shallow layer in axial coordinates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open Finset Real
namespace Angles

def radius (p q : Point) := √(d2 p q)
def vec (p q : Point) : ℂ := ⟨q.2 0 - p.2 0, q.2 1 - p.2 1⟩
def az (p q : Point) := (vec p q).arg
def vertical (p q : Point) := (q.1 - p.1)/radius p q
def horizontal (p q : Point) := ‖vec p q‖/radius p q

theorem coord (p q : Point) :
    d2 p q = (q.1-p.1)^2 + (q.2 0-p.2 0)^2 + (q.2 1-p.2 1)^2 := by
  rw [d2_comm,d2,EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,add_assoc]

theorem len {p q : Point} (h : 1 ≤ d2 p q) : 1 ≤ radius p q :=
  le_sqrt_of_sq_le (by linarith)
theorem r_sq {p q : Point} (h : 1 ≤ d2 p q) : radius p q ^ 2 = d2 p q :=
  sq_sqrt (by linarith)

theorem normed {p q : Point} (h : 1 ≤ d2 p q) :
    vertical p q ^ 2 + horizontal p q ^ 2 = 1 := by
  have hpos : 0 < radius p q := by linarith [len h]
  unfold vertical horizontal
  rw [div_pow,div_pow,← add_div,div_eq_iff (by positivity),one_mul, r_sq h, coord,
    Complex.sq_norm,Complex.normSq_apply]
  simp only [vec]
  ring

theorem heights {p q : Point} (h : 1 ≤ d2 p q)
    (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2) (hq : 0 ≤ q.1 ∧ q.1 ≤ 1/2) :
    -p.1 ≤ vertical p q ∧ vertical p q ≤ 1/2-p.1 := by
  have hl := len h
  have hpos : 0 < radius p q := by linarith
  unfold vertical
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> nlinarith [hp.1,hp.2,hq.1,hq.2]

theorem hmin {a u z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1/2)
    (hu : -z ≤ u ∧ u ≤ 1/2-z) (hu' : u^2+a^2=1) : 3/4 ≤ a^2 := by
  nlinarith [sq_nonneg (u+z),mul_nonneg (show 0 ≤ 1/2+u by linarith [hu.1,hz.2])
    (show 0 ≤ 1/2-u by linarith [hu.2,hz.1])]

theorem project {a b u v z E x : ℝ} (hz : 0 ≤ z ∧ z ≤ 1/2)
    (hu : -z ≤ u ∧ u ≤ 1/2-z) (hv : -z ≤ v ∧ v ≤ 1/2-z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu' : u^2+a^2=1) (hv' : v^2+b^2=1)
    (he : 0 ≤ E) (hd : u*v + a*b*x ≤ (1+E)/2) :
    x ≤ 3/5 + 2/3*E := by
  have hm : 3/4 ≤ a*b := by
    have h := mul_le_mul (hmin hz hu hu') (hmin hz hv hv') (by norm_num) (sq_nonneg a)
    nlinarith only [h,mul_nonneg ha hb]
  have h1 : (u-v)^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2+(u-v) by linarith [hu.1,hv.2])
      (show 0 ≤ 1/2-(u-v) by linarith [hu.2,hv.1])]
  have h2 : -1/16 ≤ u*v := by nlinarith only [sq_nonneg (u+v),h1]
  have h3 : u*v ≤ 1/4 := by
    nlinarith only [sq_nonneg (u-v),hu',hv',hmin hz hu hu',hmin hz hv hv']
  have h4 : 9*(a*b)^2-25*(1/2-u*v)^2 =
      11/4-9*(u-v)^2+7*u*v-16*(u*v)^2 := by
    rw [mul_pow,show a^2 = 1-u^2 by linarith,show b^2 = 1-v^2 by linarith]
    ring
  have h5 : 0 ≤ 9*(a*b)^2-25*(1/2-u*v)^2 := by
    rw [h4]
    nlinarith only [h1,mul_nonneg (show 0 ≤ 1/2-u*v by linarith)
      (show 0 ≤ 1+16*(u*v) by linarith)]
  have h6 : 1/2-u*v ≤ 3/5*(a*b) := by
    by_contra! hn
    nlinarith only [h5, mul_pos (show 0 < (1/2-u*v)-3/5*(a*b) by linarith)
      (show 0 < (1/2-u*v)+3/5*(a*b) by linarith)]
  apply le_of_mul_le_mul_left _ (show 0 < a*b by linarith)
  nlinarith only [h6,hd,mul_le_mul_of_nonneg_right hm he]

theorem components {p q : Point} (h : 1 ≤ d2 p q) :
    radius p q * vertical p q = q.1-p.1 ∧
    radius p q * horizontal p q * cos (az p q) = q.2 0-p.2 0 ∧
    radius p q * horizontal p q * sin (az p q) = q.2 1-p.2 1 := by
  have hh : radius p q ≠ 0 := by linarith [len h]
  unfold vertical horizontal az
  rw [mul_div_cancel₀ _ hh, mul_div_cancel₀ _ hh,Complex.norm_mul_cos_arg,
    Complex.norm_mul_sin_arg]
  exact ⟨rfl,rfl,rfl⟩

theorem dot {p q v : Point} (hq : 1 ≤ d2 p q) (hv : 1 ≤ d2 p v) (hs : 1 ≤ d2 q v) :
    vertical p q * vertical p v + horizontal p q * horizontal p v * cos (az p q - az p v)
      ≤ (1+((radius p q-1)+(radius p v-1)))/2 := by
  have hr := len hq
  have ht := len hv
  have h1 := r_sq hq
  have h2 := r_sq hv
  rw [coord] at hs h1 h2
  have h3 : 1 ≤ radius p q ^ 2 + radius p v ^ 2 - 2 *
      ((q.1-p.1)*(v.1-p.1) + (q.2 0-p.2 0)*(v.2 0-p.2 0) +
      (q.2 1-p.2 1)*(v.2 1-p.2 1)) := by
    rw [h1,h2]; linarith only [hs]
  obtain ⟨u,x,y⟩ := components hq
  obtain ⟨u',x',y'⟩ := components hv
  rw [← u,← u',← x,← x',← y,← y'] at h3
  rw [cos_sub]
  apply le_of_mul_le_mul_left _
    (mul_pos (show 0 < radius p q by linarith) (show 0 < radius p v by linarith))
  have h4 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ht))
    (show 0 ≤ radius p q + radius p v + 1 by linarith)
  linarith only [h3,h4]

theorem angle {p q v : Point} (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2)
    (hq' : 0 ≤ q.1 ∧ q.1 ≤ 1/2) (hv' : 0 ≤ v.1 ∧ v.1 ≤ 1/2)
    (hq : 1 ≤ d2 p q) (hv : 1 ≤ d2 p v) (hs : 1 ≤ d2 q v) :
    cos (az p q - az p v) ≤ 3/5+2/3*((radius p q-1)+(radius p v-1)) :=
  project hp (heights hq hp hq') (heights hv hp hv')
    (div_nonneg (norm_nonneg _) (sqrt_nonneg _)) (div_nonneg (norm_nonneg _) (sqrt_nonneg _))
    (normed hq) (normed hv) (add_nonneg (sub_nonneg.mpr (len hq))
      (sub_nonneg.mpr (len hv))) (dot hq hv hs)

theorem short {p : Point} (s : Finset Point) (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2)
    (pack : Packing s) (h : ∀ q ∈ s, (0 ≤ q.1 ∧ q.1 ≤ 1/2) ∧ 1 ≤ d2 p q)
    (hr : ∀ q ∈ s, radius p q ≤ 63/50) :
    ∑ q ∈ s, kiss (radius p q) ≤ 33/5 := by
  classical
  let ε := fun q => radius p q - 1
  have he (q) (hq : q ∈ s) : 0 ≤ ε q := sub_nonneg.mpr (len (h q hq).2)
  have hsum : ∑ q ∈ s, kiss (radius p q) =
      (s.card:ℝ) - (∑ q ∈ s, ε q)/(13/50) := by
    calc
      _ = ∑ q ∈ s, (1 - ε q / (13/50)) := by
        refine sum_congr rfl fun q hq => ?_
        unfold kiss
        rw [max_eq_right (div_nonneg (sub_nonneg.mpr (hr q hq)) (by norm_num))]
        unfold ε; ring
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div]
  have hb (q) : -π ≤ az p q ∧ az p q ≤ π :=
    ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  have hc (q) (hq : q ∈ s) (v) (hv : v ∈ s) (hne : q ≠ v) :
      cos (az p q - az p v) ≤ 3/5+2/3*(ε q+ε v) :=
    angle hp (h q hq).1 (h v hv).1 (h q hq).2 (h v hv).2 (pack hq hv hne)
  rw [hsum]
  by_contra! hn
  have hs : 0 ≤ ∑ q ∈ s, ε q := sum_nonneg he
  have hm : 7 ≤ s.card := by
    by_contra! h'
    have hh : (s.card:ℝ) ≤ 6 := by exact_mod_cast (show s.card ≤ 6 by omega)
    linarith
  by_cases h7 : s.card = 7
  · have h7' : (s.card:ℝ) = 7 := by exact_mod_cast h7
    have hg := cyclic s (az p) ε (927/1000) (94/100) (by omega) hb (by
      intro q hq v hv hne g h0 hg
      apply narrow h0 (add_nonneg (he q hq) (he v hv)) _ (hg.le.trans (hc q hq v hv hne))
      have hsub : ({q,v} : Finset Point) ⊆ s := by
        intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact hq
        · rw [mem_singleton.mp hi]; exact hv
      have hx := sum_le_sum_of_subset_of_nonneg (f := ε) hsub (fun i hi _ => he i hi)
      rw [sum_pair hne] at hx
      linarith only [hx,hn,h7'])
    linarith only [pi_bounds.2,hg,h7',hn]
  · have h8 : (8:ℝ) ≤ s.card := by exact_mod_cast (show 8 ≤ s.card by omega)
    have hg := cyclic s (az p) ε (92/100) (12/10) (by omega) hb (by
      intro q hq v hv hne g h0 hg
      apply wide h0 (add_nonneg (he q hq) (he v hv)) _ (hg.le.trans (hc q hq v hv hne))
      unfold ε; linarith only [hr q hq,hr v hv])
    linarith only [pi_bounds.2,hg,h8,hn]

end Angles

/-- Lemma 3.2. All other shallow points may be included. Sites beyond the
cutoff contribute exactly zero. No initial ordering of the sites is needed. -/
theorem shallow_kissing {p : Point} (s : Finset Point) (hp : 0 ≤ p.1 ∧ p.1 ≤ 1/2)
    (pack : Packing s) (h : ∀ q ∈ s, (0 ≤ q.1 ∧ q.1 ≤ 1/2) ∧ 1 ≤ d2 p q) :
    ∑ q ∈ s, kiss (√(d2 p q)) ≤ 33/5 := by
  let t := s.filter fun q => Angles.radius p q ≤ 63/50
  have ht : t ⊆ s := filter_subset _ _
  have he : ∑ q ∈ t, kiss (Angles.radius p q) = ∑ q ∈ s, kiss (√(d2 p q)) := by
    apply sum_subset ht
    intro q hq hqt
    have hh : 63/50 ≤ Angles.radius p q :=
      le_of_not_ge (fun hle => hqt (mem_filter.mpr ⟨hq,hle⟩))
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (by norm_num))
  rw [← he]
  exact Angles.short t hp (fun _ hx _ hy => pack (ht hx) (ht hy))
    (fun q hq => h q (ht hq)) (fun _ hq => (mem_filter.mp hq).2)
end Oler
