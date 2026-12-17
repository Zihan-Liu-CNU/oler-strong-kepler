/-
  Kepler.Text.Local.PentHexDirect.Poly5Base

  Compact finite-dimensional feasible manifold `Poly5 d_min ⊆ (Fin 5 → V3)`,
  exact angle-sum / ear-slicing identities on `Poly5`, continuity of `tau5`,
  and existence of a lexicographic minimizer `(tau5 v, bbIndex5 v)` via
  `IsCompact.exists_isMinOn`.

  Zero `sorry`, zero `native_decide`, zero imports from `LocalAuto*`.
-/
module

public import Kepler.Text.Local.PentHexDirect.GeomTri
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

open Kepler.Geom Kepler.Text

namespace Kepler.Text.Local.PentHexDirect

/-! ## 1. 2D Angle-Sum Non-Crossing Lemma in `a^\perp` -/

/-- Exact cosine/sine of `dihTri a b c` when `0 ≤ det3 a b c`. -/
lemma cos_sin_dihTri {a b c : V3}
    (ha : 0 < ‖a‖) (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖)
    (hdet : 0 ≤ det3 a b c) :
    Real.cos (dihTri a b c) = dot3 (cross3 a b) (cross3 a c) / (‖cross3 a b‖ * ‖cross3 a c‖) ∧
    Real.sin (dihTri a b c) = (‖a‖ * det3 a b c) / (‖cross3 a b‖ * ‖cross3 a c‖) := by
  have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖b‖^2) (‖c‖^2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2)
  rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4,
      ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
  have hsq : dot3 (cross3 a b) (cross3 a c) ^ 2 ≤ (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 := by nlinarith
  have hpos := mul_pos hab hac
  have hcos : Real.cos (dihTri a b c) =
      dot3 (cross3 a b) (cross3 a c) / (‖cross3 a b‖ * ‖cross3 a c‖) := by
    rw [dihTri_eq_arccos hab hac, Real.cos_arccos]
    · rw [le_div_iff₀ hpos]; nlinarith
    · rw [div_le_iff₀ hpos]; nlinarith
  have h0 : 0 ≤ dihTri a b c := by rw [dihTri_eq_arccos hab hac]; exact Real.arccos_nonneg _
  have hπ : dihTri a b c ≤ Real.pi := by rw [dihTri_eq_arccos hab hac]; exact Real.arccos_le_pi _
  have hsin : Real.sin (dihTri a b c) = (‖a‖ * det3 a b c) / (‖cross3 a b‖ * ‖cross3 a c‖) := by
    have hnn1 : 0 ≤ Real.sin (dihTri a b c) := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
    have hnn2 : 0 ≤ (‖a‖ * det3 a b c) / (‖cross3 a b‖ * ‖cross3 a c‖) := by positivity
    have hss : Real.sin (dihTri a b c) ^ 2 =
        ((‖a‖ * det3 a b c) / (‖cross3 a b‖ * ‖cross3 a c‖)) ^ 2 := by
      rw [Real.sin_sq, hcos, div_pow, div_pow]
      field_simp [hab.ne', hac.ne']
      linarith
    nlinarith
  exact ⟨hcos, hsin⟩

/-- Polynomial identity for angle-sum `sin` of two adjacent sectors in `a^\perp`. -/
lemma sin_add_cross_id (a b c d : V3) :
    ‖cross3 a c‖ ^ 2 * det3 a b d =
      det3 a b c * dot3 (cross3 a c) (cross3 a d) +
      dot3 (cross3 a b) (cross3 a c) * det3 a c d := by
  rw [norm_sq_v3 (cross3 a c)]
  unfold det3 dot3; simp [cross3]; ring

/-- Polynomial identity for angle-sum `cos` of two adjacent sectors in `a^\perp`. -/
lemma cos_add_cross_id (a b c d : V3) :
    ‖cross3 a c‖ ^ 2 * dot3 (cross3 a b) (cross3 a d) =
      dot3 (cross3 a b) (cross3 a c) * dot3 (cross3 a c) (cross3 a d) -
      ‖a‖ ^ 2 * det3 a b c * det3 a c d := by
  rw [norm_sq_v3 (cross3 a c), norm_sq_v3 a]
  unfold det3 dot3; simp [cross3]; ring

/-- Exact `cos` and `sin` of a 2-step sum `dihTri a b c + dihTri a c d`. -/
lemma cos_sin_dihTri_add2 {a b c d : V3}
    (ha : 0 < ‖a‖)
    (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖) (had : 0 < ‖cross3 a d‖)
    (h1 : 0 ≤ det3 a b c) (h2 : 0 ≤ det3 a c d) :
    Real.cos (dihTri a b c + dihTri a c d) =
      dot3 (cross3 a b) (cross3 a d) / (‖cross3 a b‖ * ‖cross3 a d‖) ∧
    Real.sin (dihTri a b c + dihTri a c d) =
      (‖a‖ * det3 a b d) / (‖cross3 a b‖ * ‖cross3 a d‖) := by
  obtain ⟨hc1, hs1⟩ := cos_sin_dihTri ha hab hac h1
  obtain ⟨hc2, hs2⟩ := cos_sin_dihTri ha hac had h2
  constructor
  · rw [Real.cos_add, hc1, hc2, hs1, hs2]
    field_simp [hab.ne', hac.ne', had.ne']
    linarith [cos_add_cross_id a b c d]
  · rw [Real.sin_add, hc1, hc2, hs1, hs2]
    field_simp [hab.ne', hac.ne', had.ne']
    linear_combination (sin_add_cross_id a b c d).symm

/-- Exact `sin` of a 3-step sum `dihTri a b c + dihTri a c d + dihTri a d e`! -/
lemma sin_dihTri_add3 {a b c d e : V3}
    (ha : 0 < ‖a‖)
    (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖)
    (had : 0 < ‖cross3 a d‖) (hae : 0 < ‖cross3 a e‖)
    (h1 : 0 ≤ det3 a b c) (h2 : 0 ≤ det3 a c d) (h3 : 0 ≤ det3 a d e) :
    Real.sin (dihTri a b c + dihTri a c d + dihTri a d e) =
      (‖a‖ * det3 a b e) / (‖cross3 a b‖ * ‖cross3 a e‖) := by
  obtain ⟨hc12, hs12⟩ := cos_sin_dihTri_add2 ha hab hac had h1 h2
  obtain ⟨hc3, hs3⟩ := cos_sin_dihTri ha had hae h3
  rw [Real.sin_add, hs12, hc12, hc3, hs3]
  field_simp [hab.ne', had.ne', hae.ne']
  linear_combination (sin_add_cross_id a b d e).symm

/-- **Angle-Sum Non-Crossing Lemma**:
If `0 ≤ det3` on the 3 consecutive sectors AND `0 ≤ det3 a b e`, and the 3-step sum
is strictly `< 2 * π`, then it is AUTOMATICALLY `≤ π`! -/
theorem angle_sum3_le_pi_of_lt_two_pi {a b c d e : V3}
    (ha : 0 < ‖a‖)
    (hab : 0 < ‖cross3 a b‖) (hac : 0 < ‖cross3 a c‖)
    (had : 0 < ‖cross3 a d‖) (hae : 0 < ‖cross3 a e‖)
    (h1 : 0 ≤ det3 a b c) (h2 : 0 ≤ det3 a c d) (h3 : 0 ≤ det3 a d e)
    (hbe : 0 ≤ det3 a b e)
    (hlt : dihTri a b c + dihTri a c d + dihTri a d e < 2 * Real.pi) :
    dihTri a b c + dihTri a c d + dihTri a d e ≤ Real.pi := by
  by_contra hgt
  set θ := dihTri a b c + dihTri a c d + dihTri a d e
  have hgt' : Real.pi < θ := lt_of_not_ge hgt
  have hneg : Real.sin θ < 0 := by
    have hpos : 0 < Real.sin (θ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hshift : Real.sin θ = -Real.sin (θ - Real.pi) := by
      have := Real.sin_add_pi (θ - Real.pi)
      rw [sub_add_cancel] at this
      exact this
    linarith
  have hnn : 0 ≤ Real.sin θ := by
    dsimp only [θ]
    rw [sin_dihTri_add3 ha hab hac had hae h1 h2 h3]
    positivity
  linarith

/-! ## 2. Compact Feasible Manifold `Poly5 d_min ⊆ (Fin 5 → V3)` -/

/-- Strict cyclic ordering of 3 indices on `Fin 5`: `(b - a).val ∈ {1,2,3}`, `(b - a).val < (c - a).val`. -/
def IsCyclic5 (a b c : Fin 5) : Prop :=
  0 < (b - a).val ∧ (b - a).val < (c - a).val

/-- Three-sector fan angle sum at vertex `i` of a 5-gon. -/
noncomputable def poly5Angle (v : Fin 5 → V3) (i : Fin 5) : ℝ :=
  dihTri (v i) (v (i + 1)) (v (i + 2)) +
  dihTri (v i) (v (i + 2)) (v (i + 3)) +
  dihTri (v i) (v (i + 3)) (v (i + 4))

/-- Per-edge upper bound on `Fin 5`: edge `0` (`dist (v 0) (v 1)`) has upper bound `e0_hi`,
while edges `1, 2, 3, 4` have upper bound `2.52`. -/
def edgeHi5 (e0_hi : ℝ) (i : Fin 5) : ℝ :=
  if i = 0 then e0_hi else 2.52

lemma edgeHi5_252 (i : Fin 5) : edgeHi5 2.52 i = 2.52 := by
  unfold edgeHi5; simp

lemma edgeHi5_le {e0_hi : ℝ} (he : e0_hi ≤ 3.01) (i : Fin 5) : edgeHi5 e0_hi i ≤ 3.01 := by
  unfold edgeHi5; split_ifs <;> linarith

lemma edgeHi5_ge {e0_hi : ℝ} (he : 2.52 ≤ e0_hi) (i : Fin 5) : 2.52 ≤ edgeHi5 e0_hi i := by
  unfold edgeHi5; split_ifs <;> linarith

/-- Compact feasible manifold of convex 5-gons in `ballAnnulus` with edge `0 ∈ [2, e0_hi]`,
edges `1..4 ∈ [2, 2.52]`, and diagonals `≥ d_min`. -/
def Poly5G (e0_hi d_min : ℝ) : Set (Fin 5 → V3) :=
  { v | (∀ i : Fin 5, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52) ∧
        (∀ i : Fin 5, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ edgeHi5 e0_hi i) ∧
        (∀ i : Fin 5, d_min ≤ dist (v i) (v (i + 2))) ∧
        (∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (v a) (v b) (v c)) ∧
        (∀ i : Fin 5, poly5Angle v i ≤ Real.pi) }

/-- Standard 5-gon feasible manifold (`e0_hi = 2.52`). -/
abbrev Poly5 (d_min : ℝ) : Set (Fin 5 → V3) := Poly5G 2.52 d_min

/-- Prolonged 5-gon feasible manifold (`e0_hi = 3.01, d_min = 2.52`). -/
abbrev Poly5Pro : Set (Fin 5 → V3) := Poly5G 3.01 2.52

/-- Linear weight `rhoV y = 1 + const1 * (y - 2) / 0.52` (matches `LocalAuto1.rhoFun`). -/
noncomputable def rhoV (y : ℝ) : ℝ :=
  1 + const1 * (y - 2) / (2.52 - 2)

/-- `sol0V = solY 2 2 2 2 2 2`. -/
noncomputable def sol0V : ℝ := solY 2 2 2 2 2 2

/-- Objective functional `tau5 v = ∑ i, rhoV ‖v i‖ * poly5Angle v i - 3 * (π + sol0V)`. -/
noncomputable def tau5 (v : Fin 5 → V3) : ℝ :=
  (∑ i : Fin 5, rhoV ‖v i‖ * poly5Angle v i) - 3 * (Real.pi + sol0V)

/-- Number of active `= 2` perimeter edges (direct `Fin 5` version of `BBindex`). -/
noncomputable def bbIndex5 (v : Fin 5 → V3) : ℕ :=
  letI := Classical.propDecidable
  (Finset.univ.filter (fun i : Fin 5 => dist (v i) (v (i + 1)) = 2)).card

/-! ## 3. Pairwise Non-Collinearity and Exact Triangulation on `Poly5G` -/

lemma fin5_ne_cases (i j : Fin 5) (hij : i ≠ j) :
    j = i + 1 ∨ j = i + 2 ∨ i = j + 2 ∨ i = j + 1 := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Law of cosines in `V3`: `dist a b ^ 2 = ‖a‖^2 + ‖b‖^2 - 2 * dot3 a b`. -/
lemma dist_sq_eq_dot3 (a b : V3) : dist a b ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * dot3 a b := by
  rw [dist_eq_norm, ← dot3_self, ← dot3_self, ← dot3_self,
      dot3_sub_left, dot3_sub_right, dot3_sub_right, dot3_comm b a]; ring

/-- Pure vector-algebra non-collinearity for a 2-step chain with one edge `≤ 3.01`
and one edge `≤ 2.52` (and chord `≥ 2`). Zero trig! -/
lemma cross3_pos_of_two_step_301 {a b c : V3}
    (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52)
    (hb1 : 2 ≤ ‖b‖) (_hb2 : ‖b‖ ≤ 2.52)
    (hc1 : 2 ≤ ‖c‖) (hc2 : ‖c‖ ≤ 2.52)
    (hab : dist a b ≤ 3.01) (hbc : dist b c ≤ 2.52) (hac : 2 ≤ dist a c) :
    0 < ‖cross3 a c‖ := by
  by_contra hle
  have h0 : ‖cross3 a c‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
  have hups0 : upsX (‖a‖ ^ 2) (‖c‖ ^ 2) (dist a c ^ 2) = 0 := by
    have h4 := four_norm_cross3_sq_eq_upsX a c
    rw [h0] at h4; linarith
  have hfac : upsX (‖a‖ ^ 2) (‖c‖ ^ 2) (dist a c ^ 2) =
      (‖a‖ + ‖c‖ + dist a c) * (‖a‖ + ‖c‖ - dist a c) *
      (‖a‖ - ‖c‖ + dist a c) * (-‖a‖ + ‖c‖ + dist a c) := by unfold upsX; ring
  rw [hfac] at hups0
  have h1 : 0 < ‖a‖ + ‖c‖ + dist a c := by linarith
  have h3 : 0 < ‖a‖ - ‖c‖ + dist a c := by linarith
  have h4 : 0 < -‖a‖ + ‖c‖ + dist a c := by linarith
  have hanti : dist a c = ‖a‖ + ‖c‖ := by
    rcases mul_eq_zero.mp hups0 with h123 | h40
    · rcases mul_eq_zero.mp h123 with h12 | h30
      · rcases mul_eq_zero.mp h12 with h10 | h20
        · linarith
        · linarith
      · linarith
    · linarith
  have hdot_ac : dot3 a c = -(‖a‖ * ‖c‖) := by
    have hlaw := dist_sq_eq_dot3 a c
    rw [hanti] at hlaw; linarith
  have hlin_zero : ‖c‖ • a + ‖a‖ • c = 0 := by
    have hsq : ‖‖c‖ • a + ‖a‖ • c‖ ^ 2 = 0 := by
      rw [← dot3_self]
      have hexp : dot3 (‖c‖ • a + ‖a‖ • c) (‖c‖ • a + ‖a‖ • c) =
          ‖c‖ ^ 2 * dot3 a a + 2 * ‖a‖ * ‖c‖ * dot3 a c + ‖a‖ ^ 2 * dot3 c c := by
        unfold dot3; simp; ring
      rw [hexp, dot3_self a, dot3_self c, hdot_ac]; ring
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (‖c‖ • a + ‖a‖ • c)])
  have hdot_b : ‖c‖ * dot3 a b + ‖a‖ * dot3 c b = 0 := by
    have h0b : dot3 (‖c‖ • a + ‖a‖ • c) b = 0 := by
      rw [hlin_zero]; unfold dot3; simp
    have hexp : dot3 (‖c‖ • a + ‖a‖ • c) b = ‖c‖ * dot3 a b + ‖a‖ * dot3 c b := by
      unfold dot3; simp; ring
    linarith
  have hd_ab : ‖a‖ ^ 2 + ‖b‖ ^ 2 - 9.0601 ≤ 2 * dot3 a b := by
    have hlaw := dist_sq_eq_dot3 a b
    have hsq : dist a b ^ 2 ≤ 9.0601 := by nlinarith [dist_nonneg (x := a) (y := b)]
    linarith
  have hd_cb : ‖c‖ ^ 2 + ‖b‖ ^ 2 - 6.3504 ≤ 2 * dot3 c b := by
    have hlaw := dist_sq_eq_dot3 c b
    rw [dist_comm] at hlaw
    have hsq : dist b c ^ 2 ≤ 6.3504 := by nlinarith [dist_nonneg (x := b) (y := c)]
    linarith
  have hcomb : ‖c‖ * (‖a‖ ^ 2 + ‖b‖ ^ 2 - 9.0601) + ‖a‖ * (‖c‖ ^ 2 + ‖b‖ ^ 2 - 6.3504) ≤ 0 := by
    have h1' : ‖c‖ * (‖a‖ ^ 2 + ‖b‖ ^ 2 - 9.0601) ≤ ‖c‖ * (2 * dot3 a b) :=
      mul_le_mul_of_nonneg_left hd_ab (by linarith)
    have h2' : ‖a‖ * (‖c‖ ^ 2 + ‖b‖ ^ 2 - 6.3504) ≤ ‖a‖ * (2 * dot3 c b) :=
      mul_le_mul_of_nonneg_left hd_cb (by linarith)
    linarith
  have hpos : 0 < ‖c‖ * (‖a‖ ^ 2 + 4 - 9.0601) + ‖a‖ * (‖c‖ ^ 2 + 4 - 6.3504) := by
    have hx : 0 ≤ (‖a‖ - 2) * (‖c‖ - 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [ha1, hc1, hx]
  have hb4 : 4 ≤ ‖b‖ ^ 2 := by nlinarith only [hb1]
  nlinarith only [hcomb, hpos, hb4, ha1, hc1]

lemma cross3_pos_of_bounds_G {e0_hi d_min : ℝ} (he_hi : e0_hi ≤ 3.01) (hd : 2 ≤ d_min)
    {v : Fin 5 → V3}
    (hnorm : ∀ i : Fin 5, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52)
    (hedge : ∀ i : Fin 5, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ edgeHi5 e0_hi i)
    (hdiag : ∀ i : Fin 5, d_min ≤ dist (v i) (v (i + 2)))
    {i j : Fin 5} (hij : i ≠ j) : 0 < ‖cross3 (v i) (v j)‖ := by
  have hedge301 : ∀ k : Fin 5, dist (v k) (v (k + 1)) ≤ 3.01 :=
    fun k => le_trans (hedge k).2 (edgeHi5_le he_hi k)
  have htwo : ∀ k : Fin 5, 0 < ‖cross3 (v k) (v (k + 2))‖ := by
    intro k
    have hk12 : k + 1 + 1 = k + 2 := by rw [add_assoc]; rfl
    by_cases hk0 : k = 0
    · have h1ne : k + 1 ≠ 0 := by subst hk0; decide
      have h12 : dist (v (k + 1)) (v (k + 2)) ≤ 2.52 := by
        rw [← hk12]; have := (hedge (k + 1)).2; unfold edgeHi5 at this; simpa [h1ne] using this
      exact cross3_pos_of_two_step_301 (hnorm k).1 (hnorm k).2 (hnorm (k + 1)).1 (hnorm (k + 1)).2
        (hnorm (k + 2)).1 (hnorm (k + 2)).2 (hedge301 k) h12 (le_trans hd (hdiag k))
    · have hk252 : dist (v k) (v (k + 1)) ≤ 2.52 := by
        have := (hedge k).2; unfold edgeHi5 at this; simpa [hk0] using this
      have h12 : dist (v (k + 1)) (v (k + 2)) ≤ 3.01 := by
        rw [← hk12]; exact hedge301 (k + 1)
      have hrev := cross3_pos_of_two_step_301 (hnorm (k + 2)).1 (hnorm (k + 2)).2
        (hnorm (k + 1)).1 (hnorm (k + 1)).2 (hnorm k).1 (hnorm k).2
        (by rw [dist_comm]; exact h12) (by rw [dist_comm]; exact hk252)
        (by rw [dist_comm]; exact le_trans hd (hdiag k))
      rwa [cross3_anticomm, norm_neg] at hrev
  rcases fin5_ne_cases i j hij with h | h | h | h
  · rw [h]
    have hups := upsX_pos_of_edge_301 (hnorm i).1 (hnorm i).2 (hnorm (i + 1)).1 (hnorm (i + 1)).2
      (hedge i).1 (hedge301 i)
    have h4 := four_norm_cross3_sq_eq_upsX (v i) (v (i + 1))
    have hsq : 0 < ‖cross3 (v i) (v (i + 1))‖ ^ 2 := by
      have : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
      simp only [this] at hups; linarith
    nlinarith [norm_nonneg (cross3 (v i) (v (i + 1)))]
  · rw [h]; exact htwo i
  · rw [h, cross3_anticomm, norm_neg]; exact htwo j
  · rw [h, cross3_anticomm, norm_neg]
    have hups := upsX_pos_of_edge_301 (hnorm j).1 (hnorm j).2 (hnorm (j + 1)).1 (hnorm (j + 1)).2
      (hedge j).1 (hedge301 j)
    have h4 := four_norm_cross3_sq_eq_upsX (v j) (v (j + 1))
    have hsq : 0 < ‖cross3 (v j) (v (j + 1))‖ ^ 2 := by
      have : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
      simp only [this] at hups; linarith
    nlinarith [norm_nonneg (cross3 (v j) (v (j + 1)))]

lemma cross3_pos_of_bounds {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 5 → V3}
    (hnorm : ∀ i : Fin 5, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52)
    (hedge : ∀ i : Fin 5, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52)
    (hdiag : ∀ i : Fin 5, d_min ≤ dist (v i) (v (i + 2)))
    {i j : Fin 5} (hij : i ≠ j) : 0 < ‖cross3 (v i) (v j)‖ :=
  cross3_pos_of_bounds_G (e0_hi := 2.52) (by norm_num) hd hnorm
    (fun i => by rw [edgeHi5_252]; exact hedge i) hdiag hij

/-- Every pair of distinct vertices in `Poly5G` has strictly positive `‖cross3 (v i) (v j)‖`! -/
theorem poly5G_cross3_pos {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min)
    {i j : Fin 5} (hij : i ≠ j) : 0 < ‖cross3 (v i) (v j)‖ :=
  cross3_pos_of_bounds_G he hd hv.1 hv.2.1 hv.2.2.1 hij

theorem poly5_cross3_pos {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 5 → V3} (hv : v ∈ Poly5 d_min)
    {i j : Fin 5} (hij : i ≠ j) : 0 < ‖cross3 (v i) (v j)‖ :=
  poly5G_cross3_pos (by norm_num) hd hv hij

/-- Helper: cyclic index checks on `Fin 5`. -/
lemma isCyclic5_shift (i : Fin 5) (a b : Fin 5) (h : 0 < a.val ∧ a.val < b.val) :
    IsCyclic5 i (i + a) (i + b) := by
  unfold IsCyclic5
  simpa [add_sub_cancel_left] using h

lemma fin5_ne_add (i : Fin 5) {k : Fin 5} (hk : k ≠ 0) : i ≠ i + k := by
  intro h
  have : k = 0 := by
    have := congrArg (fun x => x - i) h
    simpa using this.symm
  exact hk this

/-- On `Poly5G`, `poly5Angle v i = dihTri (v i) (v (i + 1)) (v (i + 4))`! -/
theorem poly5Angle_eq_dihTri_adj_G {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (i : Fin 5) :
    poly5Angle v i = dihTri (v i) (v (i + 1)) (v (i + 4)) := by
  have ha : 0 < ‖v i‖ := by linarith [(hv.1 i).1]
  have h1 := poly5G_cross3_pos he hd hv (fin5_ne_add i (by decide : (1 : Fin 5) ≠ 0))
  have h2 := poly5G_cross3_pos he hd hv (fin5_ne_add i (by decide : (2 : Fin 5) ≠ 0))
  have h3 := poly5G_cross3_pos he hd hv (fin5_ne_add i (by decide : (3 : Fin 5) ≠ 0))
  have h4 := poly5G_cross3_pos he hd hv (fin5_ne_add i (by decide : (4 : Fin 5) ≠ 0))
  have hd12 : 0 ≤ det3 (v i) (v (i + 1)) (v (i + 2)) := hv.2.2.2.1 _ _ _ (isCyclic5_shift i 1 2 (by decide))
  have hd23 : 0 ≤ det3 (v i) (v (i + 2)) (v (i + 3)) := hv.2.2.2.1 _ _ _ (isCyclic5_shift i 2 3 (by decide))
  have hd13 : 0 ≤ det3 (v i) (v (i + 1)) (v (i + 3)) := hv.2.2.2.1 _ _ _ (isCyclic5_shift i 1 3 (by decide))
  have hd34 : 0 ≤ det3 (v i) (v (i + 3)) (v (i + 4)) := hv.2.2.2.1 _ _ _ (isCyclic5_shift i 3 4 (by decide))
  have hle := hv.2.2.2.2 i
  have h34_nn : 0 ≤ dihTri (v i) (v (i + 3)) (v (i + 4)) := by
    rw [dihTri_eq_arccos h3 h4]; exact Real.arccos_nonneg _
  have h123 : dihTri (v i) (v (i + 1)) (v (i + 3)) =
      dihTri (v i) (v (i + 1)) (v (i + 2)) + dihTri (v i) (v (i + 2)) (v (i + 3)) :=
    dihTri_add_of_det3_nonneg ha h1 h2 h3 hd12 hd23 (by unfold poly5Angle at hle; linarith)
  have h134 : dihTri (v i) (v (i + 1)) (v (i + 4)) =
      dihTri (v i) (v (i + 1)) (v (i + 3)) + dihTri (v i) (v (i + 3)) (v (i + 4)) :=
    dihTri_add_of_det3_nonneg ha h1 h3 h4 hd13 hd34 (by unfold poly5Angle at hle; linarith)
  unfold poly5Angle
  linarith

theorem poly5Angle_eq_dihTri_adj {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 5 → V3}
    (hv : v ∈ Poly5 d_min) (i : Fin 5) :
    poly5Angle v i = dihTri (v i) (v (i + 1)) (v (i + 4)) :=
  poly5Angle_eq_dihTri_adj_G (by norm_num) hd hv i

/-- On `Poly5G`, `tauTri a b c = rhoV ‖a‖ * dihTri a b c + rhoV ‖b‖ * dihTri b c a + rhoV ‖c‖ * dihTri c a b - (π + sol0V)`! -/
theorem tauTri_eq_rho_sum (a b c : V3) :
    tauTri a b c =
      rhoV ‖a‖ * dihTri a b c + rhoV ‖b‖ * dihTri b c a + rhoV ‖c‖ * dihTri c a b -
        (Real.pi + sol0V) := by
  unfold tauTri taum solY lnazim ly rhoV sol0V dihTri const1
  have h52 : (2.52 : ℝ) - 2 ≠ 0 := by norm_num
  have h1 : ∀ y : ℝ, 1 + solY 2 2 2 2 2 2 / Real.pi * (y - 2) / (2.52 - 2) =
      (1 + solY 2 2 2 2 2 2 / Real.pi) - (solY 2 2 2 2 2 2 / Real.pi) * (1 + (y - 2) * (0 - 1) / (2.52 - 2)) := by
    intro y; field_simp [h52]; ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd_ab : dist b a = dist a b := dist_comm b a
  have hd_ac : dist c a = dist a c := dist_comm c a
  have hd_bc : dist c b = dist b c := dist_comm c b
  rw [h1 ‖a‖, h1 ‖b‖, h1 ‖c‖, hd_ab, hd_ac, hd_bc]
  field_simp [hpi]
  ring

/-- **Exact Ear-Slicing Identity on `Poly5G`**! -/
theorem tau5_eq_ear_add_rest_G {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (k : Fin 5) :
    tau5 v = tauTri (v k) (v (k + 1)) (v (k + 4)) +
      (rhoV ‖v (k + 1)‖ * dihTri (v (k + 1)) (v (k + 2)) (v (k + 4)) +
       rhoV ‖v (k + 2)‖ * dihTri (v (k + 2)) (v (k + 3)) (v (k + 1)) +
       rhoV ‖v (k + 3)‖ * dihTri (v (k + 3)) (v (k + 4)) (v (k + 2)) +
       rhoV ‖v (k + 4)‖ * dihTri (v (k + 4)) (v (k + 1)) (v (k + 3)) -
       2 * (Real.pi + sol0V)) := by
  have hsum : (∑ i : Fin 5, rhoV ‖v i‖ * poly5Angle v i) =
      rhoV ‖v k‖ * poly5Angle v k +
      rhoV ‖v (k + 1)‖ * poly5Angle v (k + 1) +
      rhoV ‖v (k + 2)‖ * poly5Angle v (k + 2) +
      rhoV ‖v (k + 3)‖ * poly5Angle v (k + 3) +
      rhoV ‖v (k + 4)‖ * poly5Angle v (k + 4) := by
    have hbij : (∑ i : Fin 5, rhoV ‖v i‖ * poly5Angle v i) =
        ∑ j : Fin 5, rhoV ‖v (k + j)‖ * poly5Angle v (k + j) :=
      (Equiv.sum_comp (Equiv.addLeft k) (fun i => rhoV ‖v i‖ * poly5Angle v i)).symm
    rw [hbij, Fin.sum_univ_five]
    simp only [add_zero]
  have ha0 : poly5Angle v k = dihTri (v k) (v (k + 1)) (v (k + 4)) :=
    poly5Angle_eq_dihTri_adj_G he hd hv k
  have ha2 : poly5Angle v (k + 2) = dihTri (v (k + 2)) (v (k + 3)) (v (k + 1)) := by
    rw [poly5Angle_eq_dihTri_adj_G he hd hv (k + 2)]
    have h21 : k + 2 + 1 = k + 3 := by fin_cases k <;> decide
    have h24 : k + 2 + 4 = k + 1 := by fin_cases k <;> decide
    rw [h21, h24]
  have ha3 : poly5Angle v (k + 3) = dihTri (v (k + 3)) (v (k + 4)) (v (k + 2)) := by
    rw [poly5Angle_eq_dihTri_adj_G he hd hv (k + 3)]
    have h31 : k + 3 + 1 = k + 4 := by fin_cases k <;> decide
    have h34 : k + 3 + 4 = k + 2 := by fin_cases k <;> decide
    rw [h31, h34]
  have ha1 : poly5Angle v (k + 1) =
      dihTri (v (k + 1)) (v (k + 2)) (v (k + 4)) + dihTri (v (k + 1)) (v (k + 4)) (v k) := by
    have h12 : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
    have h14 : k + 1 + 3 = k + 4 := by fin_cases k <;> decide
    have h10 : k + 1 + 4 = k := by fin_cases k <;> decide
    have hna : 0 < ‖v (k + 1)‖ := by linarith [(hv.1 (k + 1)).1]
    have hc1 := poly5G_cross3_pos he hd hv (fin5_ne_add (k + 1) (by decide : (1 : Fin 5) ≠ 0))
    have hc2 := poly5G_cross3_pos he hd hv (fin5_ne_add (k + 1) (by decide : (2 : Fin 5) ≠ 0))
    have hc3 := poly5G_cross3_pos he hd hv (fin5_ne_add (k + 1) (by decide : (3 : Fin 5) ≠ 0))
    have hc4 := poly5G_cross3_pos he hd hv (fin5_ne_add (k + 1) (by decide : (4 : Fin 5) ≠ 0))
    have hd12 := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 1) 1 2 (by decide))
    have hd23 := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 1) 2 3 (by decide))
    have hle := hv.2.2.2.2 (k + 1)
    have h34_nn : 0 ≤ dihTri (v (k + 1)) (v (k + 1 + 3)) (v (k + 1 + 4)) := by
      rw [dihTri_eq_arccos hc3 hc4]; exact Real.arccos_nonneg _
    have hadd := dihTri_add_of_det3_nonneg hna hc1 hc2 hc3 hd12 hd23 (by unfold poly5Angle at hle; linarith)
    unfold poly5Angle
    rw [← hadd, h12, h14, h10]
  have ha4 : poly5Angle v (k + 4) =
      dihTri (v (k + 4)) (v k) (v (k + 1)) + dihTri (v (k + 4)) (v (k + 1)) (v (k + 3)) := by
    have h40 : k + 4 + 1 = k := by fin_cases k <;> decide
    have h41 : k + 4 + 2 = k + 1 := by fin_cases k <;> decide
    have h43 : k + 4 + 4 = k + 3 := by fin_cases k <;> decide
    have hna : 0 < ‖v (k + 4)‖ := by linarith [(hv.1 (k + 4)).1]
    have hc1 := poly5G_cross3_pos he hd hv (fin5_ne_add (k + 4) (by decide : (1 : Fin 5) ≠ 0))
    have hc2 := poly5G_cross3_pos he hd hv (fin5_ne_add (k + 4) (by decide : (2 : Fin 5) ≠ 0))
    have hc3 := poly5G_cross3_pos he hd hv (fin5_ne_add (k + 4) (by decide : (3 : Fin 5) ≠ 0))
    have hc4 := poly5G_cross3_pos he hd hv (fin5_ne_add (k + 4) (by decide : (4 : Fin 5) ≠ 0))
    have hd23 := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 4) 2 3 (by decide))
    have hd34 := hv.2.2.2.1 _ _ _ (isCyclic5_shift (k + 4) 3 4 (by decide))
    have hle := hv.2.2.2.2 (k + 4)
    have h12_nn : 0 ≤ dihTri (v (k + 4)) (v (k + 4 + 1)) (v (k + 4 + 2)) := by
      rw [dihTri_eq_arccos hc1 hc2]; exact Real.arccos_nonneg _
    have hadd := dihTri_add_of_det3_nonneg hna hc2 hc3 hc4 hd23 hd34 (by unfold poly5Angle at hle; linarith)
    unfold poly5Angle
    rw [add_assoc, ← hadd, h40, h41, h43]
  unfold tau5
  rw [hsum, ha0, ha1, ha2, ha3, ha4, tauTri_eq_rho_sum]
  ring

theorem tau5_eq_ear_add_rest {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 5 → V3}
    (hv : v ∈ Poly5 d_min) (k : Fin 5) :
    tau5 v = tauTri (v k) (v (k + 1)) (v (k + 4)) +
      (rhoV ‖v (k + 1)‖ * dihTri (v (k + 1)) (v (k + 2)) (v (k + 4)) +
       rhoV ‖v (k + 2)‖ * dihTri (v (k + 2)) (v (k + 3)) (v (k + 1)) +
       rhoV ‖v (k + 3)‖ * dihTri (v (k + 3)) (v (k + 4)) (v (k + 2)) +
       rhoV ‖v (k + 4)‖ * dihTri (v (k + 4)) (v (k + 1)) (v (k + 3)) -
       2 * (Real.pi + sol0V)) :=
  tau5_eq_ear_add_rest_G (by norm_num) hd hv k

/-! ## 4. Continuity, Compactness, Lexicographic Minimizer, and Reflection Automorphism -/

lemma continuousAt_dihTri_eval {v : Fin 5 → V3} {a b c : Fin 5}
    (hab : 0 < ‖cross3 (v a) (v b)‖) (hac : 0 < ‖cross3 (v a) (v c)‖) :
    ContinuousAt (fun w : Fin 5 → V3 => dihTri (w a) (w b) (w c)) v := by
  have hc_ab : Continuous (fun w : Fin 5 → V3 => cross3 (w a) (w b)) :=
    show Continuous ((fun p : V3 × V3 => cross3 p.1 p.2) ∘ fun w : Fin 5 → V3 => (w a, w b)) from
      continuous_cross3.comp ((continuous_apply a).prodMk (continuous_apply b))
  have hc_ac : Continuous (fun w : Fin 5 → V3 => cross3 (w a) (w c)) :=
    show Continuous ((fun p : V3 × V3 => cross3 p.1 p.2) ∘ fun w : Fin 5 → V3 => (w a, w c)) from
      continuous_cross3.comp ((continuous_apply a).prodMk (continuous_apply c))
  have hnb : Continuous (fun w : Fin 5 → V3 => ‖cross3 (w a) (w b)‖) := hc_ab.norm
  have hnc : Continuous (fun w : Fin 5 → V3 => ‖cross3 (w a) (w c)‖) := hc_ac.norm
  have hdot : Continuous (fun w : Fin 5 → V3 => dot3 (cross3 (w a) (w b)) (cross3 (w a) (w c))) := by
    unfold dot3
    have hp : ∀ k : Fin 3, Continuous (fun x : V3 => x.ofLp k) := fun k => (EuclideanSpace.proj k).continuous
    fun_prop
  have hden_ne : ‖cross3 (v a) (v b)‖ * ‖cross3 (v a) (v c)‖ ≠ 0 := (mul_pos hab hac).ne'
  have hcont_rhs : ContinuousAt
      (fun w : Fin 5 → V3 => Real.arccos (dot3 (cross3 (w a) (w b)) (cross3 (w a) (w c)) /
        (‖cross3 (w a) (w b)‖ * ‖cross3 (w a) (w c)‖))) v :=
    Real.continuous_arccos.continuousAt.comp
      (hdot.continuousAt.div (hnb.continuousAt.mul hnc.continuousAt) hden_ne)
  have hnb_ev : ∀ᶠ w in nhds v, 0 < ‖cross3 (w a) (w b)‖ :=
    hnb.continuousAt.eventually (lt_mem_nhds hab)
  have hnc_ev : ∀ᶠ w in nhds v, 0 < ‖cross3 (w a) (w c)‖ :=
    hnc.continuousAt.eventually (lt_mem_nhds hac)
  refine hcont_rhs.congr ?_
  filter_upwards [hnb_ev, hnc_ev] with w hwb hwc
  exact (dihTri_eq_arccos hwb hwc).symm

lemma continuousAt_poly5Angle_G {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min)
    {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) (i : Fin 5) :
    ContinuousAt (fun w => poly5Angle w i) v := by
  unfold poly5Angle
  have h1 := poly5G_cross3_pos he hd hv (fin5_ne_add i (by decide : (1 : Fin 5) ≠ 0))
  have h2 := poly5G_cross3_pos he hd hv (fin5_ne_add i (by decide : (2 : Fin 5) ≠ 0))
  have h3 := poly5G_cross3_pos he hd hv (fin5_ne_add i (by decide : (3 : Fin 5) ≠ 0))
  have h4 := poly5G_cross3_pos he hd hv (fin5_ne_add i (by decide : (4 : Fin 5) ≠ 0))
  exact ((continuousAt_dihTri_eval h1 h2).add (continuousAt_dihTri_eval h2 h3)).add
    (continuousAt_dihTri_eval h3 h4)

lemma continuousAt_poly5Angle {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 5 → V3}
    (hv : v ∈ Poly5 d_min) (i : Fin 5) :
    ContinuousAt (fun w => poly5Angle w i) v :=
  continuousAt_poly5Angle_G (by norm_num) hd hv i

theorem continuousOn_tau5_G {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min) :
    ContinuousOn tau5 (Poly5G e0_hi d_min) := by
  intro v hv
  apply ContinuousAt.continuousWithinAt
  unfold tau5
  have hterm : ∀ i : Fin 5, ContinuousAt (fun w : Fin 5 → V3 => rhoV ‖w i‖ * poly5Angle w i) v := by
    intro i
    have hrho : Continuous (fun w : Fin 5 → V3 => rhoV ‖w i‖) := by unfold rhoV; fun_prop
    exact hrho.continuousAt.mul (continuousAt_poly5Angle_G he hd hv i)
  have hsum : ContinuousAt (fun w : Fin 5 → V3 => ∑ i : Fin 5, rhoV ‖w i‖ * poly5Angle w i) v := by
    have heq : (fun w : Fin 5 → V3 => ∑ i : Fin 5, rhoV ‖w i‖ * poly5Angle w i) =
        fun w => rhoV ‖w 0‖ * poly5Angle w 0 + rhoV ‖w 1‖ * poly5Angle w 1 +
                 rhoV ‖w 2‖ * poly5Angle w 2 + rhoV ‖w 3‖ * poly5Angle w 3 +
                 rhoV ‖w 4‖ * poly5Angle w 4 := by
      ext w; exact Fin.sum_univ_five _
    rw [heq]
    exact ((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add (hterm 4)
  exact hsum.sub continuousAt_const

theorem continuousOn_tau5 {d_min : ℝ} (hd : 2 ≤ d_min) : ContinuousOn tau5 (Poly5 d_min) :=
  continuousOn_tau5_G (by norm_num) hd

theorem isCompact_Poly5G {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min) :
    IsCompact (Poly5G e0_hi d_min) := by
  set Box : Set (Fin 5 → V3) := Set.univ.pi (fun _ => Metric.closedBall (0 : V3) 2.52)
  have hBox_comp : IsCompact Box :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : V3) 2.52
  set S0 : Set (Fin 5 → V3) :=
    { v | (∀ i : Fin 5, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52) ∧
          (∀ i : Fin 5, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ edgeHi5 e0_hi i) ∧
          (∀ i : Fin 5, d_min ≤ dist (v i) (v (i + 2))) ∧
          (∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (v a) (v b) (v c)) }
  have hS0_closed : IsClosed S0 := by
    have hc1 : IsClosed { v : Fin 5 → V3 | ∀ i : Fin 5, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52 } := by
      simp only [Set.setOf_forall, Set.setOf_and]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const ((continuous_apply i).norm)).inter
          (isClosed_le ((continuous_apply i).norm) continuous_const)
    have hc2 : IsClosed { v : Fin 5 → V3 | ∀ i : Fin 5, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ edgeHi5 e0_hi i } := by
      simp only [Set.setOf_forall, Set.setOf_and]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply (i + 1)))).inter
          (isClosed_le ((continuous_apply i).dist (continuous_apply (i + 1))) continuous_const)
    have hc3 : IsClosed { v : Fin 5 → V3 | ∀ i : Fin 5, d_min ≤ dist (v i) (v (i + 2)) } := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i =>
        isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply (i + 2)))
    have hc4 : IsClosed { v : Fin 5 → V3 | ∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (v a) (v b) (v c) } := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
        isClosed_iInter fun _ =>
          isClosed_le continuous_const
            (show Continuous ((fun p : V3 × V3 × V3 => det3 p.1 p.2.1 p.2.2) ∘
              fun w : Fin 5 → V3 => (w a, w b, w c)) from
              continuous_det3.comp ((continuous_apply a).prodMk ((continuous_apply b).prodMk (continuous_apply c))))
    have hEq : S0 = { v : Fin 5 → V3 | ∀ i : Fin 5, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52 } ∩
        ({ v : Fin 5 → V3 | ∀ i : Fin 5, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ edgeHi5 e0_hi i } ∩
        ({ v : Fin 5 → V3 | ∀ i : Fin 5, d_min ≤ dist (v i) (v (i + 2)) } ∩
        { v : Fin 5 → V3 | ∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (v a) (v b) (v c) })) := rfl
    rw [hEq]
    exact hc1.inter (hc2.inter (hc3.inter hc4))
  have hclosed : IsClosed (Poly5G e0_hi d_min) := by
    rw [← closure_subset_iff_isClosed]
    intro v hv_cl
    have hsub : Poly5G e0_hi d_min ⊆ S0 := fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1⟩
    have hvS0 : v ∈ S0 := hS0_closed.closure_subset (closure_mono hsub hv_cl)
    refine ⟨hvS0.1, hvS0.2.1, hvS0.2.2.1, hvS0.2.2.2, fun i => ?_⟩
    have hcross : ∀ a b : Fin 5, a ≠ b → 0 < ‖cross3 (v a) (v b)‖ :=
      fun _ _ hab => cross3_pos_of_bounds_G he hd hvS0.1 hvS0.2.1 hvS0.2.2.1 hab
    have hcont : ContinuousAt (fun w => poly5Angle w i) v := by
      unfold poly5Angle
      exact ((continuousAt_dihTri_eval (hcross _ _ (fin5_ne_add i (by decide)))
              (hcross _ _ (fin5_ne_add i (by decide)))).add
            (continuousAt_dihTri_eval (hcross _ _ (fin5_ne_add i (by decide)))
              (hcross _ _ (fin5_ne_add i (by decide))))).add
            (continuousAt_dihTri_eval (hcross _ _ (fin5_ne_add i (by decide)))
              (hcross _ _ (fin5_ne_add i (by decide))))
    by_contra hgt
    have hgt' : Real.pi < poly5Angle v i := lt_of_not_ge hgt
    have hev : ∀ᶠ w in nhds v, Real.pi < poly5Angle w i :=
      hcont.eventually (lt_mem_nhds hgt')
    rw [mem_closure_iff_nhds] at hv_cl
    obtain ⟨w, hw_gt, hw_mem⟩ := hv_cl _ hev
    change Real.pi < poly5Angle w i at hw_gt
    linarith [hw_mem.2.2.2.2 i]
  refine hBox_comp.of_isClosed_subset hclosed ?_
  intro v hv i _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hv.1 i).2

theorem isCompact_Poly5 {d_min : ℝ} (hd : 2 ≤ d_min) : IsCompact (Poly5 d_min) :=
  isCompact_Poly5G (by norm_num) hd

theorem exists_lexMin_Poly5G {e0_hi d_min : ℝ} (he : e0_hi ≤ 3.01) (hd : 2 ≤ d_min)
    (hne : (Poly5G e0_hi d_min).Nonempty) :
    ∃ v : Fin 5 → V3, v ∈ Poly5G e0_hi d_min ∧
      (∀ w ∈ Poly5G e0_hi d_min, tau5 v ≤ tau5 w) ∧
      (∀ w ∈ Poly5G e0_hi d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w) := by
  obtain ⟨v0, hv0_mem, hv0_min⟩ := (isCompact_Poly5G he hd).exists_isMinOn hne (continuousOn_tau5_G he hd)
  have hex_nat : ∃ n : ℕ, ∃ v ∈ Poly5G e0_hi d_min, tau5 v = tau5 v0 ∧ bbIndex5 v = n :=
    ⟨bbIndex5 v0, v0, hv0_mem, rfl, rfl⟩
  classical
  obtain ⟨v, hv_mem, hv_tau, hv_idx⟩ := Nat.find_spec hex_nat
  refine ⟨v, hv_mem, fun w hw => ?_, fun w hw hweq => ?_⟩
  · rw [hv_tau]; exact hv0_min hw
  · rw [hv_idx]
    exact Nat.find_min' hex_nat ⟨w, hw, hweq.trans hv_tau, rfl⟩

theorem exists_lexMin_Poly5 {d_min : ℝ} (hd : 2 ≤ d_min) (hne : (Poly5 d_min).Nonempty) :
    ∃ v : Fin 5 → V3, v ∈ Poly5 d_min ∧
      (∀ w ∈ Poly5 d_min, tau5 v ≤ tau5 w) ∧
      (∀ w ∈ Poly5 d_min, tau5 w = tau5 v → bbIndex5 v ≤ bbIndex5 w) :=
  exists_lexMin_Poly5G (by norm_num) hd hne

/-! ## 5. Orientation-Preserving Reflection Automorphism of `Poly5G` (fixes edge `0`) -/

/-- Reflection in the `z`-coordinate (`x ↦ (x 0, x 1, -x 2)`), an isometry flipping `det3`. -/
noncomputable def reflectZ (x : V3) : V3 :=
  WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![x.ofLp 0, x.ofLp 1, -(x.ofLp 2)]

lemma norm_reflectZ (x : V3) : ‖reflectZ x‖ = ‖x‖ := by
  have hsq : ‖reflectZ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← dot3_self, ← dot3_self]; unfold dot3 reflectZ
    simp
  nlinarith [norm_nonneg (reflectZ x), norm_nonneg x]

lemma dist_reflectZ (x y : V3) : dist (reflectZ x) (reflectZ y) = dist x y := by
  have hsq : dist (reflectZ x) (reflectZ y) ^ 2 = dist x y ^ 2 := by
    rw [dist_sq_eq_dot3, dist_sq_eq_dot3, norm_reflectZ, norm_reflectZ]
    have hdot : dot3 (reflectZ x) (reflectZ y) = dot3 x y := by
      unfold dot3 reflectZ; simp
    rw [hdot]
  nlinarith [dist_nonneg (x := reflectZ x) (y := reflectZ y), dist_nonneg (x := x) (y := y)]

lemma det3_reflectZ (a b c : V3) : det3 (reflectZ a) (reflectZ b) (reflectZ c) = -det3 a b c := by
  unfold det3 dot3 cross3 reflectZ; simp; ring

lemma dihTri_reflectZ (a b c : V3) : dihTri (reflectZ a) (reflectZ b) (reflectZ c) = dihTri a b c := by
  unfold dihTri
  rw [norm_reflectZ, norm_reflectZ, norm_reflectZ, dist_reflectZ, dist_reflectZ, dist_reflectZ]

/-- Reversal + reflection `v ↦ (i ↦ reflectZ (v (1 - i)))`: preserves `Poly5G e0_hi d_min`
(fixing edge `0`!), `tau5`, and `bbIndex5`! -/
noncomputable def revPoly5 (v : Fin 5 → V3) : Fin 5 → V3 :=
  fun i => reflectZ (v (1 - i))

lemma revPoly5_invol (v : Fin 5 → V3) : revPoly5 (revPoly5 v) = v := by
  funext i
  unfold revPoly5 reflectZ
  have hi : (1 : Fin 5) - (1 - i) = i := by fin_cases i <;> decide
  rw [hi]
  ext k; fin_cases k <;> simp

lemma revPoly5_poly5Angle (v : Fin 5 → V3) (i : Fin 5) :
    poly5Angle (revPoly5 v) i = poly5Angle v (1 - i) := by
  unfold poly5Angle revPoly5
  simp only [dihTri_reflectZ]
  have h1 : (1 : Fin 5) - (i + 1) = (1 - i) + 4 := by fin_cases i <;> decide
  have h2 : (1 : Fin 5) - (i + 2) = (1 - i) + 3 := by fin_cases i <;> decide
  have h3 : (1 : Fin 5) - (i + 3) = (1 - i) + 2 := by fin_cases i <;> decide
  have h4 : (1 : Fin 5) - (i + 4) = (1 - i) + 1 := by fin_cases i <;> decide
  rw [h1, h2, h3, h4,
      dihTri_sym (v (1 - i)) (v ((1 - i) + 4)) (v ((1 - i) + 3)),
      dihTri_sym (v (1 - i)) (v ((1 - i) + 3)) (v ((1 - i) + 2)),
      dihTri_sym (v (1 - i)) (v ((1 - i) + 2)) (v ((1 - i) + 1))]
  ring

lemma revPoly5_mem {e0_hi d_min : ℝ} {v : Fin 5 → V3} (hv : v ∈ Poly5G e0_hi d_min) :
    revPoly5 v ∈ Poly5G e0_hi d_min := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun a b c hcyc => ?_, fun i => ?_⟩
  · unfold revPoly5; rw [norm_reflectZ]; exact hv.1 (1 - i)
  · unfold revPoly5; rw [dist_reflectZ, dist_comm]
    have h1 : (1 : Fin 5) - (i + 1) + 1 = 1 - i := by fin_cases i <;> decide
    have hhi : edgeHi5 e0_hi ((1 : Fin 5) - (i + 1)) = edgeHi5 e0_hi i := by
      unfold edgeHi5; fin_cases i <;> simp
    have h := hv.2.1 ((1 : Fin 5) - (i + 1))
    rw [h1, hhi] at h; exact h
  · unfold revPoly5; rw [dist_reflectZ, dist_comm]
    have h2 : (1 : Fin 5) - (i + 2) + 2 = 1 - i := by fin_cases i <;> decide
    have h := hv.2.2.1 ((1 : Fin 5) - (i + 2))
    rwa [h2] at h
  · unfold revPoly5; rw [det3_reflectZ, ← det3_swap]
    have hcyc' : IsCyclic5 (1 - a) (1 - c) (1 - b) := by
      revert hcyc; unfold IsCyclic5
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    have := hv.2.2.2.1 _ _ _ hcyc'; linarith
  · rw [revPoly5_poly5Angle]; exact hv.2.2.2.2 (1 - i)

lemma revPoly5_tau5 (v : Fin 5 → V3) : tau5 (revPoly5 v) = tau5 v := by
  unfold tau5
  have hsum : (∑ i : Fin 5, rhoV ‖revPoly5 v i‖ * poly5Angle (revPoly5 v) i) =
      ∑ i : Fin 5, rhoV ‖v i‖ * poly5Angle v i := by
    have hrew : ∀ i : Fin 5, rhoV ‖revPoly5 v i‖ * poly5Angle (revPoly5 v) i =
        rhoV ‖v (1 - i)‖ * poly5Angle v (1 - i) := fun i => by
      rw [revPoly5_poly5Angle]; unfold revPoly5; rw [norm_reflectZ]
    simp_rw [hrew]
    let e : Fin 5 ≃ Fin 5 :=
      { toFun := fun i => 1 - i
        invFun := fun i => 1 - i
        left_inv := fun i => by fin_cases i <;> decide
        right_inv := fun i => by fin_cases i <;> decide }
    exact Equiv.sum_comp e (fun i => rhoV ‖v i‖ * poly5Angle v i)
  rw [hsum]

lemma revPoly5_bbIndex5 (v : Fin 5 → V3) : bbIndex5 (revPoly5 v) = bbIndex5 v := by
  classical
  unfold bbIndex5
  let e : Fin 5 ≃ Fin 5 :=
    { toFun := fun i => 1 - (i + 1)
      invFun := fun i => 1 - (i + 1)
      left_inv := fun i => by fin_cases i <;> decide
      right_inv := fun i => by fin_cases i <;> decide }
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    unfold revPoly5 at hi; rw [dist_reflectZ, dist_comm] at hi
    have h1 : e i + 1 = 1 - i := by dsimp only [e]; fin_cases i <;> decide
    rwa [h1]
  · intro a _ b _ hab; exact e.injective hab
  · intro j hj
    refine ⟨e j, ?_, e.left_inv j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    unfold revPoly5; rw [dist_reflectZ, dist_comm]
    have h1 : (1 : Fin 5) - (e j + 1) = j := by dsimp only [e]; fin_cases j <;> decide
    have h2 : (1 : Fin 5) - e j = j + 1 := by dsimp only [e]; fin_cases j <;> decide
    rw [h1, h2]; exact hj

end Kepler.Text.Local.PentHexDirect
