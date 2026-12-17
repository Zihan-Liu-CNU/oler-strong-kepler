/-
  Kepler.Text.Local.PentHexDirect.Poly6Base

  Compact finite-dimensional feasible manifold `Poly6 d_min ⊆ (Fin 6 → V3)`,
  exact angle-sum / ear-slicing / main-diag / 6T1 triangulation identities,
  antipodal-vertex exclusion (`tau6 < 0.72` ⇒ all 15 pairs non-collinear),
  continuity of `tau6`, and existence of a lexicographic minimizer `(tau6 v, bbIndex6 v)`.

  Zero `sorry`, zero `native_decide`, zero imports from `LocalAuto*`.
-/
module

public import Kepler.Text.Local.PentHexDirect.Poly5Base
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open Kepler.Geom Kepler.Text

set_option maxHeartbeats 1600000

namespace Kepler.Text.Local.PentHexDirect

private lemma dihTri_add_le_pi_of_lt_two_pi {a p q r : V3}
    (ha : 0 < ‖a‖) (hp : 0 < ‖cross3 a p‖) (hq : 0 < ‖cross3 a q‖) (hr : 0 < ‖cross3 a r‖)
    (h1 : 0 ≤ det3 a p q) (h2 : 0 ≤ det3 a q r) (h3 : 0 ≤ det3 a p r)
    (hlt2 : dihTri a p q + dihTri a q r < 2 * Real.pi) :
    dihTri a p q + dihTri a q r ≤ Real.pi := by
  by_contra hgt; push Not at hgt
  have hneg : Real.sin (dihTri a p q + dihTri a q r) < 0 := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (show 0 < dihTri a p q + dihTri a q r - Real.pi by linarith) (by linarith)
    have hsh := Real.sin_add_pi (dihTri a p q + dihTri a q r - Real.pi)
    rw [sub_add_cancel] at hsh; linarith
  have hnn : 0 ≤ Real.sin (dihTri a p q + dihTri a q r) := by
    rw [(cos_sin_dihTri_add2 ha hp hq hr h1 h2).2]; positivity
  linarith

/-! ## 1. `Fin 6` Index Helpers & Compact Manifold `Poly6` -/

lemma f6_11 (k : Fin 6) : k + 1 + 1 = k + 2 := by fin_cases k <;> decide
lemma f6_12 (k : Fin 6) : k + 1 + 2 = k + 3 := by fin_cases k <;> decide
lemma f6_13 (k : Fin 6) : k + 1 + 3 = k + 4 := by fin_cases k <;> decide
lemma f6_14 (k : Fin 6) : k + 1 + 4 = k + 5 := by fin_cases k <;> decide
lemma f6_15 (k : Fin 6) : k + 1 + 5 = k := by fin_cases k <;> decide
lemma f6_21 (k : Fin 6) : k + 2 + 1 = k + 3 := by fin_cases k <;> decide
lemma f6_22 (k : Fin 6) : k + 2 + 2 = k + 4 := by fin_cases k <;> decide
lemma f6_23 (k : Fin 6) : k + 2 + 3 = k + 5 := by fin_cases k <;> decide
lemma f6_24 (k : Fin 6) : k + 2 + 4 = k := by fin_cases k <;> decide
lemma f6_25 (k : Fin 6) : k + 2 + 5 = k + 1 := by fin_cases k <;> decide
lemma f6_31 (k : Fin 6) : k + 3 + 1 = k + 4 := by fin_cases k <;> decide
lemma f6_32 (k : Fin 6) : k + 3 + 2 = k + 5 := by fin_cases k <;> decide
lemma f6_33 (k : Fin 6) : k + 3 + 3 = k := by fin_cases k <;> decide
lemma f6_34 (k : Fin 6) : k + 3 + 4 = k + 1 := by fin_cases k <;> decide
lemma f6_35 (k : Fin 6) : k + 3 + 5 = k + 2 := by fin_cases k <;> decide
lemma f6_41 (k : Fin 6) : k + 4 + 1 = k + 5 := by fin_cases k <;> decide
lemma f6_42 (k : Fin 6) : k + 4 + 2 = k := by fin_cases k <;> decide
lemma f6_43 (k : Fin 6) : k + 4 + 3 = k + 1 := by fin_cases k <;> decide
lemma f6_44 (k : Fin 6) : k + 4 + 4 = k + 2 := by fin_cases k <;> decide
lemma f6_45 (k : Fin 6) : k + 4 + 5 = k + 3 := by fin_cases k <;> decide
lemma f6_51 (k : Fin 6) : k + 5 + 1 = k := by fin_cases k <;> decide
lemma f6_52 (k : Fin 6) : k + 5 + 2 = k + 1 := by fin_cases k <;> decide
lemma f6_53 (k : Fin 6) : k + 5 + 3 = k + 2 := by fin_cases k <;> decide
lemma f6_54 (k : Fin 6) : k + 5 + 4 = k + 3 := by fin_cases k <;> decide
lemma f6_55 (k : Fin 6) : k + 5 + 5 = k + 4 := by fin_cases k <;> decide

/-- Strict cyclic ordering of 3 indices on `Fin 6`. -/
def IsCyclic6 (a b c : Fin 6) : Prop :=
  0 < (b - a).val ∧ (b - a).val < (c - a).val

lemma isCyclic6_shift (i a b : Fin 6) (h : 0 < a.val ∧ a.val < b.val) :
    IsCyclic6 i (i + a) (i + b) := by
  unfold IsCyclic6; simpa [add_sub_cancel_left] using h

lemma f6_cyc_rot (a b c : Fin 6) (h : IsCyclic6 a b c) : IsCyclic6 b c a := by
  revert h; unfold IsCyclic6; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma f6_cyc_ne (a b c : Fin 6) (h : IsCyclic6 a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  revert h; unfold IsCyclic6; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Three-sector angle sum at vertex `i` of a 6-gon using ONLY 1-step & 2-step rays
`i+1, i+2, i+4, i+5` (never touches main diagonal `i+3`, so `cross3 > 0` EVERYWHERE!). -/
noncomputable def poly6Angle (v : Fin 6 → V3) (i : Fin 6) : ℝ :=
  dihTri (v i) (v (i + 1)) (v (i + 2)) +
  dihTri (v i) (v (i + 2)) (v (i + 4)) +
  dihTri (v i) (v (i + 4)) (v (i + 5))

/-- Compact feasible manifold of convex 6-gons in `ballAnnulus` with edges `∈ [2, 2.52]`
and all 9 diagonals (6 short + 3 main) `≥ d_min`. -/
def Poly6 (d_min : ℝ) : Set (Fin 6 → V3) :=
  { v | (∀ i : Fin 6, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52) ∧
        (∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52) ∧
        (∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 2))) ∧
        (∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 3))) ∧
        (∀ a b c : Fin 6, IsCyclic6 a b c → 0 ≤ det3 (v a) (v b) (v c)) ∧
        (∀ i : Fin 6, poly6Angle v i ≤ Real.pi) }

/-- Objective functional `tau6 v = ∑ i, rhoV ‖v i‖ * poly6Angle v i - 4 * (π + sol0V)`. -/
noncomputable def tau6 (v : Fin 6 → V3) : ℝ :=
  (∑ i : Fin 6, rhoV ‖v i‖ * poly6Angle v i) - 4 * (Real.pi + sol0V)

/-- Number of active `= 2` perimeter edges on `Fin 6`. -/
noncomputable def bbIndex6 (v : Fin 6 → V3) : ℕ :=
  letI := Classical.propDecidable
  (Finset.univ.filter (fun i : Fin 6 => dist (v i) (v (i + 1)) = 2)).card

/-! ## 2. 1-Step & 2-Step Non-Collinearity and `poly6Angle = dihTri` -/

lemma cross3_pos_step1_6 {v : Fin 6 → V3}
    (hnorm : ∀ i : Fin 6, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52)
    (hedge : ∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52)
    (i : Fin 6) : 0 < ‖cross3 (v i) (v (i + 1))‖ := by
  have hups := upsX_pos_of_edge (hnorm i).1 (hnorm i).2 (hnorm (i + 1)).1 (hnorm (i + 1)).2
    (hedge i).1 (hedge i).2
  have h4 := four_norm_cross3_sq_eq_upsX (v i) (v (i + 1))
  nlinarith [norm_nonneg (cross3 (v i) (v (i + 1)))]

lemma cross3_pos_step2_6 {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3}
    (hnorm : ∀ i : Fin 6, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52)
    (hedge : ∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52)
    (hdiag2 : ∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 2)))
    (i : Fin 6) : 0 < ‖cross3 (v i) (v (i + 2))‖ := by
  have h12 : dist (v (i + 1)) (v (i + 2)) ≤ 2.52 := by
    have := (hedge (i + 1)).2; rwa [f6_11] at this
  have hups := upsX_pos_of_two_step (hnorm i).1 (hnorm i).2 (hnorm (i + 1)).1 (hnorm (i + 1)).2
    (hnorm (i + 2)).1 (hnorm (i + 2)).2 (hedge i).2 h12 (le_trans hd (hdiag2 i))
  have h4 := four_norm_cross3_sq_eq_upsX (v i) (v (i + 2))
  nlinarith [norm_nonneg (cross3 (v i) (v (i + 2)))]

lemma cross3_pos_step12_6 {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3}
    (hnorm : ∀ i : Fin 6, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52)
    (hedge : ∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52)
    (hdiag2 : ∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 2)))
    (i : Fin 6) :
    0 < ‖cross3 (v i) (v (i + 1))‖ ∧ 0 < ‖cross3 (v i) (v (i + 2))‖ ∧
    0 < ‖cross3 (v i) (v (i + 4))‖ ∧ 0 < ‖cross3 (v i) (v (i + 5))‖ := by
  refine ⟨cross3_pos_step1_6 hnorm hedge i, cross3_pos_step2_6 hd hnorm hedge hdiag2 i, ?_, ?_⟩
  · have h := cross3_pos_step2_6 hd hnorm hedge hdiag2 (i + 4)
    rw [f6_42, cross3_anticomm, norm_neg] at h; exact h
  · have h := cross3_pos_step1_6 hnorm hedge (i + 5)
    rw [f6_51, cross3_anticomm, norm_neg] at h; exact h

lemma poly6_cross3_step12 {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min) (i : Fin 6) :
    0 < ‖cross3 (v i) (v (i + 1))‖ ∧ 0 < ‖cross3 (v i) (v (i + 2))‖ ∧
    0 < ‖cross3 (v i) (v (i + 4))‖ ∧ 0 < ‖cross3 (v i) (v (i + 5))‖ :=
  cross3_pos_step12_6 hd hv.1 hv.2.1 hv.2.2.1 i

/-- On `Poly6`, `poly6Angle v i = dihTri (v i) (v (i + 1)) (v (i + 5))`! -/
theorem poly6Angle_eq_dihTri_adj {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3}
    (hv : v ∈ Poly6 d_min) (i : Fin 6) :
    poly6Angle v i = dihTri (v i) (v (i + 1)) (v (i + 5)) := by
  have ha : 0 < ‖v i‖ := by linarith [(hv.1 i).1]
  obtain ⟨h1, h2, h4, h5⟩ := poly6_cross3_step12 hd hv i
  have hd12 : 0 ≤ det3 (v i) (v (i + 1)) (v (i + 2)) := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 2 (by decide))
  have hd24 : 0 ≤ det3 (v i) (v (i + 2)) (v (i + 4)) := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 2 4 (by decide))
  have hd14 : 0 ≤ det3 (v i) (v (i + 1)) (v (i + 4)) := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 4 (by decide))
  have hd45 : 0 ≤ det3 (v i) (v (i + 4)) (v (i + 5)) := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 4 5 (by decide))
  have hle := hv.2.2.2.2.2 i
  have h45_nn : 0 ≤ dihTri (v i) (v (i + 4)) (v (i + 5)) := by
    rw [dihTri_eq_arccos h4 h5]; exact Real.arccos_nonneg _
  have h124 := dihTri_add_of_det3_nonneg ha h1 h2 h4 hd12 hd24 (by unfold poly6Angle at hle; linarith)
  have h145 := dihTri_add_of_det3_nonneg ha h1 h4 h5 hd14 hd45 (by unfold poly6Angle at hle; linarith)
  unfold poly6Angle; linarith

/-! ## 3. Exact 6-gon Decompositions: Short-Diag (`Ear + Poly5Pro`), Main-Diag (`2 Quads`), `6T1` -/

/-- **Exact Ear-Slicing Identity on `Poly6`** (uses ONLY 1-step & 2-step edges!):
For ANY `k : Fin 6`, `tau6 v = tauTri (v k) (v (k+1)) (v (k+5))` PLUS a remainder independent of `v k`. -/
theorem tau6_eq_ear_add_rest {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3}
    (hv : v ∈ Poly6 d_min) (k : Fin 6) :
    tau6 v = tauTri (v k) (v (k + 1)) (v (k + 5)) +
      (rhoV ‖v (k + 1)‖ * dihTri (v (k + 1)) (v (k + 2)) (v (k + 5)) +
       rhoV ‖v (k + 2)‖ * dihTri (v (k + 2)) (v (k + 3)) (v (k + 1)) +
       rhoV ‖v (k + 3)‖ * dihTri (v (k + 3)) (v (k + 4)) (v (k + 2)) +
       rhoV ‖v (k + 4)‖ * dihTri (v (k + 4)) (v (k + 5)) (v (k + 3)) +
       rhoV ‖v (k + 5)‖ * dihTri (v (k + 5)) (v (k + 1)) (v (k + 4)) -
       3 * (Real.pi + sol0V)) := by
  have hsum : (∑ i : Fin 6, rhoV ‖v i‖ * poly6Angle v i) =
      rhoV ‖v k‖ * poly6Angle v k +
      rhoV ‖v (k + 1)‖ * poly6Angle v (k + 1) +
      rhoV ‖v (k + 2)‖ * poly6Angle v (k + 2) +
      rhoV ‖v (k + 3)‖ * poly6Angle v (k + 3) +
      rhoV ‖v (k + 4)‖ * poly6Angle v (k + 4) +
      rhoV ‖v (k + 5)‖ * poly6Angle v (k + 5) := by
    have hbij : (∑ i : Fin 6, rhoV ‖v i‖ * poly6Angle v i) =
        ∑ j : Fin 6, rhoV ‖v (k + j)‖ * poly6Angle v (k + j) :=
      (Equiv.sum_comp (Equiv.addLeft k) (fun i => rhoV ‖v i‖ * poly6Angle v i)).symm
    rw [hbij, Fin.sum_univ_six]; simp only [add_zero]
  have ha0 : poly6Angle v k = dihTri (v k) (v (k + 1)) (v (k + 5)) :=
    poly6Angle_eq_dihTri_adj hd hv k
  have ha2 : poly6Angle v (k + 2) = dihTri (v (k + 2)) (v (k + 3)) (v (k + 1)) := by
    rw [poly6Angle_eq_dihTri_adj hd hv (k + 2), f6_21, f6_25]
  have ha3 : poly6Angle v (k + 3) = dihTri (v (k + 3)) (v (k + 4)) (v (k + 2)) := by
    rw [poly6Angle_eq_dihTri_adj hd hv (k + 3), f6_31, f6_35]
  have ha4 : poly6Angle v (k + 4) = dihTri (v (k + 4)) (v (k + 5)) (v (k + 3)) := by
    rw [poly6Angle_eq_dihTri_adj hd hv (k + 4), f6_41, f6_45]
  have ha1 : poly6Angle v (k + 1) =
      dihTri (v (k + 1)) (v (k + 2)) (v (k + 5)) + dihTri (v (k + 1)) (v (k + 5)) (v k) := by
    have hna : 0 < ‖v (k + 1)‖ := by linarith [(hv.1 (k + 1)).1]
    obtain ⟨hc1, hc2, hc4, hc5⟩ := poly6_cross3_step12 hd hv (k + 1)
    have hd12 := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (k + 1) 1 2 (by decide))
    have hd24 := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (k + 1) 2 4 (by decide))
    have hle := hv.2.2.2.2.2 (k + 1)
    have h45_nn : 0 ≤ dihTri (v (k + 1)) (v (k + 1 + 4)) (v (k + 1 + 5)) := by
      rw [dihTri_eq_arccos hc4 hc5]; exact Real.arccos_nonneg _
    have hadd := dihTri_add_of_det3_nonneg hna hc1 hc2 hc4 hd12 hd24 (by unfold poly6Angle at hle; linarith)
    unfold poly6Angle; rw [← hadd, f6_11, f6_14, f6_15]
  have ha5 : poly6Angle v (k + 5) =
      dihTri (v (k + 5)) (v k) (v (k + 1)) + dihTri (v (k + 5)) (v (k + 1)) (v (k + 4)) := by
    have hna : 0 < ‖v (k + 5)‖ := by linarith [(hv.1 (k + 5)).1]
    obtain ⟨hc1, hc2, hc4, hc5⟩ := poly6_cross3_step12 hd hv (k + 5)
    have hd24 := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (k + 5) 2 4 (by decide))
    have hd45 := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (k + 5) 4 5 (by decide))
    have hle := hv.2.2.2.2.2 (k + 5)
    have h12_nn : 0 ≤ dihTri (v (k + 5)) (v (k + 5 + 1)) (v (k + 5 + 2)) := by
      rw [dihTri_eq_arccos hc1 hc2]; exact Real.arccos_nonneg _
    have hadd := dihTri_add_of_det3_nonneg hna hc2 hc4 hc5 hd24 hd45 (by unfold poly6Angle at hle; linarith)
    unfold poly6Angle; rw [add_assoc, ← hadd, f6_51, f6_52, f6_55]
  unfold tau6
  rw [hsum, ha0, ha1, ha2, ha3, ha4, ha5, tauTri_eq_rho_sum]
  ring

/-- Drop vertex `k` from a 6-gon to form a 5-gon `(v (k+5), v (k+1), v (k+2), v (k+3), v (k+4))`
whose edge `0` is the short diagonal `(v (k+5), v (k+1))`! -/
def dropVert6 (v : Fin 6 → V3) (k : Fin 6) : Fin 5 → V3 :=
  ![v (k + 5), v (k + 1), v (k + 2), v (k + 3), v (k + 4)]

private lemma dihTri_pi_dot_eq {a b c : V3}
    (hcab : 0 < ‖cross3 a b‖) (hcac : 0 < ‖cross3 a c‖) (hpi : dihTri a b c = Real.pi) :
    ‖a‖ ^ 2 * dot3 b c = dot3 a b * dot3 a c - ‖cross3 a b‖ * ‖cross3 a c‖ := by
  have hcos : Real.cos (dihTri a b c) = -1 := by rw [hpi, Real.cos_pi]
  have hpos := mul_pos hcab hcac
  have hdot_cr : dot3 (cross3 a b) (cross3 a c) = -(‖cross3 a b‖ * ‖cross3 a c‖) := by
    rw [dihTri_eq_arccos hcab hcac, Real.cos_arccos] at hcos
    · have := (div_eq_iff hpos.ne').mp hcos; linarith
    · have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖b‖^2) (‖c‖^2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2)
      rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
      rw [le_div_iff₀ hpos]; nlinarith
    · have hid := four_x1_deltaX_add_deltaX4_sq (‖a‖^2) (‖b‖^2) (‖c‖^2) (dist b c ^ 2) (dist a c ^ 2) (dist a b ^ 2)
      rw [← four_det3_sq_eq_deltaX, ← four_cross_dot_eq_deltaX4, ← four_norm_cross3_sq_eq_upsX, ← four_norm_cross3_sq_eq_upsX] at hid
      rw [div_le_iff₀ hpos]; nlinarith
  have hlag := dot3_cross3_cross3 a b a c; rw [dot3_self, dot3_comm b a] at hlag
  linarith

private lemma dot3_le_07 {a b : V3} (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52)
    (hb1 : 2 ≤ ‖b‖) (hb2 : ‖b‖ ≤ 2.52) (hab1 : 2 ≤ dist a b) :
    dot3 a b ≤ 0.7 * (‖a‖ * ‖b‖) := by
  have h2ab := dist_sq_eq_dot3 a b
  have h1 := mul_nonneg (show 0 ≤ 2.52 - ‖a‖ by linarith) (show 0 ≤ ‖a‖ - 2 by linarith)
  have h2 := mul_nonneg (show 0 ≤ 2.52 - ‖b‖ by linarith) (show 0 ≤ ‖b‖ - 2 by linarith)
  have h3 := mul_nonneg (show 0 ≤ 2.52 - ‖a‖ by linarith) (show 0 ≤ 2.52 - ‖b‖ by linarith)
  nlinarith

private lemma dot3_le_05 {a c : V3} (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52)
    (hc1 : 2 ≤ ‖c‖) (hc2 : ‖c‖ ≤ 2.52) (hac1 : 2.52 ≤ dist a c) :
    dot3 a c ≤ 0.5 * (‖a‖ * ‖c‖) := by
  have h2ac := dist_sq_eq_dot3 a c
  nlinarith

private lemma dot3_ge_0205 {b c : V3} (hb1 : 2 ≤ ‖b‖) (hb2 : ‖b‖ ≤ 2.52)
    (hc1 : 2 ≤ ‖c‖) (hc2 : ‖c‖ ≤ 2.52) (hbc2 : dist b c ≤ 2.52) :
    0.205 * (‖b‖ * ‖c‖) ≤ dot3 b c := by
  have h2bc := dist_sq_eq_dot3 b c
  have hsq : dist b c ^ 2 ≤ 6.3504 := by nlinarith [dist_nonneg (x := b) (y := c)]
  have h1 := mul_nonneg (show 0 ≤ 2.52 - ‖b‖ by linarith) (show 0 ≤ ‖b‖ - 2 by linarith)
  have h2 := mul_nonneg (show 0 ≤ 2.52 - ‖c‖ by linarith) (show 0 ≤ ‖c‖ - 2 by linarith)
  have h3 : 0 ≤ (‖b‖ - ‖c‖) ^ 2 := sq_nonneg _
  nlinarith

private lemma dot3_ge_neg014 {a b : V3} (ha1 : 2 ≤ ‖a‖) (hb1 : 2 ≤ ‖b‖) (hab2 : dist a b ≤ 3.01) :
    -0.14 * (‖a‖ * ‖b‖) ≤ dot3 a b := by
  have h2ab := dist_sq_eq_dot3 a b
  have hsq : dist a b ^ 2 ≤ 9.0601 := by nlinarith [dist_nonneg (x := a) (y := b)]
  have h1 : 0 ≤ (‖a‖ - ‖b‖) ^ 2 := sq_nonneg _
  nlinarith

private lemma cross3_sq_eq_dot3 (a b : V3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - dot3 a b ^ 2 := by
  rw [← dot3_self (cross3 a b), dot3_cross3_cross3, dot3_self, dot3_self, dot3_comm b a]; ring

/-- Case A: `dist a b ∈ [2, 3.01]`, `dist b c ≤ 2.52`, `dist a c ≥ 2.52` ⟹ `dihTri a b c < π`. -/
lemma dihTri_lt_pi_caseA {a b c : V3}
    (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52) (hb1 : 2 ≤ ‖b‖) (hb2 : ‖b‖ ≤ 2.52)
    (hc1 : 2 ≤ ‖c‖) (hc2 : ‖c‖ ≤ 2.52)
    (hab1 : 2 ≤ dist a b) (hab2 : dist a b ≤ 3.01) (hbc2 : dist b c ≤ 2.52) (hac1 : 2.52 ≤ dist a c)
    (hcab : 0 < ‖cross3 a b‖) (hcac : 0 < ‖cross3 a c‖) :
    dihTri a b c < Real.pi := by
  have hle : dihTri a b c ≤ Real.pi := by rw [dihTri_eq_arccos hcab hcac]; exact Real.arccos_le_pi _
  apply lt_of_le_of_ne hle; intro hpi
  have hcr_prod := dihTri_pi_dot_eq hcab hcac hpi
  have hbc_ge := dot3_ge_0205 hb1 hb2 hc1 hc2 hbc2
  have hab_lo := dot3_ge_neg014 ha1 hb1 hab2
  have hab_hi := dot3_le_07 ha1 ha2 hb1 hb2 hab1
  have hac_hi := dot3_le_05 ha1 ha2 hc1 hc2 hac1
  have hcab_sq := cross3_sq_eq_dot3 a b
  have hcac_sq := cross3_sq_eq_dot3 a c
  have hac_lo : -(‖a‖ * ‖c‖) ≤ dot3 a c := by
    have hsq : dot3 a c ^ 2 ≤ (‖a‖ * ‖c‖) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg ‖cross3 a c‖, hcac_sq]
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg c)]
  have hna2 : 0 < ‖a‖ ^ 2 := by positivity
  have hbc_lhs : 0.205 * (‖a‖ ^ 2 * (‖b‖ * ‖c‖)) ≤ ‖a‖ ^ 2 * dot3 b c := by
    have := mul_le_mul_of_nonneg_left hbc_ge hna2.le; linarith
  have habc_pos : 0 < ‖a‖ ^ 2 * (‖b‖ * ‖c‖) := by positivity
  rcases le_or_gt (dot3 a b) 0 with hab_le | hab_pos
  · rcases le_or_gt (dot3 a c) 0 with hac_le | hac_pos
    · have hprod_le : dot3 a b * dot3 a c ≤ 0.14 * (‖a‖ ^ 2 * (‖b‖ * ‖c‖)) := by
        have h1 : 0 ≤ -dot3 a b := by linarith
        have h2 : -dot3 a b ≤ 0.14 * (‖a‖ * ‖b‖) := by linarith
        have h3 : 0 ≤ -dot3 a c := by linarith
        have h4 : -dot3 a c ≤ ‖a‖ * ‖c‖ := by linarith
        have hm := mul_le_mul h2 h4 h3 (by positivity)
        linarith
      nlinarith [mul_pos hcab hcac]
    · have hprod_le : dot3 a b * dot3 a c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hab_le hac_pos.le
      nlinarith [mul_pos hcab hcac]
  · rcases le_or_gt (dot3 a c) 0 with hac_le | hac_pos
    · have hprod_le : dot3 a b * dot3 a c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hab_pos.le hac_le
      nlinarith [mul_pos hcab hcac]
    · have h1 : dot3 a b ^ 2 ≤ 0.49 * (‖a‖ ^ 2 * ‖b‖ ^ 2) := by nlinarith
      have h2 : dot3 a c ^ 2 ≤ 0.25 * (‖a‖ ^ 2 * ‖c‖ ^ 2) := by nlinarith
      have h5 : (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 - (dot3 a b * dot3 a c) ^ 2 =
          ‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2 - ‖a‖ ^ 2 * ‖c‖ ^ 2 * dot3 a b ^ 2 -
          ‖a‖ ^ 2 * ‖b‖ ^ 2 * dot3 a c ^ 2 := by rw [mul_pow, hcab_sq, hcac_sq]; ring
      have hsq_lt : (dot3 a b * dot3 a c) ^ 2 < (‖cross3 a b‖ * ‖cross3 a c‖) ^ 2 := by
        have h3 : ‖a‖ ^ 2 * ‖c‖ ^ 2 * dot3 a b ^ 2 ≤ 0.49 * (‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2) := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖c‖]
        have h4 : ‖a‖ ^ 2 * ‖b‖ ^ 2 * dot3 a c ^ 2 ≤ 0.25 * (‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2) := by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
        have ha4 : 0 < ‖a‖ ^ 4 * ‖b‖ ^ 2 * ‖c‖ ^ 2 := by positivity
        linarith
      nlinarith [mul_pos hcab hcac, mul_pos hab_pos hac_pos]

/-- Case B: `dist a b ∈ [2, 2.52]`, `dist b c ≤ 3.01`, `dist a c ≥ 2.52` ⟹ `dihTri a b c < π`. -/
lemma dihTri_lt_pi_caseB {a b c : V3}
    (ha1 : 2 ≤ ‖a‖) (ha2 : ‖a‖ ≤ 2.52) (hb1 : 2 ≤ ‖b‖) (hb2 : ‖b‖ ≤ 2.52)
    (hc1 : 2 ≤ ‖c‖) (hc2 : ‖c‖ ≤ 2.52)
    (hab1 : 2 ≤ dist a b) (hab2 : dist a b ≤ 2.52) (hbc2 : dist b c ≤ 3.01) (hac1 : 2.52 ≤ dist a c)
    (hcab : 0 < ‖cross3 a b‖) (hcac : 0 < ‖cross3 a c‖) :
    dihTri a b c < Real.pi := by
  have hle : dihTri a b c ≤ Real.pi := by rw [dihTri_eq_arccos hcab hcac]; exact Real.arccos_le_pi _
  apply lt_of_le_of_ne hle; intro hpi
  have hcr_prod := dihTri_pi_dot_eq hcab hcac hpi
  have hab_lo := dot3_ge_0205 ha1 ha2 hb1 hb2 hab2
  have hab_hi := dot3_le_07 ha1 ha2 hb1 hb2 hab1
  have hac_hi := dot3_le_05 ha1 ha2 hc1 hc2 hac1
  have hbc_lo := dot3_ge_neg014 hb1 hc1 hbc2
  have hcab_sq := cross3_sq_eq_dot3 a b
  have hcac_sq := cross3_sq_eq_dot3 a c
  have hna2 : 0 < ‖a‖ ^ 2 := by positivity
  have hP : 0 < ‖a‖ ^ 2 * (‖b‖ * ‖c‖) := by positivity
  have hbc_lhs : -0.14 * (‖a‖ ^ 2 * (‖b‖ * ‖c‖)) ≤ ‖a‖ ^ 2 * dot3 b c := by
    have := mul_le_mul_of_nonneg_left hbc_lo hna2.le; linarith
  have hcab_ge : 0.71 * (‖a‖ * ‖b‖) ≤ ‖cross3 a b‖ := by
    have h1 : dot3 a b ^ 2 ≤ 0.49 * (‖a‖ ^ 2 * ‖b‖ ^ 2) := by
      have : 0 ≤ dot3 a b := by nlinarith [show 0 < ‖a‖ * ‖b‖ by positivity]
      nlinarith
    have h2 : (0.71 * (‖a‖ * ‖b‖)) ^ 2 ≤ ‖cross3 a b‖ ^ 2 := by nlinarith [hcab_sq, show 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 by positivity]
    nlinarith [hcab, show 0 ≤ 0.71 * (‖a‖ * ‖b‖) by positivity]
  by_cases hac_neg : dot3 a c ≤ -0.7 * (‖a‖ * ‖c‖)
  · have hprod : dot3 a b * dot3 a c ≤ -0.1435 * (‖a‖ ^ 2 * (‖b‖ * ‖c‖)) := by
      have h1 : 0 ≤ dot3 a b := by nlinarith [show 0 < ‖a‖ * ‖b‖ by positivity]
      have h2 : 0.205 * (‖a‖ * ‖b‖) ≤ dot3 a b := hab_lo
      have h3 : 0.7 * (‖a‖ * ‖c‖) ≤ -dot3 a c := by linarith
      have hm := mul_le_mul h2 h3 (by positivity) h1
      linarith
    nlinarith [mul_pos hcab hcac]
  · push Not at hac_neg
    have hcac_ge : 0.71 * (‖a‖ * ‖c‖) ≤ ‖cross3 a c‖ := by
      have h1 : dot3 a c ^ 2 ≤ 0.49 * (‖a‖ ^ 2 * ‖c‖ ^ 2) := by
        have : -0.7 * (‖a‖ * ‖c‖) ≤ dot3 a c := hac_neg.le
        have : dot3 a c ≤ 0.7 * (‖a‖ * ‖c‖) := by nlinarith [hac_hi, show 0 < ‖a‖ * ‖c‖ by positivity]
        nlinarith
      have h2 : (0.71 * (‖a‖ * ‖c‖)) ^ 2 ≤ ‖cross3 a c‖ ^ 2 := by nlinarith [hcac_sq, show 0 < ‖a‖ ^ 2 * ‖c‖ ^ 2 by positivity]
      nlinarith [hcac, show 0 ≤ 0.71 * (‖a‖ * ‖c‖) by positivity]
    have hcr_ge : 0.5041 * (‖a‖ ^ 2 * (‖b‖ * ‖c‖)) ≤ ‖cross3 a b‖ * ‖cross3 a c‖ := by
      have hm := mul_le_mul hcab_ge hcac_ge (by positivity) hcab.le
      linarith
    have hdot_le : dot3 a b * dot3 a c ≤ 0.35 * (‖a‖ ^ 2 * (‖b‖ * ‖c‖)) := by
      rcases le_or_gt (dot3 a c) 0 with hc0 | hc0
      · have : dot3 a b * dot3 a c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by nlinarith [show 0 < ‖a‖ * ‖b‖ by positivity]) hc0
        linarith
      · have hm := mul_le_mul hab_hi hac_hi hc0.le (by positivity)
        linarith
    linarith

/-- **Short-Diagonal Reduction (`std6` → `1AEar + Poly5Pro`)**:
When `dist (v (k+5)) (v (k+1)) ≤ 3.01` on `v ∈ Poly6 2.52`, `dropVert6 v k ∈ Poly5Pro` with
`2.52 ≤ dist (w 0) (w 1)` AND `tau6 v = tauTri (v k) (v (k+1)) (v (k+5)) + tau5 (dropVert6 v k)`! -/
theorem poly6_short_diag_split {v : Fin 6 → V3} (hv : v ∈ Poly6 2.52) (k : Fin 6)
    (hshort : dist (v (k + 5)) (v (k + 1)) ≤ 3.01) :
    dropVert6 v k ∈ Poly5Pro ∧
    2.52 ≤ dist (dropVert6 v k 0) (dropVert6 v k 1) ∧
    tau6 v = tauTri (v k) (v (k + 1)) (v (k + 5)) + tau5 (dropVert6 v k) := by
  let w := dropVert6 v k
  have hnorm : ∀ i : Fin 5, 2 ≤ ‖w i‖ ∧ ‖w i‖ ≤ 2.52 := by
    intro i; fin_cases i <;> exact hv.1 _
  have h01_lo : 2.52 ≤ dist (v (k + 5)) (v (k + 1)) := by
    have := hv.2.2.1 (k + 5); rwa [f6_52] at this
  have hedge : ∀ i : Fin 5, 2 ≤ dist (w i) (w (i + 1)) ∧ dist (w i) (w (i + 1)) ≤ edgeHi5 3.01 i := by
    intro i; fin_cases i
    · change 2 ≤ dist (v (k + 5)) (v (k + 1)) ∧ dist (v (k + 5)) (v (k + 1)) ≤ 3.01
      exact ⟨by linarith, hshort⟩
    · change 2 ≤ dist (v (k + 1)) (v (k + 2)) ∧ dist (v (k + 1)) (v (k + 2)) ≤ 2.52
      have h := hv.2.1 (k + 1); rwa [f6_11] at h
    · change 2 ≤ dist (v (k + 2)) (v (k + 3)) ∧ dist (v (k + 2)) (v (k + 3)) ≤ 2.52
      have h := hv.2.1 (k + 2); rwa [f6_21] at h
    · change 2 ≤ dist (v (k + 3)) (v (k + 4)) ∧ dist (v (k + 3)) (v (k + 4)) ≤ 2.52
      have h := hv.2.1 (k + 3); rwa [f6_31] at h
    · change 2 ≤ dist (v (k + 4)) (v (k + 5)) ∧ dist (v (k + 4)) (v (k + 5)) ≤ 2.52
      have h := hv.2.1 (k + 4); rwa [f6_41] at h
  have hdiag : ∀ i : Fin 5, 2.52 ≤ dist (w i) (w (i + 2)) := by
    intro i; fin_cases i
    · change 2.52 ≤ dist (v (k + 5)) (v (k + 2))
      have := hv.2.2.2.1 (k + 5); rwa [f6_53] at this
    · change 2.52 ≤ dist (v (k + 1)) (v (k + 3))
      have := hv.2.2.1 (k + 1); rwa [f6_12] at this
    · change 2.52 ≤ dist (v (k + 2)) (v (k + 4))
      have := hv.2.2.1 (k + 2); rwa [f6_22] at this
    · change 2.52 ≤ dist (v (k + 3)) (v (k + 5))
      have := hv.2.2.1 (k + 3); rwa [f6_32] at this
    · change 2.52 ≤ dist (v (k + 4)) (v (k + 1))
      have := hv.2.2.2.1 (k + 4); rwa [f6_43] at this
  have hidx_cyc : ∀ a b c : Fin 5, IsCyclic5 a b c → 0 ≤ det3 (w a) (w b) (w c) := by
    intro a b c hcyc
    let emb : Fin 5 → Fin 6 := ![k + 5, k + 1, k + 2, k + 3, k + 4]
    have hweq : ∀ j : Fin 5, w j = v (emb j) := fun j => by fin_cases j <;> rfl
    rw [hweq a, hweq b, hweq c]
    apply hv.2.2.2.2.1
    have hsh : ∀ x y z : Fin 5, IsCyclic5 x y z → IsCyclic6 (emb x) (emb y) (emb z) := by
      intro x y z hxyz; dsimp only [emb]
      revert hxyz; unfold IsCyclic5 IsCyclic6
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [add_sub_add_left_eq_sub] <;> decide
    exact hsh a b c hcyc
  have hcr := fun {x y : Fin 5} (hxy : x ≠ y) =>
    cross3_pos_of_bounds_G (e0_hi := 3.01) (le_refl 3.01) (by norm_num) hnorm hedge hdiag hxy
  have h5ang_eq : ∀ j : Fin 5, poly5Angle w j ≤ Real.pi ∧
      poly5Angle w j = dihTri (w j) (w (j + 1)) (w (j + 4)) := by
    intro j
    have ha : 0 < ‖w j‖ := by linarith [(hnorm j).1]
    have hc1 := hcr (fin5_ne_add j (by decide : (1 : Fin 5) ≠ 0))
    have hc2 := hcr (fin5_ne_add j (by decide : (2 : Fin 5) ≠ 0))
    have hc3 := hcr (fin5_ne_add j (by decide : (3 : Fin 5) ≠ 0))
    have hc4 := hcr (fin5_ne_add j (by decide : (4 : Fin 5) ≠ 0))
    have hd12 := hidx_cyc _ _ _ (isCyclic5_shift j 1 2 (by decide))
    have hd23 := hidx_cyc _ _ _ (isCyclic5_shift j 2 3 (by decide))
    have hd34 := hidx_cyc _ _ _ (isCyclic5_shift j 3 4 (by decide))
    have hd13 := hidx_cyc _ _ _ (isCyclic5_shift j 1 3 (by decide))
    have hd14 := hidx_cyc _ _ _ (isCyclic5_shift j 1 4 (by decide))
    have hd_le_pi : ∀ a b : Fin 5, a ≠ j → b ≠ j → dihTri (w j) (w a) (w b) ≤ Real.pi := fun a b ha' hb' => by
      rw [dihTri_eq_arccos (hcr ha'.symm) (hcr hb'.symm)]; exact Real.arccos_le_pi _
    have hle_pi_of_sub : poly5Angle w j < 2 * Real.pi := by
      unfold poly5Angle
      fin_cases j
      · dsimp only [Fin.zero_eta] at ha hc1 hc2 hc3 hc4 hd12 hd23 hd34 hd13 hd14 hd_le_pi ⊢
        simp only [Fin.isValue, Fin.reduceAdd] at ha hc1 hc2 hc3 hc4 hd12 hd23 hd34 hd13 hd14 ⊢
        have hlt34 : dihTri (w 0) (w 3) (w 4) < Real.pi := by
          rw [dihTri_sym]
          exact dihTri_lt_pi_caseA (hnorm 0).1 (hnorm 0).2 (hnorm 4).1 (hnorm 4).2 (hnorm 3).1 (hnorm 3).2
            (by rw [dist_comm]; exact (hedge 4).1) (by rw [dist_comm]; exact le_trans (hedge 4).2 (edgeHi5_le (le_refl _) 4))
            (by rw [dist_comm]; exact (hedge 3).2) (by rw [dist_comm]; exact hdiag 3) hc4 hc3
        have h234 := dihTri_add_le_pi_of_lt_two_pi ha hc2 hc3 hc4 hd23 hd34
          (hidx_cyc _ _ _ (isCyclic5_shift 0 2 4 (by decide)))
          (by linarith [hd_le_pi 2 3 (by decide) (by decide)])
        have hlt12 : dihTri (w 0) (w 1) (w 2) < Real.pi :=
          dihTri_lt_pi_caseA (hnorm 0).1 (hnorm 0).2 (hnorm 1).1 (hnorm 1).2 (hnorm 2).1 (hnorm 2).2
            (hedge 0).1 (hedge 0).2 (hedge 1).2 (hdiag 0) hc1 hc2
        linarith
      · dsimp only [Fin.mk_one] at ha hc1 hc2 hc3 hc4 hd12 hd23 hd34 hd13 hd14 hd_le_pi ⊢
        simp only [Fin.isValue, Fin.reduceAdd] at ha hc1 hc2 hc3 hc4 hd12 hd23 hd34 hd13 hd14 ⊢
        have hlt12 : dihTri (w 1) (w 2) (w 3) < Real.pi :=
          dihTri_lt_pi_caseA (hnorm 1).1 (hnorm 1).2 (hnorm 2).1 (hnorm 2).2 (hnorm 3).1 (hnorm 3).2
            (hedge 1).1 (le_trans (hedge 1).2 (edgeHi5_le (le_refl _) 1)) (hedge 2).2 (hdiag 1) hc1 hc2
        have h123 := dihTri_add_le_pi_of_lt_two_pi ha hc1 hc2 hc3 hd12 hd23 hd13
          (by linarith [hd_le_pi 3 4 (by decide) (by decide)])
        have hlt34 : dihTri (w 1) (w 4) (w 0) < Real.pi := by
          rw [dihTri_sym]
          exact dihTri_lt_pi_caseA (hnorm 1).1 (hnorm 1).2 (hnorm 0).1 (hnorm 0).2 (hnorm 4).1 (hnorm 4).2
            (by rw [dist_comm]; exact (hedge 0).1) (by rw [dist_comm]; exact (hedge 0).2)
            (by rw [dist_comm]; exact (hedge 4).2) (by rw [dist_comm]; exact hdiag 4) hc4 hc3
        linarith
      · dsimp only [Fin.reduceFinMk] at ha hc1 hc2 hc3 hc4 hd12 hd23 hd34 hd13 hd14 hd_le_pi ⊢
        simp only [Fin.isValue, Fin.reduceAdd] at ha hc1 hc2 hc3 hc4 hd12 hd23 hd34 hd13 hd14 ⊢
        have hlt12 : dihTri (w 2) (w 3) (w 4) < Real.pi :=
          dihTri_lt_pi_caseA (hnorm 2).1 (hnorm 2).2 (hnorm 3).1 (hnorm 3).2 (hnorm 4).1 (hnorm 4).2
            (hedge 2).1 (le_trans (hedge 2).2 (edgeHi5_le (le_refl _) 2)) (hedge 3).2 (hdiag 2) hc1 hc2
        have h123 := dihTri_add_le_pi_of_lt_two_pi ha hc1 hc2 hc3 hd12 hd23 hd13
          (by linarith [hd_le_pi 4 0 (by decide) (by decide)])
        have hlt34 : dihTri (w 2) (w 0) (w 1) < Real.pi := by
          rw [dihTri_sym]
          exact dihTri_lt_pi_caseB (hnorm 2).1 (hnorm 2).2 (hnorm 1).1 (hnorm 1).2 (hnorm 0).1 (hnorm 0).2
            (by rw [dist_comm]; exact (hedge 1).1) (by rw [dist_comm]; exact (hedge 1).2)
            (by rw [dist_comm]; exact (hedge 0).2) (by rw [dist_comm]; exact hdiag 0) hc4 hc3
        linarith
      · dsimp only [Fin.reduceFinMk] at ha hc1 hc2 hc3 hc4 hd12 hd23 hd34 hd13 hd14 hd_le_pi ⊢
        simp only [Fin.isValue, Fin.reduceAdd] at ha hc1 hc2 hc3 hc4 hd12 hd23 hd34 hd13 hd14 ⊢
        have hlt12 : dihTri (w 3) (w 4) (w 0) < Real.pi :=
          dihTri_lt_pi_caseA (hnorm 3).1 (hnorm 3).2 (hnorm 4).1 (hnorm 4).2 (hnorm 0).1 (hnorm 0).2
            (hedge 3).1 (le_trans (hedge 3).2 (edgeHi5_le (le_refl _) 3)) (hedge 4).2 (hdiag 3) hc1 hc2
        have h123 := dihTri_add_le_pi_of_lt_two_pi ha hc1 hc2 hc3 hd12 hd23 hd13
          (by linarith [hd_le_pi 0 1 (by decide) (by decide)])
        have hlt34 : dihTri (w 3) (w 1) (w 2) < Real.pi := by
          rw [dihTri_sym]
          exact dihTri_lt_pi_caseA (hnorm 3).1 (hnorm 3).2 (hnorm 2).1 (hnorm 2).2 (hnorm 1).1 (hnorm 1).2
            (by rw [dist_comm]; exact (hedge 2).1) (by rw [dist_comm]; exact le_trans (hedge 2).2 (edgeHi5_le (le_refl _) 2))
            (by rw [dist_comm]; exact (hedge 1).2) (by rw [dist_comm]; exact hdiag 1) hc4 hc3
        linarith
      · dsimp only [Fin.reduceFinMk] at ha hc1 hc2 hc3 hc4 hd12 hd23 hd34 hd13 hd14 hd_le_pi ⊢
        simp only [Fin.isValue, Fin.reduceAdd] at ha hc1 hc2 hc3 hc4 hd12 hd23 hd34 hd13 hd14 ⊢
        have hlt34 : dihTri (w 4) (w 2) (w 3) < Real.pi := by
          rw [dihTri_sym]
          exact dihTri_lt_pi_caseA (hnorm 4).1 (hnorm 4).2 (hnorm 3).1 (hnorm 3).2 (hnorm 2).1 (hnorm 2).2
            (by rw [dist_comm]; exact (hedge 3).1) (by rw [dist_comm]; exact le_trans (hedge 3).2 (edgeHi5_le (le_refl _) 3))
            (by rw [dist_comm]; exact (hedge 2).2) (by rw [dist_comm]; exact hdiag 2) hc4 hc3
        have h234 := dihTri_add_le_pi_of_lt_two_pi ha hc2 hc3 hc4 hd23 hd34
          (hidx_cyc _ _ _ (isCyclic5_shift 4 2 4 (by decide)))
          (by linarith [hd_le_pi 1 2 (by decide) (by decide)])
        have hlt12 : dihTri (w 4) (w 0) (w 1) < Real.pi :=
          dihTri_lt_pi_caseB (hnorm 4).1 (hnorm 4).2 (hnorm 0).1 (hnorm 0).2 (hnorm 1).1 (hnorm 1).2
            (hedge 4).1 (hedge 4).2 (hedge 0).2 (hdiag 4) hc1 hc2
        linarith
    have hle : poly5Angle w j ≤ Real.pi :=
      angle_sum3_le_pi_of_lt_two_pi ha hc1 hc2 hc3 hc4 hd12 hd23 hd34 hd14 hle_pi_of_sub
    have h123 := dihTri_add_of_det3_nonneg ha hc1 hc2 hc3 hd12 hd23 (by
      have h34_nn : 0 ≤ dihTri (w j) (w (j + 3)) (w (j + 4)) := by rw [dihTri_eq_arccos hc3 hc4]; exact Real.arccos_nonneg _
      unfold poly5Angle at hle; linarith)
    have h134 := dihTri_add_of_det3_nonneg ha hc1 hc3 hc4 hd13 hd34 (by unfold poly5Angle at hle; linarith)
    exact ⟨hle, by unfold poly5Angle; linarith⟩
  have hw_mem : w ∈ Poly5Pro := ⟨hnorm, hedge, hdiag, hidx_cyc, fun j => (h5ang_eq j).1⟩
  refine ⟨hw_mem, h01_lo, ?_⟩
  rw [tau6_eq_ear_add_rest (by norm_num) hv k]
  unfold tau5
  rw [Fin.sum_univ_five, (h5ang_eq 0).2, (h5ang_eq 1).2, (h5ang_eq 2).2, (h5ang_eq 3).2, (h5ang_eq 4).2]
  simp only [w, dropVert6, Fin.isValue, Fin.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
             Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
             Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Exact `6T1` Triangulation Identity on `Poly6`** (3 ears + central triangle `(0, 2, 4)`,
ZERO main diagonals touched!). -/
theorem poly6_6T1_split {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3} (hv : v ∈ Poly6 d_min) :
    tau6 v =
      tauTri (v 1) (v 0) (v 2) +
      tauTri (v 3) (v 2) (v 4) +
      tauTri (v 5) (v 4) (v 0) +
      tauTri (v 0) (v 2) (v 4) := by
  have h1 := poly6Angle_eq_dihTri_adj hd hv 1
  have h3 := poly6Angle_eq_dihTri_adj hd hv 3
  have h5 := poly6Angle_eq_dihTri_adj hd hv 5
  unfold tau6
  rw [Fin.sum_univ_six, h1, h3, h5]
  unfold poly6Angle
  simp only [Fin.isValue, Fin.reduceAdd]
  rw [tauTri_eq_rho_sum (v 1), tauTri_eq_rho_sum (v 3), tauTri_eq_rho_sum (v 5), tauTri_eq_rho_sum (v 0)]
  rw [dihTri_sym (v 1) (v 0) (v 2), dihTri_sym (v 0) (v 2) (v 1), dihTri_sym (v 2) (v 1) (v 0),
      dihTri_sym (v 3) (v 2) (v 4), dihTri_sym (v 2) (v 4) (v 3), dihTri_sym (v 4) (v 3) (v 2),
      dihTri_sym (v 5) (v 4) (v 0), dihTri_sym (v 4) (v 0) (v 5), dihTri_sym (v 0) (v 5) (v 4)]
  ring

/-- Exact 4-gon decomposition of a 6-gon along main diagonal `(v i, v (i+3))` when `dist (v i) (v (i+3)) ≤ 3.01`!
Gives ALL THREE evaluation modes for each half-quad `(a, b, c, d)` (triangulation 1, triangulation 2,
and 4-triangle Lagrange average!). -/
noncomputable def quadTau (a b c d : V3) : ℝ :=
  rhoV ‖a‖ * dihTri a b d + rhoV ‖b‖ * dihTri b c a +
  rhoV ‖c‖ * dihTri c d b + rhoV ‖d‖ * dihTri d a c - 2 * (Real.pi + sol0V)

theorem poly6_main_diag_split {v : Fin 6 → V3} (hv : v ∈ Poly6 2.52) (i : Fin 6)
    (hmain : dist (v i) (v (i + 3)) ≤ 3.01) :
    tau6 v = quadTau (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) +
             quadTau (v (i + 3)) (v (i + 4)) (v (i + 5)) (v i) ∧
    (quadTau (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) =
      tauTri (v (i + 1)) (v i) (v (i + 2)) + tauTri (v (i + 3)) (v i) (v (i + 2))) ∧
    (quadTau (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) =
      tauTri (v (i + 2)) (v (i + 1)) (v (i + 3)) + tauTri (v i) (v (i + 1)) (v (i + 3))) ∧
    (∀ cDih r1 : ℝ,
      let Q (a b c : V3) : ℝ :=
        (1 / 2) * tauTri a b c + cDih * (dihTri a b c - dihTri b c a - dihTri c a b) +
        r1 * (2 * ‖a‖ - ‖b‖ - ‖c‖)
      quadTau (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) =
        Q (v (i + 1)) (v (i + 2)) (v i) + Q (v (i + 3)) (v i) (v (i + 2)) +
        Q (v (i + 2)) (v (i + 3)) (v (i + 1)) + Q (v i) (v (i + 1)) (v (i + 3))) := by
  have hnp : ∀ m : Fin 6, 0 < ‖v m‖ := fun m => by linarith [(hv.1 m).1]
  have hc03 : 0 < ‖cross3 (v i) (v (i + 3))‖ := by
    have hups := upsX_pos_of_edge_301 (hv.1 i).1 (hv.1 i).2 (hv.1 (i + 3)).1 (hv.1 (i + 3)).2
      (by linarith [hv.2.2.2.1 i]) hmain
    have h4 := four_norm_cross3_sq_eq_upsX (v i) (v (i + 3))
    have hsq : ∀ x : ℝ, x * x = x ^ 2 := fun x => (sq x).symm
    simp only [hsq] at hups
    nlinarith [norm_nonneg (cross3 (v i) (v (i + 3)))]
  have hc30 : 0 < ‖cross3 (v (i + 3)) (v i)‖ := by rwa [cross3_anticomm, norm_neg]
  obtain ⟨hc01, hc02, hc04, hc05⟩ := poly6_cross3_step12 (by norm_num) hv i
  obtain ⟨hc12, hc13, hc15, hc10⟩ := poly6_cross3_step12 (by norm_num) hv (i + 1)
  rw [f6_11] at hc12; rw [f6_12] at hc13; rw [f6_14] at hc15; rw [f6_15] at hc10
  obtain ⟨hc23, hc24, hc20, hc21⟩ := poly6_cross3_step12 (by norm_num) hv (i + 2)
  rw [f6_21] at hc23; rw [f6_22] at hc24; rw [f6_24] at hc20; rw [f6_25] at hc21
  obtain ⟨hc34, hc35, hc31, hc32⟩ := poly6_cross3_step12 (by norm_num) hv (i + 3)
  rw [f6_31] at hc34; rw [f6_32] at hc35; rw [f6_34] at hc31; rw [f6_35] at hc32
  -- Split `poly6Angle v i` across `v (i+3)` and `poly6Angle v (i+3)` across `v i`:
  have hsplit_0 : poly6Angle v i = dihTri (v i) (v (i + 1)) (v (i + 3)) + dihTri (v i) (v (i + 3)) (v (i + 5)) := by
    rw [poly6Angle_eq_dihTri_adj (by norm_num) hv i]
    have h013_le : dihTri (v i) (v (i + 1)) (v (i + 3)) + dihTri (v i) (v (i + 3)) (v (i + 5)) ≤ Real.pi := by
      have h23_lt : dihTri (v i) (v (i + 2)) (v (i + 3)) < Real.pi := by
        rw [dihTri_sym]
        exact dihTri_lt_pi_caseA (hv.1 i).1 (hv.1 i).2 (hv.1 (i + 3)).1 (hv.1 (i + 3)).2 (hv.1 (i + 2)).1 (hv.1 (i + 2)).2
          (by linarith [hv.2.2.2.1 i]) hmain (by rw [dist_comm]; have := (hv.2.1 (i + 2)).2; rwa [f6_21] at this)
          (hv.2.2.1 i) hc03 hc02
      have h34_lt : dihTri (v i) (v (i + 3)) (v (i + 4)) < Real.pi :=
        dihTri_lt_pi_caseA (hv.1 i).1 (hv.1 i).2 (hv.1 (i + 3)).1 (hv.1 (i + 3)).2 (hv.1 (i + 4)).1 (hv.1 (i + 4)).2
          (by linarith [hv.2.2.2.1 i]) hmain (by have := (hv.2.1 (i + 3)).2; rwa [f6_31] at this)
          (by rw [dist_comm]; have := hv.2.2.1 (i + 4); rwa [f6_42] at this) hc03 hc04
      have h234_le := dihTri_add_le_pi_of_lt_two_pi (hnp i) hc02 hc03 hc04
        (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 2 3 (by decide)))
        (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 3 4 (by decide)))
        (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 2 4 (by decide))) (by linarith)
      have h234_eq := dihTri_add_of_det3_nonneg (hnp i) hc02 hc03 hc04
        (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 2 3 (by decide)))
        (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 3 4 (by decide))) h234_le
      have hle := hv.2.2.2.2.2 i; unfold poly6Angle at hle
      have h123 := dihTri_add_of_det3_nonneg (hnp i) hc01 hc02 hc03
        (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 2 (by decide)))
        (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 2 3 (by decide))) (by
          have hnn1 : 0 ≤ dihTri (v i) (v (i + 3)) (v (i + 4)) := by rw [dihTri_eq_arccos hc03 hc04]; exact Real.arccos_nonneg _
          have hnn2 : 0 ≤ dihTri (v i) (v (i + 4)) (v (i + 5)) := by rw [dihTri_eq_arccos hc04 hc05]; exact Real.arccos_nonneg _
          linarith)
      have h345 := dihTri_add_of_det3_nonneg (hnp i) hc03 hc04 hc05
        (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 3 4 (by decide)))
        (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 4 5 (by decide))) (by
          have hnn1 : 0 ≤ dihTri (v i) (v (i + 1)) (v (i + 2)) := by rw [dihTri_eq_arccos hc01 hc02]; exact Real.arccos_nonneg _
          have hnn2 : 0 ≤ dihTri (v i) (v (i + 2)) (v (i + 3)) := by rw [dihTri_eq_arccos hc02 hc03]; exact Real.arccos_nonneg _
          linarith)
      linarith
    exact dihTri_add_of_det3_nonneg (hnp i) hc01 hc03 hc05
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 3 (by decide)))
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 3 5 (by decide))) h013_le
  -- By exact symmetry at `i + 3`:
  have hsplit_3 : poly6Angle v (i + 3) =
      dihTri (v (i + 3)) (v (i + 4)) (v i) + dihTri (v (i + 3)) (v i) (v (i + 2)) := by
    rw [poly6Angle_eq_dihTri_adj (by norm_num) hv (i + 3), f6_31, f6_35]
    have h23_lt : dihTri (v (i + 3)) (v (i + 5)) (v i) < Real.pi := by
      rw [dihTri_sym]
      exact dihTri_lt_pi_caseA (hv.1 (i + 3)).1 (hv.1 (i + 3)).2 (hv.1 i).1 (hv.1 i).2 (hv.1 (i + 5)).1 (hv.1 (i + 5)).2
        (by rw [dist_comm]; linarith [hv.2.2.2.1 i]) (by rw [dist_comm]; exact hmain)
        (by rw [dist_comm]; have := (hv.2.1 (i + 5)).2; rwa [f6_51] at this)
        (by have := hv.2.2.1 (i + 3); rwa [f6_32] at this) hc30 hc35
    have h34_lt : dihTri (v (i + 3)) (v i) (v (i + 1)) < Real.pi :=
      dihTri_lt_pi_caseA (hv.1 (i + 3)).1 (hv.1 (i + 3)).2 (hv.1 i).1 (hv.1 i).2 (hv.1 (i + 1)).1 (hv.1 (i + 1)).2
        (by rw [dist_comm]; linarith [hv.2.2.2.1 i]) (by rw [dist_comm]; exact hmain)
        (hv.2.1 i).2 (by rw [dist_comm]; have := hv.2.2.1 (i + 1); rwa [f6_12] at this) hc30 hc31
    have h234_le := dihTri_add_le_pi_of_lt_two_pi (hnp (i + 3)) hc35 hc30 hc31
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 2 3 (by decide)); rwa [f6_32, f6_33] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 3 4 (by decide)); rwa [f6_33, f6_34] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 2 4 (by decide)); rwa [f6_32, f6_34] at this) (by linarith)
    have h234_eq := dihTri_add_of_det3_nonneg (hnp (i + 3)) hc35 hc30 hc31
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 2 3 (by decide)); rwa [f6_32, f6_33] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 3 4 (by decide)); rwa [f6_33, f6_34] at this) h234_le
    have hle := hv.2.2.2.2.2 (i + 3); unfold poly6Angle at hle; rw [f6_31, f6_32, f6_34, f6_35] at hle
    have h123 := dihTri_add_of_det3_nonneg (hnp (i + 3)) hc34 hc35 hc30
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 1 2 (by decide)); rwa [f6_31, f6_32] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 2 3 (by decide)); rwa [f6_32, f6_33] at this) (by
        have hnn1 : 0 ≤ dihTri (v (i + 3)) (v i) (v (i + 1)) := by rw [dihTri_eq_arccos hc30 hc31]; exact Real.arccos_nonneg _
        have hnn2 : 0 ≤ dihTri (v (i + 3)) (v (i + 1)) (v (i + 2)) := by rw [dihTri_eq_arccos hc31 hc32]; exact Real.arccos_nonneg _
        linarith)
    have h345 := dihTri_add_of_det3_nonneg (hnp (i + 3)) hc30 hc31 hc32
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 3 4 (by decide)); rwa [f6_33, f6_34] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 4 5 (by decide)); rwa [f6_34, f6_35] at this) (by
        have hnn1 : 0 ≤ dihTri (v (i + 3)) (v (i + 4)) (v (i + 5)) := by rw [dihTri_eq_arccos hc34 hc35]; exact Real.arccos_nonneg _
        have hnn2 : 0 ≤ dihTri (v (i + 3)) (v (i + 5)) (v i) := by rw [dihTri_eq_arccos hc35 hc30]; exact Real.arccos_nonneg _
        linarith)
    exact dihTri_add_of_det3_nonneg (hnp (i + 3)) hc34 hc30 hc32
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 1 3 (by decide)); rwa [f6_31, f6_33] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 3 5 (by decide)); rwa [f6_33, f6_35] at this) (by linarith)
  -- Four dihedral splits of the left 4-gon `(v i, v(i+1), v(i+2), v(i+3))`:
  have hq_d0 : dihTri (v i) (v (i + 1)) (v (i + 3)) =
      dihTri (v i) (v (i + 1)) (v (i + 2)) + dihTri (v i) (v (i + 2)) (v (i + 3)) := by
    have h12 : dihTri (v i) (v (i + 1)) (v (i + 2)) < Real.pi :=
      dihTri_lt_pi_caseA (hv.1 i).1 (hv.1 i).2 (hv.1 (i + 1)).1 (hv.1 (i + 1)).2 (hv.1 (i + 2)).1 (hv.1 (i + 2)).2
        (hv.2.1 i).1 (by linarith [(hv.2.1 i).2]) (by have := (hv.2.1 (i + 1)).2; rwa [f6_11] at this) (hv.2.2.1 i) hc01 hc02
    have h23 : dihTri (v i) (v (i + 2)) (v (i + 3)) ≤ Real.pi := by rw [dihTri_eq_arccos hc02 hc03]; exact Real.arccos_le_pi _
    have hle := dihTri_add_le_pi_of_lt_two_pi (hnp i) hc01 hc02 hc03
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 2 (by decide)))
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 2 3 (by decide)))
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 3 (by decide))) (by linarith)
    exact dihTri_add_of_det3_nonneg (hnp i) hc01 hc02 hc03
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 2 (by decide)))
      (hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 2 3 (by decide))) hle
  have hq_d1 : dihTri (v (i + 1)) (v (i + 2)) (v i) =
      dihTri (v (i + 1)) (v (i + 2)) (v (i + 3)) + dihTri (v (i + 1)) (v (i + 3)) (v i) := by
    have h123 : dihTri (v (i + 1)) (v (i + 2)) (v (i + 3)) < Real.pi :=
      dihTri_lt_pi_caseA (hv.1 (i + 1)).1 (hv.1 (i + 1)).2 (hv.1 (i + 2)).1 (hv.1 (i + 2)).2 (hv.1 (i + 3)).1 (hv.1 (i + 3)).2
        (by have := (hv.2.1 (i + 1)).1; rwa [f6_11] at this) (by have := (hv.2.1 (i + 1)).2; rw [f6_11] at this; linarith)
        (by have := (hv.2.1 (i + 2)).2; rwa [f6_21] at this) (by have := hv.2.2.1 (i + 1); rwa [f6_12] at this) hc12 hc13
    have h30 : dihTri (v (i + 1)) (v (i + 3)) (v i) ≤ Real.pi := by rw [dihTri_eq_arccos hc13 hc10]; exact Real.arccos_le_pi _
    have hsum_le := dihTri_add_le_pi_of_lt_two_pi (hnp (i + 1)) hc12 hc13 hc10
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 1) 1 2 (by decide)); rwa [f6_11, f6_12] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 1) 2 5 (by decide)); rwa [f6_12, f6_15] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 1) 1 5 (by decide)); rwa [f6_11, f6_15] at this) (by linarith)
    exact dihTri_add_of_det3_nonneg (hnp (i + 1)) hc12 hc13 hc10
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 1) 1 2 (by decide)); rwa [f6_11, f6_12] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 1) 2 5 (by decide)); rwa [f6_12, f6_15] at this) hsum_le
  have hq_d2 : dihTri (v (i + 2)) (v (i + 3)) (v (i + 1)) =
      dihTri (v (i + 2)) (v (i + 3)) (v i) + dihTri (v (i + 2)) (v i) (v (i + 1)) := by
    have h01 : dihTri (v (i + 2)) (v i) (v (i + 1)) < Real.pi := by
      rw [dihTri_sym]
      exact dihTri_lt_pi_caseA (hv.1 (i + 2)).1 (hv.1 (i + 2)).2 (hv.1 (i + 1)).1 (hv.1 (i + 1)).2 (hv.1 i).1 (hv.1 i).2
        (by rw [dist_comm]; have := (hv.2.1 (i + 1)).1; rwa [f6_11] at this)
        (by rw [dist_comm]; have := (hv.2.1 (i + 1)).2; rw [f6_11] at this; linarith)
        (by rw [dist_comm]; exact (hv.2.1 i).2) (by rw [dist_comm]; exact hv.2.2.1 i) hc21 hc20
    have h30 : dihTri (v (i + 2)) (v (i + 3)) (v i) ≤ Real.pi := by rw [dihTri_eq_arccos hc23 hc20]; exact Real.arccos_le_pi _
    have hsum_le := dihTri_add_le_pi_of_lt_two_pi (hnp (i + 2)) hc23 hc20 hc21
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 2) 1 4 (by decide)); rwa [f6_21, f6_24] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 2) 4 5 (by decide)); rwa [f6_24, f6_25] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 2) 1 5 (by decide)); rwa [f6_21, f6_25] at this) (by linarith)
    exact dihTri_add_of_det3_nonneg (hnp (i + 2)) hc23 hc20 hc21
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 2) 1 4 (by decide)); rwa [f6_21, f6_24] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 2) 4 5 (by decide)); rwa [f6_24, f6_25] at this) hsum_le
  have hq_d3 : dihTri (v (i + 3)) (v i) (v (i + 2)) =
      dihTri (v (i + 3)) (v i) (v (i + 1)) + dihTri (v (i + 3)) (v (i + 1)) (v (i + 2)) := by
    have h12 : dihTri (v (i + 3)) (v (i + 1)) (v (i + 2)) < Real.pi := by
      rw [dihTri_sym]
      exact dihTri_lt_pi_caseA (hv.1 (i + 3)).1 (hv.1 (i + 3)).2 (hv.1 (i + 2)).1 (hv.1 (i + 2)).2 (hv.1 (i + 1)).1 (hv.1 (i + 1)).2
        (by rw [dist_comm]; have := (hv.2.1 (i + 2)).1; rwa [f6_21] at this)
        (by rw [dist_comm]; have := (hv.2.1 (i + 2)).2; rw [f6_21] at this; linarith)
        (by rw [dist_comm]; have := (hv.2.1 (i + 1)).2; rwa [f6_11] at this)
        (by rw [dist_comm]; have := hv.2.2.1 (i + 1); rwa [f6_12] at this) hc32 hc31
    have h01 : dihTri (v (i + 3)) (v i) (v (i + 1)) ≤ Real.pi := by rw [dihTri_eq_arccos hc30 hc31]; exact Real.arccos_le_pi _
    have hsum_le := dihTri_add_le_pi_of_lt_two_pi (hnp (i + 3)) hc30 hc31 hc32
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 3 4 (by decide)); rwa [f6_33, f6_34] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 4 5 (by decide)); rwa [f6_34, f6_35] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 3 5 (by decide)); rwa [f6_33, f6_35] at this) (by linarith)
    exact dihTri_add_of_det3_nonneg (hnp (i + 3)) hc30 hc31 hc32
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 3 4 (by decide)); rwa [f6_33, f6_34] at this)
      (by have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 4 5 (by decide)); rwa [f6_34, f6_35] at this) hsum_le
  have htri1 : quadTau (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) =
      tauTri (v (i + 1)) (v i) (v (i + 2)) + tauTri (v (i + 3)) (v i) (v (i + 2)) := by
    unfold quadTau
    rw [hq_d0, hq_d2, tauTri_eq_rho_sum (v (i + 1)), tauTri_eq_rho_sum (v (i + 3)),
        dihTri_sym (v (i + 1)) (v i) (v (i + 2)), dihTri_sym (v i) (v (i + 2)) (v (i + 1)),
        dihTri_sym (v (i + 2)) (v (i + 1)) (v i)]
    ring
  have htri2 : quadTau (v i) (v (i + 1)) (v (i + 2)) (v (i + 3)) =
      tauTri (v (i + 2)) (v (i + 1)) (v (i + 3)) + tauTri (v i) (v (i + 1)) (v (i + 3)) := by
    unfold quadTau
    rw [hq_d1, hq_d3, tauTri_eq_rho_sum (v (i + 2)), tauTri_eq_rho_sum (v i),
        dihTri_sym (v (i + 2)) (v (i + 1)) (v (i + 3)), dihTri_sym (v (i + 1)) (v (i + 3)) (v (i + 2)),
        dihTri_sym (v (i + 3)) (v (i + 2)) (v (i + 1))]
    ring
  refine ⟨?_, htri1, htri2, fun cDih r1 => ?_⟩
  · have hsum : (∑ m : Fin 6, rhoV ‖v m‖ * poly6Angle v m) =
        rhoV ‖v i‖ * poly6Angle v i + rhoV ‖v (i + 1)‖ * poly6Angle v (i + 1) +
        rhoV ‖v (i + 2)‖ * poly6Angle v (i + 2) + rhoV ‖v (i + 3)‖ * poly6Angle v (i + 3) +
        rhoV ‖v (i + 4)‖ * poly6Angle v (i + 4) + rhoV ‖v (i + 5)‖ * poly6Angle v (i + 5) := by
      have hbij := (Equiv.sum_comp (Equiv.addLeft i) (fun m => rhoV ‖v m‖ * poly6Angle v m)).symm
      rw [hbij, Fin.sum_univ_six]; simp only [Equiv.coe_addLeft, add_zero]
    have ha1 : poly6Angle v (i + 1) = dihTri (v (i + 1)) (v (i + 2)) (v i) := by
      rw [poly6Angle_eq_dihTri_adj (by norm_num) hv (i + 1), f6_11, f6_15]
    have ha2 : poly6Angle v (i + 2) = dihTri (v (i + 2)) (v (i + 3)) (v (i + 1)) := by
      rw [poly6Angle_eq_dihTri_adj (by norm_num) hv (i + 2), f6_21, f6_25]
    have ha4 : poly6Angle v (i + 4) = dihTri (v (i + 4)) (v (i + 5)) (v (i + 3)) := by
      rw [poly6Angle_eq_dihTri_adj (by norm_num) hv (i + 4), f6_41, f6_45]
    have ha5 : poly6Angle v (i + 5) = dihTri (v (i + 5)) (v i) (v (i + 4)) := by
      rw [poly6Angle_eq_dihTri_adj (by norm_num) hv (i + 5), f6_51, f6_55]
    unfold tau6 quadTau
    rw [hsum, hsplit_0, ha1, ha2, hsplit_3, ha4, ha5]; ring
  · have hswap : ∀ a b c : V3, tauTri a b c = tauTri a c b := fun a b c => by
      rw [tauTri_eq_rho_sum, tauTri_eq_rho_sum, dihTri_sym a b c, dihTri_sym b c a, dihTri_sym c a b]; ring
    dsimp only
    rw [hswap (v (i + 1)) (v (i + 2)) (v i), hswap (v (i + 2)) (v (i + 3)) (v (i + 1))]
    linear_combination (1 / 2) * htri1 + (1 / 2) * htri2 - cDih * hq_d0 - cDih * hq_d1 - cDih * hq_d2 - cDih * hq_d3

private lemma sol0V_bounds6 : (0.55 : ℝ) < sol0V ∧ sol0V < 0.552 := by
  unfold sol0V solY dihY dihXf
  have hΔ : deltaX (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) = 128 := by unfold deltaX; norm_num
  have hd4 : deltaX4 (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) = 16 := by unfold deltaX4; norm_num
  rw [hΔ, hd4]
  have h2048 : (4 : ℝ) * (2 * 2) * 128 = 2048 := by norm_num
  rw [h2048]
  have hrt : atn2 (Real.sqrt 2048) (-16) = -Real.arctan (1 / Real.sqrt 8) := by
    have h1 : |-16| < Real.sqrt 2048 := by
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      have hsq : (16 : ℝ) ^ 2 < Real.sqrt 2048 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg 2048]
    unfold atn2; simp only [h1, ↓reduceIte]
    have hsq : Real.sqrt 2048 = 16 * Real.sqrt 8 := by
      rw [show (2048 : ℝ) = 16 ^ 2 * 8 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [hsq, show (-16 : ℝ) / (16 * Real.sqrt 8) = -(1 / Real.sqrt 8) by
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 8)], Real.arctan_neg]
  rw [hrt]
  have h1s8_lo : (0.3535 : ℝ) ≤ 1 / Real.sqrt 8 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (0.3535 * Real.sqrt 8) ^ 2 ≤ (1 : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 8]
  have h1s8_hi : 1 / Real.sqrt 8 ≤ (0.3536 : ℝ) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (1 : ℝ) ^ 2 ≤ (0.3536 * Real.sqrt 8) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 8]
  have hat_lb : (0.33975 : ℝ) ≤ Real.arctan 0.3535 := by
    have := arctan_ge_poly7 (by norm_num : (0 : ℝ) ≤ 0.3535); norm_num at this; linarith
  have hat_ub : Real.arctan 0.3536 < 0.3401 := by
    let g : ℝ → ℝ := fun t => (t - t ^ 3 / 3 + t ^ 5 / 5) - Real.arctan t
    have hdg : ∀ t : ℝ, HasDerivAt g (t ^ 6 / (1 + t ^ 2)) t := fun t => by
      have hp : HasDerivAt (fun s : ℝ => s - s ^ 3 / 3 + s ^ 5 / 5) (1 - t ^ 2 + t ^ 4) t :=
        (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
          ((hasDerivAt_pow 5 t).div_const 5)).congr_deriv (by ring)
      refine (hp.sub (Real.hasDerivAt_arctan t)).congr_deriv ?_
      have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]; ring
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t => (hdg t).continuousAt).continuousOn
      (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hdg t).deriv]; positivity)
    have hle := hmono Set.self_mem_Ici (by norm_num : (0 : ℝ) ≤ 0.3536) (by norm_num)
    have hz : g 0 = 0 := by simp [g]
    rw [hz] at hle; dsimp only [g] at hle; norm_num at hle; linarith
  have hat1 := le_trans hat_lb (Real.arctan_le_arctan_iff.mpr h1s8_lo)
  have hat2 := lt_of_le_of_lt (Real.arctan_le_arctan_iff.mpr h1s8_hi) hat_ub
  have hpi1 := Real.pi_gt_d4; have hpi2 := Real.pi_lt_d4
  constructor <;> linarith

/-- **Antipodal-Vertex Exclusion on `Poly6`**:
If `v ∈ Poly6 d_min`, all 6 short diagonals are `> 3.01`, and `tau6 v < 0.72`, then
**EVERY** pair of distinct vertices `i ≠ j` in `Fin 6` satisfies `0 < ‖cross3 (v i) (v j)‖`! -/
theorem poly6_cross3_pos_all_of_tau_lt {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3}
    (hv : v ∈ Poly6 d_min) (hshort : ∀ i : Fin 6, 3.01 < dist (v i) (v (i + 2)))
    (htau : tau6 v < 0.72) {i j : Fin 6} (hij : i ≠ j) :
    0 < ‖cross3 (v i) (v j)‖ := by
  have h12 := poly6_cross3_step12 hd hv i
  have hcases : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact h12.1
  · exact h12.2.1
  · -- Main diagonal `(v i, v (i + 3))`: if `‖cross3 (v i) (v (i + 3))‖ = 0`, then `v (i + 3) = -t • v i`!
    by_contra hle
    have hcr0 : ‖cross3 (v i) (v (i + 3))‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hups0 : upsX (‖v i‖ ^ 2) (‖v (i + 3)‖ ^ 2) (dist (v i) (v (i + 3)) ^ 2) = 0 := by
      have h4 := four_norm_cross3_sq_eq_upsX (v i) (v (i + 3)); rw [hcr0] at h4; linarith
    have hfac : upsX (‖v i‖ ^ 2) (‖v (i + 3)‖ ^ 2) (dist (v i) (v (i + 3)) ^ 2) =
        (‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i + 3))) * (‖v i‖ + ‖v (i + 3)‖ - dist (v i) (v (i + 3))) *
        (‖v i‖ - ‖v (i + 3)‖ + dist (v i) (v (i + 3))) * (-‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i + 3))) := by
      unfold upsX; ring
    rw [hfac] at hups0
    have hdi3 : 2 ≤ dist (v i) (v (i + 3)) := le_trans hd (hv.2.2.2.1 i)
    have hanti : dist (v i) (v (i + 3)) = ‖v i‖ + ‖v (i + 3)‖ := by
      have h1 : 0 < ‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i + 3)) := by linarith [(hv.1 i).1, (hv.1 (i + 3)).1]
      have h3 : 0 < ‖v i‖ - ‖v (i + 3)‖ + dist (v i) (v (i + 3)) := by linarith [(hv.1 i).1, (hv.1 (i + 3)).2]
      have h4 : 0 < -‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i + 3)) := by linarith [(hv.1 i).2, (hv.1 (i + 3)).1]
      rcases mul_eq_zero.mp hups0 with h123 | h40
      · rcases mul_eq_zero.mp h123 with h12' | h30
        · rcases mul_eq_zero.mp h12' with h10 | h20 <;> linarith
        · linarith
      · linarith
    have hdot_anti : dot3 (v i) (v (i + 3)) = -(‖v i‖ * ‖v (i + 3)‖) := by
      have := dist_sq_eq_dot3 (v i) (v (i + 3)); rw [hanti] at this; linarith
    have hlin0 : ‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3) = 0 := by
      have hsq : ‖‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3)‖ ^ 2 = 0 := by
        rw [← dot3_self]
        have hexp : dot3 (‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3)) (‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3)) =
            ‖v (i + 3)‖ ^ 2 * dot3 (v i) (v i) + 2 * ‖v i‖ * ‖v (i + 3)‖ * dot3 (v i) (v (i + 3)) +
            ‖v i‖ ^ 2 * dot3 (v (i + 3)) (v (i + 3)) := by unfold dot3; simp; ring
        rw [hexp, dot3_self, dot3_self, hdot_anti]; ring
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3))])
    have hv3_eq : v (i + 3) = -(‖v (i + 3)‖ / ‖v i‖) • v i := by
      have hni : ‖v i‖ ≠ 0 := by linarith [(hv.1 i).1]
      ext k; have hk := congrArg (fun x : V3 => x.ofLp k) hlin0
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hk ⊢
      field_simp [hni]; linarith
    -- Deduce `det3 (v i) (v (i+1)) (v (i+2)) = 0`, `det3 (v i) (v (i+4)) (v (i+5)) = 0`, hence 4 flat angles = π!
    have hflat_of_det0 : ∀ m : Fin 6, det3 (v m) (v (m + 1)) (v (m + 5)) = 0 → poly6Angle v m = Real.pi := by
      intro m hdm0
      rw [poly6Angle_eq_dihTri_adj hd hv m]
      have hm_pos : 0 < dihTri (v m) (v (m + 1)) (v (m + 5)) := by
        unfold dihTri
        exact dihY_pos_of_diag_ge_301 (hv.1 m).1 (hv.1 m).2 (hv.1 (m + 1)).1 (hv.1 (m + 1)).2
          (hv.1 (m + 5)).1 (hv.1 (m + 5)).2
          (by have := (hshort (m + 5)).le; rw [f6_52, dist_comm] at this; exact this)
          (by have := (hv.2.1 (m + 5)).1; rw [f6_51, dist_comm] at this; exact this)
          (by have := (hv.2.1 (m + 5)).2; rw [f6_51, dist_comm] at this; exact this)
          (hv.2.1 m).1 (hv.2.1 m).2
      obtain ⟨hm1, _, _, hm5⟩ := poly6_cross3_step12 hd hv m
      have hs := (cos_sin_dihTri (by linarith [(hv.1 m).1]) hm1 hm5 (by rw [hdm0])).2
      rw [hdm0, mul_zero, zero_div] at hs
      have hle_pi : dihTri (v m) (v (m + 1)) (v (m + 5)) ≤ Real.pi := by
        rw [dihTri_eq_arccos hm1 hm5]; exact Real.arccos_le_pi _
      by_contra hne_pi
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hm_pos (lt_of_le_of_ne hle_pi hne_pi)
      linarith
    have hdet_012 : det3 (v i) (v (i + 1)) (v (i + 2)) = 0 := by
      have hge := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 1 2 (by decide))
      have hle' : 0 ≤ det3 (v (i + 1)) (v (i + 2)) (v (i + 3)) := by
        have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 1) 1 2 (by decide)); rwa [f6_11, f6_12] at this
      rw [hv3_eq, det3_smul_right, det3_cyclic, det3_cyclic] at hle'
      have hpos_r : 0 < ‖v (i + 3)‖ / ‖v i‖ := div_pos (by linarith [(hv.1 (i + 3)).1]) (by linarith [(hv.1 i).1])
      nlinarith
    have hdet_045 : det3 (v i) (v (i + 4)) (v (i + 5)) = 0 := by
      have hge := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift i 4 5 (by decide))
      have hle' : 0 ≤ det3 (v (i + 3)) (v (i + 4)) (v (i + 5)) := by
        have := hv.2.2.2.2.1 _ _ _ (isCyclic6_shift (i + 3) 1 2 (by decide)); rwa [f6_31, f6_32] at this
      rw [hv3_eq, det3_smul_left] at hle'
      have hpos_r : 0 < ‖v (i + 3)‖ / ‖v i‖ := div_pos (by linarith [(hv.1 (i + 3)).1]) (by linarith [(hv.1 i).1])
      nlinarith
    have ha1 : poly6Angle v (i + 1) = Real.pi := hflat_of_det0 (i + 1) (by
      rw [f6_11, f6_15, det3_cyclic, det3_cyclic]; exact hdet_012)
    have ha2 : poly6Angle v (i + 2) = Real.pi := hflat_of_det0 (i + 2) (by
      rw [f6_21, f6_25, hv3_eq, det3_smul_mid, det3_cyclic, hdet_012, mul_zero])
    have ha4 : poly6Angle v (i + 4) = Real.pi := hflat_of_det0 (i + 4) (by
      rw [f6_41, f6_45, hv3_eq, det3_smul_right, det3_cyclic, det3_cyclic, hdet_045, mul_zero])
    have ha5 : poly6Angle v (i + 5) = Real.pi := hflat_of_det0 (i + 5) (by
      rw [f6_51, f6_55, det3_cyclic]; exact hdet_045)
    have hsol_bounds : 0.55 < sol0V ∧ sol0V < 0.552 := sol0V_bounds6
    have hrho_ge_one : ∀ y : ℝ, 2 ≤ y → 1 ≤ rhoV y := fun y hy => by
      unfold rhoV const1
      have hs0 : 0 < solY 2 2 2 2 2 2 := by change (0 : ℝ) < sol0V; linarith [hsol_bounds.1]
      have h1 : 0 < solY 2 2 2 2 2 2 / Real.pi := div_pos hs0 Real.pi_pos
      have h2 : 0 ≤ solY 2 2 2 2 2 2 / Real.pi * (y - 2) / (2.52 - 2) :=
        div_nonneg (mul_nonneg h1.le (by linarith)) (by norm_num)
      linarith
    -- Bound each pole `m ∈ {i, i+3}` + its two flat neighbors: `rho(m)*ang(m) + (rho(m+1)-1)*π + (rho(m+5)-1)*π ≥ 1.47`!
    have hpole : ∀ m : Fin 6, 1.47 ≤
        rhoV ‖v m‖ * poly6Angle v m + (rhoV ‖v (m + 1)‖ - 1) * Real.pi + (rhoV ‖v (m + 5)‖ - 1) * Real.pi := by
      intro m
      have hr0 := hrho_ge_one _ (hv.1 m).1
      have hr1 := hrho_ge_one _ (hv.1 (m + 1)).1
      have hr5 := hrho_ge_one _ (hv.1 (m + 5)).1
      have hang_nn : 0 ≤ poly6Angle v m := by
        rw [poly6Angle_eq_dihTri_adj hd hv m]
        obtain ⟨hm1, _, _, hm5⟩ := poly6_cross3_step12 hd hv m
        rw [dihTri_eq_arccos hm1 hm5]; exact Real.arccos_nonneg _
      have h301 : 3.01 ≤ dist (v (m + 1)) (v (m + 5)) := by
        have := (hshort (m + 5)).le; rw [f6_52, dist_comm] at this; exact this
      have he5 : 2 ≤ dist (v m) (v (m + 5)) ∧ dist (v m) (v (m + 5)) ≤ 2.52 := by
        have := hv.2.1 (m + 5); rw [f6_51, dist_comm] at this; exact this
      have he1 := hv.2.1 m
      by_cases hsmall : ‖v (m + 1)‖ ≤ 2.20 ∧ ‖v (m + 5)‖ ≤ 2.20
      · -- `deltaX4 < 0` ⇒ `poly6Angle v m > π / 2 > 1.57 > 1.47`!
        have hd4_neg : deltaX4 (‖v m‖ * ‖v m‖) (‖v (m + 1)‖ * ‖v (m + 1)‖) (‖v (m + 5)‖ * ‖v (m + 5)‖)
            (dist (v (m + 1)) (v (m + 5)) * dist (v (m + 1)) (v (m + 5)))
            (dist (v m) (v (m + 5)) * dist (v m) (v (m + 5)))
            (dist (v m) (v (m + 1)) * dist (v m) (v (m + 1))) < 0 := by
          unfold deltaX4
          set x1 := ‖v m‖ * ‖v m‖; set x2 := ‖v (m + 1)‖ * ‖v (m + 1)‖; set x3 := ‖v (m + 5)‖ * ‖v (m + 5)‖
          set x4 := dist (v (m + 1)) (v (m + 5)) * dist (v (m + 1)) (v (m + 5))
          set x5 := dist (v m) (v (m + 5)) * dist (v m) (v (m + 5))
          set x6 := dist (v m) (v (m + 1)) * dist (v m) (v (m + 1))
          have hx1a : (4 : ℝ) ≤ x1 := by nlinarith [(hv.1 m).1]
          have hx1b : x1 ≤ 6.3504 := by nlinarith [(hv.1 m).1, (hv.1 m).2]
          have hx2a : (4 : ℝ) ≤ x2 := by nlinarith [(hv.1 (m + 1)).1]
          have hx2b : x2 ≤ 4.84 := by nlinarith [(hv.1 (m + 1)).1, hsmall.1]
          have hx3a : (4 : ℝ) ≤ x3 := by nlinarith [(hv.1 (m + 5)).1]
          have hx3b : x3 ≤ 4.84 := by nlinarith [(hv.1 (m + 5)).1, hsmall.2]
          have hx4a : (9.0601 : ℝ) ≤ x4 := by nlinarith [h301]
          have hx5a : (4 : ℝ) ≤ x5 := by nlinarith [he5.1]
          have hx5b : x5 ≤ 6.3504 := by nlinarith [he5.1, he5.2]
          have hx6a : (4 : ℝ) ≤ x6 := by nlinarith [he1.1]
          have hx6b : x6 ≤ 6.3504 := by nlinarith [he1.1, he1.2]
          have h1 : -x2 * x3 - x1 * x4 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 - x4 + x5 + x6) ≤
              -x2 * x3 + x2 * x5 + x3 * x6 - x5 * x6 + x1 * (-x1 + x2 + x3 - 18.1202 + x5 + x6) := by nlinarith only [hx1a, hx4a]
          have h2 : x2 * x5 + x3 * x6 - x5 * x6 + x1 * (x5 + x6) ≤
              x2 * 6.3504 + x3 * 6.3504 - 6.3504 * 6.3504 + x1 * (6.3504 + 6.3504) := by
            have ha := mul_nonneg (show 0 ≤ x1 + x2 - x6 by linarith) (show 0 ≤ 6.3504 - x5 by linarith)
            have hb := mul_nonneg (show 0 ≤ x1 + x3 - 6.3504 by linarith) (show 0 ≤ 6.3504 - x6 by linarith)
            nlinarith only [ha, hb]
          have h3 : -x2 * x3 + (x1 + 6.3504) * (x2 + x3) ≤ -4.84 * 4.84 + (x1 + 6.3504) * (4.84 + 4.84) := by
            have ha := mul_nonneg (show 0 ≤ x1 + 6.3504 - x3 by linarith) (show 0 ≤ 4.84 - x2 by linarith)
            have hb := mul_nonneg (show 0 ≤ x1 + 6.3504 - 4.84 by linarith) (show 0 ≤ 4.84 - x3 by linarith)
            nlinarith only [ha, hb]
          have hq : 0 ≤ (x1 - 4) ^ 2 := sq_nonneg _
          nlinarith only [h1, h2, h3, hq, hx1a, hx1b]
        have hgt_pi2 : Real.pi / 2 < poly6Angle v m := by
          rw [poly6Angle_eq_dihTri_adj hd hv m]; exact dihY_gt_pi_div_two_of_deltaX4_neg hd4_neg
        have hpi := Real.pi_gt_d4
        nlinarith [Real.pi_pos]
      · -- At least one of `‖v (m+1)‖, ‖v (m+5)‖` is `≥ 2.20`, so `(rho-1)*π ≥ 0.21` AND `dihY ≥ 1.26`!
        have hbig : 2.20 ≤ ‖v (m + 1)‖ ∨ 2.20 ≤ ‖v (m + 5)‖ := by
          by_contra h; push Not at h; exact hsmall ⟨h.1.le, h.2.le⟩
        have hsol_gt : (0.55 : ℝ) < sol0V := hsol_bounds.1
        have hrho_add : 0.21 ≤ (rhoV ‖v (m + 1)‖ - 1) * Real.pi + (rhoV ‖v (m + 5)‖ - 1) * Real.pi := by
          have hrho_eq : ∀ y : ℝ, (rhoV y - 1) * Real.pi = sol0V * (y - 2) / 0.52 := fun y => by
            unfold rhoV const1 sol0V; field_simp [Real.pi_ne_zero]; ring
          rw [hrho_eq, hrho_eq]
          rcases hbig with hb1 | hb5
          · have h1 : 0.21 ≤ sol0V * (‖v (m + 1)‖ - 2) / 0.52 := by
              rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.52)]; nlinarith
            have h2 : 0 ≤ sol0V * (‖v (m + 5)‖ - 2) / 0.52 := div_nonneg (mul_nonneg (by linarith) (by linarith [(hv.1 (m + 5)).1])) (by norm_num)
            linarith
          · have h1 : 0 ≤ sol0V * (‖v (m + 1)‖ - 2) / 0.52 := div_nonneg (mul_nonneg (by linarith) (by linarith [(hv.1 (m + 1)).1])) (by norm_num)
            have h2 : 0.21 ≤ sol0V * (‖v (m + 5)‖ - 2) / 0.52 := by
              rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.52)]; nlinarith
            linarith
        -- And `1.26 ≤ poly6Angle v m`:
        have hang_ge : 1.26 ≤ poly6Angle v m := by
          rw [poly6Angle_eq_dihTri_adj hd hv m]; unfold dihTri dihY dihXf
          set x1 := ‖v m‖ * ‖v m‖; set x2 := ‖v (m + 1)‖ * ‖v (m + 1)‖; set x3 := ‖v (m + 5)‖ * ‖v (m + 5)‖
          set x4 := dist (v (m + 1)) (v (m + 5)) * dist (v (m + 1)) (v (m + 5))
          set x5 := dist (v m) (v (m + 5)) * dist (v m) (v (m + 5))
          set x6 := dist (v m) (v (m + 1)) * dist (v m) (v (m + 1))
          by_cases hd4n : deltaX4 x1 x2 x3 x4 x5 x6 < 0
          · have hpi := Real.pi_gt_d4
            have hp := atn2_pos_of_y_pos (Real.sqrt_nonneg (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) (neg_pos.mpr hd4n)
            linarith
          · push Not at hd4n
            have hd4_le := deltaX4_le_14_of_diag_ge_301 (hv.1 m).1 (hv.1 m).2 (hv.1 (m + 1)).1 (hv.1 (m + 1)).2
              (hv.1 (m + 5)).1 (hv.1 (m + 5)).2 h301 he5.1 he5.2 he1.1 he1.2
            have hu1 := upsX_ge_48_of_box (hv.1 m).1 (hv.1 m).2 (hv.1 (m + 1)).1 (hv.1 (m + 1)).2 he1.1 he1.2
            have hu2 := upsX_ge_48_of_box (hv.1 m).1 (hv.1 m).2 (hv.1 (m + 5)).1 (hv.1 (m + 5)).2 he5.1 he5.2
            have hcm := four_x1_deltaX_add_deltaX4_sq x1 x2 x3 x4 x5 x6
            have h4Δ : 2108 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by nlinarith only [hd4n, hd4_le, hu1, hu2, hcm]
            have hsq_ge : 45.9 ≤ Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
              have hsq' : (45.9 : ℝ) ^ 2 ≤ Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ^ 2 := by
                rw [Real.sq_sqrt (by linarith only [h4Δ])]; linarith only [h4Δ]
              nlinarith only [hsq', Real.sqrt_nonneg (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)]
            have hSpos : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by linarith only [hsq_ge]
            have habs : |-deltaX4 x1 x2 x3 x4 x5 x6| < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
              rw [abs_neg, abs_of_nonneg hd4n]; linarith only [hd4_le, hsq_ge]
            have hatn : atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) (-deltaX4 x1 x2 x3 x4 x5 x6) =
                Real.arctan (-deltaX4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
              unfold atn2; simp only [habs, ↓reduceIte]
            rw [hatn]
            have hrat : -0.31 ≤ -deltaX4 x1 x2 x3 x4 x5 x6 / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
              rw [le_div_iff₀ hSpos]; nlinarith only [hd4_le, hsq_ge]
            have harc : -0.31 ≤ Real.arctan (-0.31) := by
              have hlt : Real.arctan 0.31 ≤ 0.31 := by
                let g : ℝ → ℝ := fun t => t - Real.arctan t
                have hdg : ∀ t : ℝ, HasDerivAt g (t ^ 2 / (1 + t ^ 2)) t := fun t => by
                  refine ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).congr_deriv ?_
                  have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
                  field_simp [hpos]; ring
                have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
                  (continuous_iff_continuousAt.mpr fun t => (hdg t).continuousAt).continuousOn
                  (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
                  (fun t _ => by rw [(hdg t).deriv]; positivity)
                have hle := hmono Set.self_mem_Ici (by norm_num : (0 : ℝ) ≤ 0.31) (by norm_num)
                have hz : g 0 = 0 := by simp [g]
                rw [hz] at hle; dsimp only [g] at hle; linarith
              rw [show (-0.31 : ℝ) = -(0.31 : ℝ) by norm_num, Real.arctan_neg]; linarith
            have hpi := Real.pi_gt_d4
            linarith only [hpi, harc, Real.arctan_le_arctan_iff.mpr hrat]
        nlinarith only [hr0, hrho_add, hang_ge]
    have hsol_lt : sol0V < 0.552 := hsol_bounds.2
    have hp0 := hpole i
    have hp3 := hpole (i + 3); rw [f6_31, f6_35] at hp3
    have hsum : (∑ m : Fin 6, rhoV ‖v m‖ * poly6Angle v m) =
        rhoV ‖v i‖ * poly6Angle v i + rhoV ‖v (i + 1)‖ * poly6Angle v (i + 1) +
        rhoV ‖v (i + 2)‖ * poly6Angle v (i + 2) + rhoV ‖v (i + 3)‖ * poly6Angle v (i + 3) +
        rhoV ‖v (i + 4)‖ * poly6Angle v (i + 4) + rhoV ‖v (i + 5)‖ * poly6Angle v (i + 5) := by
      have hbij := (Equiv.sum_comp (Equiv.addLeft i) (fun m => rhoV ‖v m‖ * poly6Angle v m)).symm
      rw [hbij, Fin.sum_univ_six]; simp only [Equiv.coe_addLeft, add_zero]
    unfold tau6 at htau
    rw [hsum, ha1, ha2, ha4, ha5] at htau
    linarith
  · exact h12.2.2.1
  · exact h12.2.2.2

/-! ## 4. Continuity, Compactness, and Lexicographic Minimizer on `Poly6` -/

lemma continuousAt_dihTri_eval6 {v : Fin 6 → V3} {a b c : Fin 6}
    (hab : 0 < ‖cross3 (v a) (v b)‖) (hac : 0 < ‖cross3 (v a) (v c)‖) :
    ContinuousAt (fun w : Fin 6 → V3 => dihTri (w a) (w b) (w c)) v := by
  have hc_ab : Continuous (fun w : Fin 6 → V3 => cross3 (w a) (w b)) :=
    show Continuous ((fun p : V3 × V3 => cross3 p.1 p.2) ∘ fun w : Fin 6 → V3 => (w a, w b)) from
      continuous_cross3.comp ((continuous_apply a).prodMk (continuous_apply b))
  have hc_ac : Continuous (fun w : Fin 6 → V3 => cross3 (w a) (w c)) :=
    show Continuous ((fun p : V3 × V3 => cross3 p.1 p.2) ∘ fun w : Fin 6 → V3 => (w a, w c)) from
      continuous_cross3.comp ((continuous_apply a).prodMk (continuous_apply c))
  have hnb : Continuous (fun w : Fin 6 → V3 => ‖cross3 (w a) (w b)‖) := hc_ab.norm
  have hnc : Continuous (fun w : Fin 6 → V3 => ‖cross3 (w a) (w c)‖) := hc_ac.norm
  have hdot : Continuous (fun w : Fin 6 → V3 => dot3 (cross3 (w a) (w b)) (cross3 (w a) (w c))) := by
    unfold dot3
    have hp : ∀ k : Fin 3, Continuous (fun x : V3 => x.ofLp k) := fun k => (EuclideanSpace.proj k).continuous
    fun_prop
  have hden_ne : ‖cross3 (v a) (v b)‖ * ‖cross3 (v a) (v c)‖ ≠ 0 := (mul_pos hab hac).ne'
  have hcont_rhs : ContinuousAt
      (fun w : Fin 6 → V3 => Real.arccos (dot3 (cross3 (w a) (w b)) (cross3 (w a) (w c)) /
        (‖cross3 (w a) (w b)‖ * ‖cross3 (w a) (w c)‖))) v :=
    Real.continuous_arccos.continuousAt.comp
      (hdot.continuousAt.div (hnb.continuousAt.mul hnc.continuousAt) hden_ne)
  refine hcont_rhs.congr ?_
  filter_upwards [hnb.continuousAt.eventually (lt_mem_nhds hab),
                  hnc.continuousAt.eventually (lt_mem_nhds hac)] with w hwb hwc
  exact (dihTri_eq_arccos hwb hwc).symm

lemma continuousAt_poly6Angle {d_min : ℝ} (hd : 2 ≤ d_min) {v : Fin 6 → V3}
    (hv : v ∈ Poly6 d_min) (i : Fin 6) :
    ContinuousAt (fun w => poly6Angle w i) v := by
  unfold poly6Angle
  obtain ⟨h1, h2, h4, h5⟩ := poly6_cross3_step12 hd hv i
  exact ((continuousAt_dihTri_eval6 h1 h2).add (continuousAt_dihTri_eval6 h2 h4)).add
    (continuousAt_dihTri_eval6 h4 h5)

theorem continuousOn_tau6 {d_min : ℝ} (hd : 2 ≤ d_min) : ContinuousOn tau6 (Poly6 d_min) := by
  intro v hv
  apply ContinuousAt.continuousWithinAt
  unfold tau6
  have hterm : ∀ i : Fin 6, ContinuousAt (fun w : Fin 6 → V3 => rhoV ‖w i‖ * poly6Angle w i) v := fun i =>
    (show Continuous (fun w : Fin 6 → V3 => rhoV ‖w i‖) by unfold rhoV; fun_prop).continuousAt.mul
      (continuousAt_poly6Angle hd hv i)
  have hsum : ContinuousAt (fun w : Fin 6 → V3 => ∑ i : Fin 6, rhoV ‖w i‖ * poly6Angle w i) v := by
    have heq : (fun w : Fin 6 → V3 => ∑ i : Fin 6, rhoV ‖w i‖ * poly6Angle w i) =
        fun w => rhoV ‖w 0‖ * poly6Angle w 0 + rhoV ‖w 1‖ * poly6Angle w 1 +
                 rhoV ‖w 2‖ * poly6Angle w 2 + rhoV ‖w 3‖ * poly6Angle w 3 +
                 rhoV ‖w 4‖ * poly6Angle w 4 + rhoV ‖w 5‖ * poly6Angle w 5 := by
      ext w; simp [Fin.sum_univ_six]
    rw [heq]
    exact (((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add (hterm 4)).add (hterm 5)
  exact hsum.sub continuousAt_const

theorem isCompact_Poly6 {d_min : ℝ} (hd : 2 ≤ d_min) : IsCompact (Poly6 d_min) := by
  set Box : Set (Fin 6 → V3) := Set.univ.pi (fun _ => Metric.closedBall (0 : V3) 2.52)
  have hBox_comp : IsCompact Box :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : V3) 2.52
  set S0 : Set (Fin 6 → V3) :=
    { v | (∀ i : Fin 6, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52) ∧
          (∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52) ∧
          (∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 2))) ∧
          (∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 3))) ∧
          (∀ a b c : Fin 6, IsCyclic6 a b c → 0 ≤ det3 (v a) (v b) (v c)) }
  have hS0_closed : IsClosed S0 := by
    have hc1 : IsClosed { v : Fin 6 → V3 | ∀ i : Fin 6, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52 } := by
      simp only [Set.setOf_forall, Set.setOf_and]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const ((continuous_apply i).norm)).inter
          (isClosed_le ((continuous_apply i).norm) continuous_const)
    have hc2 : IsClosed { v : Fin 6 → V3 | ∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52 } := by
      simp only [Set.setOf_forall, Set.setOf_and]
      exact isClosed_iInter fun i =>
        (isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply (i + 1)))).inter
          (isClosed_le ((continuous_apply i).dist (continuous_apply (i + 1))) continuous_const)
    have hc3 : IsClosed { v : Fin 6 → V3 | ∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 2)) } := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i =>
        isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply (i + 2)))
    have hc4 : IsClosed { v : Fin 6 → V3 | ∀ i : Fin 6, d_min ≤ dist (v i) (v (i + 3)) } := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i =>
        isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply (i + 3)))
    have hc5 : IsClosed { v : Fin 6 → V3 | ∀ a b c : Fin 6, IsCyclic6 a b c → 0 ≤ det3 (v a) (v b) (v c) } := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
        isClosed_iInter fun _ =>
          isClosed_le continuous_const
            (show Continuous ((fun p : V3 × V3 × V3 => det3 p.1 p.2.1 p.2.2) ∘
              fun w : Fin 6 → V3 => (w a, w b, w c)) from
              continuous_det3.comp ((continuous_apply a).prodMk ((continuous_apply b).prodMk (continuous_apply c))))
    exact hc1.inter (hc2.inter (hc3.inter (hc4.inter hc5)))
  have hclosed : IsClosed (Poly6 d_min) := by
    rw [← closure_subset_iff_isClosed]
    intro v hv_cl
    have hsub : Poly6 d_min ⊆ S0 := fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1⟩
    have hvS0 : v ∈ S0 := hS0_closed.closure_subset (closure_mono hsub hv_cl)
    refine ⟨hvS0.1, hvS0.2.1, hvS0.2.2.1, hvS0.2.2.2.1, hvS0.2.2.2.2, fun i => ?_⟩
    obtain ⟨h1, h2, h4, h5⟩ := cross3_pos_step12_6 hd hvS0.1 hvS0.2.1 hvS0.2.2.1 i
    have hcont : ContinuousAt (fun w => poly6Angle w i) v := by
      unfold poly6Angle
      exact ((continuousAt_dihTri_eval6 h1 h2).add (continuousAt_dihTri_eval6 h2 h4)).add
        (continuousAt_dihTri_eval6 h4 h5)
    by_contra hgt
    have hgt' : Real.pi < poly6Angle v i := lt_of_not_ge hgt
    rw [mem_closure_iff_nhds] at hv_cl
    obtain ⟨w, hw_gt, hw_mem⟩ := hv_cl _ (hcont.eventually (lt_mem_nhds hgt'))
    change Real.pi < poly6Angle w i at hw_gt
    linarith [hw_mem.2.2.2.2.2 i]
  refine hBox_comp.of_isClosed_subset hclosed ?_
  intro v hv i _
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hv.1 i).2

theorem exists_lexMin_Poly6 {d_min : ℝ} (hd : 2 ≤ d_min) (hne : (Poly6 d_min).Nonempty) :
    ∃ v : Fin 6 → V3, v ∈ Poly6 d_min ∧
      (∀ w ∈ Poly6 d_min, tau6 v ≤ tau6 w) ∧
      (∀ w ∈ Poly6 d_min, tau6 w = tau6 v → bbIndex6 v ≤ bbIndex6 w) := by
  obtain ⟨v0, hv0_mem, hv0_min⟩ := (isCompact_Poly6 hd).exists_isMinOn hne (continuousOn_tau6 hd)
  have hex_nat : ∃ n : ℕ, ∃ v ∈ Poly6 d_min, tau6 v = tau6 v0 ∧ bbIndex6 v = n :=
    ⟨bbIndex6 v0, v0, hv0_mem, rfl, rfl⟩
  classical
  obtain ⟨v, hv_mem, hv_tau, hv_idx⟩ := Nat.find_spec hex_nat
  refine ⟨v, hv_mem, fun w hw => ?_, fun w hw hweq => ?_⟩
  · rw [hv_tau]; exact hv0_min hw
  · rw [hv_idx]; exact Nat.find_min' hex_nat ⟨w, hw, hweq.trans hv_tau, rfl⟩

end Kepler.Text.Local.PentHexDirect
