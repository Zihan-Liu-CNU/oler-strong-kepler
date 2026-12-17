/-
Kepler.Text.Local.TrigHelpersCompat — `namespace Kepler.Text` compatibility re-exports
of the 14 standalone utility declarations from `Kepler.Text.Local.PentHexDirect.TrigHelpers`.

Now that legacy `LocalAuto11/19/22/38` are retired, this tiny shim preserves exact
`Kepler.Text.<name>` constant resolution for all transitive downstream consumers
(`TaumMonoBridge`, `TaumSlotKit`, `AzimBridge`, `LpGeoIneq106`, `LpModelSatXYapexIvt`,
`Tame.Tight.*`, `LP.M25.*`, `Nli.*`) with zero edits to downstream files.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), zero `sorry`.
-/
module

public import Kepler.Text.Local.PentHexDirect.TrigHelpers


@[expose] public section

namespace Kepler.Text

open Kepler.Geom

theorem taum_sym_cases2_p19 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y2 y1 y3 y5 y4 y6 = taum y1 y2 y3 y4 y5 y6 ∧
      taum y1 y3 y2 y4 y6 y5 = taum y1 y2 y3 y4 y5 y6 ∧
      taum y3 y1 y2 y6 y4 y5 = taum y1 y2 y3 y4 y5 y6 ∧
      taum y3 y2 y1 y6 y5 y4 = taum y1 y2 y3 y4 y5 y6 :=
  Kepler.Text.Local.PentHexDirect.taum_sym_cases2_p19 y1 y2 y3 y4 y5 y6

theorem xrr_sym_p22 (y1 y2 y6 : ℝ) : xrr y1 y2 y6 = xrr y2 y1 y6 :=
  Kepler.Text.Local.PentHexDirect.xrr_sym_p22 y1 y2 y6

theorem derived_form_xrr_p22 (y1 y2 y6 : ℝ) :
    derivedForm (0 < y1 ∧ 0 < y2) (fun q => xrr y1 y2 q) (8 * y6 / (y1 * y2)) y6
      Set.univ :=
  Kepler.Text.Local.PentHexDirect.derived_form_xrr_p22 y1 y2 y6

theorem delta_x_xrr_p22 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : y1 ≠ 0) (hy2 : y2 ≠ 0)
    (hy3 : y3 ≠ 0) :
    deltaX 4 4 4 (xrr y2 y3 y4) (xrr y1 y3 y5) (xrr y1 y2 y6) =
      64 * deltaY y1 y2 y3 y4 y5 y6 / (y1 * y2 * y3) ^ 2 :=
  Kepler.Text.Local.PentHexDirect.delta_x_xrr_p22 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3

theorem delta_x4_dim_reduction_p22 (y1 y2 y3 y4 y5 y6 : ℝ) (hy1 : y1 ≠ 0)
    (hy2 : y2 ≠ 0) (hy3 : y3 ≠ 0) :
    deltaX4 4 4 4 (8 * (1 - (y2 * y2 + y3 * y3 - y4 * y4) / (2 * y2 * y3)))
        (8 * (1 - (y1 * y1 + y3 * y3 - y5 * y5) / (2 * y1 * y3)))
        (8 * (1 - (y1 * y1 + y2 * y2 - y6 * y6) / (2 * y1 * y2))) =
      16 * yOfX deltaX4 y1 y2 y3 y4 y5 y6 / (y1 * y1 * y2 * y3) :=
  Kepler.Text.Local.PentHexDirect.delta_x4_dim_reduction_p22 y1 y2 y3 y4 y5 y6 hy1 hy2 hy3

theorem xrr_bounds_2_p22 (y1 y2 y6 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy6 : 0 < y6) :
    (0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) ↔
      0 < xrr y1 y2 y6 ∧ xrr y1 y2 y6 < 16) :=
  Kepler.Text.Local.PentHexDirect.xrr_bounds_2_p22 y1 y2 y6 hy1 hy2 hy6

theorem dih_y_mono_p22 (y1 y2 y3 y4 y5 y6 y4' : ℝ)
    (hle : y4 ≤ y4') (hy1 : 0 < y1) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hd' : 0 ≤ deltaY y1 y2 y3 y4' y5 y6) :
    dihY y1 y2 y3 y4 y5 y6 ≤ dihY y1 y2 y3 y4' y5 y6 :=
  Kepler.Text.Local.PentHexDirect.dih_y_mono_p22 y1 y2 y3 y4 y5 y6 y4' hle hy1 hy4 hd hd'

theorem DELTA_Y_POS_4POINTS (v0 v1 v2 v3 : V3) :
    0 ≤ deltaY (dist v0 v1) (dist v0 v2) (dist v0 v3) (dist v2 v3)
      (dist v1 v3) (dist v1 v2) :=
  Kepler.Text.Local.PentHexDirect.DELTA_Y_POS_4POINTS v0 v1 v2 v3

noncomputable def deltaX1f_p11 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  x4 * (-x1 + x2 + x3 - x4 + x5 + x6) - x1 * x4 +
    x2 * x5 + x3 * x6 - x2 * x6 - x3 * x5

noncomputable def edge2FlatD_x1f_p11 (d x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  quadraticRootPlus x4 (-(deltaX1f_p11 0 x2 x3 x4 x5 x6))
    (d - deltaX 0 x2 x3 x4 x5 x6)

theorem delta_x1_decreasing_p11 {x1 x2 x3 x4 x5 x6 x1' : ℝ} (hle : x1 ≤ x1')
    (hx4 : 0 ≤ x4) :
    deltaX1f_p11 x1' x2 x3 x4 x5 x6 ≤ deltaX1f_p11 x1 x2 x3 x4 x5 x6 :=
  Kepler.Text.Local.PentHexDirect.delta_x1_decreasing_p11 hle hx4

theorem edge2_flatD_x1_expanded_p11 (d x2 x3 x4 x5 x6 : ℝ) :
    edge2FlatD_x1f_p11 d x2 x3 x4 x5 x6 =
      (deltaX1f_p11 0 x2 x3 x4 x5 x6 +
        Real.sqrt (upsX x2 x3 x4 * upsX x4 x5 x6 - 4 * x4 * d)) /
        (2 * x4) :=
  Kepler.Text.Local.PentHexDirect.edge2_flatD_x1_expanded_p11 d x2 x3 x4 x5 x6

theorem edge2_flatD_x1_continuous_p11 {x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 < upsX x2 x3 x4) (h2 : 0 < upsX x4 x5 x6) (hx4 : 0 < x4) :
    ContinuousAt (fun q => edge2FlatD_x1f_p11 0 q x3 x4 x5 x6) x2 :=
  Kepler.Text.Local.PentHexDirect.edge2_flatD_x1_continuous_p11 h1 h2 hx4

theorem edge2_flatD_x1_works_p11 {x2 x3 x4 x5 x6 : ℝ}
    (h1 : 0 ≤ upsX x2 x3 x4) (h2 : 0 ≤ upsX x4 x5 x6) (hx4 : x4 ≠ 0) :
    deltaX (edge2FlatD_x1f_p11 0 x2 x3 x4 x5 x6) x2 x3 x4 x5 x6 = 0 :=
  Kepler.Text.Local.PentHexDirect.edge2_flatD_x1_works_p11 h1 h2 hx4

/-! ### Additional transitive `LocalAuto11/19/38` tiny utilities consumed by LP/Tame/Kc -/

def ineq_p11 : List (ℝ × ℝ × ℝ) → Prop → Prop
  | [], u => u
  | (p, x, q) :: t, u => x < p ∨ q < x ∨ ineq_p11 t u

theorem sol0Pos_p19 : 0 < sol0 := by
  have h2 : (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
  have h3 : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [h2]; exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h4 : Real.arccos (1 / 2) < Real.arccos (1 / 3) :=
    Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have h5 : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  linarith

theorem dihY_swap23_p19 (a b c d e f : ℝ) :
    dihY a b c d e f = dihY a c b d f e := by
  have hD2 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := fun _ _ _ _ _ _ =>
    by simp only [deltaX]; ring
  have hD4 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x3 x2 x4 x6 x5 := fun _ _ _ _ _ _ =>
    by simp only [deltaX4]; ring
  show dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (f * f)
      = dihXf (a * a) (c * c) (b * b) (d * d) (f * f) (e * e)
  unfold dihXf
  rw [hD2 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f),
    hD4 (a * a) (b * b) (c * c) (d * d) (e * e) (f * f)]

theorem taum_sym2 (y1 y2 y3 y4 y5 y6 : ℝ) :
    taum y1 y2 y3 y4 y5 y6 = taum y2 y1 y3 y5 y4 y6 ∧
    taum y1 y2 y3 y4 y5 y6 = taum y1 y3 y2 y4 y6 y5 :=
  ⟨(taum_sym_cases2_p19 y1 y2 y3 y4 y5 y6).1.symm,
   (taum_sym_cases2_p19 y1 y2 y3 y4 y5 y6).2.1.symm⟩

theorem FORALL_BIJ_SQUARE_p11 {P : ℝ → Prop} {ym yM : ℝ} (h1 : 0 ≤ ym)
    (h2 : 0 ≤ yM) :
    ((∀ x, ym * ym ≤ x ∧ x ≤ yM * yM → P x) ↔
      ∀ y, ym ≤ y ∧ y ≤ yM → P (y * y)) := by
  constructor
  · intro hP y hy
    obtain ⟨hy1, hy2⟩ := hy
    exact hP (y * y) ⟨by nlinarith, by nlinarith⟩
  · intro hP x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hx0 : 0 ≤ x := by nlinarith [sq_nonneg ym, hx1]
    have hy4 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
    have e1 : ym ≤ Real.sqrt x := by
      have hle : Real.sqrt (ym * ym) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx1
      rwa [Real.sqrt_mul_self h1] at hle
    have e2 : Real.sqrt x ≤ yM := by
      have hle : Real.sqrt x ≤ Real.sqrt (yM * yM) := Real.sqrt_le_sqrt hx2
      rwa [Real.sqrt_mul_self h2] at hle
    have hv := hP (Real.sqrt x) ⟨e1, e2⟩
    have hx' : x = Real.sqrt x * Real.sqrt x := hy4.symm
    rw [hx']
    exact hv

theorem REAL_WLOG_DS_LEMMA_p11 {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h23 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6 ↔ P y1 y3 y2 y4 y6 y5)
    (h56 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6 ↔ P y1 y5 y6 y4 y2 y3)
    (hmax : ∀ y1 y2 y3 y4 y5 y6 : ℝ, y3 ≤ y2 → y5 ≤ y2 → y6 ≤ y2 →
      P y1 y2 y3 y4 y5 y6) :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ, P y1 y2 y3 y4 y5 y6 := by
  intro y1 y2 y3 y4 y5 y6
  have hne : ({y2, y3, y5, y6} : Finset ℝ).Nonempty := ⟨y2, by simp⟩
  have ha1 : ({y2, y3, y5, y6} : Finset ℝ).max' hne ∈ {y2, y3, y5, y6} :=
    Finset.max'_mem _ hne
  have ha2 : ∀ x ∈ ({y2, y3, y5, y6} : Finset ℝ),
      x ≤ ({y2, y3, y5, y6} : Finset ℝ).max' hne := fun x hx => Finset.le_max' _ x hx
  rcases Finset.mem_insert.mp ha1 with heq | ha1
  · have b3 := ha2 y3 (by simp); rw [heq] at b3
    have b5 := ha2 y5 (by simp); rw [heq] at b5
    have b6 := ha2 y6 (by simp); rw [heq] at b6
    exact hmax y1 y2 y3 y4 y5 y6 b3 b5 b6
  rcases Finset.mem_insert.mp ha1 with heq | ha1
  · have b2 := ha2 y2 (by simp); rw [heq] at b2
    have b5 := ha2 y5 (by simp); rw [heq] at b5
    have b6 := ha2 y6 (by simp); rw [heq] at b6
    rw [← h23 y1 y3 y2 y4 y6 y5]
    exact hmax y1 y3 y2 y4 y6 y5 b2 b6 b5
  rcases Finset.mem_insert.mp ha1 with heq | ha1
  · have b2 := ha2 y2 (by simp); rw [heq] at b2
    have b3 := ha2 y3 (by simp); rw [heq] at b3
    have b6 := ha2 y6 (by simp); rw [heq] at b6
    rw [← h56 y1 y5 y6 y4 y2 y3]
    exact hmax y1 y5 y6 y4 y2 y3 b6 b2 b3
  · rcases Finset.mem_singleton.mp ha1 with heq
    have b2 := ha2 y2 (by simp); rw [heq] at b2
    have b3 := ha2 y3 (by simp); rw [heq] at b3
    have b5 := ha2 y5 (by simp); rw [heq] at b5
    rw [← h56 y1 y5 y6 y4 y2 y3, ← h23 y1 y6 y5 y4 y3 y2]
    exact hmax y1 y6 y5 y4 y3 y2 b5 b3 b2

private theorem quadRootPlus_works_compat {a b c : ℝ} (ha : a ≠ 0)
    (hD : 0 ≤ b ^ 2 - 4 * a * c) :
    a * quadraticRootPlus a b c ^ 2 + b * quadraticRootPlus a b c + c = 0 := by
  have hsq : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := by
    rw [pow_two]; exact Real.mul_self_sqrt hD
  have hden : ((2:ℝ) * a) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero ha)
  have key : ((2:ℝ) * a) ^ 2 * (a * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) /
      ((2:ℝ) * a)) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) /
      ((2:ℝ) * a)) + c)
      = a * Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 - a * b ^ 2 + 4 * a ^ 2 * c := by
    field_simp
    ring
  rw [hsq] at key
  have key2 : ((2:ℝ) * a) ^ 2 * (a * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) /
      ((2:ℝ) * a)) ^ 2 + b * ((-b + Real.sqrt (b ^ 2 - 4 * a * c)) /
      ((2:ℝ) * a)) + c) = 0 := by rw [key]; ring
  rcases mul_eq_zero.mp key2 with h0 | h0
  · exact absurd h0 hden
  · exact h0

private theorem quadratic_root_exists_compat {a b c x : ℝ} (ha : 0 < a)
    (h : a * x ^ 2 + b * x + c ≤ 0) :
    ∃ y, x ≤ y ∧ a * y ^ 2 + b * y + c = 0 := by
  have key : (b + 2 * a * x) ^ 2 - 4 * a * (a * x ^ 2 + b * x + c)
      = b ^ 2 - 4 * a * c := by ring
  have hD : 0 ≤ b ^ 2 - 4 * a * c := by
    have h1 : 0 ≤ (2 * a * x + b) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ -4 * a * (a * x ^ 2 + b * x + c) := by nlinarith
    nlinarith [h1, h2]
  have hX : 0 ≤ -(4 * a * (a * x ^ 2 + b * x + c)) := by nlinarith
  have hnum : 0 ≤ -(b + 2 * a * x) + Real.sqrt ((b + 2 * a * x) ^ 2
      - 4 * a * (a * x ^ 2 + b * x + c)) := by
    have hmono : Real.sqrt ((b + 2 * a * x) ^ 2)
        ≤ Real.sqrt ((b + 2 * a * x) ^ 2 - 4 * a * (a * x ^ 2 + b * x + c)) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg (b + 2 * a * x), hX])
    have habs : b + 2 * a * x ≤ Real.sqrt ((b + 2 * a * x) ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]; exact le_abs_self (a := b + 2 * a * x)
    linarith
  have ha2 : 0 ≤ (2:ℝ) * a := by linarith
  refine ⟨x + quadraticRootPlus a (b + 2 * a * x) (a * x ^ 2 + b * x + c),
    ?_, ?_⟩
  · unfold quadraticRootPlus
    exact le_add_of_nonneg_right (div_nonneg hnum ha2)
  · have hw := quadRootPlus_works_compat (a := a) (b := b + 2 * a * x)
      (c := a * x ^ 2 + b * x + c) (by linarith) (by rw [key]; exact hD)
    set q := quadraticRootPlus a (b + 2 * a * x) (a * x ^ 2 + b * x + c)
    calc a * (x + q) ^ 2 + b * (x + q) + c
        = a * q ^ 2 + (b + 2 * a * x) * q + (a * x ^ 2 + b * x + c) := by ring
      _ = 0 := hw

theorem delta_y_root_exists_p11 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h : 0 ≤ deltaY y1 y2 y3 y4 y5 y6) (hy1 : 0 < y1) (hy4 : 0 < y4) :
    ∃ y4', y4 ≤ y4' ∧ deltaY y1 y2 y3 y4' y5 y6 = 0 := by
  have hy4nn : 0 ≤ y4 := le_of_lt hy4
  have hx1p : 0 < y1 * y1 := by nlinarith
  have hquad : ∀ z : ℝ, deltaX (y1 * y1) (y2 * y2) (y3 * y3) z (y5 * y5) (y6 * y6)
      = (-(y1 * y1)) * z ^ 2 + deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) 0 (y5 * y5) (y6 * y6) * z
        + deltaX (y1 * y1) (y2 * y2) (y3 * y3) 0 (y5 * y5) (y6 * y6) := by
    intro z; simp only [deltaX, deltaX4]; ring
  obtain ⟨x4', hx4'1, hx4'2⟩ := quadratic_root_exists_compat
    (a := y1 * y1) (b := -deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) 0 (y5 * y5) (y6 * y6))
    (c := -deltaX (y1 * y1) (y2 * y2) (y3 * y3) 0 (y5 * y5) (y6 * y6))
    (x := y4 * y4) hx1p (by have := hquad (y4 * y4); unfold deltaY at h; linarith)
  have hx4'0 : 0 ≤ x4' := by nlinarith [sq_nonneg y4, hx4'1]
  refine ⟨Real.sqrt x4', ?_, ?_⟩
  · have h1 : Real.sqrt (y4 * y4) ≤ Real.sqrt x4' := Real.sqrt_le_sqrt hx4'1
    rwa [Real.sqrt_mul_self hy4nn] at h1
  · have hsq : Real.sqrt x4' * Real.sqrt x4' = x4' := Real.mul_self_sqrt hx4'0
    show deltaX (y1 * y1) (y2 * y2) (y3 * y3) (Real.sqrt x4' * Real.sqrt x4')
      (y5 * y5) (y6 * y6) = 0
    rw [hsq, hquad x4']; linarith

end Kepler.Text
