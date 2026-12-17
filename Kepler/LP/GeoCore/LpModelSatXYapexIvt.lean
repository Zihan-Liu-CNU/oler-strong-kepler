/-
  Kepler.Text.LP.GeoCore.LpModelSatXYapexIvt — the IVT base of the
  `yapex_sup_flat` upstream chain (lane `hlp-modelsatx-yapex-ivt-w1`,
  2026-12-10; pure addition).

  ## What this module is

  HOL `Lp_details.LEMMA_8673686234` (`lp_details.hl:864`, consumed by
  `yapex_sup_flat_fan`, `lp_ineqs_proofs2-compiled.hl:507`) needs the
  IVT chain

    `IVT_delta_y_full` (:713) ← `IVT_delta_x_full` (:554) ←
    `IVT_delta_x` (:403) ← `IVT_edge2_flatD_x1` (:300) ← `REAL_IVT_INCREASING`.

  This module ports the **first link** (stage S1):
  `IVT_edge2_flatD_x1` (:300) and `IVT_delta_x` (:403), plus the two
  ingredients they need that were missing at HEAD:

  * `edge2_flatD_x1_delta_lemma2_p11` — HOL
    `Pent_hex.edge2_flatD_x1_delta_lemma2` (`pent_hex.hl:1306`) in the
    `_p11` quadratic-root rendering (LocalAuto19 hosts only the
    `abcOfQuadratic` rendering of the same statement);
  * `REAL_IVT_INCREASING` is replaced by Mathlib's
    `intermediate_value_Icc` (`Icc (f a) (f b) ⊆ f '' Icc a b`); the
    `real_interval`/`atreal` spelling of HOL is the `Set.Icc`/
    `ContinuousOn` spelling here.

  Everything else is **reused verbatim** from `Kepler.Text.LocalAuto11`
  (`edge2_flatD_x1_expanded_p11`, `edge2_flatD_x1_continuous_p11`,
  `edge2_flatD_x1_works_p11`, `delta_x1_decreasing_p11`,
  `delta_x1_sym_p11`); no statement is duplicated.

  ## Fidelity

  * `IVT_edge2_flatD_x1_p11` is the HOL statement at `lp_details.hl:300-311`
    with `edge2_flatD_x1` ↦ `edge2FlatD_x1f_p11` (LocalAuto11's rendering
    through `quadraticRootPlus`, `lp_details.hl:221-227`).
  * `IVT_delta_x_p11` is `lp_details.hl:403-415` verbatim.
  * `deltaY` symmetries used downstream are proved here by `ring` (the
    `Gamma4Deriv3` copies cover only the rotation half of the 24-element
    tetrahedral group; `(2 3)(5 6)` is a reflection and is not among them).

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.Text.Local.TrigHelpersCompat


@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.ModelX.YapexIvt

open Kepler.Text

/-! ## §1 Small `_p11` kit: affine form of `delta_x1`, bridges, symmetry -/

/-- `ups_x` is symmetric in its first two arguments (`Collect_geom.UPS_X_SYM`). -/
theorem upsX_swap12_p11 (a b c : ℝ) : upsX a b c = upsX b a c := by
  simp only [upsX]; ring

/-- `ups_x` is symmetric in its last two arguments (`Collect_geom.UPS_X_SYM`). -/
theorem upsX_swap23_p11 (a b c : ℝ) : upsX a b c = upsX a c b := by
  simp only [upsX]; ring

/-- `delta_x1` is affine in `x1` with slope `-2 x4` (HOL `delta_x` is
quadratic in `x1`; `Nonlin_def.delta_x1` is its partial). -/
theorem deltaX1f_p11_affine (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX1f_p11 x1 x2 x3 x4 x5 x6
      = -(2 * x4 * x1) + deltaX1f_p11 0 x2 x3 x4 x5 x6 := by
  simp only [deltaX1f_p11]; ring

/-- Finite-difference form of `delta_x` in its first slot
(`Pent_hex`'s quadratic reconstruction; `ring` only). -/
theorem deltaX_diff_p11 (x1 z1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6
      = deltaX z1 x2 x3 x4 x5 x6 + deltaX1f_p11 x1 x2 x3 x4 x5 x6 * (x1 - z1)
        + x4 * (x1 - z1) ^ 2 := by
  simp only [deltaX1f_p11, deltaX]; ring

/-- `delta_x` symmetry `(2 3)(5 6)` (a reflection of the tetrahedral group;
not among the `Gamma4Deriv3` rotations). -/
theorem deltaX_sym_23_56_p11 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x3 x2 x4 x6 x5 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

/-- `delta_x` symmetry `(2 6)(3 5)`. -/
theorem deltaX_sym_26_35_p11 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x6 x5 x4 x3 x2 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

/-- `delta_x` symmetry `(2 5)(3 6)` (`g4d_deltaX_p156423`; reproved to
keep this module's import face at `LocalAuto11` only). -/
theorem deltaX_sym_25_36_p11 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x5 x6 x4 x2 x3 = deltaX x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX]; ring

/-- `delta_x1` symmetry `(2 6)(3 5)`. -/
theorem deltaX1f_sym_26_35_p11 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX1f_p11 x1 x6 x5 x4 x3 x2 = deltaX1f_p11 x1 x2 x3 x4 x5 x6 := by
  simp only [deltaX1f_p11]; ring

/-- `delta_y` symmetry `(2 3)(5 6)`. -/
theorem deltaY_sym_23_56_p11 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by
  simp only [deltaY, deltaX]; ring

/-- `delta_y` symmetry `(2 5)(3 6)` (the `delta_y_sym` second clause of
`Merge_ineq`; the `_p19` twin is `LocalAuto22Close`'s `hp1`). -/
theorem deltaY_sym_25_36_p11 (y1 y2 y3 y4 y5 y6 : ℝ) :
    deltaY y1 y5 y6 y4 y2 y3 = deltaY y1 y2 y3 y4 y5 y6 := by
  simp only [deltaY, deltaX]; ring

/-- `y_of_x delta_x1` is `delta_x1` at squared lengths (definitional). -/
theorem yOfX_deltaX1f_p11 (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX deltaX1f_p11 y1 y2 y3 y4 y5 y6
      = deltaX1f_p11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) :=
  rfl

/-! ## §2 `edge2_flatD_x1_delta_lemma2` in the `_p11` rendering -/

/-- HOL `Pent_hex.edge2_flatD_x1_delta_lemma2` (`pent_hex.hl:1306`): when
`d` is the Cayley value at `x1` and `delta_x1 < 0`, the positive
flat-edge root is `x1` itself.

Rendered through `edge2FlatD_x1f_p11` (LocalAuto11's `quadraticRootPlus`
form).  Proof: the affine identity makes `x1` the larger root of the
quadratic `x4 z² - delta_x1(0) z + (d - delta_x(0))`, and
`delta_x1 x1 < 0` says exactly that the derivative at `x1` is positive. -/
theorem edge2_flatD_x1_delta_lemma2_p11 (d x1 x2 x3 x4 x5 x6 : ℝ)
    (hd : deltaX x1 x2 x3 x4 x5 x6 = d) (hx4 : 0 < x4)
    (hΔ : deltaX1f_p11 x1 x2 x3 x4 x5 x6 < 0) :
    edge2FlatD_x1f_p11 d x2 x3 x4 x5 x6 = x1 := by
  -- the quadratic identity `d - delta_x z = x4 z² + b z + c`
  have hquad : ∀ z : ℝ, d - deltaX z x2 x3 x4 x5 x6
      = x4 * z ^ 2 + (-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) * z
        + (d - deltaX 0 x2 x3 x4 x5 x6) := by
    intro z
    have h1 : d = deltaX x1 x2 x3 x4 x5 x6 := hd.symm
    rw [h1]
    simp only [deltaX1f_p11, deltaX]
    ring
  have hroot : x4 * x1 ^ 2 + (-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) * x1
      + (d - deltaX 0 x2 x3 x4 x5 x6) = 0 := by
    have h := hquad x1
    rw [hd, sub_self] at h
    exact h.symm
  -- the derivative at `x1` equals `-(delta_x1 x1)`, so it is positive
  have hderiv : 2 * x4 * x1 + (-(deltaX1f_p11 0 x2 x3 x4 x5 x6))
      = -(deltaX1f_p11 x1 x2 x3 x4 x5 x6) := by
    rw [deltaX1f_p11_affine x1 x2 x3 x4 x5 x6]; ring
  have hpos : 0 < 2 * x4 * x1 + (-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) := by
    rw [hderiv]; linarith
  have hdisc : (-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) ^ 2
        - 4 * x4 * (d - deltaX 0 x2 x3 x4 x5 x6)
      = (2 * x4 * x1 + (-(deltaX1f_p11 0 x2 x3 x4 x5 x6))) ^ 2 := by
    -- from `hroot`, `c = -(a x1² + b x1)`
    have hc : (d - deltaX 0 x2 x3 x4 x5 x6)
        = -(x4 * x1 ^ 2 + (-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) * x1) := by
      linarith [hroot]
    rw [hc]; ring
  have hsqrt : Real.sqrt ((-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) ^ 2
        - 4 * x4 * (d - deltaX 0 x2 x3 x4 x5 x6))
      = 2 * x4 * x1 + (-(deltaX1f_p11 0 x2 x3 x4 x5 x6)) := by
    rw [hdisc, Real.sqrt_sq hpos.le]
  unfold edge2FlatD_x1f_p11 quadraticRootPlus
  rw [hsqrt]
  have hx4' : x4 ≠ 0 := ne_of_gt hx4
  field_simp
  ring

/-! ## §3 `IVT_edge2_flatD_x1` (`lp_details.hl:300`) -/

/-- HOL `Lp_details.IVT_edge2_flatD_x1` (`lp_details.hl:300-311`).

`REAL_IVT_INCREASING` is Mathlib's `intermediate_value_Icc`; the
`real_interval`/`atreal` spelling becomes `Set.Icc`/`ContinuousOn`. -/
theorem IVT_edge2_flatD_x1_p11 {x1m x1M x2m x2M x3 x4 x5 x6 : ℝ}
    (hups2 : ∀ x2, x2m ≤ x2 → x2 ≤ x2M → 0 < upsX x2 x3 x4)
    (hups4 : 0 < upsX x4 x5 x6)
    (hx4 : 0 < x4)
    (hx1 : x1m ≤ x1M)
    (hx2 : x2m ≤ x2M)
    (hroot : deltaX x1M x2M x3 x4 x5 x6 = 0)
    (hmono : ∀ x1 x2, x1m ≤ x1 → x1 ≤ x1M → x2m ≤ x2 → x2 ≤ x2M →
      deltaX1f_p11 x1 x2 x3 x4 x5 x6 < 0) :
    (∃ x2, x2m ≤ x2 ∧ x2 ≤ x2M ∧
      edge2FlatD_x1f_p11 0 x2 x3 x4 x5 x6 = x1m) ∨
    (x1m < edge2FlatD_x1f_p11 0 x2m x3 x4 x5 x6) := by
  by_cases h : ∀ x2, x2m ≤ x2 → x2 ≤ x2M →
      x1m < edge2FlatD_x1f_p11 0 x2 x3 x4 x5 x6
  · -- `x2m` already realizes the strict inequality
    exact Or.inr (h x2m le_rfl hx2)
  push_neg at h
  obtain ⟨x2, hx2a, hx2b, hx2le⟩ := h
  -- the right endpoint value is `x1M` (delta_lemma2)
  have hval : edge2FlatD_x1f_p11 0 x2M x3 x4 x5 x6 = x1M :=
    edge2_flatD_x1_delta_lemma2_p11 0 x1M x2M x3 x4 x5 x6 hroot hx4
      (hmono x1M x2M hx1 le_rfl hx2 le_rfl)
  -- continuity on the interval `[x2, x2M]`
  have hcont : ContinuousOn (fun q => edge2FlatD_x1f_p11 0 q x3 x4 x5 x6)
      (Set.Icc x2 x2M) := by
    intro q hq
    have hq1 : x2m ≤ q := by linarith [hx2a, hq.1]
    have hq2 : q ≤ x2M := hq.2
    exact (edge2_flatD_x1_continuous_p11 (hups2 q hq1 hq2) hups4 hx4).continuousWithinAt
  have hmem : x1m ∈ Set.Icc (edge2FlatD_x1f_p11 0 x2 x3 x4 x5 x6)
      (edge2FlatD_x1f_p11 0 x2M x3 x4 x5 x6) :=
    ⟨hx2le, by rw [hval]; exact hx1⟩
  have hxab : x2 ≤ x2M := by linarith [hx2a, hx2b]
  obtain ⟨x2', hx2'mem, hx2'eq⟩ :=
    intermediate_value_Icc (α := ℝ) (a := x2) (b := x2M)
      (f := fun q => edge2FlatD_x1f_p11 0 q x3 x4 x5 x6) hxab hcont hmem
  exact Or.inl ⟨x2', by linarith [hx2a, hx2'mem.1], hx2'mem.2, hx2'eq⟩

/-! ## §4 `IVT_delta_x` (`lp_details.hl:403`) -/

/-- HOL `Lp_details.IVT_delta_x` (`lp_details.hl:403-415`).

The monotonicity hypothesis at `x1m` upgrades to the whole `x1`-interval
through `delta_x1_decreasing_p11` (exactly the HOL proof's first step). -/
theorem IVT_delta_x_p11 {x1m x1M x2m x2M x3 x4 x5 x6 : ℝ}
    (hups2 : ∀ x2, x2m ≤ x2 → x2 ≤ x2M → 0 < upsX x2 x3 x4)
    (hups4 : 0 < upsX x4 x5 x6)
    (hx4 : 0 < x4)
    (hx1 : x1m ≤ x1M)
    (hx2 : x2m ≤ x2M)
    (hroot : deltaX x1M x2M x3 x4 x5 x6 = 0)
    (hmono : ∀ x2, x2m ≤ x2 → x2 ≤ x2M →
      deltaX1f_p11 x1m x2 x3 x4 x5 x6 < 0) :
    (∃ x2, x2m ≤ x2 ∧ x2 ≤ x2M ∧ deltaX x1m x2 x3 x4 x5 x6 = 0) ∨
    (∃ x1, x1m < x1 ∧ deltaX x1 x2m x3 x4 x5 x6 = 0) := by
  have hmono' : ∀ x1 x2, x1m ≤ x1 → x1 ≤ x1M → x2m ≤ x2 → x2 ≤ x2M →
      deltaX1f_p11 x1 x2 x3 x4 x5 x6 < 0 := by
    intro x1 x2 h1 _ h2a h2b
    have hdec := delta_x1_decreasing_p11 (x1 := x1m) (x1' := x1) (x2 := x2)
      (x3 := x3) (x4 := x4) (x5 := x5) (x6 := x6) h1 hx4.le
    linarith [hmono x2 h2a h2b]
  rcases IVT_edge2_flatD_x1_p11 hups2 hups4 hx4 hx1 hx2 hroot hmono' with
    ⟨x2, h2a, h2b, h2eq⟩ | hlt
  · exact Or.inl ⟨x2, h2a, h2b, by
      have h0 := edge2_flatD_x1_works_p11 (x2 := x2) (x3 := x3) (x4 := x4)
        (x5 := x5) (x6 := x6) (le_of_lt (hups2 x2 h2a h2b)) (le_of_lt hups4)
        (ne_of_gt hx4)
      rw [h2eq] at h0
      exact h0⟩
  · exact Or.inr ⟨edge2FlatD_x1f_p11 0 x2m x3 x4 x5 x6, hlt, by
      exact edge2_flatD_x1_works_p11 (x2 := x2m) (x3 := x3) (x4 := x4)
        (x5 := x5) (x6 := x6) (le_of_lt (hups2 x2m le_rfl hx2)) (le_of_lt hups4)
        (ne_of_gt hx4)⟩

end Kepler.Text.LP.GeoCore.ModelX.YapexIvt

