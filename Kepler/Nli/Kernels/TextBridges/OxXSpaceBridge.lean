/-
Kepler.Text.OxXSpaceBridge — lane `ox-xspace-bridge-pilot-w1` (2026-12-04).

**The x-space expression layer of the Ox `gamma4fgcy` inequalities, and the
symbolic bridge `x-space form (y_i ^ 2) = y-space form (y_i)` for one debt,
`nliOx3q1h_n1_i30` (HOL `prep-OXLZLEZ 6346351218 1 30`).**

HOL proves each Ox `ineqm` in the *x* space (`x_i` = squared edge lengths,
`reference/flyspeck/azure/ineqs.txt`), while the Lean statements are in the y
space (`x_i = y_i ^ 2`, `y_of_x`).  The recon lane `ox-xspace-prep-recon-w1`
established numerically (403 points / debt, `<= 3.3e-15`) that

  `HOL_expr x  =  - LeanLHS y`   at  `x = y ^ 2`

for the four smallest Ox debts; this module turns that into a theorem for
`n1_i30`, i.e. it proves that the x-space expression built here *is* the
statement's left-hand side after the substitution `x_i = y_i * y_i`.

Contents
* `xDih1..xDih6` — HOL `dihatn_x` / `dih{2..6}atn_x` (sphere.hl:888-928) written
  through `SphereKit.dihXf` on the six `rotate`d tuples (`rotate2..6`,
  sphere.hl:654-666); `SphereKit.atn2` and HOL's `atn` agree on the x box
  because the `sqrt` argument is positive there (`atn2_eq_arctan`).
* `gchi` — HOL `gchi` (sphere.hl:698), the affine-in-`y` weight
  `4 mm1 / pi - 504 (mm2/pi) / 13 + 200 y (mm2/pi) / 13`.
* `dihY_sym23` / `dihY_sym26` — the Klein-four invariance of `dihY`
  (re-proof of the landed `PackingAuto25` pair `dihY_sym23P25` / `dihY_sym26P25`,
  kept local so this module does not pull the `PackingAuto25` hub).
* `solYSum_eq` — the six-dihedral combination of the four `solY` terms
  (`solYSum = 2 * sum of the six dihY of vol4f - 4 pi`), by the twelve-term
  Klein-four rewrite table + `ring`.
* `vol4f_eq` — `vol4f` in the six-dihedral form.
* `xOxF` — the x-space expression (`-`HOL's ineqm LHS for `n1_i30`, i.e. the
  statement's left-hand side substituted by `x_i = y_i ^ 2`).
* `xOxF_sq` — **the bridge**:
  `xOxF (y1*y1) ... (y6*y6) = gamma4fgcy y lmfun / 2 + (bump (y1/2) - bump (y4/2))
   + (-0.17025) * dihY y + 0.094709*y1 + 0.098535*(y2+y3+y5+y6) + (-0.692034)`
  on the statement box, with the box-uniform `lmfun` branches (zero on
  `y1/2`, `y4/2`; linear on `y2,y3,y5,y6/2`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no `set_option`.
-/
module

public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Packing.PackDefs.DuunhorOapvion

public import Kepler.Text.Packing.Tskajxy.Cell3Gamma

public import Kepler.Nli.Banks.Rest.NliBanks17

@[expose] public section

namespace Kepler.Text

open Kepler.Text

noncomputable section

/-! ## Numeric facts about the Ox constants -/

theorem h0_pos' : (0 : ℝ) < h0 := by norm_num [h0]

theorem hplus_pos' : (0 : ℝ) < hplus := by norm_num [hplus]

theorem h0_le_hplus' : h0 ≤ hplus := by norm_num [h0, hplus]

/-- `2 * hminus ≤ 2 * h0` (the statement's `hminus` box is inside the `h0` box
that the `lmfun` branches use). -/
theorem two_hminus_le_two_h0' : 2 * hminus ≤ 2 * h0 := by
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds
  have hp : h0 = 1.26 := rfl
  linarith [hmn.2, hp]

/-! ## The x-space dihedral angles and `gchi` -/

/-- HOL `dihatn_x` (sphere.hl:888) through `SphereKit.dihXf`: on the box the
`atan` argument is `-(delta_x4)/sqrt(4 x1 delta_x)` with a positive `sqrt`
argument, which is exactly `atn2`'s right-half-plane branch. -/
noncomputable def xDih1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  dihXf x1 x2 x3 x4 x5 x6

/-- HOL `dih2atn_x` (sphere.hl:895), `rotate2 f x = f x2 x3 x1 x5 x6 x4`. -/
noncomputable def xDih2 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  dihXf x2 x3 x1 x5 x6 x4

/-- HOL `dih3atn_x` (sphere.hl:902). -/
noncomputable def xDih3 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  dihXf x3 x1 x2 x6 x4 x5

/-- HOL `dih4atn_x` (sphere.hl:909), `rotate4`. -/
noncomputable def xDih4 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  dihXf x4 x2 x6 x1 x5 x3

/-- HOL `dih5atn_x` (sphere.hl:916), `rotate5`. -/
noncomputable def xDih5 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  dihXf x5 x3 x4 x2 x6 x1

/-- HOL `dih6atn_x` (sphere.hl:923), `rotate6`. -/
noncomputable def xDih6 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  dihXf x6 x1 x5 x3 x4 x2

/-- HOL `gchi` (sphere.hl:698): `4 mm1/pi - 504 (mm2/pi)/13 + 200 y (mm2/pi)/13`. -/
noncomputable def gchi (y : ℝ) : ℝ :=
  (4 * mm1 / Real.pi) - (504 * (mm2 / Real.pi)) / 13 + (200 * y * (mm2 / Real.pi)) / 13

/-! ## `dihY`, `solY` and the Klein-four invariance -/

/-- `dihY` is invariant under `(2 3)(5 6)` (local re-proof of
`dihY_sym23P25`, `PackingAuto25/Part03:68`; kept local to avoid the PA25 hub
import). -/
theorem dihY_sym23 (a b c d e g : ℝ) : dihY a b c d e g = dihY a c b d g e := by
  have hD2 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX; ring
  have hD4 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x3 x2 x4 x6 x5 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX4; ring
  show dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)
      = dihXf (a * a) (c * c) (b * b) (d * d) (g * g) (e * e)
  unfold dihXf
  rw [hD2 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g),
    hD4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)]

/-- `dihY` is invariant under `(2 6)(3 5)` (local re-proof of
`dihY_sym26P25`, `PackingAuto25/Part03:83`). -/
theorem dihY_sym26 (a b c d e g : ℝ) : dihY a b c d e g = dihY a g e d c b := by
  have hD1 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x6 x5 x4 x3 x2 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX; ring
  have hD3 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
      deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x6 x5 x4 x3 x2 := by
    intro x1 x2 x3 x4 x5 x6; unfold deltaX4; ring
  show dihXf (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)
      = dihXf (a * a) (g * g) (e * e) (d * d) (c * c) (b * b)
  unfold dihXf
  rw [hD1 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g),
    hD3 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g)]

/-- **The six-dihedral form of the four `solY` terms of `vol4f`**
(`solYSum = 2 * (sum of the six `dihY` of `vol4f`) - 4 pi`), proved by the
twelve-term Klein-four rewrite table and `ring`. -/
theorem solYSum_eq (a b c d e g : ℝ) :
    solY a b c d e g + solY a e g d b c + solY d e c a b g + solY d b g a e c
      = 2 * (dihY a b c d e g + dihY b c a e g d + dihY c a b g d e
             + dihY d c e a g b + dihY e a g b d c + dihY g a e c d b)
        - 4 * Real.pi := by
  simp only [solY]
  have h1 : dihY a b c d e g = dihY a e g d b c := by rw [dihY_sym23, dihY_sym26]
  have h2 : dihY b c a e g d = dihY b g d e c a := by rw [dihY_sym23, dihY_sym26]
  have h3 : dihY c a b g d e = dihY c d e g a b := by rw [dihY_sym23, dihY_sym26]
  have h4 : dihY d c e a g b = dihY d e c a b g := by rw [dihY_sym23]
  have h5 : dihY d c e a g b = dihY d b g a e c := by rw [dihY_sym26]
  have h6 : dihY e a g b d c = dihY e g a b c d := by rw [dihY_sym23]
  have h7 : dihY e a g b d c = dihY e c d b g a := by rw [dihY_sym26]
  have h8 : dihY g a e c d b = dihY g d b c a e := by rw [dihY_sym23, dihY_sym26]
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8]
  ring

/-- `vol4f` in the six-dihedral form: the four `solY` terms collapse to
`(4 mm1/pi) * sum d_i - 8 mm1`, and the six `lmfun` arms are kept as they are. -/
theorem vol4f_eq (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    vol4f y1 y2 y3 y4 y5 y6 f
      = (4 * mm1 / Real.pi) *
          (dihY y1 y2 y3 y4 y5 y6 + dihY y2 y3 y1 y5 y6 y4
            + dihY y3 y1 y2 y6 y4 y5 + dihY y4 y3 y5 y1 y6 y2
            + dihY y5 y1 y6 y2 y4 y3 + dihY y6 y1 y5 y3 y4 y2)
        - 8 * mm1
        - (8 * mm2 / Real.pi) *
          (f (y1 / 2) * dihY y1 y2 y3 y4 y5 y6 + f (y2 / 2) * dihY y2 y3 y1 y5 y6 y4
            + f (y3 / 2) * dihY y3 y1 y2 y6 y4 y5 + f (y4 / 2) * dihY y4 y3 y5 y1 y6 y2
            + f (y5 / 2) * dihY y5 y1 y6 y2 y4 y3 + f (y6 / 2) * dihY y6 y1 y5 y3 y4 y2) := by
  simp only [vol4f]
  rw [solYSum_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ## The `lmfun` branches and `gchi` -/

/-- `lmfun` is zero on the zero branch (including `h = h0`, where the linear
branch also evaluates to `0`). -/
theorem lmfun_eq_zero' {h : ℝ} (hh : h0 ≤ h) : lmfun h = 0 := by
  unfold lmfun
  by_cases hc : h ≤ h0
  · rw [if_pos hc]
    have he : h = h0 := le_antisymm hc hh
    rw [he]
    ring
  · rw [if_neg hc]

/-- `lmfun` on the linear branch. -/
theorem lmfun_eq_lin' {h : ℝ} (hh : h ≤ h0) : lmfun h = (h0 - h) / (h0 - 1) := by
  unfold lmfun
  rw [if_pos hh]

/-- The x-space `gchi` on the linear branch is `4 mm1/pi - (8 mm2/pi) lmfun (y/2)`. -/
theorem gchi_eq_lin {y : ℝ} (hy : y / 2 ≤ h0) :
    gchi y = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y / 2) := by
  rw [lmfun_eq_lin' hy]
  unfold gchi
  have h0v : h0 = 1.26 := rfl
  rw [h0v]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-! ## The x-space expression -/

/-- **The x-space expression**: `-`HOL's `prep-OXLZLEZ 6346351218 1 30` LHS
(`ineqs.txt:5053`), i.e. the statement's left-hand side with `x_i = y_i ^ 2`.
The `(2 mm1/pi) (d1 + d4)` arm is HOL's constant-arm pair, `gchi` is HOL's
affine weight, and the two `bump`s are HOL's `halfbump_x1` / `halfbump_x4`. -/
noncomputable def xOxF (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
    (1 / 2) * volXf x1 x2 x3 x4 x5 x6
  + 4 * mm1
  - (2 * mm1 / Real.pi) * (xDih1 x1 x2 x3 x4 x5 x6 + xDih4 x1 x2 x3 x4 x5 x6)
  - (1 / 2) * (gchi (Real.sqrt x2) * xDih2 x1 x2 x3 x4 x5 x6
             + gchi (Real.sqrt x3) * xDih3 x1 x2 x3 x4 x5 x6
             + gchi (Real.sqrt x5) * xDih5 x1 x2 x3 x4 x5 x6
             + gchi (Real.sqrt x6) * xDih6 x1 x2 x3 x4 x5 x6)
  + bump (Real.sqrt x1 / 2) - bump (Real.sqrt x4 / 2)
  - 0.17025 * xDih1 x1 x2 x3 x4 x5 x6
  + 0.094709 * Real.sqrt x1
  + 0.098535 * (Real.sqrt x2 + Real.sqrt x3 + Real.sqrt x5 + Real.sqrt x6)
  - 0.692034

/-- **The bridge** (`n1_i30`): the x-space expression at `x_i = y_i * y_i` is the
statement's left-hand side on the statement box. -/
theorem xOxF_sq (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * h0 ≤ y1) (h1h : y1 ≤ 7 * h0 / 4 + 1 * hplus / 4)
    (h2l : (2 : ℝ) ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : (2 : ℝ) ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 1 * h0 / 2 + 3 * hplus / 2 ≤ y4) (h4h : y4 ≤ 2 * hplus)
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : (2 : ℝ) ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    xOxF (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + (bump (y1 / 2) - bump (y4 / 2))
        + (-0.17025) * dihY y1 y2 y3 y4 y5 y6 + 0.094709 * y1
        + 0.098535 * (y2 + y3 + y5 + y6) + (-0.692034) := by
  -- positivity (for `sqrt (y * y) = y`)
  have h1p : (0 : ℝ) < y1 := by
    have := h0_pos'
    linarith
  have h2p : (0 : ℝ) < y2 := by linarith
  have h3p : (0 : ℝ) < y3 := by linarith
  have h4p : (0 : ℝ) < y4 := by
    have h0p := h0_pos'
    have hpp := hplus_pos'
    linarith
  have h5p : (0 : ℝ) < y5 := by linarith
  have h6p : (0 : ℝ) < y6 := by linarith
  have s1 : Real.sqrt (y1 * y1) = y1 := Real.sqrt_mul_self (le_of_lt h1p)
  have s2 : Real.sqrt (y2 * y2) = y2 := Real.sqrt_mul_self (le_of_lt h2p)
  have s3 : Real.sqrt (y3 * y3) = y3 := Real.sqrt_mul_self (le_of_lt h3p)
  have s4 : Real.sqrt (y4 * y4) = y4 := Real.sqrt_mul_self (le_of_lt h4p)
  have s5 : Real.sqrt (y5 * y5) = y5 := Real.sqrt_mul_self (le_of_lt h5p)
  have s6 : Real.sqrt (y6 * y6) = y6 := Real.sqrt_mul_self (le_of_lt h6p)
  -- the box-uniform `lmfun` branches
  have hmm := two_hminus_le_two_h0'
  have b1 : lmfun (y1 / 2) = 0 := by
    apply lmfun_eq_zero'
    linarith
  have b4 : lmfun (y4 / 2) = 0 := by
    apply lmfun_eq_zero'
    have hhp := h0_le_hplus'
    linarith
  have b2 : gchi y2 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y2 / 2) :=
    gchi_eq_lin (by linarith)
  have b3 : gchi y3 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y3 / 2) :=
    gchi_eq_lin (by linarith)
  have b5 : gchi y5 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y5 / 2) :=
    gchi_eq_lin (by linarith)
  have b6 : gchi y6 = 4 * mm1 / Real.pi - (8 * mm2 / Real.pi) * lmfun (y6 / 2) :=
    gchi_eq_lin (by linarith)
  -- the six HOL dihedrals at `x = y * y` are the six `vol4f` `dihY` arms
  have d1' : xDih1 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y1 y2 y3 y4 y5 y6 := rfl
  have d2' : xDih2 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y2 y3 y1 y5 y6 y4 := rfl
  have d3' : xDih3 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y3 y1 y2 y6 y4 y5 := rfl
  have d4' : xDih4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y4 y3 y5 y1 y6 y2 := by
    show dihY y4 y2 y6 y1 y5 y3 = dihY y4 y3 y5 y1 y6 y2
    exact dihY_sym26 y4 y2 y6 y1 y5 y3
  have d5' : xDih5 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y5 y1 y6 y2 y4 y3 := by
    show dihY y5 y3 y4 y2 y6 y1 = dihY y5 y1 y6 y2 y4 y3
    exact dihY_sym26 y5 y3 y4 y2 y6 y1
  have d6' : xDih6 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = dihY y6 y1 y5 y3 y4 y2 := rfl
  have vol' : volXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)
      = volY y1 y2 y3 y4 y5 y6 := rfl
  have bump1 : bump (Real.sqrt (y1 * y1) / 2) = bump (y1 / 2) := by rw [s1]
  have bump4 : bump (Real.sqrt (y4 * y4) / 2) = bump (y4 / 2) := by rw [s4]
  rw [xOxF]
  simp only [d1', d2', d3', d4', d5', d6', vol', s1, s2, s3, s4, s5, s6]
  rw [gamma4fgcy, vol4f_eq]
  rw [b1, b4, b2, b3, b5, b6]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end

end Kepler.Text
