/-
Kepler.Nli.TskCell3.Cell3Sound — Soundness Bridge for `mkWt2ADivSqrtDeltaNodes`,
`eta_y^2 > 2` Corner Pruning, and 1-Leaf Closure of `nliCell3QZECFICwt0corner`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.TskCell3.Cell3Core
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.MatanSound
public import Kepler.Text.Packing.PA21.Tsk034Capstone


@[expose] public section

namespace Kepler.Nli.TskCell3

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ qrToQ_def qrVal FoldI gchi1R)
open Kepler.Nli.Engines.LpCompact (wpOfBox pCheckMonoDir_sound)
open Kepler.Nli.Tier1Diet.W64b5b (evalWtFunI mkMatanCert pEvalRootMatan pEvalRootMatan_sound
  MatanTree checkMatanTree checkMatanTree_sound)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

/-! ## 1. Algebraic Bridge for `mkWt2ADivSqrtDeltaNodes` -/

private noncomputable def c3Delta (x4 x5 x6 : ℝ) : ℝ :=
  4 * (x4 * x5 + x4 * x6 + x5 * x6) - 2 * (x4 * x4 + x5 * x5 + x6 * x6) - x4 * x5 * x6

private noncomputable def c3SolTerm (ya yb xa xb xc d : ℝ) : ℝ :=
  let A := ya * yb * (Real.sqrt 2 + (ya + yb) * (1 / 2)) + (Real.sqrt 2 * (1 / 2)) * (xa + xb - xc)
  matan (d * ((1 / 4) * (A⁻¹ * A⁻¹))) * A⁻¹

private noncomputable def c3DihTerm (ya xa xb xc d : ℝ) : ℝ :=
  let f := ya * (xb + xc - xa)
  (2 * f⁻¹) * matan ((4 * d) * (f⁻¹ * f⁻¹))

private theorem c3_solEuler_222_eq {ya yb yc : ℝ} (hya : 0 < ya) (hyb : 0 < yb) :
    solEulerXDivSqrtdelta (ya * ya) 2 (yb * yb) 2 (yc * yc) 2 =
      c3SolTerm ya yb (ya * ya) (yb * yb) (yc * yc) (c3Delta (ya * ya) (yb * yb) (yc * yc)) := by
  unfold solEulerXDivSqrtdelta c3SolTerm
  have hs_a : Real.sqrt (ya * ya) = ya := by rw [← sq]; exact Real.sqrt_sq hya.le
  have hs_b : Real.sqrt (yb * yb) = yb := by rw [← sq]; exact Real.sqrt_sq hyb.le
  have hs_prod : Real.sqrt (ya * ya * 2 * (yb * yb)) = ya * yb * Real.sqrt 2 := by
    rw [show ya * ya * 2 * (yb * yb) = (ya * yb) ^ 2 * 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hA : Real.sqrt (ya * ya * 2 * (yb * yb)) +
      Real.sqrt (ya * ya) * (2 + yb * yb - 2) / 2 +
      Real.sqrt 2 * (ya * ya + yb * yb - yc * yc) / 2 +
      Real.sqrt (yb * yb) * (ya * ya + 2 - 2) / 2 =
      ya * yb * (Real.sqrt 2 + (ya + yb) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (ya * ya + yb * yb - yc * yc) := by
    rw [hs_prod, hs_a, hs_b]; ring
  have hd : deltaX (ya * ya) 2 (yb * yb) 2 (yc * yc) 2 = c3Delta (ya * ya) (yb * yb) (yc * yc) := by
    unfold c3Delta deltaX; ring
  rw [hA, hd]
  set A := ya * yb * (Real.sqrt 2 + (ya + yb) * (1 / 2)) + Real.sqrt 2 * (1 / 2) * (ya * ya + yb * yb - yc * yc)
  rw [div_eq_mul_inv, div_eq_mul_inv, show (4 * A ^ 2)⁻¹ = (1 / 4) * (A⁻¹ * A⁻¹) by rw [mul_inv, sq, mul_inv]; ring]

private theorem c3_dihPos_222_eq {ya yb yc : ℝ} (hya : 0 < ya) :
    dihXDivSqrtdeltaPosbranch (ya * ya) 2 (yc * yc) 2 (yb * yb) 2 =
      c3DihTerm ya (ya * ya) (yb * yb) (yc * yc) (c3Delta (ya * ya) (yb * yb) (yc * yc)) := by
  unfold dihXDivSqrtdeltaPosbranch c3DihTerm
  have hd4 : deltaX4 (ya * ya) 2 (yc * yc) 2 (yb * yb) 2 = (ya * ya) * (yb * yb + yc * yc - ya * ya) := by
    unfold deltaX4; ring
  have hd : deltaX (ya * ya) 2 (yc * yc) 2 (yb * yb) 2 = c3Delta (ya * ya) (yb * yb) (yc * yc) := by
    unfold c3Delta deltaX; ring
  have hs : Real.sqrt (4 * (ya * ya)) = 2 * ya := by
    rw [show 4 * (ya * ya) = (2 * ya) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hd4, hd, hs]
  have hya0 : ya ≠ 0 := ne_of_gt hya
  have h1 : 2 * ya / (ya * ya * (yb * yb + yc * yc - ya * ya)) = 2 * (ya * (yb * yb + yc * yc - ya * ya))⁻¹ := by
    by_cases h0 : yb * yb + yc * yc - ya * ya = 0
    · simp [h0]
    · field_simp [hya0, h0]
  have h2 : 4 * (ya * ya) * c3Delta (ya * ya) (yb * yb) (yc * yc) /
      (ya * ya * (yb * yb + yc * yc - ya * ya)) ^ 2 =
      4 * c3Delta (ya * ya) (yb * yb) (yc * yc) *
        ((ya * (yb * yb + yc * yc - ya * ya))⁻¹ * (ya * (yb * yb + yc * yc - ya * ya))⁻¹) := by
    by_cases h0 : yb * yb + yc * yc - ya * ya = 0
    · simp [h0]
    · field_simp [hya0, h0]
  dsimp only; rw [h1, h2]

private theorem c3_gchi1_mul_lfun (y : ℝ) :
    (8 * mm2 / Real.pi) * lfun (y / 2) = gchi1R * ((63 / 25 : ℝ) - y) := by
  unfold lfun h0 gchi1R; ring

noncomputable def wt2ATargetFun (m4 m5 sub016 : Bool) (y : Fin 6 → ℝ) : ℝ :=
  yOfX (gamma3fXDivSqrtdelta (if m4 then 1 else 0) (if m5 then 1 else 0) 1)
    (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (y 3) (y 4) (y 5) -
  (if sub016 then
    (0.016 : ℝ) * yOfX dih4XDivSqrtdeltaPosbranch
      (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (y 3) (y 4) (y 5)
   else 0)

private theorem wt2ATargetFun_closed {m4 m5 sub016 : Bool} {y : Fin 6 → ℝ}
    (hy4 : 0 < y 3) (hy5 : 0 < y 4) (hy6 : 0 < y 5) :
    let x4 := y 3 * y 3; let x5 := y 4 * y 4; let x6 := y 5 * y 5
    let d := c3Delta x4 x5 x6
    let s1 := c3SolTerm (y 4) (y 3) x5 x4 x6 d
    let s2 := c3SolTerm (y 5) (y 4) x6 x5 x4 d
    let s3 := c3SolTerm (y 3) (y 5) x4 x6 x5 d
    let d4 := c3DihTerm (y 3) x4 x5 x6 d
    let d5 := c3DihTerm (y 4) x5 x6 x4 d
    let d6 := c3DihTerm (y 5) x6 x4 x5 d
    wt2ATargetFun m4 m5 sub016 y =
      (1 / 12 : ℝ) - ((4 * mm1 / Real.pi) * (1 / 2)) * (s1 + s2 + s3) +
        gchi1R *
          (((63 / 25 : ℝ) - y 5) * d6 +
            (if m5 then ((63 / 25 : ℝ) - y 4) * d5 else 0) +
            (if m4 then ((63 / 25 : ℝ) - y 3) * d4 else 0)) -
        (if sub016 then (2 / 125 : ℝ) * d4 else 0) := by
  intro x4 x5 x6 d s1 s2 s3 d4 d5 d6
  unfold wt2ATargetFun yOfX gamma3fXDivSqrtdelta dih4XDivSqrtdeltaPosbranch
    constant6 scalar6 mk456 compose6 two6 projY4 projY5 projY6 projX4 projX5 projX6 uni
    rotate4 rotate5 rotate6
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsy4 : Real.sqrt (y 3 * y 3) = y 3 := by rw [← sq]; exact Real.sqrt_sq hy4.le
  have hsy5 : Real.sqrt (y 4 * y 4) = y 4 := by rw [← sq]; exact Real.sqrt_sq hy5.le
  have hsy6 : Real.sqrt (y 5 * y 5) = y 5 := by rw [← sq]; exact Real.sqrt_sq hy6.le
  rw [hs2, hsy4, hsy5, hsy6]; simp only [constant6]
  have hsol1 : solEulerXDivSqrtdelta (y 4 * y 4) 2 (y 3 * y 3) 2 (y 5 * y 5) 2 = s1 := by
    have h := c3_solEuler_222_eq (yc := y 5) hy5 hy4
    have hd : c3Delta (y 4 * y 4) (y 3 * y 3) (y 5 * y 5) = d := by simp only [d, x4, x5, x6, c3Delta]; ring
    simpa [s1, x4, x5, x6, hd] using h
  have hsol2 : solEulerXDivSqrtdelta (y 5 * y 5) 2 (y 4 * y 4) 2 (y 3 * y 3) 2 = s2 := by
    have h := c3_solEuler_222_eq (yc := y 3) hy6 hy5
    have hd : c3Delta (y 5 * y 5) (y 4 * y 4) (y 3 * y 3) = d := by simp only [d, x4, x5, x6, c3Delta]; ring
    simpa [s2, x4, x5, x6, hd] using h
  have hsol3 : solEulerXDivSqrtdelta (y 3 * y 3) 2 (y 5 * y 5) 2 (y 4 * y 4) 2 = s3 := by
    have h := c3_solEuler_222_eq (yc := y 4) hy4 hy6
    have hd : c3Delta (y 3 * y 3) (y 5 * y 5) (y 4 * y 4) = d := by simp only [d, x4, x5, x6, c3Delta]; ring
    simpa [s3, x4, x5, x6, hd] using h
  have hdih4 : dihXDivSqrtdeltaPosbranch (y 3 * y 3) 2 (y 5 * y 5) 2 (y 4 * y 4) 2 = d4 := by
    simpa [d4, d, x4, x5, x6] using c3_dihPos_222_eq (yb := y 4) (yc := y 5) hy4
  have hdih5 : dihXDivSqrtdeltaPosbranch (y 4 * y 4) 2 (y 3 * y 3) 2 (y 5 * y 5) 2 = d5 := by
    have h := c3_dihPos_222_eq (yb := y 5) (yc := y 3) hy5
    have hd : c3Delta (y 4 * y 4) (y 5 * y 5) (y 3 * y 3) = d := by simp only [d, x4, x5, x6, c3Delta]; ring
    simpa [d5, x4, x5, x6, hd] using h
  have hdih6 : dihXDivSqrtdeltaPosbranch (y 5 * y 5) 2 (y 4 * y 4) 2 (y 3 * y 3) 2 = d6 := by
    have h := c3_dihPos_222_eq (yb := y 3) (yc := y 4) hy6
    have hd : c3Delta (y 5 * y 5) (y 3 * y 3) (y 4 * y 4) = d := by simp only [d, x4, x5, x6, c3Delta]; ring
    simpa [d6, x4, x5, x6, hd] using h
  rw [hsol1, hsol2, hsol3, hdih4, hdih5, hdih6]
  have hl4 : lfun (y 3 * 0.5) * (8 * mm2 / Real.pi) = gchi1R * ((63 / 25 : ℝ) - y 3) := by
    rw [show y 3 * (0.5 : ℝ) = y 3 / 2 by ring, mul_comm, c3_gchi1_mul_lfun]
  have hl5 : lfun (y 4 * 0.5) * (8 * mm2 / Real.pi) = gchi1R * ((63 / 25 : ℝ) - y 4) := by
    rw [show y 4 * (0.5 : ℝ) = y 4 / 2 by ring, mul_comm, c3_gchi1_mul_lfun]
  have hl6 : lfun (y 5 * 0.5) * (8 * mm2 / Real.pi) = gchi1R * ((63 / 25 : ℝ) - y 5) := by
    rw [show y 5 * (0.5 : ℝ) = y 5 / 2 by ring, mul_comm, c3_gchi1_mul_lfun]
  have h016 : (0.016 : ℝ) = 2 / 125 := by norm_num
  cases m4 <;> cases m5 <;> cases sub016 <;> simp only [↓reduceIte, Bool.false_eq_true, h016]
  · linear_combination d6 * hl6
  · linear_combination d6 * hl6
  · linear_combination d5 * hl5 + d6 * hl6
  · linear_combination d5 * hl5 + d6 * hl6
  · linear_combination d4 * hl4 + d6 * hl6
  · linear_combination d4 * hl4 + d6 * hl6
  · linear_combination d4 * hl4 + d5 * hl5 + d6 * hl6
  · linear_combination d4 * hl4 + d5 * hl5 + d6 * hl6

theorem wt2ATargetFun_swap45 (m4 : Bool) (y : Fin 6 → ℝ)
    (hy4 : 0 < y 3) (hy5 : 0 < y 4) (hy6 : 0 < y 5) :
    wt2ATargetFun m4 true false (vec6 (y 0) (y 1) (y 2) (y 3) (y 5) (y 4)) =
      wt2ATargetFun m4 true false y := by
  let y' : Fin 6 → ℝ := vec6 (y 0) (y 1) (y 2) (y 3) (y 5) (y 4)
  have h1 := wt2ATargetFun_closed (m4 := m4) (m5 := true) (sub016 := false) (y := y') hy4 hy6 hy5
  have h2 := wt2ATargetFun_closed (m4 := m4) (m5 := true) (sub016 := false) (y := y) hy4 hy5 hy6
  change wt2ATargetFun m4 true false y' = wt2ATargetFun m4 true false y
  rw [h1, h2]; simp only [y', vec6]; unfold c3SolTerm c3DihTerm c3Delta
  have hd : 4 * (y 3 * y 3 * (y 5 * y 5) + y 3 * y 3 * (y 4 * y 4) + y 5 * y 5 * (y 4 * y 4)) -
      2 * (y 3 * y 3 * (y 3 * y 3) + y 5 * y 5 * (y 5 * y 5) + y 4 * y 4 * (y 4 * y 4)) -
      y 3 * y 3 * (y 5 * y 5) * (y 4 * y 4) =
      4 * (y 3 * y 3 * (y 4 * y 4) + y 3 * y 3 * (y 5 * y 5) + y 4 * y 4 * (y 5 * y 5)) -
      2 * (y 3 * y 3 * (y 3 * y 3) + y 4 * y 4 * (y 4 * y 4) + y 5 * y 5 * (y 5 * y 5)) -
      y 3 * y 3 * (y 4 * y 4) * (y 5 * y 5) := by ring
  have hs13 : y 5 * y 3 * (Real.sqrt 2 + (y 5 + y 3) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (y 5 * y 5 + y 3 * y 3 - y 4 * y 4) =
      y 3 * y 5 * (Real.sqrt 2 + (y 3 + y 5) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (y 3 * y 3 + y 5 * y 5 - y 4 * y 4) := by ring
  have hs2 : y 4 * y 5 * (Real.sqrt 2 + (y 4 + y 5) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (y 4 * y 4 + y 5 * y 5 - y 3 * y 3) =
      y 5 * y 4 * (Real.sqrt 2 + (y 5 + y 4) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (y 5 * y 5 + y 4 * y 4 - y 3 * y 3) := by ring
  have hs31 : y 3 * y 4 * (Real.sqrt 2 + (y 3 + y 4) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (y 3 * y 3 + y 4 * y 4 - y 5 * y 5) =
      y 4 * y 3 * (Real.sqrt 2 + (y 4 + y 3) * (1 / 2)) +
      Real.sqrt 2 * (1 / 2) * (y 4 * y 4 + y 3 * y 3 - y 5 * y 5) := by ring
  have hd4 : y 3 * (y 5 * y 5 + y 4 * y 4 - y 3 * y 3) = y 3 * (y 4 * y 4 + y 5 * y 5 - y 3 * y 3) := by ring
  have hd56 : y 5 * (y 4 * y 4 + y 3 * y 3 - y 5 * y 5) = y 5 * (y 3 * y 3 + y 4 * y 4 - y 5 * y 5) := by ring
  have hd65 : y 4 * (y 3 * y 3 + y 5 * y 5 - y 4 * y 4) = y 4 * (y 5 * y 5 + y 3 * y 3 - y 4 * y 4) := by ring
  rw [hd, hs13, hs2, hs31, hd4, hd56, hd65]
  cases m4 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

theorem mkWt2ADivSqrtDeltaNodes_vocab (m4 m5 sub016 : Bool) :
    ∀ nd ∈ mkWt2ADivSqrtDeltaNodes m4 m5 sub016, nd.op ≤ 5 ∨ nd.op = 7 ∨ nd.op = 12 := by
  intro nd hnd
  cases m4 <;> cases m5 <;> cases sub016 <;>
    (unfold mkWt2ADivSqrtDeltaNodes at hnd
     simp only [List.cons_append, List.nil_append, List.mem_cons, List.replicate,
       ↓reduceIte, Bool.false_eq_true, Bool.true_or, Bool.or_true, Bool.false_or] at hnd
     rcases hnd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
       h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
       h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
       h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
       h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
       h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
       h | h | h | h | h | h | h | h | h | h | h <;>
     (subst h; decide))

theorem mkWt2ADivSqrtDeltaNodes_eval (m4 m5 sub016 : Bool) (root : CBox6)
    (hpos : ∀ y, (tBox root).mem y → 0 < y 3 ∧ 0 < y 4 ∧ 0 < y 5) :
    ∃ ff fs, FoldI evalWtFunI (mkWt2ADivSqrtDeltaNodes m4 m5 sub016) [] = some (ff :: fs) ∧
      ∀ y, (tBox root).mem y → ff y = wt2ATargetFun m4 m5 sub016 y := by
  cases m4 <;> cases m5 <;> cases sub016
  all_goals
    refine ⟨_, _, rfl, fun y hy => ?_⟩
    obtain ⟨h4, h5, h6⟩ := hpos y hy
    rw [wt2ATargetFun_closed h4 h5 h6]
    dsimp only [c3SolTerm, c3DihTerm, c3Delta, Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk2, Kepler.Nli.Engines.OxCompact.mk7, qrVal]; simp only [qrToQ_def]
    norm_num only
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, sub_zero]
    try rfl

/-! ## 2. Exact `eta_y^2 > 2` Corner Pruning on `[2, √8]^3` (`[4, 8]^3` in `x`-space) -/

private theorem c3_upsX_pos {a b c : ℝ}
    (ha : 4 ≤ a) (ha' : a ≤ 8) (hb : 4 ≤ b) (hb' : b ≤ 8) (hc : 4 ≤ c) (hc' : c ≤ 8) :
    0 < upsX a b c := by
  have hform : upsX a b c = a * (2 * (b + c) - a) - (b - c) ^ 2 := by unfold upsX; ring
  have hbc : (b - c) ^ 2 ≤ 16 := by nlinarith
  have hm : (4 : ℝ) * 8 ≤ a * (2 * (b + c) - a) :=
    mul_le_mul ha (by linarith) (by norm_num) (by linarith)
  linarith

private theorem c3_eta_step1 {b c a1 a2 : ℝ} (hbc : 0 ≤ b * c)
    (hu1 : 0 < upsX a1 b c) (hu2 : 0 < upsX a2 b c)
    (h1 : a1 ≤ a2) (h2 : (b - c) ^ 2 ≤ a1 * a2) :
    a1 * b * c / upsX a1 b c ≤ a2 * b * c / upsX a2 b c := by
  rw [div_le_div_iff₀ hu1 hu2]
  have hid : a2 * b * c * upsX a1 b c - a1 * b * c * upsX a2 b c =
      b * c * ((a2 - a1) * (a1 * a2 - (b - c) ^ 2)) := by unfold upsX; ring
  have hnn := mul_nonneg hbc (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))
  linarith

/-- Universal `eta_y^2 > 2` corner cut: on `[2, √8]^3`, if `c4 ≤ y4, c5 ≤ y5, c6 ≤ y6`
and `c4^2*c5^2*c6^2 > 2*upsX(c4^2, c5^2, c6^2)`, then `eta_y y4 y5 y6 ^ 2 > 2`! -/
theorem eta_y_sq_gt2_of_corner {y4 y5 y6 c4 c5 c6 : ℝ}
    (h4l : 2 ≤ c4) (hc4 : c4 ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : 2 ≤ c5) (hc5 : c5 ≤ y5) (h5h : y5 ≤ Real.sqrt 8)
    (h6l : 2 ≤ c6) (hc6 : c6 ≤ y6) (h6h : y6 ≤ Real.sqrt 8)
    (hcut : 2 * upsX (c4 * c4) (c5 * c5) (c6 * c6) < (c4 * c4) * (c5 * c5) * (c6 * c6)) :
    eta_y y4 y5 y6 ^ 2 > 2 := by
  have hs8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hys8 : ∀ y : ℝ, 2 ≤ y → y ≤ Real.sqrt 8 → y * y ≤ 8 := fun y hy hy' => by
    have := mul_le_mul hy' hy' (by linarith) (Real.sqrt_nonneg 8); linarith [hs8]
  set a := y4 * y4; set b := y5 * y5; set c := y6 * y6
  set a0 := c4 * c4; set b0 := c5 * c5; set c0 := c6 * c6
  have ha0 : 4 ≤ a0 := by nlinarith
  have ha0a : a0 ≤ a := by nlinarith
  have ha8 : a ≤ 8 := hys8 y4 (by linarith) h4h
  have hb0 : 4 ≤ b0 := by nlinarith
  have hb0b : b0 ≤ b := by nlinarith
  have hb8 : b ≤ 8 := hys8 y5 (by linarith) h5h
  have hc0 : 4 ≤ c0 := by nlinarith
  have hc0c : c0 ≤ c := by nlinarith
  have hc8 : c ≤ 8 := hys8 y6 (by linarith) h6h
  have hu000 : 0 < upsX a0 b0 c0 := c3_upsX_pos ha0 (by linarith) hb0 (by linarith) hc0 (by linarith)
  have hua00 : 0 < upsX a b0 c0 := c3_upsX_pos (by linarith) ha8 hb0 (by linarith) hc0 (by linarith)
  have huab0 : 0 < upsX a b c0 := c3_upsX_pos (by linarith) ha8 (by linarith) hb8 hc0 (by linarith)
  have huabc : 0 < upsX a b c := c3_upsX_pos (by linarith) ha8 (by linarith) hb8 (by linarith) hc8
  have hsym12 : ∀ p q r : ℝ, upsX p q r = upsX q p r := fun _ _ _ => by unfold upsX; ring
  have hsym13 : ∀ p q r : ℝ, upsX p q r = upsX r q p := fun _ _ _ => by unfold upsX; ring
  have s1 : a0 * b0 * c0 / upsX a0 b0 c0 ≤ a * b0 * c0 / upsX a b0 c0 :=
    c3_eta_step1 (by positivity) hu000 hua00 ha0a (by nlinarith)
  have s2 : a * b0 * c0 / upsX a b0 c0 ≤ a * b * c0 / upsX a b c0 := by
    have h := c3_eta_step1 (b := a) (c := c0) (a1 := b0) (a2 := b) (by nlinarith)
      (by rwa [hsym12]) (by rwa [hsym12]) hb0b (by nlinarith)
    rw [hsym12 b0 a c0, hsym12 b a c0] at h
    simpa only [show b0 * a * c0 = a * b0 * c0 by ring, show b * a * c0 = a * b * c0 by ring] using h
  have s3 : a * b * c0 / upsX a b c0 ≤ a * b * c / upsX a b c := by
    have h := c3_eta_step1 (b := b) (c := a) (a1 := c0) (a2 := c) (by nlinarith)
      (by rwa [hsym13]) (by rwa [hsym13]) hc0c (by nlinarith)
    rw [hsym13 c0 b a, hsym13 c b a] at h
    simpa only [show c0 * b * a = a * b * c0 by ring, show c * b * a = a * b * c by ring] using h
  have hcorner : (2 : ℝ) < a0 * b0 * c0 / upsX a0 b0 c0 := (lt_div_iff₀ hu000).mpr hcut
  have heq : eta_y y4 y5 y6 ^ 2 = a * b * c / upsX a b c := by
    have huns : eta_y y4 y5 y6 = Real.sqrt (a * b * c / upsX a b c) := rfl
    rw [huns, Real.sq_sqrt (div_nonneg (mul_nonneg (by nlinarith) (by linarith)) huabc.le)]
  linarith

/-! ## 3. Exact Corner Identity `wt2ATargetFun true true false (1,1,1,2,2,2) = 0` & `nliCell3QZECFICwt0corner` -/

private theorem c3_tau0_pos : 0 < tau0 := by
  have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  have ha : Real.arccos (1 / 3) ≤ Real.pi / 2 - 1 / 3 := by
    have hsin : Real.sin (1 / 3) ≤ 1 / 3 := le_of_lt (Real.sin_lt (by norm_num))
    have hcw : Real.cos (Real.pi / 2 - 1 / 3) = Real.sin (1 / 3) := Real.cos_pi_div_two_sub (1 / 3)
    have hstep := Real.arccos_le_arccos (hcw.trans_le hsin)
    rwa [Real.arccos_cos (by linarith) (by linarith)] at hstep
  have h0 : tau0 = 4 * Real.pi - 20 * sol0 := rfl
  have h0' : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  rw [h0, h0']; linarith

private theorem c3_arccos13 : Real.arccos (1 / 3) = Real.pi - 2 * Real.arctan (Real.sqrt 2) := by
  have h1 : (0 : ℝ) < Real.arctan (Real.sqrt 2) := Real.arctan_pos.mpr (by positivity)
  have h2 : Real.arctan (Real.sqrt 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hcos : Real.cos (Real.pi - 2 * Real.arctan (Real.sqrt 2)) = 1 / 3 := by
    rw [Real.cos_pi_sub, Real.cos_two_mul, Real.cos_arctan]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hsq]; norm_num [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [← hcos, Real.arccos_cos (by linarith) (by linarith)]

private theorem c3_beta : Real.arctan (3 - 2 * Real.sqrt 2) = Real.arctan (Real.sqrt 2) - Real.pi / 4 := by
  have hs2 : (1.414 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 :=
    ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩
  have ha1 : 0 < Real.arctan (Real.sqrt 2) := Real.arctan_pos.mpr (by positivity)
  have ha2 : Real.arctan (Real.sqrt 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hb1 : 0 < Real.arctan (3 - 2 * Real.sqrt 2) := Real.arctan_pos.mpr (by linarith)
  have hb2 : Real.arctan (3 - 2 * Real.sqrt 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hnh : ∀ x : ℝ, 0 < x → x < Real.pi / 2 → ∀ k : ℤ, x ≠ (2 * k + 1) * Real.pi / 2 := by
    intro x hx1 hx2 k hk
    have hpi := Real.pi_pos
    rcases le_or_gt (0 : ℤ) k with hge | hlt
    · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      nlinarith
    · have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : (1 : ℝ) + Real.sqrt 2 * (3 - 2 * Real.sqrt 2) ≠ 0 := by nlinarith [hsq2, hs2.1]
  have htan : Real.tan (Real.arctan (Real.sqrt 2) - Real.arctan (3 - 2 * Real.sqrt 2)) = 1 := by
    rw [Real.tan_sub' ⟨hnh _ ha1 ha2, hnh _ hb1 hb2⟩, Real.tan_arctan, Real.tan_arctan]
    have hEq : Real.sqrt 2 - (3 - 2 * Real.sqrt 2) = 1 + Real.sqrt 2 * (3 - 2 * Real.sqrt 2) := by
      nlinarith [hsq2]
    rw [hEq, div_self hne]
  have hsub : Real.arctan (Real.sqrt 2) - Real.arctan (3 - 2 * Real.sqrt 2) = Real.pi / 4 := by
    rw [← Real.arctan_one, ← htan, Real.arctan_tan (by linarith) (by linarith)]
  linarith

private theorem wt0_corner_zero : wt2ATargetFun true true false (vec6 1 1 1 2 2 2) = 0 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2ne : Real.sqrt 2 ≠ 0 := by positivity
  have hpine : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
  have htau0ne : tau0 ≠ 0 := ne_of_gt c3_tau0_pos
  have hsol : solEulerXDivSqrtdelta 4 2 4 2 4 2 = Real.arctan (3 - 2 * Real.sqrt 2) / (2 * Real.sqrt 2) := by
    have hD : deltaX 4 2 4 2 4 2 = 32 := by norm_num [deltaX]
    have hs32 : Real.sqrt 32 = 4 * Real.sqrt 2 := by
      rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpos : (0 : ℝ) < 3 - 2 * Real.sqrt 2 := by
      have : Real.sqrt 2 < 1.42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num); linarith
    simp only [solEulerXDivSqrtdelta]; rw [hD, show (4 : ℝ) * 2 * 4 = 32 by norm_num, hs32]; simp only [hs4]
    have ha : (4 : ℝ) * Real.sqrt 2 + 2 * (2 + 4 - 2) / 2 + Real.sqrt 2 * (4 + 4 - 4) / 2 +
        2 * (4 + 2 - 2) / 2 = 8 + 6 * Real.sqrt 2 := by ring
    rw [ha]
    have hq : (3 - 2 * Real.sqrt 2) ^ 2 = 32 / (4 * (8 + 6 * Real.sqrt 2) ^ 2) := by
      rw [eq_div_iff (by positivity)]; nlinarith [hsq2]
    have hmat : matan ((3 - 2 * Real.sqrt 2) ^ 2) = Real.arctan (3 - 2 * Real.sqrt 2) / (3 - 2 * Real.sqrt 2) := by
      have hp2 : (0 : ℝ) < (3 - 2 * Real.sqrt 2) ^ 2 := by positivity
      unfold matan; rw [if_neg (ne_of_gt hp2), if_pos hp2, Real.sqrt_sq hpos.le]
    rw [← hq, hmat]
    have hden : (3 - 2 * Real.sqrt 2) * (8 + 6 * Real.sqrt 2) = 2 * Real.sqrt 2 := by nlinarith [hsq2]
    rw [div_div, hden]
  have hdih : dihXDivSqrtdeltaPosbranch 4 2 4 2 4 2 = Real.arctan (Real.sqrt 2) / (4 * Real.sqrt 2) := by
    have hD4 : deltaX4 4 2 4 2 4 2 = 16 := by norm_num [deltaX4]
    have hD : deltaX 4 2 4 2 4 2 = 32 := by norm_num [deltaX]
    simp only [dihXDivSqrtdeltaPosbranch]; rw [hD4, hD]
    have hm2 : matan 2 = Real.arctan (Real.sqrt 2) / Real.sqrt 2 := by
      unfold matan; rw [if_neg (by norm_num), if_pos (by norm_num)]
    rw [show Real.sqrt (4 * 4) = 4 by rw [show (4 : ℝ) * 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        show (4 : ℝ) * 4 * 32 / 16 ^ 2 = 2 by norm_num, hm2]
    field_simp [hsqrt2ne]; norm_num
  have hlfun1 : lfun 1 = 1 := by unfold lfun h0; norm_num
  have hsol0 : sol0 = 2 * Real.pi - 6 * Real.arctan (Real.sqrt 2) := by
    unfold sol0; rw [c3_arccos13]; ring
  have htau0 : tau0 = 120 * Real.arctan (Real.sqrt 2) - 36 * Real.pi := by
    unfold tau0; rw [hsol0]; ring
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  unfold wt2ATargetFun yOfX gamma3fXDivSqrtdelta constant6 scalar6 mk456 compose6 two6
    projY4 projY5 projY6 projX4 projX5 projX6 uni rotate4 rotate5 rotate6
  simp only [vec6, ↓reduceIte, Bool.false_eq_true, sub_zero, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, constant6]
  have hs4 : Real.sqrt (2 * 2) = 2 := by rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs4]; norm_num only
  rw [hlfun1, hsol, hdih, c3_beta]
  unfold mm1 mm2
  rw [hs8, hsol0, htau0]
  have htf : (120 * Real.arctan (Real.sqrt 2) - 36 * Real.pi : ℝ) ≠ 0 := by rwa [← htau0]
  have htf3 : (Real.arctan (Real.sqrt 2) * 120 - Real.pi * 36 : ℝ) ≠ 0 := by
    intro h; exact htf (by linarith)
  field_simp [hpine, hsqrt2ne, htf]
  field_simp [htf3]
  ring

/-- **1-leaf `MatanCore` closure of `bank_QZECFICwt0corner` (`nliCell3QZECFICwt0corner`)**,
retiring `NliBanks18` (3,046 LOC) + `NliBanks10/11/19/20` (5 legacy files!). -/
theorem nliCell3QZECFICwt0corner : bank_QZECFICwt0corner := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hpos_box : ∀ y, (tBox box_wt0corner).mem y → 0 < y 3 ∧ 0 < y 4 ∧ 0 < y 5 := by
    intro y hy
    have h3 := (hy 3).1; have h4 := (hy 4).1; have h5 := (hy 5).1
    simp only [tBox, box_wt0corner, vec6, qrToQ_def] at h3 h4 h5
    norm_num at h3 h4 h5; exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨ff, fs, hfold, hff⟩ := mkWt2ADivSqrtDeltaNodes_eval true true false box_wt0corner hpos_box
  have hchk := wt0corner_mono_ok
  unfold checkMatanAll3Mono at hchk
  split at hchk
  · rename_i hv
    cases hr : pEvalRootMatan (wpOfBox box_wt0corner) (mkMatanCert box_wt0corner (mkWt2ADivSqrtDeltaNodes true true false)) with
    | none => simp [hr] at hchk
    | some r =>
      simp only [hr, Bool.and_eq_true] at hchk
      obtain ⟨⟨hd3, hd4⟩, hd5⟩ := hchk
      obtain ⟨hE⟩ := pEvalRootMatan_sound hv (mkWt2ADivSqrtDeltaNodes_vocab true true false) hfold hr
      have hlo3 : (qrToQ (box_wt0corner.lo 3) : ℝ) = 2 := by simp [box_wt0corner, vec6, qrToQ_def]
      have hlo4 : (qrToQ (box_wt0corner.lo 4) : ℝ) = 2 := by simp [box_wt0corner, vec6, qrToQ_def]
      have hlo5 : (qrToQ (box_wt0corner.lo 5) : ℝ) = 2 := by simp [box_wt0corner, vec6, qrToQ_def]
      have hmem : ∀ a b c : ℝ, 2 ≤ a → a ≤ 2.01 → 2 ≤ b → b ≤ 2.01 → 2 ≤ c → c ≤ 2.01 →
          (tBox box_wt0corner).mem (vec6 1 1 1 a b c) := fun a b c ha ha' hb hb' hc hc' i => by
        fin_cases i <;> simp only [tBox, box_wt0corner, vec6, qrToQ_def] <;> norm_num <;>
          exact ⟨by linarith, by linarith⟩
      have s3 := pCheckMonoDir_sound hv hE 3 false (by simpa [Kepler.Nli.Engines.LpCompact.pCheckMonoDir] using hd3) (vec6 1 1 1 y4 y5 y6) (hmem y4 y5 y6 h4l h4h h5l h5h h6l h6h)
      have s4 := pCheckMonoDir_sound hv hE 4 false (by simpa [Kepler.Nli.Engines.LpCompact.pCheckMonoDir] using hd4) (vec6 1 1 1 2 y5 y6) (hmem 2 y5 y6 le_rfl (by norm_num) h5l h5h h6l h6h)
      have s5 := pCheckMonoDir_sound hv hE 5 false (by simpa [Kepler.Nli.Engines.LpCompact.pCheckMonoDir] using hd5) (vec6 1 1 1 2 2 y6) (hmem 2 2 y6 le_rfl (by norm_num) le_rfl (by norm_num) h6l h6h)
      have u3 : Function.update (vec6 1 1 1 y4 y5 y6) 3 (qrToQ (box_wt0corner.lo 3) : ℝ) = vec6 1 1 1 2 y5 y6 := by
        rw [hlo3]; funext i; fin_cases i <;> rfl
      have u4 : Function.update (vec6 1 1 1 2 y5 y6) 4 (qrToQ (box_wt0corner.lo 4) : ℝ) = vec6 1 1 1 2 2 y6 := by
        rw [hlo4]; funext i; fin_cases i <;> rfl
      have u5 : Function.update (vec6 1 1 1 2 2 y6) 5 (qrToQ (box_wt0corner.lo 5) : ℝ) = vec6 1 1 1 2 2 2 := by
        rw [hlo5]; funext i; fin_cases i <;> rfl
      simp only [Bool.false_eq_true, ↓reduceIte, u3, u4, u5] at s3 s4 s5
      have hge0 : 0 ≤ wt2ATargetFun true true false (vec6 1 1 1 y4 y5 y6) := by
        have e0 := hff (vec6 1 1 1 2 2 2) (hmem 2 2 2 le_rfl (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num))
        have e1 := hff (vec6 1 1 1 2 2 y6) (hmem 2 2 y6 le_rfl (by norm_num) le_rfl (by norm_num) h6l h6h)
        have e2 := hff (vec6 1 1 1 2 y5 y6) (hmem 2 y5 y6 le_rfl (by norm_num) h5l h5h h6l h6h)
        have e3 := hff (vec6 1 1 1 y4 y5 y6) (hmem y4 y5 y6 h4l h4h h5l h5h h6l h6h)
        linarith [wt0_corner_zero]
      have hign : yOfX (gamma3fXDivSqrtdelta 1 1 1) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 =
          yOfX (gamma3fXDivSqrtdelta 1 1 1) y1 y2 y3 y4 y5 y6 := rfl
      unfold wt2ATargetFun at hge0
      simp only [↓reduceIte, Bool.false_eq_true, sub_zero, vec6] at hge0
      rwa [hign] at hge0
  · cases hchk

end Kepler.Nli.TskCell3
