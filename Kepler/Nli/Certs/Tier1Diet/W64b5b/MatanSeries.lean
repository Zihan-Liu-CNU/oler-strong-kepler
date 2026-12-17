/-
Kepler.Nli.Tier1Diet.W64b5b.MatanSound — Mathlib-side Soundness for `MatanCore` (`OP_MATAN`, `op = 12`).

Proves:
1. `pSqrt2_mem`: `√2 ∈ pSqrt2` at scale `2^-96`.
2. `pSqrtPInt_sound`: a-posteriori soundness of `pSqrtPInt`.
3. `halfAngleStep_sound` / `halfAngle4_sound`: `arctan(u) = 2 * arctan(u / (1 + √(1 + u^2)))`
   iterated 4× + `pAtanLoPoly_le` / `pAtanHiPoly_ge`.
4. Exact finite power-series remainder bounds for `matan`, `matanD`, `matanDD` on `(-1, 1)`
   (both positive `0 < x ≤ 1/4` alternating and negative `-3/4 < x < 0` geometric branches).
5. `pMatanPt_sound` & `pMatanInterval_sound` (via `lkB_matan_transport`, `lkB_matanD_monotoneOn`,
   `lkB_matanDD_antitoneOn`).
6. `contDiffAt_matan_gt2` (`matan` is `C^2` on `(-1, ∞)`) + `pMatanJet_sound` (via `NLI6.Sem.hCompN`).
7. `pEvalRootMatan_sound` & `checkMatanTree_sound` (reusing `LpCompact.CoreSoundL2Plus.pCheckDualChol_pos`
   and `pCheckMonoDir_sound`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.MatanCore
public import Kepler.Nli.Engines.LpCompact.CoreSoundL2Plus
public import Kepler.Nli.Core.MatanCalc

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

export Kepler.Nli.Core
  (lkB_hasDerivAt_artanh lkB_matan_neg_eq lkB_matan_zero
   lkB_matanD_monotoneOn lkB_matanDD_antitoneOn lkB_matanDD_continuousAt_zero)

open OxI (pS)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight tBox qrToQ FoldI pqiMem)
open Kepler.Nli.Engines.LpCompact (pFloorDiv pCeilDiv)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 4000000

/-! ## 1. Arithmetic & `pSqrt2` / `pSqrtPInt` Soundness -/

theorem ms_pS_pos_R : (0 : ℝ) < (pS : ℝ) := by norm_num [pS]
theorem ms_pS_pos_I : (0 : Int) < (pS : Int) := by decide
theorem ms_oxI_pS : (OxI.pS : Int) = (pS : Int) := rfl

theorem ms_pFloorDiv_le (a b : Int) (hb : 0 < b) :
    ((pFloorDiv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold pFloorDiv
  have hmul : b * (a.ediv b) ≤ a := by
    have hrem : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
    have hnn : 0 ≤ a.emod b := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hmulR : (b : ℝ) * (a.ediv b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  linarith

theorem ms_div_le_pCeilDiv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((pCeilDiv a b : Int) : ℝ) := by
  unfold pCeilDiv
  have hmul : a ≤ b * ((a + b - 1).ediv b) := by
    have hrem : b * ((a + b - 1).ediv b) + (a + b - 1).emod b = a + b - 1 :=
      Int.mul_ediv_add_emod (a + b - 1) b
    have hlt : (a + b - 1).emod b < b := Int.emod_lt_of_pos (a + b - 1) hb
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hmulR : (a : ℝ) ≤ (b : ℝ) * (((a + b - 1).ediv b : Int) : ℝ) := by exact_mod_cast hmul
  linarith

theorem ms_pFloor_le (a : Int) :
    ((OxI.pFloor a : Int) : ℝ) ≤ (a : ℝ) / (pS : ℝ) := by
  have heq : OxI.pFloor a = pFloorDiv a (pS : Int) := rfl
  rw [heq]; exact ms_pFloorDiv_le a (pS : Int) ms_pS_pos_I

theorem ms_div_le_pCeil (a : Int) :
    (a : ℝ) / (pS : ℝ) ≤ ((OxI.pCeil a : Int) : ℝ) := by
  have h := ms_pFloor_le (-a)
  have hdef : OxI.pCeil a = -OxI.pFloor (-a) := rfl
  rw [hdef, Int.cast_neg]
  simp only [Int.cast_neg, neg_div] at h
  linarith

theorem ms_pqi_mem_iff {lo hi : Int} {v : ℝ} :
    pqiMem ⟨⟨lo⟩, ⟨hi⟩⟩ v ↔
      (lo : ℝ) / (pS : ℝ) ≤ v ∧ v ≤ (hi : ℝ) / (pS : ℝ) := Iff.rfl

theorem ms_pqi_bounds {I : OxI.PQI} {v : ℝ} (h : pqiMem I v) :
    (I.lo.n : ℝ) / (pS : ℝ) ≤ v ∧ v ≤ (I.hi.n : ℝ) / (pS : ℝ) := h

theorem pSqrt2_mem : pqiMem pSqrt2 (Real.sqrt 2) := by
  unfold pSqrt2
  rw [ms_pqi_mem_iff]
  have hpS : (0 : ℝ) < (pS : ℝ) := ms_pS_pos_R
  constructor
  · rw [div_le_iff₀ hpS, ← Real.sqrt_sq (le_of_lt hpS), ← Real.sqrt_mul (by norm_num)]
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num [pS]
  · rw [le_div_iff₀ hpS, ← Real.sqrt_sq (le_of_lt hpS), ← Real.sqrt_mul (by norm_num)]
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num [pS]

theorem pSqrtPInt_sound {a slo shi : Int} (h : pSqrtPInt a = some (slo, shi)) :
    0 < a ∧ 0 < slo ∧
      (slo : ℝ) / (pS : ℝ) ≤ Real.sqrt ((a : ℝ) / (pS : ℝ)) ∧
      Real.sqrt ((a : ℝ) / (pS : ℝ)) ≤ (shi : ℝ) / (pS : ℝ) := by
  unfold pSqrtPInt at h
  by_cases ha : a ≤ 0
  · simp [ha] at h
  · push Not at ha
    simp only [decide_eq_false (not_le.mpr ha), Bool.false_eq_true, ↓reduceIte] at h
    set n := a * (OxI.pS : Int)
    set s0 := heronLoop n 14 (max 1 (a.ediv 2 + mHalf))
    set sl := if decide (s0 * s0 ≤ n) = true then s0 else s0 - 1
    set sh := if (sl * sl == n) = true then sl else sl + 1
    change (if (decide (0 < sl) && decide (sl * sl ≤ n) && decide (n ≤ sh * sh)) = true
      then some (sl, sh) else none) = some (slo, shi) at h
    split at h
    · rename_i hchk
      injection h with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hpos, hlo⟩, hhi⟩ := hchk
      have hpS : (0 : ℝ) < (pS : ℝ) := ms_pS_pos_R
      have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      have hsloR : (0 : ℝ) < (sl : ℝ) := by exact_mod_cast hpos
      have hshiR : (0 : ℝ) ≤ (sh : ℝ) := by
        have : sl ≤ sh := by dsimp only [sh]; split_ifs <;> omega
        linarith [show (sl : ℝ) ≤ (sh : ℝ) by exact_mod_cast this]
      have hloR : (sl : ℝ) * (sl : ℝ) ≤ (a : ℝ) * (pS : ℝ) := by
        have : ((sl * sl : Int) : ℝ) ≤ ((a * (pS : Int) : Int) : ℝ) := by exact_mod_cast hlo
        simpa [ms_oxI_pS] using this
      have hhiR : (a : ℝ) * (pS : ℝ) ≤ (sh : ℝ) * (sh : ℝ) := by
        have : ((a * (pS : Int) : Int) : ℝ) ≤ ((sh * sh : Int) : ℝ) := by exact_mod_cast hhi
        simpa [ms_oxI_pS] using this
      refine ⟨ha, hpos, ?_, ?_⟩
      · rw [Real.le_sqrt (div_nonneg hsloR.le hpS.le) (div_nonneg haR.le hpS.le)]
        rw [div_pow, sq, sq, div_le_div_iff₀ (mul_pos hpS hpS) hpS]
        nlinarith
      · rw [Real.sqrt_le_left (div_nonneg hshiR hpS.le)]
        rw [div_pow, sq, sq, div_le_div_iff₀ hpS (mul_pos hpS hpS)]
        nlinarith
    · cases h

/-! ## 2. Half-Angle Reduction Soundness (`halfAngleStep`, `halfAngle4`) -/

noncomputable def halfAngleG (u : ℝ) : ℝ := u / (1 + Real.sqrt (1 + u ^ 2))

theorem halfAngleG_pos {u : ℝ} (hu : 0 < u) : 0 < halfAngleG u := by
  unfold halfAngleG
  exact div_pos hu (by positivity)

theorem halfAngleG_lt_one {u : ℝ} (hu : 0 < u) : halfAngleG u < 1 := by
  unfold halfAngleG
  have hden : 0 < 1 + Real.sqrt (1 + u ^ 2) := by positivity
  rw [div_lt_one hden]
  have hlt : u < Real.sqrt (1 + u ^ 2) := by
    rw [Real.lt_sqrt hu.le]; nlinarith
  linarith

theorem halfAngleG_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    halfAngleG a ≤ halfAngleG b := by
  unfold halfAngleG
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hda : 0 < 1 + Real.sqrt (1 + a ^ 2) := by positivity
  have hdb : 0 < 1 + Real.sqrt (1 + b ^ 2) := by positivity
  rw [div_le_div_iff₀ hda hdb]
  have hsq : b * Real.sqrt (1 + a ^ 2) ≥ a * Real.sqrt (1 + b ^ 2) := by
    have h1 : (a * Real.sqrt (1 + b ^ 2)) ^ 2 ≤ (b * Real.sqrt (1 + a ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    have hnn1 : 0 ≤ a * Real.sqrt (1 + b ^ 2) := by positivity
    have hnn2 : 0 ≤ b * Real.sqrt (1 + a ^ 2) := by positivity
    nlinarith [sq_nonneg (b * Real.sqrt (1 + a ^ 2) - a * Real.sqrt (1 + b ^ 2))]
  nlinarith

theorem arctan_eq_two_mul_halfAngleG {u : ℝ} (hu : 0 < u) :
    Real.arctan u = 2 * Real.arctan (halfAngleG u) := by
  set g := halfAngleG u with hg
  have hg0 : 0 < g := halfAngleG_pos hu
  have hg1 : g < 1 := halfAngleG_lt_one hu
  set θ := Real.arctan g with hθ
  have hθ0 : 0 < θ := Real.arctan_pos.mpr hg0
  have hθ4 : θ < Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono hg1
  have h2θ_lo : -(Real.pi / 2) < 2 * θ := by linarith [Real.pi_pos]
  have h2θ_hi : 2 * θ < Real.pi / 2 := by linarith
  have htan : Real.tan (2 * θ) = u := by
    rw [Real.tan_two_mul, Real.tan_arctan]
    have hs : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    have hden : 1 + Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
    have hg_def : g = u / (1 + Real.sqrt (1 + u ^ 2)) := rfl
    have h1mg : 1 - g ^ 2 ≠ 0 := by nlinarith
    have hden2 : (1 + Real.sqrt (1 + u ^ 2)) ^ 2 - u ^ 2 ≠ 0 := by
      have : 0 ≤ Real.sqrt (1 + u ^ 2) := Real.sqrt_nonneg _
      nlinarith [hs]
    rw [hg_def]
    field_simp [hden, hden2]
    nlinarith [hs]
  rw [← htan, Real.arctan_tan h2θ_lo h2θ_hi]

theorem halfAngleStep_sound {ulo uhi tlo thi : Int} {u : ℝ}
    (hstep : halfAngleStep ulo uhi = some (tlo, thi))
    (hlo : (ulo : ℝ) / (pS : ℝ) ≤ u) (hhi : u ≤ (uhi : ℝ) / (pS : ℝ)) :
    0 < tlo ∧ (tlo : ℝ) / (pS : ℝ) ≤ halfAngleG u ∧ halfAngleG u ≤ (thi : ℝ) / (pS : ℝ) := by
  unfold halfAngleStep at hstep
  by_cases hbad : ulo ≤ 0 ∨ uhi < ulo
  · rcases hbad with h1 | h2
    · simp [h1] at hstep
    · simp [h2] at hstep
  · push Not at hbad
    obtain ⟨hulo_pos, hle_u⟩ := hbad
    simp only [decide_eq_false (not_le.mpr hulo_pos), decide_eq_false (not_lt.mpr hle_u),
      Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hsq1 : pSqrtPInt ((OxI.pS : Int) + OxI.pCeil (ulo * ulo)) with
    | none => rw [hsq1] at hstep; cases hstep
    | some p1 =>
      cases hsq2 : pSqrtPInt ((OxI.pS : Int) + OxI.pFloor (uhi * uhi)) with
      | none => rw [hsq1, hsq2] at hstep; cases hstep
      | some p2 =>
        rcases p1 with ⟨r1Lo, r1Hi⟩
        rcases p2 with ⟨r2Lo, r2Hi⟩
        rw [hsq1, hsq2] at hstep
        dsimp only at hstep
        split at hstep
        · rename_i hden
          split at hstep
          · rename_i htchk
            injection hstep with hpair
            rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hden htchk
            have hpS : (0 : ℝ) < (pS : ℝ) := ms_pS_pos_R
            have huloR : (0 : ℝ) < (ulo : ℝ) / (pS : ℝ) := div_pos (by exact_mod_cast hulo_pos) hpS
            have huhiR : (0 : ℝ) < (uhi : ℝ) / (pS : ℝ) :=
              lt_of_lt_of_le huloR (div_le_div_of_nonneg_right (by exact_mod_cast hle_u) hpS.le)
            obtain ⟨_, _, _, hr1_ub⟩ := pSqrtPInt_sound hsq1
            obtain ⟨_, _, hr2_lb, _⟩ := pSqrtPInt_sound hsq2
            -- Lower bound: tlo/pS ≤ g(ulo/pS) ≤ g(u)
            have hceil_u : ((ulo : ℝ) / (pS : ℝ)) ^ 2 ≤ ((OxI.pCeil (ulo * ulo) : Int) : ℝ) / (pS : ℝ) := by
              have hc := ms_div_le_pCeil (ulo * ulo)
              rw [sq, ← mul_div_mul_comm, div_le_div_iff₀ (mul_pos hpS hpS) hpS]
              have hc' : (ulo : ℝ) * (ulo : ℝ) ≤ ((OxI.pCeil (ulo * ulo) : Int) : ℝ) * (pS : ℝ) := by
                have := (div_le_iff₀ hpS).mp hc; simpa using this
              nlinarith
            have hrad1 : Real.sqrt (1 + ((ulo : ℝ) / (pS : ℝ)) ^ 2) ≤ (r1Hi : ℝ) / (pS : ℝ) := by
              refine le_trans (Real.sqrt_le_sqrt ?_) hr1_ub
              rw [Int.cast_add, add_div, ms_oxI_pS, Int.cast_natCast, div_self (ne_of_gt hpS)]
              linarith
            have hdenHiR : (0 : ℝ) < ((pS : Int) + r1Hi : Int) := by exact_mod_cast hden.2
            have hgl : (pFloorDiv (ulo * (pS : Int)) ((pS : Int) + r1Hi) : ℝ) / (pS : ℝ) ≤
                halfAngleG ((ulo : ℝ) / (pS : ℝ)) := by
              have hfl := ms_pFloorDiv_le (ulo * (pS : Int)) ((pS : Int) + r1Hi) hden.2
              have h1 : (pFloorDiv (ulo * (pS : Int)) ((pS : Int) + r1Hi) : ℝ) / (pS : ℝ) ≤
                  ((ulo : ℝ) / (pS : ℝ)) / (1 + (r1Hi : ℝ) / (pS : ℝ)) := by
                have hfl' := div_le_div_of_nonneg_right hfl hpS.le
                refine le_trans hfl' (le_of_eq ?_)
                push_cast [ms_oxI_pS]
                field_simp [ne_of_gt hpS]
              refine le_trans h1 ?_
              unfold halfAngleG
              exact div_le_div_of_nonneg_left huloR.le (by positivity) (by linarith)
            -- Upper bound: g(u) ≤ g(uhi/pS) ≤ thi/pS
            have hfloor_u : ((OxI.pFloor (uhi * uhi) : Int) : ℝ) / (pS : ℝ) ≤ ((uhi : ℝ) / (pS : ℝ)) ^ 2 := by
              have hf := ms_pFloor_le (uhi * uhi)
              rw [sq, ← mul_div_mul_comm, div_le_div_iff₀ hpS (mul_pos hpS hpS)]
              have hf' : ((OxI.pFloor (uhi * uhi) : Int) : ℝ) * (pS : ℝ) ≤ (uhi : ℝ) * (uhi : ℝ) := by
                have := (le_div_iff₀ hpS).mp hf; simpa using this
              nlinarith
            have hrad2 : (r2Lo : ℝ) / (pS : ℝ) ≤ Real.sqrt (1 + ((uhi : ℝ) / (pS : ℝ)) ^ 2) := by
              refine le_trans hr2_lb (Real.sqrt_le_sqrt ?_)
              rw [Int.cast_add, add_div, ms_oxI_pS, Int.cast_natCast, div_self (ne_of_gt hpS)]
              linarith
            have hgu : halfAngleG ((uhi : ℝ) / (pS : ℝ)) ≤
                (pCeilDiv (uhi * (pS : Int)) ((pS : Int) + r2Lo) : ℝ) / (pS : ℝ) := by
              have hcl := ms_div_le_pCeilDiv (uhi * (pS : Int)) ((pS : Int) + r2Lo) hden.1
              have h2 : halfAngleG ((uhi : ℝ) / (pS : ℝ)) ≤
                  ((uhi : ℝ) / (pS : ℝ)) / (1 + (r2Lo : ℝ) / (pS : ℝ)) := by
                unfold halfAngleG
                have hden2_pos : (0 : ℝ) < 1 + (r2Lo : ℝ) / (pS : ℝ) := by
                  have : (0 : ℝ) < ((pS : Int) + r2Lo : Int) := by exact_mod_cast hden.1
                  rw [Int.cast_add, Int.cast_natCast] at this
                  have := div_pos this hpS
                  rwa [add_div, div_self (ne_of_gt hpS)] at this
                exact div_le_div_of_nonneg_left huhiR.le hden2_pos (by linarith)
              refine le_trans h2 ?_
              have hcl' := div_le_div_of_nonneg_right hcl hpS.le
              refine le_trans (le_of_eq ?_) hcl'
              push_cast [ms_oxI_pS]
              field_simp [ne_of_gt hpS]
            exact ⟨htchk.1, le_trans hgl (halfAngleG_mono huloR hlo),
              le_trans (halfAngleG_mono (lt_of_lt_of_le huloR hlo) hhi) hgu⟩
          · cases hstep
        · cases hstep

theorem halfAngle4_sound {slo shi ulo uhi : Int} {s : ℝ}
    (h4 : halfAngle4 slo shi = some (ulo, uhi))
    (hs_lo : (slo : ℝ) / (pS : ℝ) ≤ s) (hs_hi : s ≤ (shi : ℝ) / (pS : ℝ))
    (hs_pos : 0 < s) :
    0 < ulo ∧
      (16 : ℝ) * Real.arctan ((ulo : ℝ) / (pS : ℝ)) ≤ Real.arctan s ∧
      Real.arctan s ≤ (16 : ℝ) * Real.arctan ((uhi : ℝ) / (pS : ℝ)) := by
  unfold halfAngle4 at h4
  cases h1 : halfAngleStep slo shi with
  | none => simp [h1] at h4
  | some p1 =>
    rcases p1 with ⟨u1l, u1h⟩; simp only [h1, Bind.bind, Option.bind] at h4
    cases h2 : halfAngleStep u1l u1h with
    | none => simp [h2] at h4
    | some p2 =>
      rcases p2 with ⟨u2l, u2h⟩; simp only [h2, Bind.bind, Option.bind] at h4
      cases h3 : halfAngleStep u2l u2h with
      | none => simp [h3] at h4
      | some p3 =>
        rcases p3 with ⟨u3l, u3h⟩; simp only [h3, Bind.bind, Option.bind] at h4
        obtain ⟨_, h1l, h1h⟩ := halfAngleStep_sound h1 hs_lo hs_hi
        obtain ⟨_, h2l, h2h⟩ := halfAngleStep_sound h2 h1l h1h
        obtain ⟨_, h3l, h3h⟩ := halfAngleStep_sound h3 h2l h2h
        obtain ⟨h4pos, h4l, h4h⟩ := halfAngleStep_sound h4 h3l h3h
        have hg1 := halfAngleG_pos hs_pos
        have hg2 := halfAngleG_pos hg1
        have hg3 := halfAngleG_pos hg2
        have hat : Real.arctan s = 16 * Real.arctan (halfAngleG (halfAngleG (halfAngleG (halfAngleG s)))) := by
          rw [arctan_eq_two_mul_halfAngleG hs_pos,
              arctan_eq_two_mul_halfAngleG hg1,
              arctan_eq_two_mul_halfAngleG hg2,
              arctan_eq_two_mul_halfAngleG hg3]
          ring
        rw [hat]
        exact ⟨h4pos,
          mul_le_mul_of_nonneg_left (Real.arctan_mono h4l) (by norm_num),
          mul_le_mul_of_nonneg_left (Real.arctan_mono h4h) (by norm_num)⟩

/-! ## 3. Exact Finite Power-Series Remainder Bounds for `matan`, `matanD`, `matanDD` -/

theorem mvt_bounds_zero {f : ℝ → ℝ} {lo hi u : ℝ} (hu : 0 ≤ u)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (deriv f t) t)
    (hf0 : f 0 = 0)
    (hderiv_lo : ∀ t ∈ Set.Icc (0 : ℝ) u, lo ≤ deriv f t)
    (hderiv_hi : ∀ t ∈ Set.Icc (0 : ℝ) u, deriv f t ≤ hi) :
    lo * u ≤ f u ∧ f u ≤ hi * u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [hf0]
  · have hcont : ContinuousOn f (Set.Icc 0 u) :=
      fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
    have hdiff_oo : DifferentiableOn ℝ f (Set.Ioo 0 u) :=
      fun t ht => (hdiff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hpos hcont hdiff_oo
    have hc_cc : c ∈ Set.Icc 0 u := Set.Ioo_subset_Icc_self hc
    rw [hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hpos)] at hslope
    have hlo := hderiv_lo c hc_cc
    have hhi := hderiv_hi c hc_cc
    constructor <;> nlinarith

theorem mvt_nonneg_of_deriv_nonneg {f : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) u, ∃ d, HasDerivAt f d t ∧ 0 ≤ d)
    (hf0 : f 0 = 0) : 0 ≤ f u := by
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (deriv f t) t := by
    intro t ht; obtain ⟨d, hd, _⟩ := hdiff t ht; rwa [hd.deriv]
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) u, (0 : ℝ) ≤ deriv f t := by
    intro t ht; obtain ⟨d, hd, hnn⟩ := hdiff t ht; rwa [hd.deriv]
  have h3 : ∀ t ∈ Set.Icc (0 : ℝ) u, deriv f t ≤ deriv f t := fun _ _ => le_refl _
  rcases eq_or_lt_of_le hu with rfl | hpos
  · linarith
  · have hcont : ContinuousOn f (Set.Icc 0 u) :=
      fun t ht => (h1 t ht).continuousAt.continuousWithinAt
    have hdiff_oo : DifferentiableOn ℝ f (Set.Ioo 0 u) :=
      fun t ht => (h1 t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hpos hcont hdiff_oo
    have hnn := h2 c (Set.Ioo_subset_Icc_self hc)
    rw [hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hpos)] at hslope
    nlinarith

-- Algebraic finite geometric sum identities (proved by simple induction on N)
theorem sum_geom_alt (N : ℕ) (t : ℝ) (ht : 1 + t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), (-t) ^ k) = (1 - (-t) ^ (N + 1)) / (1 + t) := by
  induction N with
  | zero => simp; field_simp [ht]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp [ht]
    ring

theorem sum_geom_pos (N : ℕ) (t : ℝ) (ht : 1 - t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), t ^ k) = (1 - t ^ (N + 1)) / (1 - t) := by
  induction N with
  | zero => simp; field_simp [ht]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp [ht]
    ring

theorem sum_dgeom_alt (N : ℕ) (t : ℝ) (ht : 1 + t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (-t) ^ k) =
      (1 - (-t) ^ (N + 1) * (((N : ℝ) + 2) + ((N : ℝ) + 1) * t)) / (1 + t) ^ 2 := by
  induction N with
  | zero => simp; field_simp [ht]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp [ht]
    ring

theorem sum_dgeom_pos (N : ℕ) (t : ℝ) (ht : 1 - t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * t ^ k) =
      (1 - t ^ (N + 1) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t)) / (1 - t) ^ 2 := by
  induction N with
  | zero => simp; field_simp [ht]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp [ht]
    ring

theorem sum_ddgeom_alt (N : ℕ) (t : ℝ) (ht : 1 + t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * (-t) ^ k) =
      (2 - (-t) ^ (N + 1) *
        (((N : ℝ) + 3) * ((N : ℝ) + 2) + 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t +
          ((N : ℝ) + 2) * ((N : ℝ) + 1) * t ^ 2)) / (1 + t) ^ 3 := by
  induction N with
  | zero => simp; field_simp [ht]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp [ht]
    ring

theorem sum_ddgeom_pos (N : ℕ) (t : ℝ) (ht : 1 - t ≠ 0) :
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * t ^ k) =
      (2 - t ^ (N + 1) *
        (((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t +
          ((N : ℝ) + 2) * ((N : ℝ) + 1) * t ^ 2)) / (1 - t) ^ 3 := by
  induction N with
  | zero => simp; field_simp [ht]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp [ht]
    ring

-- Positive branch (0 < x, even N): exact alternating remainder bounds for matan, matanD, matanDD
theorem matan_pos_series_bounds {N : ℕ} (hN : Even N) {x : ℝ} (hx : 0 < x) :
    let S0 := ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * x ^ k / (2 * k + 1 : ℝ)
    let S1 := ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * x ^ k / (2 * k + 3 : ℝ)
    let S2 := ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * x ^ k / (2 * k + 5 : ℝ)
    (S0 - x ^ (N + 1) / (2 * (N + 1 : ℕ) + 1 : ℝ) ≤ matan x ∧ matan x ≤ S0) ∧
    (S1 ≤ matanD x ∧ matanD x ≤ S1 + ((N + 1 : ℕ) + 1 : ℝ) * x ^ (N + 1) / (2 * (N + 1 : ℕ) + 3 : ℝ)) ∧
    (S2 - ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * x ^ (N + 1) / (2 * (N + 1 : ℕ) + 5 : ℝ) ≤ matanDD x ∧ matanDD x ≤ S2) := by
  obtain ⟨m, rfl⟩ := hN
  set N := m + m
  have hodd : (-1 : ℝ) ^ (N + 1) = -1 := by
    rw [show N + 1 = 2 * m + 1 by omega, pow_add, pow_mul]; norm_num
  set u := Real.sqrt x
  have hu : 0 < u := Real.sqrt_pos.mpr hx
  have hu2 : u ^ 2 = x := Real.sq_sqrt hx.le
  have hmat : matan x = Real.arctan u / u := by
    unfold matan; rw [if_neg (ne_of_gt hx), if_pos hx]
  have hpow_u : ∀ k : ℕ, u ^ (2 * k) = x ^ k := fun k => by rw [pow_mul, hu2]
  -- 1. matan(x)
  have h0 : (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * x ^ k / (2 * k + 1 : ℝ)) -
      x ^ (N + 1) / (2 * (N + 1 : ℕ) + 1 : ℝ) ≤ matan x ∧
      matan x ≤ ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * x ^ k / (2 * k + 1 : ℝ) := by
    let P0 : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1 : ℝ)
    have hP0_d : ∀ t : ℝ, HasDerivAt P0 (∑ k ∈ Finset.range (N + 1), (-(t ^ 2)) ^ k) t := by
      intro t
      have hterm : ∀ k ∈ Finset.range (N + 1),
          HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ k * s ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ((-(t ^ 2)) ^ k) t := by
        intro k _
        have h1 := ((hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)).div_const (2 * (k : ℝ) + 1)
        refine h1.congr_deriv ?_
        have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]
        rw [show (-(t ^ 2)) ^ k = (-1 : ℝ) ^ k * t ^ (2 * k) by rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]]
        push_cast; field_simp [hne]
      simpa [P0] using HasDerivAt.fun_sum hterm
    have hsub_nn : 0 ≤ P0 u - Real.arctan u := by
      refine mvt_nonneg_of_deriv_nonneg (f := fun t => P0 t - Real.arctan t) hu.le (fun t ht => ?_) (by simp [P0])
      refine ⟨(∑ k ∈ Finset.range (N + 1), (-(t ^ 2)) ^ k) - 1 / (1 + t ^ 2),
        (hP0_d t).sub (Real.hasDerivAt_arctan t), ?_⟩
      rw [sum_geom_alt N (t ^ 2) (by positivity)]
      rw [neg_eq_neg_one_mul, mul_pow, hodd]
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have h1 : (1 - -1 * (t ^ 2) ^ (N + 1)) / (1 + t ^ 2) - 1 / (1 + t ^ 2) = (t ^ 2) ^ (N + 1) / (1 + t ^ 2) := by
        field_simp [ne_of_gt hpos]; ring
      rw [h1]; positivity
    have hlo_nn : 0 ≤ Real.arctan u - P0 u + u ^ (2 * (N + 1) + 1) / (2 * (N + 1 : ℕ) + 1 : ℝ) := by
      refine mvt_nonneg_of_deriv_nonneg
        (f := fun t => Real.arctan t - P0 t + t ^ (2 * (N + 1) + 1) / (2 * (N + 1 : ℕ) + 1 : ℝ))
        hu.le (fun t ht => ?_) (by simp [P0])
      have htail : HasDerivAt (fun s : ℝ => s ^ (2 * (N + 1) + 1) / (2 * (N + 1 : ℕ) + 1 : ℝ)) (t ^ (2 * (N + 1))) t := by
        have h1 := (hasDerivAt_pow (2 * (N + 1) + 1) t).div_const (2 * (N + 1 : ℕ) + 1 : ℝ)
        refine h1.congr_deriv ?_
        have hne : (2 * (N + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]; push_cast; field_simp [hne]
      refine ⟨1 / (1 + t ^ 2) - (∑ k ∈ Finset.range (N + 1), (-(t ^ 2)) ^ k) + t ^ (2 * (N + 1)),
        ((Real.hasDerivAt_arctan t).sub (hP0_d t)).add htail, ?_⟩
      rw [sum_geom_alt N (t ^ 2) (by positivity)]
      rw [neg_eq_neg_one_mul, mul_pow, hodd]
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have h1 : 1 / (1 + t ^ 2) - (1 - -1 * (t ^ 2) ^ (N + 1)) / (1 + t ^ 2) + t ^ (2 * (N + 1)) =
          t ^ 2 * (t ^ 2) ^ (N + 1) / (1 + t ^ 2) := by
        rw [show t ^ (2 * (N + 1)) = (t ^ 2) ^ (N + 1) by rw [pow_mul]]
        field_simp [ne_of_gt hpos]; ring
      rw [h1]; positivity
    have hP0_eq : P0 u = u * ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * x ^ k / (2 * k + 1 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, hpow_u]; ring
    have hu_tail : u ^ (2 * (N + 1) + 1) / (2 * (N + 1 : ℕ) + 1 : ℝ) =
        u * (x ^ (N + 1) / (2 * (N + 1 : ℕ) + 1 : ℝ)) := by rw [pow_succ, hpow_u]; ring
    rw [hmat, le_div_iff₀ hu, div_le_iff₀ hu]
    rw [hP0_eq] at hsub_nn hlo_nn
    rw [hu_tail] at hlo_nn
    constructor <;> linarith
  -- 2. matanD(x)
  have h1 : (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * x ^ k / (2 * k + 3 : ℝ)) ≤ matanD x ∧
      matanD x ≤ (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * x ^ k / (2 * k + 3 : ℝ)) +
        ((N + 1 : ℕ) + 1 : ℝ) * x ^ (N + 1) / (2 * (N + 1 : ℕ) + 3 : ℝ) := by
    let H1 : ℝ → ℝ := fun t => t / (1 + t ^ 2) - Real.arctan t
    have hH1_d : ∀ t : ℝ, HasDerivAt H1 (-2 * t ^ 2 / (1 + t ^ 2) ^ 2) t := by
      intro t
      have hden : 1 + t ^ 2 ≠ 0 := by positivity
      have hq := (hasDerivAt_id t).div ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)) hden
      refine (hq.sub (Real.hasDerivAt_arctan t)).congr_deriv ?_
      simp only [Pi.add_apply, id_eq]; field_simp [hden]; ring
    let P1 : ℝ → ℝ := fun t =>
      2 * ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * t ^ (2 * k + 3) / (2 * k + 3 : ℝ)
    have hP1_d : ∀ t : ℝ, HasDerivAt P1 (-2 * t ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (-(t ^ 2)) ^ k) t := by
      intro t
      have hterm : ∀ k ∈ Finset.range (N + 1),
          HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * s ^ (2 * k + 3) / (2 * k + 3 : ℝ))
            (-t ^ 2 * (((k : ℝ) + 1) * (-(t ^ 2)) ^ k)) t := by
        intro k _
        have h := ((hasDerivAt_pow (2 * k + 3) t).const_mul ((-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1))).div_const (2 * (k : ℝ) + 3)
        refine h.congr_deriv ?_
        have hne : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
        rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, pow_add,
            show (-(t ^ 2)) ^ k = (-1 : ℝ) ^ k * t ^ (2 * k) by rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul],
            pow_succ]
        push_cast; field_simp [hne]; ring
      have hs := (HasDerivAt.fun_sum hterm).const_mul 2
      refine hs.congr_deriv ?_
      rw [← Finset.mul_sum]; ring
    have hge : 0 ≤ H1 u - P1 u := by
      refine mvt_nonneg_of_deriv_nonneg (f := fun t => H1 t - P1 t) hu.le (fun t _ => ?_) (by simp [H1, P1])
      refine ⟨-2 * t ^ 2 / (1 + t ^ 2) ^ 2 - (-2 * t ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (-(t ^ 2)) ^ k),
        (hH1_d t).sub (hP1_d t), ?_⟩
      rw [sum_dgeom_alt N (t ^ 2) (by positivity),
          show (-(t ^ 2)) ^ (N + 1) = -1 * (t ^ 2) ^ (N + 1) by rw [neg_eq_neg_one_mul, mul_pow, hodd]]
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have heq : -2 * t ^ 2 / (1 + t ^ 2) ^ 2 -
          -2 * t ^ 2 * ((1 - -1 * (t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) + ((N : ℝ) + 1) * t ^ 2)) / (1 + t ^ 2) ^ 2) =
          2 * t ^ 2 * (t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) + ((N : ℝ) + 1) * t ^ 2) / (1 + t ^ 2) ^ 2 := by
        field_simp [ne_of_gt hpos]; ring
      rw [heq]; positivity
    have hle : 0 ≤ P1 u - H1 u + 2 * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 3) / (2 * (N + 1 : ℕ) + 3 : ℝ) := by
      refine mvt_nonneg_of_deriv_nonneg
        (f := fun t => P1 t - H1 t + 2 * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 3) / (2 * (N + 1 : ℕ) + 3 : ℝ))
        hu.le (fun t _ => ?_) (by simp [H1, P1])
      have htail : HasDerivAt (fun s : ℝ => 2 * ((N + 1 : ℕ) + 1 : ℝ) * s ^ (2 * (N + 1) + 3) / (2 * (N + 1 : ℕ) + 3 : ℝ))
          (2 * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 2)) t := by
        have h := ((hasDerivAt_pow (2 * (N + 1) + 3) t).const_mul (2 * ((N + 1 : ℕ) + 1 : ℝ))).div_const (2 * (N + 1 : ℕ) + 3 : ℝ)
        refine h.congr_deriv ?_
        have hne : (2 * (N + 1 : ℕ) + 3 : ℝ) ≠ 0 := by positivity
        rw [show 2 * (N + 1) + 3 - 1 = 2 * (N + 1) + 2 by omega]; push_cast; field_simp [hne]
      refine ⟨(-2 * t ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (-(t ^ 2)) ^ k) - (-2 * t ^ 2 / (1 + t ^ 2) ^ 2) +
          2 * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 2),
        ((hP1_d t).sub (hH1_d t)).add htail, ?_⟩
      rw [sum_dgeom_alt N (t ^ 2) (by positivity),
          show (-(t ^ 2)) ^ (N + 1) = -1 * (t ^ 2) ^ (N + 1) by rw [neg_eq_neg_one_mul, mul_pow, hodd]]
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have htp : (t ^ 2) ^ (N + 1) * t ^ 2 = t ^ (2 * (N + 1) + 2) := by
        rw [← pow_mul, ← pow_add]
      have heq : -2 * t ^ 2 * ((1 - -1 * (t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) + ((N : ℝ) + 1) * t ^ 2)) / (1 + t ^ 2) ^ 2) -
          -2 * t ^ 2 / (1 + t ^ 2) ^ 2 + 2 * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 2) =
          2 * ((t ^ 2) ^ (N + 1) * t ^ 2) * ((((N : ℝ) + 3) * t ^ 2 + ((N : ℝ) + 2) * t ^ 4)) / (1 + t ^ 2) ^ 2 := by
        rw [← htp]; push_cast; field_simp [ne_of_gt hpos]; ring
      rw [heq]; positivity
    have hH1_eq : H1 u = 2 * u ^ 3 * matanD x := by
      rw [matanD_of_ne (ne_of_gt hx), hmat]
      have hne : u ≠ 0 := ne_of_gt hu
      have h1x : 1 + u ^ 2 ≠ 0 := by positivity
      dsimp only [H1]; rw [← hu2]; field_simp [hne, h1x]
    have hP1_eq : P1 u = 2 * u ^ 3 * ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * x ^ k / (2 * k + 3 : ℝ) := by
      dsimp only [P1]; rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show u ^ (2 * k + 3) = u ^ (2 * k) * u ^ 3 by rw [pow_add], hpow_u]; ring
    have hu3 : 2 * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 3) / (2 * (N + 1 : ℕ) + 3 : ℝ) =
        2 * u ^ 3 * (((N + 1 : ℕ) + 1 : ℝ) * x ^ (N + 1) / (2 * (N + 1 : ℕ) + 3 : ℝ)) := by
      rw [pow_add, hpow_u]; ring
    have h2u3 : 0 < 2 * u ^ 3 := by positivity
    rw [hH1_eq, hP1_eq] at hge hle
    rw [hu3] at hle
    constructor <;> nlinarith
  -- 3. matanDD(x)
  have h2 : (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * x ^ k / (2 * k + 5 : ℝ)) -
      ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * x ^ (N + 1) / (2 * (N + 1 : ℕ) + 5 : ℝ) ≤ matanDD x ∧
      matanDD x ≤ ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * x ^ k / (2 * k + 5 : ℝ) := by
    let H2 : ℝ → ℝ := fun t => 3 * Real.arctan t - t * (3 + 5 * t ^ 2) / (1 + t ^ 2) ^ 2
    have hH2_d : ∀ t : ℝ, HasDerivAt H2 (8 * t ^ 4 / (1 + t ^ 2) ^ 3) t := by
      intro t
      have hden : 1 + t ^ 2 ≠ 0 := by positivity
      have hden2 : (1 + t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
      have hnum : HasDerivAt (fun s : ℝ => s * (3 + 5 * s ^ 2)) (3 + 15 * t ^ 2) t := by
        have h := (hasDerivAt_id t).mul ((hasDerivAt_const t (3 : ℝ)).add ((hasDerivAt_pow 2 t).const_mul 5))
        refine h.congr_deriv ?_; simp only [Pi.add_apply, id_eq]; ring
      have hd2 : HasDerivAt (fun s : ℝ => (1 + s ^ 2) ^ 2) (4 * t * (1 + t ^ 2)) t := by
        have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)).pow 2
        refine h.congr_deriv ?_; simp only [Pi.add_apply]; ring
      have hq := hnum.div hd2 hden2
      refine (((Real.hasDerivAt_arctan t).const_mul 3).sub hq).congr_deriv ?_
      field_simp [hden]; ring
    let P2 : ℝ → ℝ := fun t =>
      4 * ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * t ^ (2 * k + 5) / (2 * k + 5 : ℝ)
    have hP2_d : ∀ t : ℝ, HasDerivAt P2 (4 * t ^ 4 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * (-(t ^ 2)) ^ k) t := by
      intro t
      have hterm : ∀ k ∈ Finset.range (N + 1),
          HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * s ^ (2 * k + 5) / (2 * k + 5 : ℝ))
            (t ^ 4 * (((k : ℝ) + 2) * ((k : ℝ) + 1) * (-(t ^ 2)) ^ k)) t := by
        intro k _
        have h := ((hasDerivAt_pow (2 * k + 5) t).const_mul ((-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1))).div_const (2 * (k : ℝ) + 5)
        refine h.congr_deriv ?_
        have hne : (2 * (k : ℝ) + 5) ≠ 0 := by positivity
        rw [show 2 * k + 5 - 1 = 2 * k + 4 by omega, pow_add,
            show (-(t ^ 2)) ^ k = (-1 : ℝ) ^ k * t ^ (2 * k) by rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]]
        push_cast; field_simp [hne]
      have hs := (HasDerivAt.fun_sum hterm).const_mul 4
      refine hs.congr_deriv ?_
      rw [← Finset.mul_sum]; ring
    have hle : 0 ≤ P2 u - H2 u := by
      refine mvt_nonneg_of_deriv_nonneg (f := fun t => P2 t - H2 t) hu.le (fun t _ => ?_) (by simp [H2, P2])
      refine ⟨4 * t ^ 4 * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * (-(t ^ 2)) ^ k) - 8 * t ^ 4 / (1 + t ^ 2) ^ 3,
        (hP2_d t).sub (hH2_d t), ?_⟩
      rw [sum_ddgeom_alt N (t ^ 2) (by positivity),
          show (-(t ^ 2)) ^ (N + 1) = -1 * (t ^ 2) ^ (N + 1) by rw [neg_eq_neg_one_mul, mul_pow, hodd]]
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have heq : 4 * t ^ 4 * ((2 - -1 * (t ^ 2) ^ (N + 1) *
          (((N : ℝ) + 3) * ((N : ℝ) + 2) + 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 +
            ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2)) / (1 + t ^ 2) ^ 3) - 8 * t ^ 4 / (1 + t ^ 2) ^ 3 =
          4 * t ^ 4 * (t ^ 2) ^ (N + 1) *
            (((N : ℝ) + 3) * ((N : ℝ) + 2) + 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 +
              ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2) / (1 + t ^ 2) ^ 3 := by
        field_simp [ne_of_gt hpos]; ring
      rw [heq]; positivity
    have hge : 0 ≤ H2 u - P2 u + 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) *
        u ^ (2 * (N + 1) + 5) / (2 * (N + 1 : ℕ) + 5 : ℝ) := by
      refine mvt_nonneg_of_deriv_nonneg
        (f := fun t => H2 t - P2 t + 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) *
          t ^ (2 * (N + 1) + 5) / (2 * (N + 1 : ℕ) + 5 : ℝ))
        hu.le (fun t _ => ?_) (by simp [H2, P2])
      have htail : HasDerivAt
          (fun s : ℝ => 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) *
            s ^ (2 * (N + 1) + 5) / (2 * (N + 1 : ℕ) + 5 : ℝ))
          (4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 4)) t := by
        have h := ((hasDerivAt_pow (2 * (N + 1) + 5) t).const_mul
          (4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ))).div_const (2 * (N + 1 : ℕ) + 5 : ℝ)
        refine h.congr_deriv ?_
        have hne : (2 * (N + 1 : ℕ) + 5 : ℝ) ≠ 0 := by positivity
        rw [show 2 * (N + 1) + 5 - 1 = 2 * (N + 1) + 4 by omega]; push_cast; field_simp [hne]
      refine ⟨8 * t ^ 4 / (1 + t ^ 2) ^ 3 - 4 * t ^ 4 * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * (-(t ^ 2)) ^ k) +
          4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 4),
        ((hH2_d t).sub (hP2_d t)).add htail, ?_⟩
      rw [sum_ddgeom_alt N (t ^ 2) (by positivity),
          show (-(t ^ 2)) ^ (N + 1) = -1 * (t ^ 2) ^ (N + 1) by rw [neg_eq_neg_one_mul, mul_pow, hodd]]
      have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have htp : (t ^ 2) ^ (N + 1) * t ^ 4 = t ^ (2 * (N + 1) + 4) := by
        rw [← pow_mul, ← pow_add]
      have heq : 8 * t ^ 4 / (1 + t ^ 2) ^ 3 - 4 * t ^ 4 * ((2 - -1 * (t ^ 2) ^ (N + 1) *
          (((N : ℝ) + 3) * ((N : ℝ) + 2) + 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 +
            ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2)) / (1 + t ^ 2) ^ 3) +
          4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 4) =
          4 * ((t ^ 2) ^ (N + 1) * t ^ 4) *
            ((((N : ℝ) + 3) * ((N : ℝ) + 4) * t ^ 2) +
             (2 * ((N : ℝ) + 3) * ((N : ℝ) + 2) + ((N : ℝ) + 3) * ((N : ℝ) + 2)) * t ^ 4 -
             ((N : ℝ) + 2) * ((N : ℝ) + 1) * t ^ 4 +
             ((N : ℝ) + 3) * ((N : ℝ) + 2) * t ^ 6) / (1 + t ^ 2) ^ 3 := by
        rw [← htp]; push_cast; field_simp [ne_of_gt hpos]; ring
      rw [heq]
      have hmid : (0 : ℝ) ≤ (2 * ((N : ℝ) + 3) * ((N : ℝ) + 2) + ((N : ℝ) + 3) * ((N : ℝ) + 2)) * t ^ 4 -
          ((N : ℝ) + 2) * ((N : ℝ) + 1) * t ^ 4 := by
        have hfac : (2 * ((N : ℝ) + 3) * ((N : ℝ) + 2) + ((N : ℝ) + 3) * ((N : ℝ) + 2)) * t ^ 4 -
            ((N : ℝ) + 2) * ((N : ℝ) + 1) * t ^ 4 = ((N : ℝ) + 2) * (2 * (N : ℝ) + 8) * t ^ 4 := by ring
        rw [hfac]; positivity
      have hnum' : (0 : ℝ) ≤ (((N : ℝ) + 3) * ((N : ℝ) + 4) * t ^ 2) +
          (2 * ((N : ℝ) + 3) * ((N : ℝ) + 2) + ((N : ℝ) + 3) * ((N : ℝ) + 2)) * t ^ 4 -
          ((N : ℝ) + 2) * ((N : ℝ) + 1) * t ^ 4 +
          ((N : ℝ) + 3) * ((N : ℝ) + 2) * t ^ 6 := by
        have ht2 : (0 : ℝ) ≤ (((N : ℝ) + 3) * ((N : ℝ) + 4) * t ^ 2) := by positivity
        have ht6 : (0 : ℝ) ≤ ((N : ℝ) + 3) * ((N : ℝ) + 2) * t ^ 6 := by positivity
        linarith
      exact div_nonneg (mul_nonneg (by positivity) hnum') (by positivity)
    have hH2_eq : H2 u = 4 * u ^ 5 * matanDD x := by
      rw [matanDD_of_ne (ne_of_gt hx), hmat]
      have hne : u ≠ 0 := ne_of_gt hu
      have h1x : 1 + u ^ 2 ≠ 0 := by positivity
      dsimp only [H2]; rw [← hu2]; field_simp [hne, h1x]; ring
    have hP2_eq : P2 u = 4 * u ^ 5 * ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * x ^ k / (2 * k + 5 : ℝ) := by
      dsimp only [P2]; rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add, hpow_u]; ring
    have hu5 : 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 5) / (2 * (N + 1 : ℕ) + 5 : ℝ) =
        4 * u ^ 5 * (((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * x ^ (N + 1) / (2 * (N + 1 : ℕ) + 5 : ℝ)) := by
      rw [pow_add, hpow_u]; ring
    have h4u5 : 0 < 4 * u ^ 5 := by positivity
    rw [hH2_eq, hP2_eq] at hge hle
    rw [hu5] at hge
    constructor <;> nlinarith
  exact ⟨h0, h1, h2⟩

-- Negative branch (-1 < -r < 0): exact positive-term remainder bounds for matan, matanD, matanDD
theorem matan_neg_series_bounds (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let S0 := ∑ k ∈ Finset.range (N + 1), r ^ k / (2 * k + 1 : ℝ)
    let S1 := ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * r ^ k / (2 * k + 3 : ℝ)
    let S2 := ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * r ^ k / (2 * k + 5 : ℝ)
    (S0 ≤ matan (-r) ∧ matan (-r) ≤ S0 + r ^ (N + 1) / ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ))) ∧
    (-S1 - ((N + 1 : ℕ) + 1 : ℝ) * r ^ (N + 1) / ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ)) ≤ matanD (-r) ∧ matanD (-r) ≤ -S1) ∧
    (S2 ≤ matanDD (-r) ∧ matanDD (-r) ≤ S2 + ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * r ^ (N + 1) / ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ))) := by
  set u := Real.sqrt r
  have hu0 : 0 < u := Real.sqrt_pos.mpr hr0
  have hu2 : u ^ 2 = r := Real.sq_sqrt hr0.le
  have hu1 : u < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h1mr : 0 < 1 - r := by linarith
  have hpow_u : ∀ k : ℕ, u ^ (2 * k) = r ^ k := fun k => by rw [pow_mul, hu2]
  have hmat : matan (-r) = Real.artanh u / u := by
    have h := lkB_matan_neg_eq hu0 hu1
    rwa [hu2] at h
  have ht_lt1 : ∀ t ∈ Set.Icc (0 : ℝ) u, t < 1 := fun t ht => lt_of_le_of_lt ht.2 hu1
  have ht_gt_m1 : ∀ t ∈ Set.Icc (0 : ℝ) u, -1 < t := fun t ht => by linarith [ht.1]
  have h1mt2_ge : ∀ t ∈ Set.Icc (0 : ℝ) u, 1 - r ≤ 1 - t ^ 2 := fun t ht => by
    have : t ^ 2 ≤ r := by rw [← hu2]; nlinarith [ht.1, ht.2]
    linarith
  -- 1. matan(-r)
  have h0 : (∑ k ∈ Finset.range (N + 1), r ^ k / (2 * k + 1 : ℝ)) ≤ matan (-r) ∧
      matan (-r) ≤ (∑ k ∈ Finset.range (N + 1), r ^ k / (2 * k + 1 : ℝ)) +
        r ^ (N + 1) / ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ)) := by
    let P0 : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (N + 1), t ^ (2 * k + 1) / (2 * k + 1 : ℝ)
    have hP0_d : ∀ t : ℝ, HasDerivAt P0 (∑ k ∈ Finset.range (N + 1), (t ^ 2) ^ k) t := by
      intro t
      have hterm : ∀ k ∈ Finset.range (N + 1),
          HasDerivAt (fun s : ℝ => s ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ((t ^ 2) ^ k) t := by
        intro k _
        have h := (hasDerivAt_pow (2 * k + 1) t).div_const (2 * (k : ℝ) + 1)
        refine h.congr_deriv ?_
        have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]; rw [← pow_mul]; push_cast; field_simp [hne]
      simpa [P0] using HasDerivAt.fun_sum hterm
    have hge : 0 ≤ Real.artanh u - P0 u := by
      refine mvt_nonneg_of_deriv_nonneg (f := fun t => Real.artanh t - P0 t) hu0.le (fun t ht => ?_) (by simp [P0])
      have hden : 1 - t ^ 2 > 0 := lt_of_lt_of_le h1mr (h1mt2_ge t ht)
      refine ⟨1 / (1 - t ^ 2) - ∑ k ∈ Finset.range (N + 1), (t ^ 2) ^ k,
        (lkB_hasDerivAt_artanh (ht_lt1 t ht) (ht_gt_m1 t ht)).sub (hP0_d t), ?_⟩
      rw [sum_geom_pos N (t ^ 2) (ne_of_gt hden)]
      have heq : 1 / (1 - t ^ 2) - (1 - (t ^ 2) ^ (N + 1)) / (1 - t ^ 2) = (t ^ 2) ^ (N + 1) / (1 - t ^ 2) := by
        field_simp [ne_of_gt hden]; ring
      rw [heq]; positivity
    have hle : 0 ≤ P0 u - Real.artanh u + u ^ (2 * (N + 1) + 1) / ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ)) := by
      refine mvt_nonneg_of_deriv_nonneg
        (f := fun t => P0 t - Real.artanh t + t ^ (2 * (N + 1) + 1) / ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ)))
        hu0.le (fun t ht => ?_) (by simp [P0])
      have hden : 1 - t ^ 2 > 0 := lt_of_lt_of_le h1mr (h1mt2_ge t ht)
      have htail : HasDerivAt (fun s : ℝ => s ^ (2 * (N + 1) + 1) / ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ)))
          (t ^ (2 * (N + 1)) / (1 - r)) t := by
        have h := (hasDerivAt_pow (2 * (N + 1) + 1) t).div_const ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ))
        refine h.congr_deriv ?_
        have hne : (2 * (N + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]; push_cast; field_simp [hne, ne_of_gt h1mr]
      refine ⟨(∑ k ∈ Finset.range (N + 1), (t ^ 2) ^ k) - 1 / (1 - t ^ 2) + t ^ (2 * (N + 1)) / (1 - r),
        ((hP0_d t).sub (lkB_hasDerivAt_artanh (ht_lt1 t ht) (ht_gt_m1 t ht))).add htail, ?_⟩
      rw [sum_geom_pos N (t ^ 2) (ne_of_gt hden)]
      have htp : (t ^ 2) ^ (N + 1) = t ^ (2 * (N + 1)) := by rw [← pow_mul]
      have ht_nn : (0 : ℝ) ≤ t ^ (2 * (N + 1)) := by rw [← htp]; positivity
      rw [htp]
      have hdiv : t ^ (2 * (N + 1)) / (1 - t ^ 2) ≤ t ^ (2 * (N + 1)) / (1 - r) :=
        div_le_div_of_nonneg_left ht_nn h1mr (h1mt2_ge t ht)
      have heq : (1 - t ^ (2 * (N + 1))) / (1 - t ^ 2) - 1 / (1 - t ^ 2) = -(t ^ (2 * (N + 1)) / (1 - t ^ 2)) := by
        field_simp [ne_of_gt hden]; ring
      linarith
    have hP0_eq : P0 u = u * ∑ k ∈ Finset.range (N + 1), r ^ k / (2 * k + 1 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ, hpow_u]; ring
    have hu_tail : u ^ (2 * (N + 1) + 1) / ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ)) =
        u * (r ^ (N + 1) / ((1 - r) * (2 * (N + 1 : ℕ) + 1 : ℝ))) := by rw [pow_succ, hpow_u]; ring
    rw [hmat, le_div_iff₀ hu0, div_le_iff₀ hu0]
    rw [hP0_eq] at hge hle; rw [hu_tail] at hle
    constructor <;> linarith
  -- 2. matanD(-r)
  have h1 : -(∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * r ^ k / (2 * k + 3 : ℝ)) -
      ((N + 1 : ℕ) + 1 : ℝ) * r ^ (N + 1) / ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ)) ≤ matanD (-r) ∧
      matanD (-r) ≤ -(∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * r ^ k / (2 * k + 3 : ℝ)) := by
    let H1 : ℝ → ℝ := fun t => Real.artanh t - t / (1 - t ^ 2)
    have hH1_d : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt H1 (-2 * t ^ 2 / (1 - t ^ 2) ^ 2) t := by
      intro t ht
      have hden : 1 - t ^ 2 ≠ 0 := ne_of_gt (lt_of_lt_of_le h1mr (h1mt2_ge t ht))
      have hq := (hasDerivAt_id t).div ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)) hden
      refine ((lkB_hasDerivAt_artanh (ht_lt1 t ht) (ht_gt_m1 t ht)).sub hq).congr_deriv ?_
      simp only [Pi.sub_apply, id_eq]; field_simp [hden]; ring
    let P1 : ℝ → ℝ := fun t => -2 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * t ^ (2 * k + 3) / (2 * k + 3 : ℝ)
    have hP1_d : ∀ t : ℝ, HasDerivAt P1 (-2 * t ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (t ^ 2) ^ k) t := by
      intro t
      have hterm : ∀ k ∈ Finset.range (N + 1),
          HasDerivAt (fun s : ℝ => ((k : ℝ) + 1) * s ^ (2 * k + 3) / (2 * k + 3 : ℝ))
            (t ^ 2 * (((k : ℝ) + 1) * (t ^ 2) ^ k)) t := by
        intro k _
        have h := ((hasDerivAt_pow (2 * k + 3) t).const_mul ((k : ℝ) + 1)).div_const (2 * (k : ℝ) + 3)
        refine h.congr_deriv ?_
        have hne : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
        rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, pow_add, ← pow_mul]; push_cast; field_simp [hne]
      have hs := (HasDerivAt.fun_sum hterm).const_mul (-2)
      refine hs.congr_deriv ?_
      rw [← Finset.mul_sum]; ring
    have hle : 0 ≤ P1 u - H1 u := by
      refine mvt_nonneg_of_deriv_nonneg (f := fun t => P1 t - H1 t) hu0.le (fun t ht => ?_) (by simp [H1, P1])
      have hden : 1 - t ^ 2 > 0 := lt_of_lt_of_le h1mr (h1mt2_ge t ht)
      refine ⟨(-2 * t ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (t ^ 2) ^ k) - (-2 * t ^ 2 / (1 - t ^ 2) ^ 2),
        (hP1_d t).sub (hH1_d t ht), ?_⟩
      rw [sum_dgeom_pos N (t ^ 2) (ne_of_gt hden)]
      have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht_lt1 t ht]
      have hfac : 0 ≤ ((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2 := by nlinarith
      have heq : -2 * t ^ 2 * ((1 - (t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2)) / (1 - t ^ 2) ^ 2) -
          -2 * t ^ 2 / (1 - t ^ 2) ^ 2 =
          2 * t ^ 2 * (t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2) / (1 - t ^ 2) ^ 2 := by
        field_simp [ne_of_gt hden]; ring
      rw [heq]; positivity
    have hge : 0 ≤ H1 u - P1 u + 2 * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 3) / ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ)) := by
      refine mvt_nonneg_of_deriv_nonneg
        (f := fun t => H1 t - P1 t + 2 * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 3) / ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ)))
        hu0.le (fun t ht => ?_) (by simp [H1, P1])
      have hden : 1 - t ^ 2 > 0 := lt_of_lt_of_le h1mr (h1mt2_ge t ht)
      have htail : HasDerivAt
          (fun s : ℝ => 2 * ((N + 1 : ℕ) + 1 : ℝ) * s ^ (2 * (N + 1) + 3) / ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ)))
          (2 * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 2) / (1 - r) ^ 2) t := by
        have h := ((hasDerivAt_pow (2 * (N + 1) + 3) t).const_mul (2 * ((N + 1 : ℕ) + 1 : ℝ))).div_const
          ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ))
        refine h.congr_deriv ?_
        have hne : (2 * (N + 1 : ℕ) + 3 : ℝ) ≠ 0 := by positivity
        rw [show 2 * (N + 1) + 3 - 1 = 2 * (N + 1) + 2 by omega]; push_cast; field_simp [hne, ne_of_gt h1mr]
      refine ⟨-2 * t ^ 2 / (1 - t ^ 2) ^ 2 - (-2 * t ^ 2 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * (t ^ 2) ^ k) +
          2 * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 2) / (1 - r) ^ 2,
        ((hH1_d t ht).sub (hP1_d t)).add htail, ?_⟩
      rw [sum_dgeom_pos N (t ^ 2) (ne_of_gt hden)]
      have htp : (t ^ 2) ^ (N + 1) * t ^ 2 = t ^ (2 * (N + 1) + 2) := by rw [← pow_mul, ← pow_add]
      have ht_nn : (0 : ℝ) ≤ t ^ (2 * (N + 1) + 2) := by rw [← htp]; positivity
      have hbd1 : 2 * t ^ (2 * (N + 1) + 2) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2) ≤
          2 * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 2) := by
        have hsub : ((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2 ≤ ((N + 1 : ℕ) + 1 : ℝ) := by
          push_cast; nlinarith [sq_nonneg t]
        have := mul_le_mul_of_nonneg_left hsub (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ht_nn)
        linarith
      have hsq_le : (1 - r) ^ 2 ≤ (1 - t ^ 2) ^ 2 := by nlinarith [h1mt2_ge t ht, h1mr]
      have hdiv : 2 * t ^ (2 * (N + 1) + 2) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2) / (1 - t ^ 2) ^ 2 ≤
          2 * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 2) / (1 - r) ^ 2 :=
        le_trans (div_le_div_of_nonneg_right hbd1 (by positivity))
          (div_le_div_of_nonneg_left (mul_nonneg (by positivity) ht_nn) (by positivity) hsq_le)
      have heq : -2 * t ^ 2 / (1 - t ^ 2) ^ 2 -
          -2 * t ^ 2 * ((1 - (t ^ 2) ^ (N + 1) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2)) / (1 - t ^ 2) ^ 2) =
          -(2 * t ^ (2 * (N + 1) + 2) * (((N : ℝ) + 2) - ((N : ℝ) + 1) * t ^ 2) / (1 - t ^ 2) ^ 2) := by
        rw [← htp]; field_simp [ne_of_gt hden]; ring
      linarith
    have hH1_eq : H1 u = 2 * u ^ 3 * matanD (-r) := by
      rw [matanD_of_ne (by linarith), hmat]
      have hne : u ≠ 0 := ne_of_gt hu0
      have h1r : 1 - u ^ 2 ≠ 0 := by rw [hu2]; linarith
      have h1r' : 1 + -(u ^ 2) ≠ 0 := by rw [hu2]; linarith
      dsimp only [H1]; rw [← hu2]; field_simp [hne, h1r, h1r']; ring
    have hP1_eq : P1 u = 2 * u ^ 3 * (-(∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * r ^ k / (2 * k + 3 : ℝ))) := by
      dsimp only [P1]
      rw [show 2 * u ^ 3 * -(∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * r ^ k / (2 * k + 3 : ℝ)) =
        -2 * (u ^ 3 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * r ^ k / (2 * k + 3 : ℝ)) by ring]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add, hpow_u]; ring
    have hu3 : 2 * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 3) / ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ)) =
        2 * u ^ 3 * (((N + 1 : ℕ) + 1 : ℝ) * r ^ (N + 1) / ((1 - r) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ))) := by
      rw [pow_add, hpow_u]; ring
    have h2u3 : 0 < 2 * u ^ 3 := by positivity
    rw [hH1_eq, hP1_eq] at hge hle; rw [hu3] at hge
    constructor <;> nlinarith
  -- 3. matanDD(-r)
  have h2 : (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * r ^ k / (2 * k + 5 : ℝ)) ≤ matanDD (-r) ∧
      matanDD (-r) ≤ (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * r ^ k / (2 * k + 5 : ℝ)) +
        ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * r ^ (N + 1) / ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ)) := by
    let H2 : ℝ → ℝ := fun t => 3 * Real.artanh t - t * (3 - 5 * t ^ 2) / (1 - t ^ 2) ^ 2
    have hH2_d : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt H2 (8 * t ^ 4 / (1 - t ^ 2) ^ 3) t := by
      intro t ht
      have hden : 1 - t ^ 2 ≠ 0 := ne_of_gt (lt_of_lt_of_le h1mr (h1mt2_ge t ht))
      have hden2 : (1 - t ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
      have hnum : HasDerivAt (fun s : ℝ => s * (3 - 5 * s ^ 2)) (3 - 15 * t ^ 2) t := by
        have h := (hasDerivAt_id t).mul ((hasDerivAt_const t (3 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 5))
        refine h.congr_deriv ?_; simp only [Pi.sub_apply, id_eq]; ring
      have hd2 : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2) (-4 * t * (1 - t ^ 2)) t := by
        have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).pow 2
        refine h.congr_deriv ?_; simp only [Pi.sub_apply]; ring
      have hq := hnum.div hd2 hden2
      refine (((lkB_hasDerivAt_artanh (ht_lt1 t ht) (ht_gt_m1 t ht)).const_mul 3).sub hq).congr_deriv ?_
      field_simp [hden]; ring
    let P2 : ℝ → ℝ := fun t => 4 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * t ^ (2 * k + 5) / (2 * k + 5 : ℝ)
    have hP2_d : ∀ t : ℝ, HasDerivAt P2 (4 * t ^ 4 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * (t ^ 2) ^ k) t := by
      intro t
      have hterm : ∀ k ∈ Finset.range (N + 1),
          HasDerivAt (fun s : ℝ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * s ^ (2 * k + 5) / (2 * k + 5 : ℝ))
            (t ^ 4 * (((k : ℝ) + 2) * ((k : ℝ) + 1) * (t ^ 2) ^ k)) t := by
        intro k _
        have h := ((hasDerivAt_pow (2 * k + 5) t).const_mul (((k : ℝ) + 2) * ((k : ℝ) + 1))).div_const (2 * (k : ℝ) + 5)
        refine h.congr_deriv ?_
        have hne : (2 * (k : ℝ) + 5) ≠ 0 := by positivity
        rw [show 2 * k + 5 - 1 = 2 * k + 4 by omega, pow_add, ← pow_mul]; push_cast; field_simp [hne]
      have hs := (HasDerivAt.fun_sum hterm).const_mul 4
      refine hs.congr_deriv ?_
      rw [← Finset.mul_sum]; ring
    have hpoly_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) u,
        0 ≤ ((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 +
          ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2 := by
      intro t ht
      have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg t, by nlinarith [ht.1, ht_lt1 t ht]⟩
      have hfac : ((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 +
          ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2 =
          ((N : ℝ) + 2) * ((N : ℝ) + 1) * (1 - t ^ 2) ^ 2 + 2 * ((N : ℝ) + 1) * (1 - t ^ 2) + 2 := by
        ring
      rw [hfac]
      have h1mt : 0 ≤ 1 - t ^ 2 := by linarith [ht2.2]
      positivity
    have hpoly_le : ∀ t ∈ Set.Icc (0 : ℝ) u,
        ((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 +
          ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2 ≤ ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) := by
      intro t ht
      have ht2 : 0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 := ⟨sq_nonneg t, by nlinarith [ht.1, ht_lt1 t ht]⟩
      push_cast
      have h1 : ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2 ≤ ((N : ℝ) + 2) * ((N : ℝ) + 1) * t ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [ht2.1, ht2.2]) (by positivity)
      have h2 : ((N : ℝ) + 2) * ((N : ℝ) + 1) * t ^ 2 ≤ 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) ht2.1
      nlinarith
    have hge : 0 ≤ H2 u - P2 u := by
      refine mvt_nonneg_of_deriv_nonneg (f := fun t => H2 t - P2 t) hu0.le (fun t ht => ?_) (by simp [H2, P2])
      have hden : 1 - t ^ 2 > 0 := lt_of_lt_of_le h1mr (h1mt2_ge t ht)
      refine ⟨8 * t ^ 4 / (1 - t ^ 2) ^ 3 - 4 * t ^ 4 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * (t ^ 2) ^ k,
        (hH2_d t ht).sub (hP2_d t), ?_⟩
      rw [sum_ddgeom_pos N (t ^ 2) (ne_of_gt hden)]
      have heq : 8 * t ^ 4 / (1 - t ^ 2) ^ 3 - 4 * t ^ 4 * ((2 - (t ^ 2) ^ (N + 1) *
          (((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 +
            ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2)) / (1 - t ^ 2) ^ 3) =
          4 * t ^ 4 * (t ^ 2) ^ (N + 1) *
            (((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 +
              ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2) / (1 - t ^ 2) ^ 3 := by
        field_simp [ne_of_gt hden]; ring
      rw [heq]; exact div_nonneg (mul_nonneg (by positivity) (hpoly_nonneg t ht)) (by positivity)
    have hle : 0 ≤ P2 u - H2 u + 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) *
        u ^ (2 * (N + 1) + 5) / ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ)) := by
      refine mvt_nonneg_of_deriv_nonneg
        (f := fun t => P2 t - H2 t + 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) *
          t ^ (2 * (N + 1) + 5) / ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ)))
        hu0.le (fun t ht => ?_) (by simp [H2, P2])
      have hden : 1 - t ^ 2 > 0 := lt_of_lt_of_le h1mr (h1mt2_ge t ht)
      have htail : HasDerivAt
          (fun s : ℝ => 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) *
            s ^ (2 * (N + 1) + 5) / ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ)))
          (4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 4) / (1 - r) ^ 3) t := by
        have h := ((hasDerivAt_pow (2 * (N + 1) + 5) t).const_mul
          (4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ))).div_const
          ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ))
        refine h.congr_deriv ?_
        have hne : (2 * (N + 1 : ℕ) + 5 : ℝ) ≠ 0 := by positivity
        rw [show 2 * (N + 1) + 5 - 1 = 2 * (N + 1) + 4 by omega]; push_cast; field_simp [hne, ne_of_gt h1mr]
      refine ⟨4 * t ^ 4 * (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * (t ^ 2) ^ k) - 8 * t ^ 4 / (1 - t ^ 2) ^ 3 +
          4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 4) / (1 - r) ^ 3,
        ((hP2_d t).sub (hH2_d t ht)).add htail, ?_⟩
      rw [sum_ddgeom_pos N (t ^ 2) (ne_of_gt hden)]
      have htp : (t ^ 2) ^ (N + 1) * t ^ 4 = t ^ (2 * (N + 1) + 4) := by rw [← pow_mul, ← pow_add]
      have ht_nn : (0 : ℝ) ≤ t ^ (2 * (N + 1) + 4) := by rw [← htp]; positivity
      have hcub : (1 - r) ^ 3 ≤ (1 - t ^ 2) ^ 3 := pow_le_pow_left₀ h1mr.le (h1mt2_ge t ht) 3
      have hbd1 : 4 * t ^ (2 * (N + 1) + 4) *
          (((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 +
            ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2) ≤
          4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * t ^ (2 * (N + 1) + 4) := by
        have hpl := hpoly_le t ht
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) ht_nn]
      have hdiv := le_trans (div_le_div_of_nonneg_right hbd1 (by positivity))
        (div_le_div_of_nonneg_left (mul_nonneg (by positivity) ht_nn) (by positivity) hcub)
      have heq : 4 * t ^ 4 * ((2 - (t ^ 2) ^ (N + 1) *
          (((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 +
            ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2)) / (1 - t ^ 2) ^ 3) - 8 * t ^ 4 / (1 - t ^ 2) ^ 3 =
          -(4 * t ^ (2 * (N + 1) + 4) *
            (((N : ℝ) + 3) * ((N : ℝ) + 2) - 2 * ((N : ℝ) + 3) * ((N : ℝ) + 1) * t ^ 2 +
              ((N : ℝ) + 2) * ((N : ℝ) + 1) * (t ^ 2) ^ 2) / (1 - t ^ 2) ^ 3) := by
        rw [← htp]; field_simp [ne_of_gt hden]; ring
      linarith
    have hH2_eq : H2 u = 4 * u ^ 5 * matanDD (-r) := by
      rw [matanDD_of_ne (by linarith), hmat]
      have hne : u ≠ 0 := ne_of_gt hu0
      have h1r : 1 - u ^ 2 ≠ 0 := by rw [hu2]; linarith
      have h1r' : 1 + -(u ^ 2) ≠ 0 := by rw [hu2]; linarith
      dsimp only [H2]; rw [← hu2]; field_simp [hne, h1r, h1r']; ring
    have hP2_eq : P2 u = 4 * u ^ 5 * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * r ^ k / (2 * k + 5 : ℝ) := by
      dsimp only [P2]; rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_add, hpow_u]; ring
    have hu5 : 4 * ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * u ^ (2 * (N + 1) + 5) / ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ)) =
        4 * u ^ 5 * (((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * r ^ (N + 1) / ((1 - r) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ))) := by
      rw [pow_add, hpow_u]; ring
    have h4u5 : 0 < 4 * u ^ 5 := by positivity
    rw [hH2_eq, hP2_eq] at hge hle; rw [hu5] at hle
    constructor <;> nlinarith
  exact ⟨h0, h1, h2⟩


end Kepler.Nli.Tier1Diet.W64b5b
