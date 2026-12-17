/-
Kepler.Nli.Tier1Diet.W64b5b.W6Flat56Sound — Mathlib-side Soundness for `W6Flat56Core`.

Proves kernel-checked soundness (True Standard Three; ZERO `sorry`/`admit`/`axiom`/`native_decide`):
1. `oxDebt_pos_of_qitFlat56` — drop-in `FlatCoreV2` soundness for `W6_Qitnpea`.
2. `natSqrt56_sound`, `siMatanPt56_sound`, `siMatanInterval56_sound`, `sMatanJet56_sound` —
   soundness of pure-`Nat`/shift `2^-56` `OP_MATAN` reusing `FlatCoreV2ArithSound.atanLoNonNeg56_le`,
   `atanHiNonNeg56_ge`, `MatanSeries.matan_{pos,neg}_series_bounds`, and `MatanCalc`.
3. `evalWtFlat56_sound` & `checkWtTreeFlat56_sound` — direct 3D `SJet56` soundness for
   `W6_Wt0` and `W6_Wt1` (`wtTargetFun3d`), reusing `V2Sound.sSlackOk56_pos`,
   `pCheckDualChol56_pos`, and `pCheckMonoDir56_sound`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.W6Flat56Core
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.MatanSound
public import Kepler.Nli.Engines.LpCompact.FlatCoreSound
public import Kepler.Nli.Engines.RestCompact.Flat56Sound
public import Kepler.Nli.Engines.OxCompact.ShapeBank

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (vec6 CBox6 OxDebtCfg OxRootCond CompactLeaf CompactTree
  tBox qrToQ qrToQ_def qrVal qrVal_le qrVal_lt boxValidB boxSubB boxSubB_mem_cbox
  boxSplitLeft boxSplitRight checkOxRootB oxGenFCfg oxRootCond_of_checkOxRootB
  mkOxNodes mkOxNodes_eval checkCompactTree checkCompactTree_sound evalOxFunI evalOxFun6I
  evalOxFunI_eq_evalOxFun6I pi_bounds_real mm1_bounds_real mm2_bounds_real gchi1R)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.RestCompact (pEvalOxRootFlat56 pEvalOxRootFlat56_sound)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 400000

/-! ## 1. `W6_Qitnpea` `FlatCoreV2` Soundness (`oxDebt_pos_of_qitFlat56`) -/

theorem checkQitLeafFlat56_sound {cfg : OxDebtCfg} {root : CBox6}
    (hroot : OxRootCond cfg root)
    {lf : CompactLeaf} (hchk : checkQitLeafFlat56 cfg root lf = true) :
    ∀ x, (CBox6.mk lf.lo lf.hi).mem x → 0 < oxGenFCfg cfg x := by
  unfold checkQitLeafFlat56 at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hsub, hval⟩, hok⟩ := hchk
  cases hr : pEvalOxRootFlat56 (mkFlatBox56 ⟨lf.lo, lf.hi⟩) (mkOxNodes cfg lf.sig lf.s0 lf.s1 lf.s2 lf.s3) with
  | none => simp [hr] at hok
  | some r =>
    simp only [hr] at hok
    obtain ⟨ff, fs, hfoldF, heqF⟩ := mkOxNodes_eval hroot lf.sig lf.s0 lf.s1 lf.s2 lf.s3
    rw [← evalOxFunI_eq_evalOxFun6I] at hfoldF
    have hAE := (pEvalOxRootFlat56_sound hval hfoldF hr).1
    intro x hx
    have hxr : root.mem x := boxSubB_mem_cbox hsub hx
    rw [← heqF x hxr]
    exact pSlackOk56_pos hval hAE hok x hx

theorem oxDebt_pos_of_qitFlat56 (cfg : OxDebtCfg) (root : CBox6)
    (batches : List (List CompactLeaf)) (tree : CompactTree)
    (hrootB : checkOxRootB cfg root = true)
    (hbatches : ∀ b ∈ batches, checkQitBatchFlat56 cfg root b = true)
    (htree : checkCompactTree ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray) root tree = true) :
    ∀ x, root.mem x → 0 < oxGenFCfg cfg x := by
  have hroot := oxRootCond_of_checkOxRootB cfg root hrootB
  have hcert : ∀ idx (h : idx < ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray).size),
      ∀ x, (((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx]).mem x → 0 < oxGenFCfg cfg x := by
    intro idx hlt x hx
    have hmem : ((batches.flatten.map fun lf => CBox6.mk lf.lo lf.hi).toArray)[idx] ∈
        batches.flatten.map (fun lf => CBox6.mk lf.lo lf.hi) := by simp
    obtain ⟨lf, hlf_flat, hbox_eq⟩ := List.mem_map.mp hmem
    obtain ⟨b, hb_mem, hlf_b⟩ := List.mem_flatten.mp hlf_flat
    rw [← hbox_eq] at hx
    exact checkQitLeafFlat56_sound hroot (List.all_eq_true.mp (hbatches b hb_mem) lf hlf_b) x hx
  exact checkCompactTree_sound _ hcert tree root htree

/-! ## 2. `2^-56` Arithmetic & `SI` Constants Soundness -/

private theorem w6_pSNat_pos_R : (0 : ℝ) < (pSNat56 : ℝ) := by norm_num [pSNat56]
private theorem w6_pS56_eq : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]
private theorem w6_pS56_pos_I : (0 : Int) < pS56 := by decide

private theorem w6_shiftRight56_le (n : Nat) :
    ((n >>> 56 : Nat) : ℝ) ≤ (n : ℝ) / (pSNat56 : ℝ) := by
  have hpS := w6_pSNat_pos_R
  have hdiv : n >>> 56 = n / pSNat56 := by
    rw [Nat.shiftRight_eq_div_pow]; rfl
  rw [hdiv, le_div_iff₀ hpS]
  have hmul : (n / pSNat56) * pSNat56 ≤ n := Nat.div_mul_le_self n pSNat56
  exact_mod_cast hmul

private theorem w6_le_natCeilShift56 (n : Nat) :
    (n : ℝ) / (pSNat56 : ℝ) ≤ ((natCeilShift56 n : Nat) : ℝ) := by
  have hpS := w6_pSNat_pos_R
  rw [div_le_iff₀ hpS]
  cases n with
  | zero => simp [natCeilShift56]
  | succ m =>
      have hdiv : Nat.shiftRight m 56 = m / pSNat56 := by
        change m >>> 56 = m / pSNat56
        rw [Nat.shiftRight_eq_div_pow]; rfl
      dsimp only [natCeilShift56]; rw [hdiv]
      have hlt : m < (m / pSNat56 + 1) * pSNat56 := by
        have h1 := Nat.div_add_mod m pSNat56
        have h2 := Nat.mod_lt m (by decide : 0 < pSNat56)
        nlinarith only [h1, h2]
      have hle : m + 1 ≤ (m / pSNat56 + 1) * pSNat56 := hlt
      exact_mod_cast hle

private theorem w6_natDiv_le (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem w6_le_natCeilDiv (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((natCeilDiv a b : Nat) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  unfold natCeilDiv
  have hle : a ≤ ((a + b - 1) / b) * b := by
    have h1 : ((a + b - 1) / b) * b + (a + b - 1) % b = a + b - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    omega
  exact_mod_cast hle

private theorem w6_shiftLeft56 (n : Nat) :
    ((n <<< 56 : Nat) : ℝ) = (n : ℝ) * (pSNat56 : ℝ) := by
  rw [Nat.shiftLeft_eq]
  have : (2 ^ 56 : Nat) = pSNat56 := by decide
  rw [this, Nat.cast_mul]

private theorem w6_siMem_intBoundsToSI {lo hi : Int} {v : ℝ}
    (hlo : (lo : ℝ) / (pSNat56 : ℝ) ≤ v) (hhi : v ≤ (hi : ℝ) / (pSNat56 : ℝ)) :
    V2Sound.siMem (intBoundsToSI lo hi) v := by
  have hpS := w6_pSNat_pos_R
  have hord : lo ≤ hi := by
    have hR : (lo : ℝ) ≤ (hi : ℝ) := (div_le_div_iff_of_pos_right hpS).mp (le_trans hlo hhi)
    exact_mod_cast hR
  cases lo with
  | ofNat a =>
      cases hi with
      | ofNat b =>
          cases a with
          | zero =>
              cases b with
              | zero =>
                  rw [show intBoundsToSI (Int.ofNat 0) (Int.ofNat 0) = .zero from rfl]
                  change v = 0
                  simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_div] at hlo hhi
                  linarith
              | succ b' =>
                  rw [show intBoundsToSI (Int.ofNat 0) (Int.ofNat (b' + 1)) = .pos 0 (b' + 1) from rfl]
                  dsimp only [V2Sound.siMem]
                  simpa [Int.ofNat_eq_natCast] using And.intro hlo hhi
          | succ a' =>
              rw [show intBoundsToSI (Int.ofNat (a' + 1)) (Int.ofNat b) = .pos (a' + 1) b from rfl]
              dsimp only [V2Sound.siMem]
              simpa [Int.ofNat_eq_natCast] using And.intro hlo hhi
      | negSucc b =>
          simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at hord; omega
  | negSucc a =>
      cases hi with
      | ofNat b =>
          dsimp only [intBoundsToSI, V2Sound.siMem]
          simp only [Int.cast_negSucc, Int.ofNat_eq_natCast, neg_div] at hlo hhi ⊢
          push_cast at hlo ⊢
          exact ⟨by linarith, hhi⟩
      | negSucc b =>
          dsimp only [intBoundsToSI, V2Sound.siMem]
          simp only [Int.cast_negSucc, neg_div] at hlo hhi ⊢
          push_cast at hlo hhi ⊢
          exact ⟨by linarith, by linarith⟩

private theorem w6_siToFQI_mem {I : SI} {v : ℝ} (h : V2Sound.siMem I v) :
    ((siToFQI I).lo : ℝ) / (pSNat56 : ℝ) ≤ v ∧ v ≤ ((siToFQI I).hi : ℝ) / (pSNat56 : ℝ) := by
  cases I with
  | zero =>
      simp only [siToFQI, fqiZero, V2Sound.siMem, Int.cast_zero, zero_div] at h ⊢
      exact ⟨h.ge, h.le⟩
  | pos a b => simpa [siToFQI, V2Sound.siMem] using h
  | neg a b =>
      dsimp only [siToFQI, V2Sound.siMem] at h ⊢
      simp only [Int.negOfNat_eq, Int.cast_neg, Int.cast_natCast, neg_div] at h ⊢
      exact h
  | mix a b =>
      dsimp only [siToFQI, V2Sound.siMem] at h ⊢
      simp only [Int.negOfNat_eq, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast, neg_div] at h ⊢
      exact h

private theorem siMem_siTwo56W6 : V2Sound.siMem siTwo56W6 2 := by
  dsimp [V2Sound.siMem, siTwo56W6, pSNat56]; norm_num
private theorem siMem_siFour56W6 : V2Sound.siMem siFour56W6 4 := by
  dsimp [V2Sound.siMem, siFour56W6, pSNat56]; norm_num
private theorem siMem_siHalf56W6 : V2Sound.siMem siHalf56W6 (1 / 2) := by
  dsimp [V2Sound.siMem, siHalf56W6, halfNat56, pSNat56]; norm_num
private theorem siMem_siQtr56W6 : V2Sound.siMem siQtr56W6 (1 / 4) := by
  dsimp [V2Sound.siMem, siQtr56W6, qtrNat56, pSNat56]; norm_num
private theorem siMem_siOne12_56 : V2Sound.siMem siOne12_56 (1 / 12) := by
  dsimp [V2Sound.siMem, siOne12_56, pSNat56]; norm_num
private theorem siMem_siOne125_56 : V2Sound.siMem siOne125_56 (1 / 125) := by
  dsimp [V2Sound.siMem, siOne125_56, pSNat56]; norm_num
private theorem siMem_si252_56 : V2Sound.siMem si252_56 (63 / 25) := by
  dsimp [V2Sound.siMem, si252_56, pSNat56]; norm_num

private theorem siMem_siSqrt2_56 : V2Sound.siMem siSqrt2_56 (Real.sqrt 2) := by
  dsimp only [V2Sound.siMem, siSqrt2_56]
  have hpS := w6_pSNat_pos_R
  constructor
  · rw [div_le_iff₀ hpS, ← Real.sqrt_sq hpS.le, ← Real.sqrt_mul (by norm_num),
        Real.le_sqrt (by norm_num) (by positivity)]
    norm_num [pSNat56]
  · rw [le_div_iff₀ hpS, ← Real.sqrt_sq hpS.le, ← Real.sqrt_mul (by norm_num),
        Real.sqrt_le_left (by norm_num)]
    norm_num [pSNat56]

private theorem siMem_siSqrt2Half_56 : V2Sound.siMem siSqrt2Half_56 (Real.sqrt 2 * (1 / 2)) := by
  dsimp only [V2Sound.siMem, siSqrt2Half_56]
  have h := siMem_siSqrt2_56
  dsimp only [V2Sound.siMem, siSqrt2_56] at h
  norm_num [pSNat56] at h ⊢
  constructor <;> linarith

private theorem siMem_siTwoMm1Pi_56 : V2Sound.siMem siTwoMm1Pi_56 ((4 * mm1 / Real.pi) * (1 / 2)) := by
  dsimp only [V2Sound.siMem, siTwoMm1Pi_56]
  obtain ⟨hpl, hph⟩ := pi_bounds_real
  obtain ⟨hm1l, hm1h⟩ := mm1_bounds_real
  have hpi : (0 : ℝ) < Real.pi := by linarith
  have h1 : (46427476588681842 : ℝ) / (pSNat56 : ℝ) * Real.pi ≤ 2 * mm1 := by
    norm_num [pSNat56]; nlinarith only [hph, hm1l]
  have h2 : 2 * mm1 ≤ (46427479377310732 : ℝ) / (pSNat56 : ℝ) * Real.pi := by
    norm_num [pSNat56]; nlinarith only [hpl, hm1h]
  have heq : (4 * mm1 / Real.pi) * (1 / 2) = 2 * mm1 / Real.pi := by ring
  rw [heq, le_div_iff₀ hpi, div_le_iff₀ hpi]
  exact ⟨h1, h2⟩

private theorem siMem_siGchi1_56 : V2Sound.siMem siGchi1_56 gchi1R := by
  dsimp only [V2Sound.siMem, siGchi1_56]
  obtain ⟨hpl, hph⟩ := pi_bounds_real
  obtain ⟨hm2l, hm2h⟩ := mm2_bounds_real
  have hpi : (0 : ℝ) < Real.pi := by linarith
  have hg : gchi1R = (200 * mm2 / 13) / Real.pi := by unfold gchi1R; ring
  rw [hg, le_div_iff₀ hpi, div_le_iff₀ hpi]
  constructor
  · norm_num [pSNat56]; nlinarith only [hph, hm2l]
  · norm_num [pSNat56]; nlinarith only [hpl, hm2h]

/-! ## 3. `natSqrt56`, `siMatanPt56`, `siMatanInterval56`, `sMatanJet56` Soundness -/

private theorem natSqrt56Check_sound {v s1 slo shi : Nat} (h : natSqrt56Check v s1 = some (slo, shi)) :
    0 < slo ∧ slo * slo ≤ v ∧ v ≤ shi * shi := by
  have aux : ∀ a b : Nat,
      (if decide (0 < a) && decide (a * a ≤ v) && decide (v ≤ b * b) then some (a, b) else none) = some (slo, shi) →
      0 < slo ∧ slo * slo ≤ v ∧ v ≤ shi * shi := by
    intro a b hab
    split at hab
    · rename_i hchk
      injection hab with hp; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩
    · cases hab
  exact aux _ _ h

private theorem natSqrt56_sound {x slo shi : Nat} (h : natSqrt56 x = some (slo, shi)) :
    0 < x ∧ 0 < slo ∧
      (slo : ℝ) / (pSNat56 : ℝ) ≤ Real.sqrt ((x : ℝ) / (pSNat56 : ℝ)) ∧
      Real.sqrt ((x : ℝ) / (pSNat56 : ℝ)) ≤ (shi : ℝ) / (pSNat56 : ℝ) := by
  unfold natSqrt56 at h
  by_cases hx : x = 0
  · simp [hx] at h
  · have hx_pos : 0 < x := Nat.pos_of_ne_zero hx
    simp only [beq_iff_eq, hx, ↓reduceIte] at h
    obtain ⟨hslo_pos, hlo, hhi⟩ := natSqrt56Check_sound h
    have hpS := w6_pSNat_pos_R
    have hv_eq : ((x <<< 56 : Nat) : ℝ) = (x : ℝ) * (pSNat56 : ℝ) := w6_shiftLeft56 x
    have hloR : (slo : ℝ) * (slo : ℝ) ≤ (x : ℝ) * (pSNat56 : ℝ) := by
      rw [← hv_eq]; exact_mod_cast hlo
    have hhiR : (x : ℝ) * (pSNat56 : ℝ) ≤ (shi : ℝ) * (shi : ℝ) := by
      rw [← hv_eq]; exact_mod_cast hhi
    refine ⟨hx_pos, hslo_pos, ?_, ?_⟩
    · rw [Real.le_sqrt (by positivity) (by positivity), div_pow, sq, sq,
          div_le_div_iff₀ (mul_pos hpS hpS) hpS]
      nlinarith only [hloR, hpS]
    · rw [Real.sqrt_le_left (by positivity), div_pow, sq, sq,
          div_le_div_iff₀ hpS (mul_pos hpS hpS)]
      nlinarith only [hhiR, hpS]

private theorem natMulShift_le {a b : Nat} {x y : ℝ}
    (hax : (a : ℝ) / (pSNat56 : ℝ) ≤ x) (hby : (b : ℝ) / (pSNat56 : ℝ) ≤ y) :
    (((a * b) >>> 56 : Nat) : ℝ) / (pSNat56 : ℝ) ≤ x * y := by
  have hpS := w6_pSNat_pos_R
  have hf := div_le_div_of_nonneg_right (w6_shiftRight56_le (a * b)) hpS.le
  have h1 : (((a * b : Nat) : ℝ) / (pSNat56 : ℝ)) / (pSNat56 : ℝ) =
      ((a : ℝ) / (pSNat56 : ℝ)) * ((b : ℝ) / (pSNat56 : ℝ)) := by
    push_cast; field_simp [ne_of_gt hpS]
  rw [h1] at hf
  exact le_trans hf (mul_le_mul hax hby (by positivity) (le_trans (by positivity) hax))

private theorem le_natMulCeilShift {a b : Nat} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxa : x ≤ (a : ℝ) / (pSNat56 : ℝ)) (hyb : y ≤ (b : ℝ) / (pSNat56 : ℝ)) :
    x * y ≤ ((natCeilShift56 (a * b) : Nat) : ℝ) / (pSNat56 : ℝ) := by
  have hpS := w6_pSNat_pos_R
  have hc := div_le_div_of_nonneg_right (w6_le_natCeilShift56 (a * b)) hpS.le
  have h1 : (((a * b : Nat) : ℝ) / (pSNat56 : ℝ)) / (pSNat56 : ℝ) =
      ((a : ℝ) / (pSNat56 : ℝ)) * ((b : ℝ) / (pSNat56 : ℝ)) := by
    push_cast; field_simp [ne_of_gt hpS]
  rw [h1] at hc
  exact le_trans (mul_le_mul hxa hyb hy (le_trans hx hxa)) hc

private theorem natDiv_term_le {p m d : Nat} {val : ℝ}
    (hd : 0 < d) (hval : (p : ℝ) / (pSNat56 : ℝ) ≤ val) :
    (((p * m) / d : Nat) : ℝ) / (pSNat56 : ℝ) ≤ (m : ℝ) * val / (d : ℝ) := by
  have hpS := w6_pSNat_pos_R
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 := div_le_div_of_nonneg_right (w6_natDiv_le (p * m) d hd) hpS.le
  have h2 : ((p * m : Nat) : ℝ) / (d : ℝ) / (pSNat56 : ℝ) = (m : ℝ) * ((p : ℝ) / (pSNat56 : ℝ)) / (d : ℝ) := by
    push_cast; ring
  rw [h2] at h1
  exact le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hval (Nat.cast_nonneg m)) hdR.le)

private theorem term_le_natCeilDiv {p m d : Nat} {val : ℝ}
    (hd : 0 < d) (hval : val ≤ (p : ℝ) / (pSNat56 : ℝ)) :
    (m : ℝ) * val / (d : ℝ) ≤ ((natCeilDiv (p * m) d : Nat) : ℝ) / (pSNat56 : ℝ) := by
  have hpS := w6_pSNat_pos_R
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 := div_le_div_of_nonneg_right (w6_le_natCeilDiv (p * m) d hd) hpS.le
  have h2 : ((p * m : Nat) : ℝ) / (d : ℝ) / (pSNat56 : ℝ) = (m : ℝ) * ((p : ℝ) / (pSNat56 : ℝ)) / (d : ℝ) := by
    push_cast; ring
  rw [h2] at h1
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hval (Nat.cast_nonneg m)) hdR.le) h1

private theorem matanPosSeries56_inv (x : Nat) :
    ∀ (rem k plo phi : Nat) (flo fhi fplo fphi fpplo fpphi : Int),
      let xr : ℝ := (x : ℝ) / (pSNat56 : ℝ)
      (plo : ℝ) / (pSNat56 : ℝ) ≤ xr ^ k → xr ^ k ≤ (phi : ℝ) / (pSNat56 : ℝ) →
      let res := matanPosSeries56 x rem k plo phi flo fhi fplo fphi fpplo fpphi
      let s0 := ∑ j ∈ Finset.range rem, (-1 : ℝ) ^ (k + j) * xr ^ (k + j) / (2 * (k + j : ℕ) + 1 : ℝ)
      let s1 := ∑ j ∈ Finset.range rem, (-1 : ℝ) ^ (k + j + 1) * ((k + j : ℕ) + 1 : ℝ) * xr ^ (k + j) / (2 * (k + j : ℕ) + 3 : ℝ)
      let s2 := ∑ j ∈ Finset.range rem, (-1 : ℝ) ^ (k + j) * ((k + j : ℕ) + 2 : ℝ) * ((k + j : ℕ) + 1 : ℝ) * xr ^ (k + j) / (2 * (k + j : ℕ) + 5 : ℝ)
      ((res.1.1 : ℝ) / (pSNat56 : ℝ) ≤ (flo : ℝ) / (pSNat56 : ℝ) + s0 ∧ (fhi : ℝ) / (pSNat56 : ℝ) + s0 ≤ (res.1.2 : ℝ) / (pSNat56 : ℝ)) ∧
      ((res.2.1.1 : ℝ) / (pSNat56 : ℝ) ≤ (fplo : ℝ) / (pSNat56 : ℝ) + s1 ∧ (fphi : ℝ) / (pSNat56 : ℝ) + s1 ≤ (res.2.1.2 : ℝ) / (pSNat56 : ℝ)) ∧
      ((res.2.2.1.1 : ℝ) / (pSNat56 : ℝ) ≤ (fpplo : ℝ) / (pSNat56 : ℝ) + s2 ∧ (fpphi : ℝ) / (pSNat56 : ℝ) + s2 ≤ (res.2.2.1.2 : ℝ) / (pSNat56 : ℝ)) ∧
      xr ^ (k + rem) ≤ (res.2.2.2 : ℝ) / (pSNat56 : ℝ) := by
  intro rem; induction rem with
  | zero => intro k plo phi flo fhi fplo fphi fpplo fpphi xr _ hphi; simp [matanPosSeries56, hphi]
  | succ r ih =>
    intro k plo phi flo fhi fplo fphi fpplo fpphi xr hplo hphi
    have hxr_nn : 0 ≤ xr := by positivity
    have hplo' : (((plo * x) >>> 56 : Nat) : ℝ) / (pSNat56 : ℝ) ≤ xr ^ (k + 1) := by
      rw [pow_succ]; exact natMulShift_le hplo (le_refl xr)
    have hphi' : xr ^ (k + 1) ≤ ((natCeilShift56 (phi * x) : Nat) : ℝ) / (pSNat56 : ℝ) := by
      rw [pow_succ]; exact le_natMulCeilShift (pow_nonneg hxr_nn k) hxr_nn hphi (le_refl xr)
    have ht0l : ((plo / (2 * k + 1) : Nat) : ℝ) / (pSNat56 : ℝ) ≤ xr ^ k / (2 * (k : ℕ) + 1 : ℝ) := by
      simpa using natDiv_term_le (p := plo) (m := 1) (d := 2 * k + 1) (by omega) hplo
    have ht0h : xr ^ k / (2 * (k : ℕ) + 1 : ℝ) ≤ ((natCeilDiv phi (2 * k + 1) : Nat) : ℝ) / (pSNat56 : ℝ) := by
      simpa using term_le_natCeilDiv (p := phi) (m := 1) (d := 2 * k + 1) (by omega) hphi
    have ht1l : (((plo * (k + 1)) / (2 * k + 3) : Nat) : ℝ) / (pSNat56 : ℝ) ≤ ((k : ℕ) + 1 : ℝ) * xr ^ k / (2 * (k : ℕ) + 3 : ℝ) := by
      simpa using natDiv_term_le (p := plo) (m := k + 1) (d := 2 * k + 3) (by omega) hplo
    have ht1h : ((k : ℕ) + 1 : ℝ) * xr ^ k / (2 * (k : ℕ) + 3 : ℝ) ≤ ((natCeilDiv (phi * (k + 1)) (2 * k + 3) : Nat) : ℝ) / (pSNat56 : ℝ) := by
      simpa using term_le_natCeilDiv (p := phi) (m := k + 1) (d := 2 * k + 3) (by omega) hphi
    have ht2l : (((plo * ((k + 2) * (k + 1))) / (2 * k + 5) : Nat) : ℝ) / (pSNat56 : ℝ) ≤ ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * xr ^ k / (2 * (k : ℕ) + 5 : ℝ) := by
      simpa [mul_assoc] using natDiv_term_le (p := plo) (m := (k + 2) * (k + 1)) (d := 2 * k + 5) (by omega) hplo
    have ht2h : ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * xr ^ k / (2 * (k : ℕ) + 5 : ℝ) ≤ ((natCeilDiv (phi * ((k + 2) * (k + 1))) (2 * k + 5) : Nat) : ℝ) / (pSNat56 : ℝ) := by
      simpa [mul_assoc] using term_le_natCeilDiv (p := phi) (m := (k + 2) * (k + 1)) (d := 2 * k + 5) (by omega) hphi
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (r + 1), f (k + j) = f k + ∑ j ∈ Finset.range r, f (k + 1 + j) := by
      intro f; rw [Finset.sum_range_succ']; simp [add_comm, add_left_comm, add_assoc]
    have hadd_div : ∀ a b : Int, ((a + b : Int) : ℝ) / (pSNat56 : ℝ) = (a : ℝ) / (pSNat56 : ℝ) + (b : ℝ) / (pSNat56 : ℝ) := by
      intro a b; push_cast; ring
    have hsub_div : ∀ a b : Int, ((a - b : Int) : ℝ) / (pSNat56 : ℝ) = (a : ℝ) / (pSNat56 : ℝ) - (b : ℝ) / (pSNat56 : ℝ) := by
      intro a b; push_cast; ring
    by_cases hev : k % 2 == 0
    · have hm1 : (-1 : ℝ) ^ k = 1 := by
        have hk : k % 2 = 0 := by simpa using hev
        obtain ⟨q, hq⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
        rw [hq, pow_mul]; norm_num
      have hm1s : (-1 : ℝ) ^ (k + 1) = -1 := by rw [pow_succ, hm1]; ring
      have hnat : ∀ n : Nat, ((Int.ofNat n : Int) : ℝ) = (n : ℝ) := fun n => by simp
      have hih := ih (k + 1) ((plo * x) >>> 56) (natCeilShift56 (phi * x))
        (flo + Int.ofNat (plo / (2 * k + 1))) (fhi + Int.ofNat (natCeilDiv phi (2 * k + 1)))
        (fplo - Int.ofNat (natCeilDiv (phi * (k + 1)) (2 * k + 3))) (fphi - Int.ofNat ((plo * (k + 1)) / (2 * k + 3)))
        (fpplo + Int.ofNat ((plo * ((k + 2) * (k + 1))) / (2 * k + 5))) (fpphi + Int.ofNat (natCeilDiv (phi * ((k + 2) * (k + 1))) (2 * k + 5)))
        hplo' hphi'
      dsimp only [matanPosSeries56, xr] at *; simp only [hev, ↓reduceIte]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((x : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 1 : ℝ)), hm1, one_mul]
        have := hih.1.1; rw [hadd_div, hnat] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((x : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 1 : ℝ)), hm1, one_mul]
        have := hih.1.2; rw [hadd_div, hnat] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 3 : ℝ)), hm1s]
        have hneg1 : (-1 : ℝ) * ((k : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 3) = -(((k : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 3)) := by ring
        have := hih.2.1.1; rw [hsub_div, hnat] at this; rw [hneg1]; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 3 : ℝ)), hm1s]
        have hneg1 : (-1 : ℝ) * ((k : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 3) = -(((k : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 3)) := by ring
        have := hih.2.1.2; rw [hsub_div, hnat] at this; rw [hneg1]; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 5 : ℝ)), hm1, one_mul]
        have := hih.2.2.1.1; rw [hadd_div, hnat] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 5 : ℝ)), hm1, one_mul]
        have := hih.2.2.1.2; rw [hadd_div, hnat] at this; linarith
      · rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2
    · have hm1 : (-1 : ℝ) ^ k = -1 := by
        have hk : k % 2 = 1 := by simp only [beq_iff_eq] at hev; omega
        obtain ⟨q, hq⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
        rw [hq, pow_succ, pow_mul]; norm_num
      have hm1s : (-1 : ℝ) ^ (k + 1) = 1 := by rw [pow_succ, hm1]; ring
      have hnat : ∀ n : Nat, ((Int.ofNat n : Int) : ℝ) = (n : ℝ) := fun n => by simp
      have hih := ih (k + 1) ((plo * x) >>> 56) (natCeilShift56 (phi * x))
        (flo - Int.ofNat (natCeilDiv phi (2 * k + 1))) (fhi - Int.ofNat (plo / (2 * k + 1)))
        (fplo + Int.ofNat ((plo * (k + 1)) / (2 * k + 3))) (fphi + Int.ofNat (natCeilDiv (phi * (k + 1)) (2 * k + 3)))
        (fpplo - Int.ofNat (natCeilDiv (phi * ((k + 2) * (k + 1))) (2 * k + 5))) (fpphi - Int.ofNat ((plo * ((k + 2) * (k + 1))) / (2 * k + 5)))
        hplo' hphi'
      dsimp only [matanPosSeries56, xr] at *; simp only [hev, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((x : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 1 : ℝ)), hm1]
        have hneg0 : (-1 : ℝ) * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 1) = -(((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 1)) := by ring
        have := hih.1.1; rw [hsub_div, hnat] at this; rw [hneg0]; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((x : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 1 : ℝ)), hm1]
        have hneg0 : (-1 : ℝ) * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 1) = -(((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 1)) := by ring
        have := hih.1.2; rw [hsub_div, hnat] at this; rw [hneg0]; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 3 : ℝ)), hm1s, one_mul]
        have := hih.2.1.1; rw [hadd_div, hnat] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 3 : ℝ)), hm1s, one_mul]
        have := hih.2.1.2; rw [hadd_div, hnat] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 5 : ℝ)), hm1]
        have hneg2 : (-1 : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 5) =
            -(((k : ℝ) + 2) * ((k : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 5)) := by ring
        have := hih.2.2.1.1; rw [hsub_div, hnat] at this; rw [hneg2]; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 5 : ℝ)), hm1]
        have hneg2 : (-1 : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 5) =
            -(((k : ℝ) + 2) * ((k : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 5)) := by ring
        have := hih.2.2.1.2; rw [hsub_div, hnat] at this; rw [hneg2]; linarith
      · rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2

private theorem matanNegSeries56_inv (rN : Nat) :
    ∀ (rem k plo phi : Nat) (flo fhi fplo fphi fpplo fpphi : Int),
      let rr : ℝ := (rN : ℝ) / (pSNat56 : ℝ)
      (plo : ℝ) / (pSNat56 : ℝ) ≤ rr ^ k → rr ^ k ≤ (phi : ℝ) / (pSNat56 : ℝ) →
      let res := matanNegSeries56 rN rem k plo phi flo fhi fplo fphi fpplo fpphi
      let s0 := ∑ j ∈ Finset.range rem, rr ^ (k + j) / (2 * (k + j : ℕ) + 1 : ℝ)
      let s1 := ∑ j ∈ Finset.range rem, ((k + j : ℕ) + 1 : ℝ) * rr ^ (k + j) / (2 * (k + j : ℕ) + 3 : ℝ)
      let s2 := ∑ j ∈ Finset.range rem, ((k + j : ℕ) + 2 : ℝ) * ((k + j : ℕ) + 1 : ℝ) * rr ^ (k + j) / (2 * (k + j : ℕ) + 5 : ℝ)
      ((res.1.1 : ℝ) / (pSNat56 : ℝ) ≤ (flo : ℝ) / (pSNat56 : ℝ) + s0 ∧ (fhi : ℝ) / (pSNat56 : ℝ) + s0 ≤ (res.1.2 : ℝ) / (pSNat56 : ℝ)) ∧
      ((res.2.1.1 : ℝ) / (pSNat56 : ℝ) ≤ (fplo : ℝ) / (pSNat56 : ℝ) - s1 ∧ (fphi : ℝ) / (pSNat56 : ℝ) - s1 ≤ (res.2.1.2 : ℝ) / (pSNat56 : ℝ)) ∧
      ((res.2.2.1.1 : ℝ) / (pSNat56 : ℝ) ≤ (fpplo : ℝ) / (pSNat56 : ℝ) + s2 ∧ (fpphi : ℝ) / (pSNat56 : ℝ) + s2 ≤ (res.2.2.1.2 : ℝ) / (pSNat56 : ℝ)) ∧
      rr ^ (k + rem) ≤ (res.2.2.2 : ℝ) / (pSNat56 : ℝ) := by
  intro rem; induction rem with
  | zero => intro k plo phi flo fhi fplo fphi fpplo fpphi rr _ hphi; simp [matanNegSeries56, hphi]
  | succ r ih =>
    intro k plo phi flo fhi fplo fphi fpplo fpphi rr hplo hphi
    have hrr_nn : 0 ≤ rr := by positivity
    have hplo' : (((plo * rN) >>> 56 : Nat) : ℝ) / (pSNat56 : ℝ) ≤ rr ^ (k + 1) := by
      rw [pow_succ]; exact natMulShift_le hplo (le_refl rr)
    have hphi' : rr ^ (k + 1) ≤ ((natCeilShift56 (phi * rN) : Nat) : ℝ) / (pSNat56 : ℝ) := by
      rw [pow_succ]; exact le_natMulCeilShift (pow_nonneg hrr_nn k) hrr_nn hphi (le_refl rr)
    have ht0l : ((plo / (2 * k + 1) : Nat) : ℝ) / (pSNat56 : ℝ) ≤ rr ^ k / (2 * (k : ℕ) + 1 : ℝ) := by
      simpa using natDiv_term_le (p := plo) (m := 1) (d := 2 * k + 1) (by omega) hplo
    have ht0h : rr ^ k / (2 * (k : ℕ) + 1 : ℝ) ≤ ((natCeilDiv phi (2 * k + 1) : Nat) : ℝ) / (pSNat56 : ℝ) := by
      simpa using term_le_natCeilDiv (p := phi) (m := 1) (d := 2 * k + 1) (by omega) hphi
    have ht1l : (((plo * (k + 1)) / (2 * k + 3) : Nat) : ℝ) / (pSNat56 : ℝ) ≤ ((k : ℕ) + 1 : ℝ) * rr ^ k / (2 * (k : ℕ) + 3 : ℝ) := by
      simpa using natDiv_term_le (p := plo) (m := k + 1) (d := 2 * k + 3) (by omega) hplo
    have ht1h : ((k : ℕ) + 1 : ℝ) * rr ^ k / (2 * (k : ℕ) + 3 : ℝ) ≤ ((natCeilDiv (phi * (k + 1)) (2 * k + 3) : Nat) : ℝ) / (pSNat56 : ℝ) := by
      simpa using term_le_natCeilDiv (p := phi) (m := k + 1) (d := 2 * k + 3) (by omega) hphi
    have ht2l : (((plo * ((k + 2) * (k + 1))) / (2 * k + 5) : Nat) : ℝ) / (pSNat56 : ℝ) ≤ ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * rr ^ k / (2 * (k : ℕ) + 5 : ℝ) := by
      simpa [mul_assoc] using natDiv_term_le (p := plo) (m := (k + 2) * (k + 1)) (d := 2 * k + 5) (by omega) hplo
    have ht2h : ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * rr ^ k / (2 * (k : ℕ) + 5 : ℝ) ≤ ((natCeilDiv (phi * ((k + 2) * (k + 1))) (2 * k + 5) : Nat) : ℝ) / (pSNat56 : ℝ) := by
      simpa [mul_assoc] using term_le_natCeilDiv (p := phi) (m := (k + 2) * (k + 1)) (d := 2 * k + 5) (by omega) hphi
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (r + 1), f (k + j) = f k + ∑ j ∈ Finset.range r, f (k + 1 + j) := by
      intro f; rw [Finset.sum_range_succ']; simp [add_comm, add_left_comm, add_assoc]
    have hadd_div : ∀ a b : Int, ((a + b : Int) : ℝ) / (pSNat56 : ℝ) = (a : ℝ) / (pSNat56 : ℝ) + (b : ℝ) / (pSNat56 : ℝ) := by
      intro a b; push_cast; ring
    have hsub_div : ∀ a b : Int, ((a - b : Int) : ℝ) / (pSNat56 : ℝ) = (a : ℝ) / (pSNat56 : ℝ) - (b : ℝ) / (pSNat56 : ℝ) := by
      intro a b; push_cast; ring
    have hih := ih (k + 1) ((plo * rN) >>> 56) (natCeilShift56 (phi * rN))
      (flo + Int.ofNat (plo / (2 * k + 1))) (fhi + Int.ofNat (natCeilDiv phi (2 * k + 1)))
      (fplo - Int.ofNat (natCeilDiv (phi * (k + 1)) (2 * k + 3))) (fphi - Int.ofNat ((plo * (k + 1)) / (2 * k + 3)))
      (fpplo + Int.ofNat ((plo * ((k + 2) * (k + 1))) / (2 * k + 5))) (fpphi + Int.ofNat (natCeilDiv (phi * ((k + 2) * (k + 1))) (2 * k + 5)))
      hplo' hphi'
    have hnat : ∀ n : Nat, ((Int.ofNat n : Int) : ℝ) = (n : ℝ) := fun n => by simp
    dsimp only [matanNegSeries56, rr] at *
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [hsplit (fun n => ((rN : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 1 : ℝ))]; have := hih.1.1; rw [hadd_div, hnat] at this; linarith
    · rw [hsplit (fun n => ((rN : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 1 : ℝ))]; have := hih.1.2; rw [hadd_div, hnat] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 1) * ((rN : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 3 : ℝ))]; have := hih.2.1.1; rw [hsub_div, hnat] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 1) * ((rN : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 3 : ℝ))]; have := hih.2.1.2; rw [hsub_div, hnat] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((rN : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 5 : ℝ))]; have := hih.2.2.1.1; rw [hadd_div, hnat] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 2) * ((n : ℝ) + 1) * ((rN : ℝ) / (pSNat56 : ℝ)) ^ n / (2 * n + 5 : ℝ))]; have := hih.2.2.1.2; rw [hadd_div, hnat] at this; linarith
    · rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2

theorem siMatanPt56_sound {x : Int} {fl fh fpl fph fppl fpph : Int}
    (h : siMatanPt56 x = some ((fl, fh), (fpl, fph), (fppl, fpph))) :
    let xr : ℝ := (x : ℝ) / (pSNat56 : ℝ)
    (-3 / 4 : ℝ) < xr ∧
    ((fl : ℝ) / (pSNat56 : ℝ) ≤ matan xr ∧ matan xr ≤ (fh : ℝ) / (pSNat56 : ℝ)) ∧
    ((fpl : ℝ) / (pSNat56 : ℝ) ≤ matanD xr ∧ matanD xr ≤ (fph : ℝ) / (pSNat56 : ℝ)) ∧
    ((fppl : ℝ) / (pSNat56 : ℝ) ≤ matanDD xr ∧ matanDD xr ≤ (fpph : ℝ) / (pSNat56 : ℝ)) := by
  have hpS := w6_pSNat_pos_R
  have hadd_div : ∀ a b : Int, ((a + b : Int) : ℝ) / (pSNat56 : ℝ) = (a : ℝ) / (pSNat56 : ℝ) + (b : ℝ) / (pSNat56 : ℝ) := by
    intro a b; push_cast; ring
  have hsub_div : ∀ a b : Int, ((a - b : Int) : ℝ) / (pSNat56 : ℝ) = (a : ℝ) / (pSNat56 : ℝ) - (b : ℝ) / (pSNat56 : ℝ) := by
    intro a b; push_cast; ring
  unfold siMatanPt56 at h
  by_cases hlow : x ≤ -threeQtrInt56
  · simp [hlow] at h
  · push Not at hlow
    have hxr_gt : (-3 / 4 : ℝ) < (x : ℝ) / (pSNat56 : ℝ) := by
      have hm34 : (threeQtrInt56 : ℝ) = (3 / 4 : ℝ) * (pSNat56 : ℝ) := by norm_num [threeQtrInt56, pSNat56]
      have hxR : -(threeQtrInt56 : ℝ) < (x : ℝ) := by exact_mod_cast hlow
      rw [lt_div_iff₀ hpS]; linarith
    simp only [decide_eq_false (not_le.mpr hlow), Bool.false_eq_true, ↓reduceIte] at h
    by_cases hz : x == 0
    · simp only [hz, ↓reduceIte, Option.some.injEq] at h
      rcases Prod.mk.inj h with ⟨h1, h23⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h23 with ⟨h2, h3⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      have hx0 : x = 0 := by simpa using hz
      subst hx0
      have hzr : ((0 : Int) : ℝ) / (pSNat56 : ℝ) = 0 := by simp
      refine ⟨hxr_gt, ?_, ?_, ?_⟩
      · rw [hzr, lkB_matan_zero, w6_pS56_eq, div_self (ne_of_gt hpS)]; exact ⟨le_refl _, le_refl _⟩
      · rw [hzr, matanD_zero]
        have hl := div_le_div_of_nonneg_right (ms_pFloorDiv_le (-pS56) 3 (by decide)) hpS.le
        have hh := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (-pS56) 3 (by decide)) hpS.le
        have heq : ((-pS56 : Int) : ℝ) / ((3 : Int) : ℝ) / (pSNat56 : ℝ) = -(1 / 3) := by
          push_cast; rw [w6_pS56_eq]; field_simp [ne_of_gt hpS]
        rw [heq] at hl hh; exact ⟨hl, hh⟩
      · rw [hzr, matanDD_zero]
        have hl := div_le_div_of_nonneg_right (ms_pFloorDiv_le (2 * pS56) 5 (by decide)) hpS.le
        have hh := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (2 * pS56) 5 (by decide)) hpS.le
        have heq : ((2 * pS56 : Int) : ℝ) / ((5 : Int) : ℝ) / (pSNat56 : ℝ) = 2 / 5 := by
          push_cast; rw [w6_pS56_eq]; field_simp [ne_of_gt hpS]
        rw [heq] at hl hh; exact ⟨hl, hh⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hposQ : (0 < x) ∧ (x ≤ qtrInt56)
      · have hcond : (decide (0 < x) && decide (x ≤ qtrInt56)) = true := by simp [hposQ.1, hposQ.2]
        simp only [hcond, ↓reduceIte, Option.some.injEq] at h
        rcases Prod.mk.inj h with ⟨h1, h23⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h23 with ⟨h2, h3⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
        have hxN_eq : ((x.toNat : Nat) : ℝ) = (x : ℝ) := by
          have : (x.toNat : Int) = x := Int.toNat_of_nonneg hposQ.1.le
          exact_mod_cast this
        have hxr_pos : (0 : ℝ) < (x : ℝ) / (pSNat56 : ℝ) := div_pos (by exact_mod_cast hposQ.1) hpS
        have hinv := matanPosSeries56_inv x.toNat 27 0 pSNat56 pSNat56 0 0 0 0 0 0
          (by simp [div_self (ne_of_gt hpS)]) (by simp [div_self (ne_of_gt hpS)])
        rw [hxN_eq] at hinv
        have hser := matan_pos_series_bounds (N := 26) (by decide) hxr_pos
        set res := matanPosSeries56 x.toNat 27 0 pSNat56 pSNat56 0 0 0 0 0 0
        have hphi : ((x : ℝ) / (pSNat56 : ℝ)) ^ 27 ≤ (res.2.2.2 : ℝ) / (pSNat56 : ℝ) := by simpa [res] using hinv.2.2.2
        have hS0 : (∑ k ∈ Finset.range 27, (-1 : ℝ) ^ k * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 1)) =
            (∑ j ∈ Finset.range 27, (-1 : ℝ) ^ (0 + j) * ((x : ℝ) / (pSNat56 : ℝ)) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 1)) := by simp
        have hS1 : (∑ k ∈ Finset.range 27, (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 3)) =
            (∑ j ∈ Finset.range 27, (-1 : ℝ) ^ (0 + j + 1) * (((0 + j : ℕ) : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 3)) := by simp
        have hS2 : (∑ k ∈ Finset.range 27, (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 5)) =
            (∑ j ∈ Finset.range 27, (-1 : ℝ) ^ (0 + j) * (((0 + j : ℕ) : ℝ) + 2) * (((0 + j : ℕ) : ℝ) + 1) * ((x : ℝ) / (pSNat56 : ℝ)) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 5)) := by simp
        refine ⟨hxr_gt, ?_, ?_, ?_⟩
        · rw [hsub_div]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
          have ht0 : ((x : ℝ) / (pSNat56 : ℝ)) ^ 27 / (55 : ℝ) ≤ (natCeilDiv res.2.2.2 55 : ℝ) / (pSNat56 : ℝ) := by
            simpa using term_le_natCeilDiv (p := res.2.2.2) (m := 1) (d := 55) (by decide) hphi
          have h0l := hinv.1.1; have h0h := hinv.1.2; simp only [Int.cast_zero, zero_div, zero_add] at h0l h0h
          have hs0l := hser.1.1; have hs0h := hser.1.2; rw [hS0] at hs0l hs0h; norm_num at hs0l hs0h
          exact ⟨by linarith only [h0l, ht0, hs0l], by linarith only [h0h, hs0h]⟩
        · rw [hadd_div]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
          have ht1 : (28 : ℝ) * ((x : ℝ) / (pSNat56 : ℝ)) ^ 27 / (57 : ℝ) ≤ (natCeilDiv (res.2.2.2 * 28) 57 : ℝ) / (pSNat56 : ℝ) := by
            simpa using term_le_natCeilDiv (p := res.2.2.2) (m := 28) (d := 57) (by decide) hphi
          have h1l := hinv.2.1.1; have h1h := hinv.2.1.2; simp only [Int.cast_zero, zero_div, zero_add] at h1l h1h
          have hs1l := hser.2.1.1; have hs1h := hser.2.1.2; rw [hS1] at hs1l hs1h; norm_num at hs1l hs1h
          exact ⟨by linarith only [h1l, hs1l], by linarith only [h1h, ht1, hs1h]⟩
        · rw [hsub_div]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
          have ht2 : (29 : ℝ) * (28 : ℝ) * ((x : ℝ) / (pSNat56 : ℝ)) ^ 27 / (59 : ℝ) ≤ (natCeilDiv (res.2.2.2 * 29 * 28) 59 : ℝ) / (pSNat56 : ℝ) := by
            have h1 := term_le_natCeilDiv (p := res.2.2.2) (m := 29 * 28) (d := 59) (by decide) hphi
            rw [← Nat.mul_assoc] at h1; linarith only [h1]
          have h2l := hinv.2.2.1.1; have h2h := hinv.2.2.1.2; simp only [Int.cast_zero, zero_div, zero_add] at h2l h2h
          have hs2l := hser.2.2.1; have hs2h := hser.2.2.2; rw [hS2] at hs2l hs2h; norm_num at hs2l hs2h
          exact ⟨by linarith only [h2l, ht2, hs2l], by linarith only [h2h, hs2h]⟩
      · have hcond : (decide (0 < x) && decide (x ≤ qtrInt56)) = false := by
          by_cases h1 : 0 < x
          · have h2 : ¬ (x ≤ qtrInt56) := fun hle => hposQ ⟨h1, hle⟩; simp [h1, h2]
          · simp [h1]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hneg : x < 0
        · simp only [decide_eq_true hneg, ↓reduceIte, Option.some.injEq] at h
          rcases Prod.mk.inj h with ⟨h1, h23⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases Prod.mk.inj h23 with ⟨h2, h3⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          set rN := (-x).toNat
          set omr := pSNat56 - rN
          set N : Nat := if decide (rN ≤ qtrNat56) then 26 else if decide (rN ≤ halfNat56) then 50 else 110
          have hrN_I : (rN : Int) = -x := Int.toNat_of_nonneg (by omega)
          have hrN_pos : 0 < rN := by omega
          have hrN_lt : rN < pSNat56 := by
            have : threeQtrInt56 < (pSNat56 : Int) := by decide
            omega
          have homr_pos : 0 < omr := by omega
          have hrr_pos : (0 : ℝ) < (rN : ℝ) / (pSNat56 : ℝ) := div_pos (by exact_mod_cast hrN_pos) hpS
          have hrr_lt1 : (rN : ℝ) / (pSNat56 : ℝ) < 1 := by
            rw [div_lt_one hpS]; exact_mod_cast hrN_lt
          have hx_eq : (x : ℝ) / (pSNat56 : ℝ) = -((rN : ℝ) / (pSNat56 : ℝ)) := by
            have : (x : ℝ) = -(rN : ℝ) := by
              have : ((rN : Int) : ℝ) = ((-x : Int) : ℝ) := congrArg (fun z : Int => (z : ℝ)) hrN_I
              push_cast at this; linarith
            rw [this, neg_div]
          have hinv := matanNegSeries56_inv rN (N + 1) 0 pSNat56 pSNat56 0 0 0 0 0 0
            (by simp [div_self (ne_of_gt hpS)]) (by simp [div_self (ne_of_gt hpS)])
          have hser := matan_neg_series_bounds N hrr_pos hrr_lt1
          set res := matanNegSeries56 rN (N + 1) 0 pSNat56 pSNat56 0 0 0 0 0 0
          have hphi : ((rN : ℝ) / (pSNat56 : ℝ)) ^ (N + 1) ≤ (res.2.2.2 : ℝ) / (pSNat56 : ℝ) := by simpa [res] using hinv.2.2.2
          have homr_eq : (omr : ℝ) / (pSNat56 : ℝ) = (1 : ℝ) - (rN : ℝ) / (pSNat56 : ℝ) := by
            dsimp only [omr]; rw [Nat.cast_sub hrN_lt.le, sub_div, div_self (ne_of_gt hpS)]
          have h1mr_pos : (0 : ℝ) < (1 : ℝ) - (rN : ℝ) / (pSNat56 : ℝ) := by linarith
          have hdiv_omr : ∀ (a : Nat) (v : ℝ), v ≤ (a : ℝ) / (pSNat56 : ℝ) →
              v / ((1 : ℝ) - (rN : ℝ) / (pSNat56 : ℝ)) ≤ (natCeilDiv (a <<< 56) omr : ℝ) / (pSNat56 : ℝ) := by
            intro a v hva
            have hc := div_le_div_of_nonneg_right (w6_le_natCeilDiv (a <<< 56) omr homr_pos) hpS.le
            have h1 : v / ((1 : ℝ) - (rN : ℝ) / (pSNat56 : ℝ)) ≤ ((a : ℝ) / (pSNat56 : ℝ)) / ((omr : ℝ) / (pSNat56 : ℝ)) := by
              rw [homr_eq]; exact div_le_div_of_nonneg_right hva h1mr_pos.le
            have h2 : ((a : ℝ) / (pSNat56 : ℝ)) / ((omr : ℝ) / (pSNat56 : ℝ)) =
                ((a <<< 56 : Nat) : ℝ) / (omr : ℝ) / (pSNat56 : ℝ) := by
              rw [w6_shiftLeft56]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (omr : ℝ) by exact_mod_cast homr_pos)]
            rw [h2] at h1; exact le_trans h1 hc
          set tail1 := natCeilDiv (res.2.2.2 <<< 56) omr
          set tail2 := natCeilDiv (tail1 <<< 56) omr
          set tail3 := natCeilDiv (tail2 <<< 56) omr
          have ht1_bd : ((rN : ℝ) / (pSNat56 : ℝ)) ^ (N + 1) / ((1 : ℝ) - (rN : ℝ) / (pSNat56 : ℝ)) ≤ (tail1 : ℝ) / (pSNat56 : ℝ) :=
            hdiv_omr res.2.2.2 (((rN : ℝ) / (pSNat56 : ℝ)) ^ (N + 1)) hphi
          have ht2_bd : ((rN : ℝ) / (pSNat56 : ℝ)) ^ (N + 1) / ((1 : ℝ) - (rN : ℝ) / (pSNat56 : ℝ)) ^ 2 ≤ (tail2 : ℝ) / (pSNat56 : ℝ) := by
            rw [sq, ← div_div]; exact hdiv_omr tail1 _ ht1_bd
          have ht3_bd : ((rN : ℝ) / (pSNat56 : ℝ)) ^ (N + 1) / ((1 : ℝ) - (rN : ℝ) / (pSNat56 : ℝ)) ^ 3 ≤ (tail3 : ℝ) / (pSNat56 : ℝ) := by
            rw [show ((1 : ℝ) - (rN : ℝ) / (pSNat56 : ℝ)) ^ 3 = ((1 : ℝ) - (rN : ℝ) / (pSNat56 : ℝ)) ^ 2 * ((1 : ℝ) - (rN : ℝ) / (pSNat56 : ℝ)) by ring, ← div_div]
            exact hdiv_omr tail2 _ ht2_bd
          have hS0 : (∑ k ∈ Finset.range (N + 1), ((rN : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 1)) =
              (∑ j ∈ Finset.range (N + 1), ((rN : ℝ) / (pSNat56 : ℝ)) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 1)) := by simp
          have hS1 : (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * ((rN : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 3)) =
              (∑ j ∈ Finset.range (N + 1), (((0 + j : ℕ) : ℝ) + 1) * ((rN : ℝ) / (pSNat56 : ℝ)) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 3)) := by simp
          have hS2 : (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((rN : ℝ) / (pSNat56 : ℝ)) ^ k / (2 * (k : ℝ) + 5)) =
              (∑ j ∈ Finset.range (N + 1), (((0 + j : ℕ) : ℝ) + 2) * (((0 + j : ℕ) : ℝ) + 1) * ((rN : ℝ) / (pSNat56 : ℝ)) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 5)) := by simp
          refine ⟨hxr_gt, ?_, ?_, ?_⟩
          · rw [hx_eq, hadd_div]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
            have h0l := hinv.1.1; have h0h := hinv.1.2; simp only [Int.cast_zero, zero_div, zero_add] at h0l h0h
            have htb : ((rN : ℝ) / (pSNat56 : ℝ)) ^ (N + 1) / ((1 - (rN : ℝ) / (pSNat56 : ℝ)) * (2 * ((N + 1 : ℕ) : ℝ) + 1)) ≤
                (natCeilDiv tail1 (2 * (N + 1) + 1) : ℝ) / (pSNat56 : ℝ) := by
              rw [← div_div]
              have h1 := term_le_natCeilDiv (p := tail1) (m := 1) (d := 2 * (N + 1) + 1) (by omega) ht1_bd
              push_cast at h1 ⊢; simpa [one_mul] using h1
            have hs0l := hser.1.1; have hs0h := hser.1.2
            exact ⟨by linarith only [h0l, hs0l], by linarith only [h0h, htb, hs0h]⟩
          · rw [hx_eq, hsub_div]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
            have h1l := hinv.2.1.1; have h1h := hinv.2.1.2; simp only [Int.cast_zero, zero_div, zero_sub, zero_add] at h1l h1h
            have htb : (((N + 1 : ℕ) : ℝ) + 1) * ((rN : ℝ) / (pSNat56 : ℝ)) ^ (N + 1) /
                ((1 - (rN : ℝ) / (pSNat56 : ℝ)) ^ 2 * (2 * ((N + 1 : ℕ) : ℝ) + 3)) ≤
                (natCeilDiv (tail2 * (N + 1 + 1)) (2 * (N + 1) + 3) : ℝ) / (pSNat56 : ℝ) := by
              rw [mul_div_assoc, ← div_div, ← mul_div_assoc]
              have h1 := term_le_natCeilDiv (p := tail2) (m := N + 1 + 1) (d := 2 * (N + 1) + 3) (by omega) ht2_bd
              push_cast at h1 ⊢; exact h1
            have hs1l := hser.2.1.1; have hs1h := hser.2.1.2
            exact ⟨by linarith only [h1l, htb, hs1l], by linarith only [h1h, hs1h]⟩
          · rw [hx_eq, hadd_div]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
            have h2l := hinv.2.2.1.1; have h2h := hinv.2.2.1.2; simp only [Int.cast_zero, zero_div, zero_add] at h2l h2h
            have htb : (((N + 1 : ℕ) : ℝ) + 2) * (((N + 1 : ℕ) : ℝ) + 1) * ((rN : ℝ) / (pSNat56 : ℝ)) ^ (N + 1) /
                ((1 - (rN : ℝ) / (pSNat56 : ℝ)) ^ 3 * (2 * ((N + 1 : ℕ) : ℝ) + 5)) ≤
                (natCeilDiv (tail3 * (N + 1 + 2) * (N + 1 + 1)) (2 * (N + 1) + 5) : ℝ) / (pSNat56 : ℝ) := by
              rw [mul_div_assoc, ← div_div, ← mul_div_assoc]
              have h1 := term_le_natCeilDiv (p := tail3) (m := (N + 1 + 2) * (N + 1 + 1)) (d := 2 * (N + 1) + 5) (by omega) ht3_bd
              rw [← Nat.mul_assoc] at h1; push_cast at h1 ⊢; simpa [mul_assoc] using h1
            have hs2l := hser.2.2.1; have hs2h := hser.2.2.2
            exact ⟨by linarith only [h2l, hs2l], by linarith only [h2h, htb, hs2h]⟩
        · -- Case B: x > 1/4 using 1-step `natSqrt56` + `FlatCoreV2` `atanLoNonNeg56`/`atanHiNonNeg56`!
          simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte] at h
          have hx_pos : 0 < x := by
            have hne : x ≠ 0 := fun h0 => hz (by simp [h0])
            omega
          set xN := x.toNat
          have hxN_eq : ((xN : Nat) : ℝ) = (x : ℝ) := by
            have : (xN : Int) = x := Int.toNat_of_nonneg hx_pos.le
            exact_mod_cast this
          cases hsq : natSqrt56 xN with
          | none => simp [hsq] at h
          | some sp =>
            rcases sp with ⟨slo, shi⟩; simp only [hsq] at h
            generalize hatlo_def : atanLoNonNeg56 slo = atlo at h
            generalize hathi_def : atanHiNonNeg56 shi = athi at h
            split at h
            · rename_i hpos_d
              injection h with hp
              rcases Prod.mk.inj hp with ⟨h1, h23⟩; rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
              rcases Prod.mk.inj h23 with ⟨h2, h3⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos_d
              obtain ⟨hfx2Lo_pos, hopx2Lo_pos⟩ := hpos_d
              set xr : ℝ := (x : ℝ) / (pSNat56 : ℝ)
              have hxr_pos : 0 < xr := div_pos (by exact_mod_cast hx_pos) hpS
              have hxr_eqN : xr = (xN : ℝ) / (pSNat56 : ℝ) := by simp [xr, hxN_eq]
              obtain ⟨hxN_pos, hslo_pos, hslo_le, hle_shi⟩ := natSqrt56_sound hsq
              rw [← hxr_eqN] at hslo_le hle_shi
              have hs_pos : 0 < Real.sqrt xr := Real.sqrt_pos.mpr hxr_pos
              have hshi_pos : 0 < shi := by
                have h1 : (0 : ℝ) < (shi : ℝ) / (pSNat56 : ℝ) := lt_of_lt_of_le hs_pos hle_shi
                have h2 : (0 : ℝ) < (shi : ℝ) := (div_pos_iff_of_pos_right hpS).mp h1
                exact_mod_cast h2
              have hatlo_R : (atlo : ℝ) / (pSNat56 : ℝ) ≤ Real.arctan (Real.sqrt xr) := by
                rw [← hatlo_def]; exact le_trans (V2Sound.atanLoNonNeg56_le slo) (Real.arctan_mono hslo_le)
              have hathi_R : Real.arctan (Real.sqrt xr) ≤ (athi : ℝ) / (pSNat56 : ℝ) := by
                rw [← hathi_def]; exact le_trans (Real.arctan_mono hle_shi) (V2Sound.atanHiNonNeg56_ge shi)
              have hmat_eq : matan xr = Real.arctan (Real.sqrt xr) / Real.sqrt xr := by
                unfold matan; rw [if_neg (ne_of_gt hxr_pos), if_pos hxr_pos]
              set flo : Int := Int.ofNat ((atlo <<< 56) / shi)
              set fhi : Int := Int.ofNat (natCeilDiv (athi <<< 56) slo)
              have hflo_le : (flo : ℝ) / (pSNat56 : ℝ) ≤ matan xr := by
                have hfl := div_le_div_of_nonneg_right (w6_natDiv_le (atlo <<< 56) shi hshi_pos) hpS.le
                have h1 : ((atlo <<< 56 : Nat) : ℝ) / (shi : ℝ) / (pSNat56 : ℝ) = ((atlo : ℝ) / (pSNat56 : ℝ)) / ((shi : ℝ) / (pSNat56 : ℝ)) := by
                  rw [w6_shiftLeft56]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (shi : ℝ) by exact_mod_cast hshi_pos)]
                rw [h1] at hfl; rw [hmat_eq]
                have h2 : ((atlo : ℝ) / (pSNat56 : ℝ)) / ((shi : ℝ) / (pSNat56 : ℝ)) ≤ Real.arctan (Real.sqrt xr) / Real.sqrt xr := by
                  rw [div_le_div_iff₀ (div_pos (by exact_mod_cast hshi_pos) hpS) hs_pos]
                  exact mul_le_mul hatlo_R hle_shi hs_pos.le (Real.arctan_pos.mpr hs_pos).le
                dsimp only [flo]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
                exact le_trans hfl h2
              have hfhi_ge : matan xr ≤ (fhi : ℝ) / (pSNat56 : ℝ) := by
                have hcl := div_le_div_of_nonneg_right (w6_le_natCeilDiv (athi <<< 56) slo hslo_pos) hpS.le
                have h1 : ((athi <<< 56 : Nat) : ℝ) / (slo : ℝ) / (pSNat56 : ℝ) = ((athi : ℝ) / (pSNat56 : ℝ)) / ((slo : ℝ) / (pSNat56 : ℝ)) := by
                  rw [w6_shiftLeft56]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (slo : ℝ) by exact_mod_cast hslo_pos)]
                rw [h1] at hcl; rw [hmat_eq]
                have h2 : Real.arctan (Real.sqrt xr) / Real.sqrt xr ≤ ((athi : ℝ) / (pSNat56 : ℝ)) / ((slo : ℝ) / (pSNat56 : ℝ)) := by
                  rw [div_le_div_iff₀ hs_pos (div_pos (by exact_mod_cast hslo_pos) hpS)]
                  exact mul_le_mul hathi_R hslo_le (by positivity) (le_trans (Real.arctan_pos.mpr hs_pos).le hathi_R)
                dsimp only [fhi]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
                exact le_trans h2 hcl
              set opx := pSNat56 + xN
              have hopx_pos : 0 < opx := by omega
              have hopx_eq : (opx : ℝ) / (pSNat56 : ℝ) = 1 + xr := by
                rw [hxr_eqN]; dsimp only [opx]; push_cast; rw [add_div, div_self (ne_of_gt hpS)]
              set invLo : Int := Int.ofNat ((pSNat56 <<< 56) / opx)
              set invHi : Int := Int.ofNat (natCeilDiv (pSNat56 <<< 56) opx)
              have hinvLo : (invLo : ℝ) / (pSNat56 : ℝ) ≤ 1 / (1 + xr) := by
                have hfl := div_le_div_of_nonneg_right (w6_natDiv_le (pSNat56 <<< 56) opx hopx_pos) hpS.le
                have h1 : ((pSNat56 <<< 56 : Nat) : ℝ) / (opx : ℝ) / (pSNat56 : ℝ) = 1 / (1 + xr) := by
                  rw [← hopx_eq, w6_shiftLeft56]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (opx : ℝ) by exact_mod_cast hopx_pos)]
                rw [h1] at hfl; dsimp only [invLo]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; exact hfl
              have hinvHi : 1 / (1 + xr) ≤ (invHi : ℝ) / (pSNat56 : ℝ) := by
                have hcl := div_le_div_of_nonneg_right (w6_le_natCeilDiv (pSNat56 <<< 56) opx hopx_pos) hpS.le
                have h1 : ((pSNat56 <<< 56 : Nat) : ℝ) / (opx : ℝ) / (pSNat56 : ℝ) = 1 / (1 + xr) := by
                  rw [← hopx_eq, w6_shiftLeft56]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (opx : ℝ) by exact_mod_cast hopx_pos)]
                rw [h1] at hcl; dsimp only [invHi]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; exact hcl
              set twoXN := 2 * xN; set twoX : Int := Int.ofNat twoXN
              have htwoXN_pos : 0 < twoXN := Nat.mul_pos (by decide : 0 < 2) hxN_pos
              have htwoX_pos : (0 : Int) < twoX := Int.ofNat_lt.mpr htwoXN_pos
              have htwoX_eq : (twoX : ℝ) / (pSNat56 : ℝ) = 2 * xr := by
                rw [hxr_eqN]; dsimp only [twoX, twoXN]; rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]; ring
              have hfp_lo : (pFloorDiv ((invLo - fhi) * pS56) twoX : ℝ) / (pSNat56 : ℝ) ≤ matanD xr := by
                rw [matanD_of_ne (ne_of_gt hxr_pos)]
                have hfl := div_le_div_of_nonneg_right (ms_pFloorDiv_le ((invLo - fhi) * pS56) twoX htwoX_pos) hpS.le
                have h1 : (((invLo - fhi) * pS56 : Int) : ℝ) / (twoX : ℝ) / (pSNat56 : ℝ) =
                    ((invLo : ℝ) / (pSNat56 : ℝ) - (fhi : ℝ) / (pSNat56 : ℝ)) / (2 * xr) := by
                  rw [← htwoX_eq]; push_cast; rw [w6_pS56_eq]
                  field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (twoX : ℝ) by exact_mod_cast htwoX_pos)]
                rw [h1] at hfl
                exact le_trans hfl (by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith only [hinvLo, hfhi_ge]) (by positivity))
              have hfp_hi : matanD xr ≤ (pCeilDiv ((invHi - flo) * pS56) twoX : ℝ) / (pSNat56 : ℝ) := by
                rw [matanD_of_ne (ne_of_gt hxr_pos)]
                have hcl := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv ((invHi - flo) * pS56) twoX htwoX_pos) hpS.le
                have h1 : (((invHi - flo) * pS56 : Int) : ℝ) / (twoX : ℝ) / (pSNat56 : ℝ) =
                    ((invHi : ℝ) / (pSNat56 : ℝ) - (flo : ℝ) / (pSNat56 : ℝ)) / (2 * xr) := by
                  rw [← htwoX_eq]; push_cast; rw [w6_pS56_eq]
                  field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (twoX : ℝ) by exact_mod_cast htwoX_pos)]
                rw [h1] at hcl
                exact le_trans (by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith only [hinvHi, hflo_le]) (by positivity)) hcl
              -- f''(xr) = (3*matan xr - (3+5*xr)/(1+xr)^2) / (4*xr^2)
              set opx2Lo := (opx * opx) >>> 56; set opx2Hi := natCeilShift56 (opx * opx)
              have hopx2Lo_le : (opx2Lo : ℝ) / (pSNat56 : ℝ) ≤ (1 + xr) ^ 2 := by
                rw [sq, ← hopx_eq]; exact natMulShift_le (le_refl _) (le_refl _)
              have hopx2Hi_ge : (1 + xr) ^ 2 ≤ (opx2Hi : ℝ) / (pSNat56 : ℝ) := by
                rw [sq, ← hopx_eq]; exact le_natMulCeilShift (by positivity) (by positivity) (le_refl _) (le_refl _)
              have hopx2Hi_pos : 0 < opx2Hi := by
                have : (0 : ℝ) < (opx2Hi : ℝ) / (pSNat56 : ℝ) := lt_of_lt_of_le (by positivity) hopx2Hi_ge
                exact_mod_cast (div_pos_iff_of_pos_right hpS).mp this
              set num35 := 3 * pSNat56 + 5 * xN
              have hnum35_eq : (num35 : ℝ) / (pSNat56 : ℝ) = 3 + 5 * xr := by
                rw [hxr_eqN]; dsimp only [num35]; push_cast; field_simp [ne_of_gt hpS]
              set qLo : Int := Int.ofNat ((num35 <<< 56) / opx2Hi)
              set qHi : Int := Int.ofNat (natCeilDiv (num35 <<< 56) opx2Lo)
              have hqLo : (qLo : ℝ) / (pSNat56 : ℝ) ≤ (3 + 5 * xr) / (1 + xr) ^ 2 := by
                have hfl := div_le_div_of_nonneg_right (w6_natDiv_le (num35 <<< 56) opx2Hi hopx2Hi_pos) hpS.le
                have h1 : ((num35 <<< 56 : Nat) : ℝ) / (opx2Hi : ℝ) / (pSNat56 : ℝ) = (3 + 5 * xr) / ((opx2Hi : ℝ) / (pSNat56 : ℝ)) := by
                  rw [← hnum35_eq, w6_shiftLeft56]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (opx2Hi : ℝ) by exact_mod_cast hopx2Hi_pos)]
                rw [h1] at hfl
                dsimp only [qLo]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
                exact le_trans hfl (div_le_div_of_nonneg_left (by positivity) (by positivity) hopx2Hi_ge)
              have hqHi : (3 + 5 * xr) / (1 + xr) ^ 2 ≤ (qHi : ℝ) / (pSNat56 : ℝ) := by
                have hcl := div_le_div_of_nonneg_right (w6_le_natCeilDiv (num35 <<< 56) opx2Lo hopx2Lo_pos) hpS.le
                have h1 : ((num35 <<< 56 : Nat) : ℝ) / (opx2Lo : ℝ) / (pSNat56 : ℝ) = (3 + 5 * xr) / ((opx2Lo : ℝ) / (pSNat56 : ℝ)) := by
                  rw [← hnum35_eq, w6_shiftLeft56]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (opx2Lo : ℝ) by exact_mod_cast hopx2Lo_pos)]
                rw [h1] at hcl
                dsimp only [qHi]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
                exact le_trans (div_le_div_of_nonneg_left (by positivity) (div_pos (by exact_mod_cast hopx2Lo_pos) hpS) hopx2Lo_le) hcl
              set nlo := 3 * flo - qHi; set nhi := 3 * fhi - qLo
              have hnlo_le : (nlo : ℝ) / (pSNat56 : ℝ) ≤ 3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2 := by
                dsimp only [nlo]; push_cast; rw [sub_div, mul_div_assoc]; linarith only [hflo_le, hqHi]
              have hnhi_ge : 3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2 ≤ (nhi : ℝ) / (pSNat56 : ℝ) := by
                dsimp only [nhi]; push_cast; rw [sub_div, mul_div_assoc]; linarith only [hfhi_ge, hqLo]
              set fx2Lo : Int := Int.ofNat ((twoXN * twoXN) >>> 56)
              set fx2Hi : Int := Int.ofNat (natCeilShift56 (twoXN * twoXN))
              have hfx2_lo : (fx2Lo : ℝ) / (pSNat56 : ℝ) ≤ 4 * xr ^ 2 := by
                have h1 : (twoXN : ℝ) / (pSNat56 : ℝ) = 2 * xr := by
                  rw [hxr_eqN]; dsimp only [twoXN]; push_cast; ring
                have h2 := natMulShift_le (a := twoXN) (b := twoXN) (le_of_eq h1) (le_of_eq h1)
                have h3 : 2 * xr * (2 * xr) = 4 * xr ^ 2 := by ring
                rw [h3] at h2; dsimp only [fx2Lo]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; exact h2
              have hfx2_hi : 4 * xr ^ 2 ≤ (fx2Hi : ℝ) / (pSNat56 : ℝ) := by
                have h1 : (twoXN : ℝ) / (pSNat56 : ℝ) = 2 * xr := by
                  rw [hxr_eqN]; dsimp only [twoXN]; push_cast; ring
                have h2 := le_natMulCeilShift (a := twoXN) (b := twoXN) (by positivity) (by positivity) (le_of_eq h1.symm) (le_of_eq h1.symm)
                have h3 : 2 * xr * (2 * xr) = 4 * xr ^ 2 := by ring
                rw [h3] at h2; dsimp only [fx2Hi]; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; exact h2
              have hfx2Hi_pos : (0 : Int) < fx2Hi := by
                have : (0 : ℝ) < (fx2Hi : ℝ) / (pSNat56 : ℝ) := lt_of_lt_of_le (by positivity) hfx2_hi
                exact_mod_cast (div_pos_iff_of_pos_right hpS).mp this
              have hmatDD_eq : matanDD xr = (3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2) / (4 * xr ^ 2) := by
                rw [matanDD_of_ne (ne_of_gt hxr_pos)]
                have hne : 1 + xr ≠ 0 := by linarith
                have h4x : 4 * xr ^ 2 ≠ 0 := by positivity
                field_simp [hne, h4x]; ring
              refine ⟨hxr_gt, ⟨hflo_le, hfhi_ge⟩, ⟨hfp_lo, hfp_hi⟩, ?_⟩
              rw [hmatDD_eq]; constructor
              · by_cases hn : 0 ≤ nlo
                · simp only [decide_eq_true hn, ↓reduceIte]
                  have hfl := div_le_div_of_nonneg_right (ms_pFloorDiv_le (nlo * pS56) fx2Hi hfx2Hi_pos) hpS.le
                  have h1 : ((nlo * pS56 : Int) : ℝ) / (fx2Hi : ℝ) / (pSNat56 : ℝ) = ((nlo : ℝ) / (pSNat56 : ℝ)) / ((fx2Hi : ℝ) / (pSNat56 : ℝ)) := by
                    push_cast; rw [w6_pS56_eq]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (fx2Hi : ℝ) by exact_mod_cast hfx2Hi_pos)]
                  rw [h1] at hfl
                  exact le_trans hfl (le_trans (div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hn) hpS.le) (by positivity) hfx2_hi)
                    (div_le_div_of_nonneg_right hnlo_le (by positivity)))
                · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]; push Not at hn
                  have hfl := div_le_div_of_nonneg_right (ms_pFloorDiv_le (nlo * pS56) fx2Lo hfx2Lo_pos) hpS.le
                  have h1 : ((nlo * pS56 : Int) : ℝ) / (fx2Lo : ℝ) / (pSNat56 : ℝ) = ((nlo : ℝ) / (pSNat56 : ℝ)) / ((fx2Lo : ℝ) / (pSNat56 : ℝ)) := by
                    push_cast; rw [w6_pS56_eq]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (fx2Lo : ℝ) by exact_mod_cast hfx2Lo_pos)]
                  rw [h1] at hfl
                  have hstep : ((nlo : ℝ) / (pSNat56 : ℝ)) / ((fx2Lo : ℝ) / (pSNat56 : ℝ)) ≤ ((nlo : ℝ) / (pSNat56 : ℝ)) / (4 * xr ^ 2) := by
                    rw [div_le_div_iff₀ (div_pos (by exact_mod_cast hfx2Lo_pos) hpS) (by positivity)]
                    have hnR : (nlo : ℝ) / (pSNat56 : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hpS
                    nlinarith only [hfx2_lo, hnR]
                  exact le_trans hfl (le_trans hstep (div_le_div_of_nonneg_right hnlo_le (by positivity)))
              · by_cases hn : 0 ≤ nhi
                · simp only [decide_eq_true hn, ↓reduceIte]
                  have hcl := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (nhi * pS56) fx2Lo hfx2Lo_pos) hpS.le
                  have h1 : ((nhi * pS56 : Int) : ℝ) / (fx2Lo : ℝ) / (pSNat56 : ℝ) = ((nhi : ℝ) / (pSNat56 : ℝ)) / ((fx2Lo : ℝ) / (pSNat56 : ℝ)) := by
                    push_cast; rw [w6_pS56_eq]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (fx2Lo : ℝ) by exact_mod_cast hfx2Lo_pos)]
                  rw [h1] at hcl
                  exact le_trans (div_le_div_of_nonneg_right hnhi_ge (by positivity))
                    (le_trans (div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hn) hpS.le) (div_pos (by exact_mod_cast hfx2Lo_pos) hpS) hfx2_lo) hcl)
                · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]; push Not at hn
                  have hcl := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (nhi * pS56) fx2Hi hfx2Hi_pos) hpS.le
                  have h1 : ((nhi * pS56 : Int) : ℝ) / (fx2Hi : ℝ) / (pSNat56 : ℝ) = ((nhi : ℝ) / (pSNat56 : ℝ)) / ((fx2Hi : ℝ) / (pSNat56 : ℝ)) := by
                    push_cast; rw [w6_pS56_eq]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (fx2Hi : ℝ) by exact_mod_cast hfx2Hi_pos)]
                  rw [h1] at hcl
                  have hstep : ((nhi : ℝ) / (pSNat56 : ℝ)) / (4 * xr ^ 2) ≤ ((nhi : ℝ) / (pSNat56 : ℝ)) / ((fx2Hi : ℝ) / (pSNat56 : ℝ)) := by
                    rw [div_le_div_iff₀ (by positivity) (div_pos (by exact_mod_cast hfx2Hi_pos) hpS)]
                    have hnR : (nhi : ℝ) / (pSNat56 : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hpS
                    nlinarith only [hfx2_hi, hnR]
                  exact le_trans (div_le_div_of_nonneg_right hnhi_ge (by positivity)) (le_trans hstep hcl)
            · cases h

theorem siMatanInterval56_sound {V F Fp Fpp : SI}
    (h : siMatanInterval56 V = some (F, Fp, Fpp)) :
    (-3 / 4 : ℝ) < ((siToFQI V).lo : ℝ) / (pSNat56 : ℝ) ∧
    (∀ t : ℝ, V2Sound.siMem V t →
      V2Sound.siMem F (matan t) ∧
      V2Sound.siMem Fp (matanD t) ∧
      V2Sound.siMem Fpp (matanDD t)) := by
  unfold siMatanInterval56 at h
  dsimp only at h
  by_cases hord : (siToFQI V).hi < (siToFQI V).lo
  · simp [hord] at h
  · push Not at hord
    simp only [decide_eq_false (not_lt.mpr hord), Bool.false_eq_true, ↓reduceIte] at h
    cases ha : siMatanPt56 (siToFQI V).lo with
    | none => simp [ha] at h
    | some pa =>
      rcases pa with ⟨⟨faLo, faHi⟩, ⟨fpaLo, fpaHi⟩, ⟨fppaLo, fppaHi⟩⟩
      cases hb : siMatanPt56 (siToFQI V).hi with
      | none => simp [ha, hb] at h
      | some pb =>
        rcases pb with ⟨⟨fbLo, fbHi⟩, ⟨fpbLo, fpbHi⟩, ⟨fppbLo, fppbHi⟩⟩
        simp only [ha, hb] at h
        split at h
        · injection h with hp
          rcases Prod.mk.inj hp with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
          obtain ⟨ha_gt, hfa, hfpa, hfppa⟩ := siMatanPt56_sound ha
          obtain ⟨hb_gt, hfb, hfpb, hfppb⟩ := siMatanPt56_sound hb
          refine ⟨ha_gt, fun t ht => ?_⟩
          obtain ⟨hlo_t, ht_hi⟩ := w6_siToFQI_mem ht
          have hm1_a : (-1 : ℝ) < ((siToFQI V).lo : ℝ) / (pSNat56 : ℝ) := by linarith
          have hm1_t : (-1 : ℝ) < t := by linarith
          have hm1_b : (-1 : ℝ) < ((siToFQI V).hi : ℝ) / (pSNat56 : ℝ) := by linarith
          refine ⟨w6_siMem_intBoundsToSI ?_ ?_, w6_siMem_intBoundsToSI ?_ ?_, w6_siMem_intBoundsToSI ?_ ?_⟩
          · exact le_trans hfb.1 (nb12w_matan_strictAntiOn.antitoneOn (Set.mem_Ioi.mpr hm1_t) (Set.mem_Ioi.mpr hm1_b) ht_hi)
          · exact le_trans (nb12w_matan_strictAntiOn.antitoneOn (Set.mem_Ioi.mpr hm1_a) (Set.mem_Ioi.mpr hm1_t) hlo_t) hfa.2
          · exact le_trans hfpa.1 (lkB_matanD_monotoneOn hm1_a hm1_t hlo_t)
          · exact le_trans (lkB_matanD_monotoneOn hm1_t hm1_b ht_hi) hfpb.2
          · exact le_trans hfppb.1 (lkB_matanDD_antitoneOn hm1_t hm1_b ht_hi)
          · exact le_trans (lkB_matanDD_antitoneOn hm1_a hm1_t hlo_t) hfppa.2
        · cases h

private theorem contDiffAt_matan_gt_neg1 {t : ℝ} (ht : (-1 : ℝ) < t) :
    ContDiffAt ℝ 2 matan t := by
  have hcontDD_on : ContinuousOn matanDD (Set.Ioi (-1 : ℝ)) := by
    intro y hy
    have hcontAt : ContinuousAt matanDD y := by
      by_cases hy0 : y = 0
      · subst hy0; exact lkB_matanDD_continuousAt_zero
      · have hne : ∀ᶠ z in nhds y, z ≠ 0 := isOpen_ne.mem_nhds hy0
        have hgt : ∀ᶠ z in nhds y, (-1 : ℝ) < z := isOpen_Ioi.mem_nhds hy
        have heq : matanDD =ᶠ[nhds y] fun z => (3 * matan z - (3 + 5 * z) / (1 + z) ^ 2) / (4 * z ^ 2) :=
          (hne.and hgt).mono (fun z ⟨hz0, hzgt⟩ => by
            rw [matanDD_of_ne hz0]
            have h1 : 1 + z ≠ 0 := by linarith
            have h4 : 4 * z ^ 2 ≠ 0 := by positivity
            field_simp [h4, h1]; ring)
        refine ContinuousAt.congr ?_ heq.symm
        have hm_cont : ContinuousAt matan y := (matan_hasDerivAt hy).continuousAt
        have h1_ne : (1 + y) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [Set.mem_Ioi.mp hy])
        have h4_ne : 4 * y ^ 2 ≠ 0 := by positivity
        exact (((continuousAt_const.mul hm_cont).sub
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
            ((continuousAt_const.add continuousAt_id).pow 2) h1_ne)).div
          (continuousAt_const.mul (continuousAt_id.pow 2)) h4_ne)
    exact hcontAt.continuousWithinAt
  have hCD0 : ContDiffOn ℝ 0 matanDD (Set.Ioi (-1 : ℝ)) := contDiffOn_zero.mpr hcontDD_on
  have hCD1 : ContDiffOn ℝ 1 matanD (Set.Ioi (-1 : ℝ)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun y hy => (matanD_hasDerivAt hy).differentiableAt.differentiableWithinAt,
      by simp, hCD0.congr (fun y hy => (matanD_hasDerivAt hy).deriv)⟩
  have hCD2 : ContDiffOn ℝ 2 matan (Set.Ioi (-1 : ℝ)) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun y hy => (matan_hasDerivAt hy).differentiableAt.differentiableWithinAt,
      by simp, hCD1.congr (fun y hy => (matan_hasDerivAt hy).deriv)⟩
  exact hCD2.contDiffAt (isOpen_Ioi.mem_nhds ht)

private theorem sMatanJet56_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fa : (Fin 6 → ℝ) → ℝ} {A R : SJet56}
    (hA : V2Sound.SActiveEncl (mkSBox56 b) b fa A)
    (hR : sMatanJet56 (mkSBox56 b) A = some R) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => matan (fa x)) R := by
  unfold sMatanJet56 at hR
  cases A with
  | const v =>
      dsimp only [SJet56.val] at hR
      cases h1 : siMatanInterval56 v with
      | none => simp [h1] at hR
      | some p =>
        rcases p with ⟨Fv, Fpv, Fppv⟩
        simp only [h1, Option.some.injEq] at hR; subst hR
        obtain ⟨hgt, hmem⟩ := siMatanInterval56_sound h1
        have hconst : ∀ x, V2Sound.boxMemV2 b x → fa x = fa (V2Sound.boxMidV2 b) :=
          fun x hx => hA.const_ok v rfl x hx
        have hv_mem : V2Sound.siMem v (fa (V2Sound.boxMidV2 b)) := hA.v_mem
        have hgt_m : (-1 : ℝ) < fa (V2Sound.boxMidV2 b) := by
          have := (w6_siToFQI_mem hv_mem).1; linarith
        have hgt_all : ∀ x, V2Sound.boxMemV2 b x → (-1 : ℝ) < fa x := fun x hx => by
          rw [hconst x hx]; exact hgt_m
        have hmem_all : ∀ x, V2Sound.boxMemV2 b x → V2Sound.siMem v (fa x) := fun x hx => by
          rw [hconst x hx]; exact hv_mem
        change V2Sound.SActiveEncl (mkSBox56 b) b (fun x => matan (fa x))
          (sUnaryJet56 (mkSBox56 b) (.const v) Fv Fpv Fpv Fppv)
        refine V2Sound.sActiveEncl_unary hb matan hA Fv Fpv Fpv Fppv
          (fun x hx => contDiffAt_matan_gt_neg1 (hgt_all x hx))
          (hmem _ hv_mem).1
          (by rw [(matan_hasDerivAt hgt_m).deriv]; exact (hmem _ hv_mem).2.1)
          (fun x hx => by rw [(matan_hasDerivAt (hgt_all x hx)).deriv]; exact (hmem _ (hmem_all x hx)).2.1)
          (fun x hx => by
            have hd1 : deriv matan =ᶠ[nhds (fa x)] matanD :=
              Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hgt_all x hx)) (fun y hy => (matan_hasDerivAt hy).deriv)
            rw [hd1.deriv_eq, (matanD_hasDerivAt (hgt_all x hx)).deriv]
            exact (hmem _ (hmem_all x hx)).2.2)
  | lin v g =>
      dsimp only [SJet56.val] at hR
      cases h1 : siMatanInterval56 v with
      | none => simp [h1] at hR
      | some p1 =>
        rcases p1 with ⟨Fv, Fpv, _⟩
        cases h2 : siMatanInterval56 (sVB56 (mkSBox56 b) (.lin v g)) with
        | none => simp [h1, h2] at hR
        | some p2 =>
          rcases p2 with ⟨_, Fpb, Fppb⟩
          simp only [h1, h2, Option.some.injEq] at hR; subst hR
          obtain ⟨_, hmem1⟩ := siMatanInterval56_sound h1
          obtain ⟨hgt2, hmem2⟩ := siMatanInterval56_sound h2
          have hgt_all : ∀ x, V2Sound.boxMemV2 b x → (-1 : ℝ) < fa x := fun x hx => by
            have := (w6_siToFQI_mem (V2Sound.sVB56_mem hb hA hx)).1; linarith
          have hm := V2Sound.sBoxOk_mid_mem hb
          refine V2Sound.sActiveEncl_unary hb matan hA Fv Fpv Fpb Fppb
            (fun x hx => contDiffAt_matan_gt_neg1 (hgt_all x hx))
            (hmem1 _ hA.v_mem).1
            (by rw [(matan_hasDerivAt (hgt_all _ hm)).deriv]; exact (hmem1 _ hA.v_mem).2.1)
            (fun x hx => by rw [(matan_hasDerivAt (hgt_all x hx)).deriv]; exact (hmem2 _ (V2Sound.sVB56_mem hb hA hx)).2.1)
            (fun x hx => by
              have hd1 : deriv matan =ᶠ[nhds (fa x)] matanD :=
                (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hgt_all x hx)) (fun y hy => (matan_hasDerivAt hy).deriv))
              rw [hd1.deriv_eq, (matanD_hasDerivAt (hgt_all x hx)).deriv]
              exact (hmem2 _ (V2Sound.sVB56_mem hb hA hx)).2.2)
  | full v g e =>
      dsimp only [SJet56.val] at hR
      cases h1 : siMatanInterval56 v with
      | none => simp [h1] at hR
      | some p1 =>
        rcases p1 with ⟨Fv, Fpv, _⟩
        cases h2 : siMatanInterval56 (sVB56 (mkSBox56 b) (.full v g e)) with
        | none => simp [h1, h2] at hR
        | some p2 =>
          rcases p2 with ⟨_, Fpb, Fppb⟩
          simp only [h1, h2, Option.some.injEq] at hR; subst hR
          obtain ⟨_, hmem1⟩ := siMatanInterval56_sound h1
          obtain ⟨hgt2, hmem2⟩ := siMatanInterval56_sound h2
          have hgt_all : ∀ x, V2Sound.boxMemV2 b x → (-1 : ℝ) < fa x := fun x hx => by
            have := (w6_siToFQI_mem (V2Sound.sVB56_mem hb hA hx)).1; linarith
          have hm := V2Sound.sBoxOk_mid_mem hb
          refine V2Sound.sActiveEncl_unary hb matan hA Fv Fpv Fpb Fppb
            (fun x hx => contDiffAt_matan_gt_neg1 (hgt_all x hx))
            (hmem1 _ hA.v_mem).1
            (by rw [(matan_hasDerivAt (hgt_all _ hm)).deriv]; exact (hmem1 _ hA.v_mem).2.1)
            (fun x hx => by rw [(matan_hasDerivAt (hgt_all x hx)).deriv]; exact (hmem2 _ (V2Sound.sVB56_mem hb hA hx)).2.1)
            (fun x hx => by
              have hd1 : deriv matan =ᶠ[nhds (fa x)] matanD :=
                (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (hgt_all x hx)) (fun y hy => (matan_hasDerivAt hy).deriv))
              rw [hd1.deriv_eq, (matanD_hasDerivAt (hgt_all x hx)).deriv]
              exact (hmem2 _ (V2Sound.sVB56_mem hb hA hx)).2.2)

/-! ## 4. Direct 3D Evaluator `evalWtFlat56` & `checkWtTreeFlat56` Soundness -/

noncomputable def wtDelta3d (x4 x5 x6 : ℝ) : ℝ :=
  4 * (x4 * x5 + x4 * x6 + x5 * x6) - 2 * (x4 * x4 + x5 * x5 + x6 * x6) - x4 * x5 * x6

noncomputable def wtSolTerm3d (ya yb xa xb xc d : ℝ) : ℝ :=
  let A := ya * yb * (Real.sqrt 2 + (ya + yb) * (1 / 2)) + (xa + xb - xc) * (Real.sqrt 2 * (1 / 2))
  matan (d * ((A⁻¹ * A⁻¹) * (1 / 4))) * A⁻¹

noncomputable def wtDihTerm3d (ya xa xb xc d : ℝ) : ℝ :=
  let f := ya * (xb + xc - xa)
  (f⁻¹ * 2) * matan ((d * 4) * (f⁻¹ * f⁻¹))

noncomputable def wtTargetFun3d (m4 sub008 : Bool) (z : Fin 6 → ℝ) : ℝ :=
  let y4 := z 0; let y5 := z 1; let y6 := z 2
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let d := wtDelta3d x4 x5 x6
  let s1 := wtSolTerm3d y5 y4 x5 x4 x6 d
  let s2 := wtSolTerm3d y6 y5 x6 x5 x4 d
  let s3 := wtSolTerm3d y4 y6 x4 x6 x5 d
  let d4 := wtDihTerm3d y4 x4 x5 x6 d
  let d5 := wtDihTerm3d y5 x5 x6 x4 d
  let d6 := wtDihTerm3d y6 x6 x4 x5 d
  let acc0 := (1 / 12 : ℝ) - (s1 + s2 + s3) * ((4 * mm1 / Real.pi) * (1 / 2))
  let w5 := ((63 / 25 : ℝ) - y5) * d5
  let w6 := ((63 / 25 : ℝ) - y6) * d6
  let wSum := if m4 then (w5 + w6) + ((63 / 25 : ℝ) - y4) * d4 else w5 + w6
  let acc1 := acc0 + wSum * gchi1R
  if sub008 then acc1 - d4 * (1 / 125 : ℝ) else acc1

private theorem sActiveEncl_congr {box : SBox56} {b : CBox6}
    {f g : (Fin 6 → ℝ) → ℝ} {X : SJet56}
    (hf : V2Sound.SActiveEncl box b f X) (hfg : ∀ x, f x = g x) :
    V2Sound.SActiveEncl box b g X := by
  have heq : f = g := funext hfg
  rwa [← heq]

private theorem evalWtSol56_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fya fyb fxa fxb fxc fd : (Fin 6 → ℝ) → ℝ}
    {ya yb xa xb xc d R : SJet56}
    (hya : V2Sound.SActiveEncl (mkSBox56 b) b fya ya)
    (hyb : V2Sound.SActiveEncl (mkSBox56 b) b fyb yb)
    (hxa : V2Sound.SActiveEncl (mkSBox56 b) b fxa xa)
    (hxb : V2Sound.SActiveEncl (mkSBox56 b) b fxb xb)
    (hxc : V2Sound.SActiveEncl (mkSBox56 b) b fxc xc)
    (hd : V2Sound.SActiveEncl (mkSBox56 b) b fd d)
    (hR : evalWtSol56 (mkSBox56 b) ya yb xa xb xc d = some R) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun z => wtSolTerm3d (fya z) (fyb z) (fxa z) (fxb z) (fxc z) (fd z)) R := by
  unfold evalWtSol56 at hR
  dsimp only at hR
  set A := sAddJet56
    (sMulJetS56 (mkSBox56 b) (sMulJetS56 (mkSBox56 b) ya yb)
      (sAddJet56 (.const siSqrt2_56) (sMulJetK56 (sAddJet56 ya yb) siHalf56W6)))
    (sMulJetK56 (sSubJet56 (sAddJet56 xa xb) xc) siSqrt2Half_56)
  have hA := V2Sound.sActiveEncl_add hb
    (V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_mulS hb hya hyb)
      (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_const _ siMem_siSqrt2_56)
        (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb hya hyb)
          (V2Sound.sActiveEncl_const _ siMem_siHalf56W6))))
    (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hxa hxb) hxc)
      (V2Sound.sActiveEncl_const _ siMem_siSqrt2Half_56))
  cases hiA : sInvJet56 true (mkSBox56 b) A with
  | none => simp [A, hiA] at hR
  | some invA =>
    simp only [hiA] at hR
    have hinvA := (V2Sound.sActiveEncl_inv hb hA hiA).2
    set t := sMulJetS56 (mkSBox56 b) d (sMulJetK56 (sSqrJet56 (mkSBox56 b) invA) siQtr56W6)
    have ht := V2Sound.sActiveEncl_mulS hb hd
      (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_sqr hb hinvA)
        (V2Sound.sActiveEncl_const _ siMem_siQtr56W6))
    cases hmt : sMatanJet56 (mkSBox56 b) t with
    | none => simp [t, hmt] at hR
    | some mt =>
      simp only [hmt, Option.some.injEq] at hR; subst hR
      exact V2Sound.sActiveEncl_mulS hb (sMatanJet56_sound hb ht hmt) hinvA

private theorem evalWtDih56_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fya fxa fxb fxc fd : (Fin 6 → ℝ) → ℝ}
    {ya xa xb xc d d4x R : SJet56}
    (hya : V2Sound.SActiveEncl (mkSBox56 b) b fya ya)
    (hxa : V2Sound.SActiveEncl (mkSBox56 b) b fxa xa)
    (hxb : V2Sound.SActiveEncl (mkSBox56 b) b fxb xb)
    (hxc : V2Sound.SActiveEncl (mkSBox56 b) b fxc xc)
    (hd4x : V2Sound.SActiveEncl (mkSBox56 b) b (fun z => fd z * 4) d4x)
    (hR : evalWtDih56 (mkSBox56 b) ya xa xb xc d d4x = some R) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun z => wtDihTerm3d (fya z) (fxa z) (fxb z) (fxc z) (fd z)) R := by
  unfold evalWtDih56 at hR
  dsimp only at hR
  set f := sMulJetS56 (mkSBox56 b) ya (sSubJet56 (sAddJet56 xb xc) xa)
  have hf := V2Sound.sActiveEncl_mulS hb hya (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hxb hxc) hxa)
  cases hiF : sInvJet56 true (mkSBox56 b) f with
  | none => simp [f, hiF] at hR
  | some invF =>
    simp only [hiF] at hR
    have hinvF := (V2Sound.sActiveEncl_inv hb hf hiF).2
    set t := sMulJetS56 (mkSBox56 b) d4x (sSqrJet56 (mkSBox56 b) invF)
    have ht := V2Sound.sActiveEncl_mulS hb hd4x (V2Sound.sActiveEncl_sqr hb hinvF)
    cases hmt : sMatanJet56 (mkSBox56 b) t with
    | none => simp [t, hmt] at hR
    | some mt =>
      simp only [hmt, Option.some.injEq] at hR; subst hR
      exact V2Sound.sActiveEncl_mulS hb
        (V2Sound.sActiveEncl_mulK hb hinvF (V2Sound.sActiveEncl_const _ siMem_siTwo56W6))
        (sMatanJet56_sound hb ht hmt)

private theorem cbox3dOf6_valid {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true) :
    boxValidB (cbox3dOf6 cur).lo (cbox3dOf6 cur).hi = true := by
  unfold boxValidB at hv ⊢
  rw [List.all_eq_true] at hv ⊢
  intro i _
  fin_cases i
  · exact hv 3 (by simp)
  · exact hv 4 (by simp)
  · exact hv 5 (by simp)
  · dsimp only [cbox3dOf6, vec6]; decide
  · dsimp only [cbox3dOf6, vec6]; decide
  · dsimp only [cbox3dOf6, vec6]; decide

private theorem evalWtFlat56Body_sound {m4 sub008 : Bool} {b3 : CBox6}
    (hb : V2Sound.SBoxOk (mkSBox56 b3) b3)
    {y4 y5 y6 x4 x5 x6 d d4x r : SJet56}
    (hy4 : V2Sound.SActiveEncl (mkSBox56 b3) b3 (fun z => z 0) y4)
    (hy5 : V2Sound.SActiveEncl (mkSBox56 b3) b3 (fun z => z 1) y5)
    (hy6 : V2Sound.SActiveEncl (mkSBox56 b3) b3 (fun z => z 2) y6)
    (hx4 : V2Sound.SActiveEncl (mkSBox56 b3) b3 (fun z => z 0 * z 0) x4)
    (hx5 : V2Sound.SActiveEncl (mkSBox56 b3) b3 (fun z => z 1 * z 1) x5)
    (hx6 : V2Sound.SActiveEncl (mkSBox56 b3) b3 (fun z => z 2 * z 2) x6)
    (hd : V2Sound.SActiveEncl (mkSBox56 b3) b3 (fun z => wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2)) d)
    (hd4x : V2Sound.SActiveEncl (mkSBox56 b3) b3 (fun z => wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2) * 4) d4x)
    (hr : evalWtFlat56Body m4 sub008 (mkSBox56 b3) y4 y5 y6 x4 x5 x6 d d4x = some r) :
    V2Sound.SActiveEncl (mkSBox56 b3) b3 (wtTargetFun3d m4 sub008) r := by
  unfold evalWtFlat56Body at hr
  cases hs1 : evalWtSol56 (mkSBox56 b3) y5 y4 x5 x4 x6 d with
  | none => rw [hs1] at hr; cases hr
  | some s1 =>
  rw [hs1] at hr
  cases hs2 : evalWtSol56 (mkSBox56 b3) y6 y5 x6 x5 x4 d with
  | none => rw [hs2] at hr; cases hr
  | some s2 =>
  rw [hs2] at hr
  cases hs3 : evalWtSol56 (mkSBox56 b3) y4 y6 x4 x6 x5 d with
  | none => rw [hs3] at hr; cases hr
  | some s3 =>
  rw [hs3] at hr
  cases hd4 : evalWtDih56 (mkSBox56 b3) y4 x4 x5 x6 d d4x with
  | none => rw [hd4] at hr; cases hr
  | some d4 =>
  rw [hd4] at hr
  cases hd5 : evalWtDih56 (mkSBox56 b3) y5 x5 x6 x4 d d4x with
  | none => rw [hd5] at hr; cases hr
  | some d5 =>
  rw [hd5] at hr
  cases hd6 : evalWtDih56 (mkSBox56 b3) y6 x6 x4 x5 d d4x with
  | none => rw [hd6] at hr; cases hr
  | some d6 =>
  rw [hd6] at hr
  injection hr with hr; subst hr
  have hs1E := evalWtSol56_sound hb hy5 hy4 hx5 hx4 hx6 hd hs1
  have hs2E := evalWtSol56_sound hb hy6 hy5 hx6 hx5 hx4 hd hs2
  have hs3E := evalWtSol56_sound hb hy4 hy6 hx4 hx6 hx5 hd hs3
  have hd4E := evalWtDih56_sound hb hy4 hx4 hx5 hx6 hd4x hd4
  have hd5E := evalWtDih56_sound hb hy5 hx5 hx6 hx4 hd4x hd5
  have hd6E := evalWtDih56_sound hb hy6 hx6 hx4 hx5 hd4x hd6
  have hacc0 := V2Sound.sActiveEncl_sub hb
    (V2Sound.sActiveEncl_const _ siMem_siOne12_56)
    (V2Sound.sActiveEncl_mulK hb (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hs1E hs2E) hs3E)
      (V2Sound.sActiveEncl_const _ siMem_siTwoMm1Pi_56))
  have hw5 := V2Sound.sActiveEncl_mulS hb
    (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy5) hd5E
  have hw6 := V2Sound.sActiveEncl_mulS hb
    (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy6) hd6E
  have hwSum : V2Sound.SActiveEncl (mkSBox56 b3) b3
      (fun z => if m4 then ((63 / 25 - z 1) * wtDihTerm3d (z 1) (z 1 * z 1) (z 2 * z 2) (z 0 * z 0) (wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2)) +
          (63 / 25 - z 2) * wtDihTerm3d (z 2) (z 2 * z 2) (z 0 * z 0) (z 1 * z 1) (wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2))) +
          (63 / 25 - z 0) * wtDihTerm3d (z 0) (z 0 * z 0) (z 1 * z 1) (z 2 * z 2) (wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2))
        else (63 / 25 - z 1) * wtDihTerm3d (z 1) (z 1 * z 1) (z 2 * z 2) (z 0 * z 0) (wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2)) +
          (63 / 25 - z 2) * wtDihTerm3d (z 2) (z 2 * z 2) (z 0 * z 0) (z 1 * z 1) (wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2)))
      (if m4 then sAddJet56 (sAddJet56 (sMulJetS56 (mkSBox56 b3) (sSubJet56 (.const si252_56) y5) d5) (sMulJetS56 (mkSBox56 b3) (sSubJet56 (.const si252_56) y6) d6))
          (sMulJetS56 (mkSBox56 b3) (sSubJet56 (.const si252_56) y4) d4)
        else sAddJet56 (sMulJetS56 (mkSBox56 b3) (sSubJet56 (.const si252_56) y5) d5) (sMulJetS56 (mkSBox56 b3) (sSubJet56 (.const si252_56) y6) d6)) := by
    cases m4
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact V2Sound.sActiveEncl_add hb hw5 hw6
    · simp only [↓reduceIte]
      exact V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hw5 hw6)
        (V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const _ siMem_si252_56) hy4) hd4E)
  have hacc1 := V2Sound.sActiveEncl_add hb hacc0
    (V2Sound.sActiveEncl_mulK hb hwSum (V2Sound.sActiveEncl_const _ siMem_siGchi1_56))
  cases sub008
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hacc1
  · simp only [↓reduceIte]
    exact V2Sound.sActiveEncl_sub hb hacc1 (V2Sound.sActiveEncl_mulK hb hd4E (V2Sound.sActiveEncl_const _ siMem_siOne125_56))

private theorem evalWtFlat56_sound {m4 sub008 : Bool} {cur : CBox6}
    (hv : boxValidB cur.lo cur.hi = true) {r : SJet56}
    (hr : evalWtFlat56 m4 sub008 (mkSBox56 (cbox3dOf6 cur)) = some r) :
    V2Sound.SActiveEncl (mkSBox56 (cbox3dOf6 cur)) (cbox3dOf6 cur) (wtTargetFun3d m4 sub008) r := by
  let b3 := cbox3dOf6 cur
  let sb := mkSBox56 b3
  have hb : V2Sound.SBoxOk sb b3 := V2Sound.mkSBox56_ok (cbox3dOf6_valid hv)
  let y4 : SJet56 := if sb.a.a0 then .lin sb.c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩ else .const sb.c.c0
  let y5 : SJet56 := if sb.a.a1 then .lin sb.c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩ else .const sb.c.c1
  let y6 : SJet56 := if sb.a.a2 then .lin sb.c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩ else .const sb.c.c2
  have hy4 : V2Sound.SActiveEncl sb b3 (fun z => z 0) y4 := V2Sound.sActiveEncl_coord hb 0 rfl
  have hy5 : V2Sound.SActiveEncl sb b3 (fun z => z 1) y5 := V2Sound.sActiveEncl_coord hb 1 rfl
  have hy6 : V2Sound.SActiveEncl sb b3 (fun z => z 2) y6 := V2Sound.sActiveEncl_coord hb 2 rfl
  let x4 := sSqrJet56 sb y4
  let x5 := sSqrJet56 sb y5
  let x6 := sSqrJet56 sb y6
  have hx4 : V2Sound.SActiveEncl sb b3 (fun z => z 0 * z 0) x4 := V2Sound.sActiveEncl_sqr hb hy4
  have hx5 : V2Sound.SActiveEncl sb b3 (fun z => z 1 * z 1) x5 := V2Sound.sActiveEncl_sqr hb hy5
  have hx6 : V2Sound.SActiveEncl sb b3 (fun z => z 2 * z 2) x6 := V2Sound.sActiveEncl_sqr hb hy6
  let sqSum := sAddJet56 (sAddJet56 (sSqrJet56 sb x4) (sSqrJet56 sb x5)) (sSqrJet56 sb x6)
  have hsqSum : V2Sound.SActiveEncl sb b3 (fun z => (z 0 * z 0 * (z 0 * z 0) + z 1 * z 1 * (z 1 * z 1)) + z 2 * z 2 * (z 2 * z 2)) sqSum :=
    V2Sound.sActiveEncl_add hb
      (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_sqr hb hx4) (V2Sound.sActiveEncl_sqr hb hx5))
      (V2Sound.sActiveEncl_sqr hb hx6)
  let x45 := sMulJetS56 sb x4 x5
  have hx45 : V2Sound.SActiveEncl sb b3 (fun z => (z 0 * z 0) * (z 1 * z 1)) x45 := V2Sound.sActiveEncl_mulS hb hx4 hx5
  let pairSum := sAddJet56 (sAddJet56 x45 (sMulJetS56 sb x4 x6)) (sMulJetS56 sb x5 x6)
  have hpairSum : V2Sound.SActiveEncl sb b3 (fun z => ((z 0 * z 0) * (z 1 * z 1) + (z 0 * z 0) * (z 2 * z 2)) + (z 1 * z 1) * (z 2 * z 2)) pairSum :=
    V2Sound.sActiveEncl_add hb
      (V2Sound.sActiveEncl_add hb hx45 (V2Sound.sActiveEncl_mulS hb hx4 hx6))
      (V2Sound.sActiveEncl_mulS hb hx5 hx6)
  let triple := sMulJetS56 sb x45 x6
  have htriple : V2Sound.SActiveEncl sb b3 (fun z => ((z 0 * z 0) * (z 1 * z 1)) * (z 2 * z 2)) triple :=
    V2Sound.sActiveEncl_mulS hb hx45 hx6
  let d := sSubJet56 (sSubJet56 (sMulJetK56 pairSum siFour56W6) (sMulJetK56 sqSum siTwo56W6)) triple
  have hd_raw := V2Sound.sActiveEncl_sub hb
    (V2Sound.sActiveEncl_sub hb
      (V2Sound.sActiveEncl_mulK hb hpairSum (V2Sound.sActiveEncl_const _ siMem_siFour56W6))
      (V2Sound.sActiveEncl_mulK hb hsqSum (V2Sound.sActiveEncl_const _ siMem_siTwo56W6)))
    htriple
  have hd : V2Sound.SActiveEncl sb b3 (fun z => wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2)) d :=
    sActiveEncl_congr hd_raw (fun z => by unfold wtDelta3d; ring)
  let d4x := sMulJetK56 d siFour56W6
  have hd4x : V2Sound.SActiveEncl sb b3 (fun z => wtDelta3d (z 0 * z 0) (z 1 * z 1) (z 2 * z 2) * 4) d4x :=
    V2Sound.sActiveEncl_mulK hb hd (V2Sound.sActiveEncl_const _ siMem_siFour56W6)
  exact evalWtFlat56Body_sound hb hy4 hy5 hy6 hx4 hx5 hx6 hd hd4x hr

private theorem packQRUpNat56_pos_of_fPackQRUp56_pos {q : OxI.QR}
    (h : decide (0 < fPackQRUp56 q) = true) : decide (0 < packQRUpNat56 q) = true := by
  simp only [decide_eq_true_eq] at h ⊢
  have hqn : (0 : Int) < q.n := by
    by_contra hle; push Not at hle
    have h1 : 0 ≤ -(q.n * pS56) := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hle (by decide : (0 : Int) ≤ pS56))
    have h2 : 0 ≤ Int.ediv (-(q.n * pS56)) ((q.d : Int) + 1) := Int.ediv_nonneg h1 (by omega)
    unfold fPackQRUp56 at h; omega
  have hq_pos : (0 : ℝ) < (qrToQ q : ℝ) := by
    rw [qrToQ_def]; push_cast; exact div_pos (by exact_mod_cast hqn) (by positivity)
  have hpos : (0 : ℝ) < (packQRUpNat56 q : ℝ) / (pSNat56 : ℝ) := lt_of_lt_of_le hq_pos (V2Sound.packQRUpNat56_ge q)
  have hposN : (0 : ℝ) < (packQRUpNat56 q : ℝ) := (div_pos_iff_of_pos_right w6_pSNat_pos_R).mp hpos
  exact_mod_cast hposN

private theorem sActiveEncl_mkSBox56_to_activeEncl {b : CBox6} {ff : (Fin 6 → ℝ) → ℝ} {X : SJet56}
    (h : V2Sound.SActiveEncl (mkSBox56 b) b ff X) :
    ActiveEncl b ff (sJetToFlatJet6 X) where
  diff2 := fun x hx => h.diff2 x hx
  v_mem := by
    rw [V2Sound.sJetToFlatJet6_v]
    have hm := w6_siToFQI_mem h.v_mem
    unfold fqiMem; rw [w6_pS56_eq]; exact hm
  g_mem := fun i hi => by
    have hi' : (mkSBox56 b).a.get i = true := by
      fin_cases i <;> exact packQRUpNat56_pos_of_fPackQRUp56_pos hi
    rw [V2Sound.sJetToFlatJet6_getG]
    have hm := w6_siToFQI_mem (h.g_mem i hi')
    unfold fqiMem; rw [w6_pS56_eq]; exact hm
  e_mem := fun i j hi hj ξ hξ => by
    have hi' : (mkSBox56 b).a.get i = true := by
      fin_cases i <;> exact packQRUpNat56_pos_of_fPackQRUp56_pos hi
    have hj' : (mkSBox56 b).a.get j = true := by
      fin_cases j <;> exact packQRUpNat56_pos_of_fPackQRUp56_pos hj
    rw [V2Sound.sJetToFlatJet6_getE]
    have hm := w6_siToFQI_mem (h.e_mem i j hi' hj' ξ hξ)
    unfold fqiMem; rw [w6_pS56_eq]; exact hm
  const_ok := fun hc => by rw [V2Sound.sJetToFlatJet6_isConst] at hc; cases hc

private theorem mem_cbox3dOf6 {cur : CBox6} {y : Fin 6 → ℝ} (hy : (tBox cur).mem y) :
    (tBox (cbox3dOf6 cur)).mem (vec6 (y 3) (y 4) (y 5) 0 0 0) := by
  intro i; fin_cases i
  · exact hy 3
  · exact hy 4
  · exact hy 5
  · simp [tBox, cbox3dOf6, vec6, qrToQ_def]
  · simp [tBox, cbox3dOf6, vec6, qrToQ_def]
  · simp [tBox, cbox3dOf6, vec6, qrToQ_def]

/-- **MASTER `FlatCoreV2` SOUNDNESS FOR `W6_Wt0` & `W6_Wt1`**:
Proves `0 < wtTargetFun3d m4 sub008 (vec6 (y 3) (y 4) (y 5) 0 0 0)` on the entire root box! -/
theorem checkWtTreeFlat56_sound (m4 sub008 : Bool) :
    ∀ (t : MatanTree) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      checkWtTreeFlat56 m4 sub008 symPairs cur t = true →
      ∀ y, (tBox cur).mem y → (∀ p ∈ symPairs, y p.1 ≤ y p.2) →
        0 < wtTargetFun3d m4 sub008 (vec6 (y 3) (y 4) (y 5) 0 0 0)
  | .k2t, _, cur, hchk, y, hy, _ => by
      unfold checkWtTreeFlat56 at hchk
      split at hchk
      · rename_i hv
        cases hr : evalWtFlat56 m4 sub008 (mkSBox56 (cbox3dOf6 cur)) with
        | none => simp [hr] at hchk
        | some r =>
          simp only [hr] at hchk
          have hAE := evalWtFlat56_sound hv hr
          exact V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok (cbox3dOf6_valid hv)) hAE hchk _ (mem_cbox3dOf6 hy)
      · cases hchk
  | .dualChol lam, _, cur, hchk, y, hy, _ => by
      unfold checkWtTreeFlat56 at hchk
      split at hchk
      · rename_i hv
        cases hr : evalWtFlat56 m4 sub008 (mkSBox56 (cbox3dOf6 cur)) with
        | none => simp [hr] at hchk
        | some r =>
          simp only [hr] at hchk
          have hAE := sActiveEncl_mkSBox56_to_activeEncl (evalWtFlat56_sound hv hr)
          exact pCheckDualChol56_pos (cbox3dOf6_valid hv) hAE (lam3dOf6 lam) hchk _ (mem_cbox3dOf6 hy)
      · cases hchk
  | .bisect dim cut l r, sp, cur, hchk, y, hy, hsp => by
      unfold checkWtTreeFlat56 at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨_, _⟩, hl⟩, hr⟩ := hchk
      rcases le_total (y dim) (qrToQ cut : ℝ) with hle | hge
      · refine checkWtTreeFlat56_sound m4 sub008 l sp (boxSplitLeft cur dim cut) hl y (fun i => ?_) hsp
        by_cases hid : i = dim
        · subst hid; simp [tBox, boxSplitLeft]; exact ⟨(hy i).1, hle⟩
        · simp [tBox, boxSplitLeft, hid]; exact hy i
      · refine checkWtTreeFlat56_sound m4 sub008 r sp (boxSplitRight cur dim cut) hr y (fun i => ?_) hsp
        by_cases hid : i = dim
        · subst hid; simp [tBox, boxSplitRight]; exact ⟨hge, (hy i).2⟩
        · simp [tBox, boxSplitRight, hid]; exact hy i
  | .monoPin dim toHi child, sp, cur, hchk, y, hy, hsp => by
      unfold checkWtTreeFlat56 at hchk
      split at hchk
      · rename_i hstep
        unfold checkWtMonoStepFlat56 at hstep
        split at hstep
        · rename_i hv
          cases hd3 : dim3dOf6 dim with
          | none => simp [hd3] at hstep
          | some d3 =>
            simp only [hd3] at hstep
            cases hr : evalWtFlat56 m4 sub008 (mkSBox56 (cbox3dOf6 cur)) with
            | none => simp [hr] at hstep
            | some r =>
              simp only [hr] at hstep
              have hAE := sActiveEncl_mkSBox56_to_activeEncl (evalWtFlat56_sound hv hr)
              have hle := pCheckMonoDir56_sound (cbox3dOf6_valid hv) hAE d3 toHi hstep _ (mem_cbox3dOf6 hy)
              let y' : Fin 6 → ℝ := Function.update y dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
              have hy'_mem : (tBox (boxPinFace cur dim toHi)).mem y' := by
                intro i
                by_cases hid : i = dim
                · subst hid; cases toHi <;> simp [y', tBox, boxPinFace]
                · simp [y', tBox, boxPinFace, hid]; exact hy i
              have hy'_sp : ∀ p ∈ sp.filter (fun p => if toHi then p.1 != dim else p.2 != dim), y' p.1 ≤ y' p.2 := by
                intro p hp
                simp only [List.mem_filter] at hp
                obtain ⟨hp_in, hfilt⟩ := hp
                have horig := hsp p hp_in
                cases toHi with
                | true =>
                    simp only [↓reduceIte, bne_iff_ne, ne_eq] at hfilt
                    by_cases h2 : p.2 = dim
                    · simp only [y', Function.update_of_ne hfilt, h2, Function.update_self, ↓reduceIte]
                      rw [h2] at horig; exact le_trans horig (hy dim).2
                    · simp only [y', Function.update_of_ne hfilt, Function.update_of_ne h2]; exact horig
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hfilt
                    by_cases h1 : p.1 = dim
                    · simp only [y', h1, Function.update_self, Function.update_of_ne hfilt, Bool.false_eq_true, ↓reduceIte]
                      rw [h1] at horig; exact le_trans (hy dim).1 horig
                    · simp only [y', Function.update_of_ne h1, Function.update_of_ne hfilt]; exact horig
              have hpos_pin := checkWtTreeFlat56_sound m4 sub008 child _ (boxPinFace cur dim toHi) hchk y' hy'_mem hy'_sp
              have hupd_eq : Function.update (vec6 (y 3) (y 4) (y 5) 0 0 0) d3
                  (if toHi then (qrToQ ((cbox3dOf6 cur).hi d3) : ℝ) else (qrToQ ((cbox3dOf6 cur).lo d3) : ℝ)) =
                  vec6 (y' 3) (y' 4) (y' 5) 0 0 0 := by
                funext i
                fin_cases dim <;> simp only [dim3dOf6, Option.some.injEq, reduceCtorEq] at hd3
                all_goals (subst hd3; fin_cases i <;> cases toHi <;> simp [y', cbox3dOf6, vec6])
              rw [hupd_eq] at hle
              exact lt_of_lt_of_le hpos_pin hle
        · cases hstep
      · cases hchk
  | .symPrune a b, sp, cur, hchk, y, hy, hsp => by
      unfold checkWtTreeFlat56 at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hmem, hlt⟩ := hchk
      have hpin : (a, b) ∈ sp := by
        unfold memSymPair at hmem
        have := List.any_eq_true.mp hmem
        obtain ⟨p, hp_in, hp_eq⟩ := this
        simp only [Bool.and_eq_true, beq_iff_eq] at hp_eq
        rcases p with ⟨pa, pb⟩; dsimp only at hp_eq; rcases hp_eq with ⟨rfl, rfl⟩; exact hp_in
      have hab : y a ≤ y b := hsp (a, b) hpin
      have hba : (qrToQ (cur.hi b) : ℝ) < (qrToQ (cur.lo a) : ℝ) := by
        exact_mod_cast (qrVal_lt (cur.hi b) (cur.lo a)).mp hlt
      have ha1 : (qrToQ (cur.lo a) : ℝ) ≤ y a := (hy a).1
      have hb2 : y b ≤ (qrToQ (cur.hi b) : ℝ) := (hy b).2
      linarith

end Kepler.Nli.Tier1Diet.W64b5b
