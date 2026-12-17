/-
Kepler.Nli.Masters.RM3b_MQ1Sub — Master RM3b (`M_Q1_SUB`: `3 -> 1`, 0-`atan` 1D downward-Fermat).

Proves `m_q1_sub_master` (`y1 ∈ [2h⁻, 2h⁺], y3 ∈ [2h⁻, √8], y2,y4,y5,y6 ∈ [2, 2h⁻] →
gamma4fgcy / 2 > 0.0057 ∨ yOfX rad2X > 2`), and specializes in 1 line each to all 3 verbatim
`Nli.lean` theorem statements:
  1. `bank_QITNPEA1_1_0` (`nliRestQITNPEA1_1_0_proved`)
  2. `bank_QITNPEA1_2_0` (`nliRestQITNPEA1_2_0_proved`)
  3. `bank_GLFVCVK4y4subcrit` (`nliRestGLFVCVK4y4subcrit_proved`)

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.BoxConcaveBounds
public import Kepler.Nli.Masters.Shards.RM3b_Bands
public import Kepler.Nli.Masters.Shards.RM3b_Core
public import Kepler.Nli.Banks.Rest.NliBanks17
public import Kepler.Text.Packing.PA21.Tsk034Capstone


@[expose] public section

namespace Kepler.Nli.Masters.RM3b_MQ1Sub

open OxI Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def deltaXY vec6 oxGenFCfg dihYPerm)
open Kepler.Nli.Engines.LpCompact (checkLpTreeFlat56 checkLpTreeFlat56_sound LpTreeL2Plus)
open Kepler.Nli.Masters
open Kepler.Nli.Masters.Shards

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2400000

private theorem sqrt8_le_bound : Real.sqrt 8 ≤ (22627417 / 8000000 : ℝ) := by
  have h : (8 : ℝ) ≤ (22627417 / 8000000 : ℝ) ^ 2 := by norm_num
  have h1 := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (by norm_num)] at h1

private theorem rm3b_sub_bounds {b : CBox6} {x : Fin 6 → ℝ}
    (hb : ∀ i : Fin 6,
      (qrToQ (rm3b_delta_pos_box.lo i) : ℝ) ≤ (qrToQ (b.lo i) : ℝ) ∧
      (qrToQ (b.hi i) : ℝ) ≤ (qrToQ (rm3b_delta_pos_box.hi i) : ℝ))
    (hx : (tBox b).mem x) :
    ((24635 / 10000 : ℝ) ≤ x 0 ∧ x 0 ≤ 6627 / 2500) ∧
    ((2 : ℝ) ≤ x 1 ∧ x 1 ≤ 246352 / 100000) ∧
    ((24635 / 10000 : ℝ) ≤ x 2 ∧ x 2 ≤ 2828427125 / 1000000000) ∧
    ((2 : ℝ) ≤ x 3 ∧ x 3 ≤ 246352 / 100000) ∧
    ((2 : ℝ) ≤ x 4 ∧ x 4 ≤ 246352 / 100000) ∧
    ((2 : ℝ) ≤ x 5 ∧ x 5 ≤ 246352 / 100000) := by
  have hsub : ∀ i : Fin 6, (qrToQ (rm3b_delta_pos_box.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (rm3b_delta_pos_box.hi i) : ℝ) := fun i =>
    ⟨le_trans (hb i).1 (hx i).1, le_trans (hx i).2 (hb i).2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hsub 0; simp only [rm3b_delta_pos_box, vec6, qrToQ_def] at h; norm_num at h; exact ⟨by linarith, by linarith⟩
  · have h := hsub 1; simp only [rm3b_delta_pos_box, vec6, qrToQ_def] at h; norm_num at h; exact ⟨by linarith, by linarith⟩
  · have h := hsub 2; simp only [rm3b_delta_pos_box, vec6, qrToQ_def] at h; norm_num at h; exact ⟨by linarith, by linarith⟩
  · have h := hsub 3; simp only [rm3b_delta_pos_box, vec6, qrToQ_def] at h; norm_num at h; exact ⟨by linarith, by linarith⟩
  · have h := hsub 4; simp only [rm3b_delta_pos_box, vec6, qrToQ_def] at h; norm_num at h; exact ⟨by linarith, by linarith⟩
  · have h := hsub 5; simp only [rm3b_delta_pos_box, vec6, qrToQ_def] at h; norm_num at h; exact ⟨by linarith, by linarith⟩

/-- General 1D downward-Fermat step on any sub-box of RM3b! -/
private theorem rm3b_fermat_step
    (axis : Fin 6) (lmMask : Fin 6 → Bool) (root : CBox6) (tree : LpTreeL2Plus)
    (hsub : ∀ i : Fin 6,
      (qrToQ (rm3b_delta_pos_box.lo i) : ℝ) ≤ (qrToQ (root.lo i) : ℝ) ∧
      (qrToQ (root.hi i) : ℝ) ≤ (qrToQ (rm3b_delta_pos_box.hi i) : ℝ))
    (hlm : ∀ x, (tBox root).mem x → ∀ i : Fin 6, if lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (hchk : checkLpTreeFlat56
      [mkRad2Gt2Adapter, mkSchlafliAdapter axis 2 lmMask,
       mkGamma4Adapter (vec6 false false false false false false) 2 lmMask (mkQR (-57) 10000)]
      none [] root tree = true)
    (hbase : ∀ x, (tBox root).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY (Function.update x axis (qrToQ (root.lo axis) : ℝ)) ∨
      0 < gamma4DivTarget 2 (-57 / 10000) (Function.update x axis (qrToQ (root.lo axis) : ℝ))) :
    ∀ x, (tBox root).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  have hcond : ∀ x, (tBox root).mem x →
      (∀ i : Fin 6, 0 < x i) ∧ 0 < deltaXY x ∧
      (∀ k : Fin 6, dihRatio k x < 1) := by
    intro x hx
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := rm3b_sub_bounds hsub hx
    obtain ⟨hD, hdih⟩ := rm3b_delta_and_dih x h0 h1 h2 h3 h4 h5
    exact ⟨fun i => by match i with | 0 | 1 | 2 | 3 | 4 | 5 => linarith, by linarith, hdih⟩
  have hdisj : ∀ x, (tBox root).mem x →
      0 < rhoSub8DeltaY x ∨ 0 < schlafliTarget axis lmMask x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
    have hsound := checkLpTreeFlat56_sound
      [mkRad2Gt2Adapter, mkSchlafliAdapter axis 2 lmMask,
       mkGamma4Adapter (vec6 false false false false false false) 2 lmMask (mkQR (-57) 10000)]
      [rhoSub8DeltaY, schlafliTarget axis lmMask, gamma4DivTarget 2 (qrToQ (mkQR (-57) 10000) : ℝ)]
      none root rfl
      (by
        intro idx mk F hmk hF
        match idx with
        | 0 => simp at hmk hF; subst hmk; subst hF; exact mkRad2Gt2Adapter_sound root
        | 1 =>
          simp at hmk hF; subst hmk; subst hF
          exact mkSchlafliAdapter_sound axis lmMask root
            (fun x hx => (hcond x hx).1) (fun x hx => (hcond x hx).2.1) (fun _ x hx => (hcond x hx).2.2 axis)
        | 2 =>
          cases hmk; cases hF
          exact mkGamma4Adapter_sound (vec6 false false false false false false) 2 (by omega) lmMask (mkQR (-57) 10000) root
            (fun x hx => (hcond x hx).1) (fun x hx => (hcond x hx).2.1) hlm
            (fun x hx k => by have := (hcond x hx).2.2 k; fin_cases k <;> exact this)
        | n + 3 => simp at hmk)
      tree [] root (fun _ h => h) hchk
    intro x hx
    obtain ⟨F, hFmem, hFpos⟩ := hsound x hx (by simp) trivial
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
    rcases hFmem with rfl | rfl | rfl
    · exact Or.inl hFpos
    · exact Or.inr (Or.inl hFpos)
    · right; right; rw [qrToQ_mkQR (-57) 10000 (by omega)] at hFpos; simpa [gamma4DivTarget] using hFpos
  intro x hx hx8
  set lo : ℝ := (qrToQ (root.lo axis) : ℝ)
  have hle : lo ≤ x axis := (hx axis).1
  have hupd_mem : ∀ t ∈ Set.Icc lo (x axis), (tBox root).mem (Function.update x axis t) := by
    intro t ht i
    by_cases hi : i = axis
    · subst hi; simp only [Function.update_self]; exact ⟨ht.1, le_trans ht.2 (hx i).2⟩
    · simp only [Function.update_of_ne hi]; exact hx i
  have hge2 : ∀ i : Fin 6, 2 ≤ x i := by
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := rm3b_sub_bounds hsub hx
    intro i; match i with | 0 | 1 | 2 | 3 | 4 | 5 => linarith
  have hlo2 : 2 ≤ lo := by
    have := rm3b_sub_bounds hsub (hupd_mem lo ⟨le_refl lo, hle⟩)
    fin_cases axis <;> (simp [Function.update] at this; linarith)
  have hupd_lo2 : ∀ t ∈ Set.Icc lo (x axis), ∀ i : Fin 6, 2 ≤ Function.update x axis t i := fun t ht i => by
    by_cases hi : i = axis
    · subst hi; simp [Function.update]; linarith [ht.1]
    · simp [Function.update, hi]; exact hge2 i
  have hupd_hi8 : ∀ t ∈ Set.Icc lo (x axis), ∀ i : Fin 6, Function.update x axis t i ≤ Real.sqrt 8 := fun t ht i => by
    by_cases hi : i = axis
    · subst hi; simp [Function.update]; exact le_trans ht.2 (hx8 i)
    · simp [Function.update, hi]; exact hx8 i
  have hres := downward_fermat_guarded
    (f := fun t => gamma4DivTarget 2 (-57 / 10000) (Function.update x axis t))
    (f' := fun t => schlafliTarget axis lmMask (Function.update x axis t) / Real.sqrt (deltaXY (Function.update x axis t)))
    (H := fun t => rhoSub8DeltaY (Function.update x axis t))
    hle
    (gamma4Div2_continuousOn axis (-57 / 10000) x lo (x axis)
      (fun t ht => (hcond _ (hupd_mem t ht)).1) (fun t ht => (hcond _ (hupd_mem t ht)).2.1))
    ((schlafliTarget_div_sqrt_continuousOn axis lmMask x lo (x axis) hupd_lo2 hupd_hi8
      (fun t ht => (hcond _ (hupd_mem t ht)).2.1)).continuousWithinAt ⟨hle, le_refl _⟩)
    (fun t ht => by
      have hm := hupd_mem t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hstr : if lmMask axis then t < 2 * h0 else 2 * h0 < t := by
        cases hlma : lmMask axis
        · simp only [hlma, Bool.false_eq_true, ↓reduceIte]
          have hlo_lm := hlm _ (hupd_mem lo ⟨le_refl lo, hle⟩) axis
          simp only [hlma, Bool.false_eq_true, ↓reduceIte, Function.update_self] at hlo_lm
          linarith [ht.1]
        · simp only [hlma, ↓reduceIte]
          have hx_lm := hlm x hx axis
          simp only [hlma, ↓reduceIte] at hx_lm
          linarith [ht.2]
      have hdd := gamma4Div2_hasDerivAt axis lmMask (-57 / 10000) (Function.update x axis t)
        (hcond _ hm).1 (hcond _ hm).2.1 (hlm _ hm) (by simpa [Function.update] using hstr)
      simpa [Function.update_idem, Function.update_self] using hdd)
    (fun t ht => by simpa [Function.update_eq_self] using rhoSub8DeltaY_mono_axis axis x t hge2 hx8 (le_trans hlo2 ht.1) ht.2)
    (fun t ht => by
      have hm := hupd_mem t ⟨le_of_lt ht.1, ht.2⟩
      rcases hdisj _ hm with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl (div_pos h2 (Real.sqrt_pos.mpr (hcond _ hm).2.1)))
      · exact Or.inr (Or.inr h3))
    (hbase x hx hx8)
  simpa [Function.update_eq_self] using hres

/-- Base 2D face (`rm3b_m1_m1_2D`): `y1, y3 ∈ [2h⁻, 2.52], y2=y4=y5=y6=2`. -/
private theorem rm3b_m1_m1_2D_proved :
    ∀ x, (tBox rm3b_m1_m1_2D_box).mem x →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  have hsub : ∀ i : Fin 6,
      (qrToQ (rm3b_delta_pos_box.lo i) : ℝ) ≤ (qrToQ (rm3b_m1_m1_2D_box.lo i) : ℝ) ∧
      (qrToQ (rm3b_m1_m1_2D_box.hi i) : ℝ) ≤ (qrToQ (rm3b_delta_pos_box.hi i) : ℝ) := by
    intro i; fin_cases i <;>
      (simp [rm3b_delta_pos_box, rm3b_m1_m1_2D_box, vec6, qrToQ_def]; try norm_num)
  have hlm : ∀ x, (tBox rm3b_m1_m1_2D_box).mem x → ∀ i : Fin 6,
      if vec6 true true true true true true i then x i ≤ 2 * h0 else 2 * h0 ≤ x i := by
    intro x hx i; have hi := hx i; fin_cases i <;>
      (simp [tBox, rm3b_m1_m1_2D_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  have hcond : ∀ x, (tBox rm3b_m1_m1_2D_box).mem x →
      (∀ i : Fin 6, 0 < x i) ∧ 0 < deltaXY x ∧ (∀ k : Fin 6, dihRatio k x < 1) := by
    intro x hx
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := rm3b_sub_bounds hsub hx
    obtain ⟨hD, hdih⟩ := rm3b_delta_and_dih x h0 h1 h2 h3 h4 h5
    exact ⟨fun i => by match i with | 0 | 1 | 2 | 3 | 4 | 5 => linarith, by linarith, hdih⟩
  have hsound := checkLpTreeFlat56_sound
    [mkRad2Gt2Adapter, mkGamma4Adapter (vec6 false false false false false false) 2 (vec6 true true true true true true) (mkQR (-57) 10000)]
    [rhoSub8DeltaY, gamma4DivTarget 2 (qrToQ (mkQR (-57) 10000) : ℝ)]
    none rm3b_m1_m1_2D_box rfl
    (by
      intro idx mk F hmk hF
      match idx with
      | 0 => simp at hmk hF; subst hmk; subst hF; exact mkRad2Gt2Adapter_sound rm3b_m1_m1_2D_box
      | 1 =>
        cases hmk; cases hF
        exact mkGamma4Adapter_sound (vec6 false false false false false false) 2 (by omega)
          (vec6 true true true true true true) (mkQR (-57) 10000) rm3b_m1_m1_2D_box
          (fun x hx => (hcond x hx).1) (fun x hx => (hcond x hx).2.1) hlm
          (fun x hx k => by have := (hcond x hx).2.2 k; fin_cases k <;> exact this)
      | n + 2 => simp at hmk)
    rm3b_m1_m1_2D_tree [] rm3b_m1_m1_2D_box (fun _ h => h) rm3b_m1_m1_2D_ok
  intro x hx
  obtain ⟨F, hFmem, hFpos⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl
  · exact Or.inl hFpos
  · right; rw [qrToQ_mkQR (-57) 10000 (by omega)] at hFpos; simpa [gamma4DivTarget] using hFpos

private theorem rm3b_m1_m1_d6_proved :
    ∀ x, (tBox rm3b_m1_m1_d6_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm3b_fermat_step 5 (vec6 true true true true true true) rm3b_m1_m1_d6_box rm3b_m1_m1_d6_tree ?_ ?_ rm3b_m1_m1_d6_ok ?_
  · intro i; fin_cases i <;> (simp [rm3b_delta_pos_box, rm3b_m1_m1_d6_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m1_m1_d6_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx _; apply rm3b_m1_m1_2D_proved
    intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m1_m1_2D_box, rm3b_m1_m1_d6_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))

private theorem rm3b_m1_m1_d5_proved :
    ∀ x, (tBox rm3b_m1_m1_d5_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm3b_fermat_step 4 (vec6 true true true true true true) rm3b_m1_m1_d5_box rm3b_m1_m1_d5_tree ?_ ?_ rm3b_m1_m1_d5_ok ?_
  · intro i; fin_cases i <;> (simp [rm3b_delta_pos_box, rm3b_m1_m1_d5_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m1_m1_d5_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx hx8; apply rm3b_m1_m1_d6_proved
    · intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m1_m1_d6_box, rm3b_m1_m1_d5_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))
    · intro i; by_cases hi : i = 4
      · subst hi; simp only [Function.update_self]; exact le_trans (hx 4).1 (hx8 4)
      · simp [Function.update, hi]; exact hx8 i

private theorem rm3b_m1_m1_d2_proved :
    ∀ x, (tBox rm3b_m1_m1_d2_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm3b_fermat_step 1 (vec6 true true true true true true) rm3b_m1_m1_d2_box rm3b_m1_m1_d2_tree ?_ ?_ rm3b_m1_m1_d2_ok ?_
  · intro i; fin_cases i <;> (simp [rm3b_delta_pos_box, rm3b_m1_m1_d2_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m1_m1_d2_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx hx8; apply rm3b_m1_m1_d5_proved
    · intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m1_m1_d5_box, rm3b_m1_m1_d2_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))
    · intro i; by_cases hi : i = 1
      · subst hi; simp only [Function.update_self]; exact le_trans (hx 1).1 (hx8 1)
      · simp [Function.update, hi]; exact hx8 i

private theorem rm3b_m1_m1_d4_proved :
    ∀ x, (tBox rm3b_m1_m1_d4_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm3b_fermat_step 3 (vec6 true true true true true true) rm3b_m1_m1_d4_box rm3b_m1_m1_d4_tree ?_ ?_ rm3b_m1_m1_d4_ok ?_
  · intro i; fin_cases i <;> (simp [rm3b_delta_pos_box, rm3b_m1_m1_d4_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m1_m1_d4_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx hx8; apply rm3b_m1_m1_d2_proved
    · intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m1_m1_d2_box, rm3b_m1_m1_d4_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))
    · intro i; by_cases hi : i = 3
      · subst hi; simp only [Function.update_self]; exact le_trans (hx 3).1 (hx8 3)
      · simp [Function.update, hi]; exact hx8 i

private theorem rm3b_m1_m0L_d3_proved :
    ∀ x, (tBox rm3b_m1_m0L_d3_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm3b_fermat_step 2 (vec6 true true false true true true) rm3b_m1_m0L_d3_box rm3b_m1_m0L_d3_tree ?_ ?_ rm3b_m1_m0L_d3_ok ?_
  · intro i; fin_cases i <;> (simp [rm3b_delta_pos_box, rm3b_m1_m0L_d3_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m1_m0L_d3_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx hx8; apply rm3b_m1_m1_d4_proved
    · intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m1_m1_d4_box, rm3b_m1_m0L_d3_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))
    · intro i; by_cases hi : i = 2
      · subst hi; simp only [Function.update_self]; exact le_trans (hx 2).1 (hx8 2)
      · simp [Function.update, hi]; exact hx8 i

private theorem rm3b_m0_m1_d1_proved :
    ∀ x, (tBox rm3b_m0_m1_d1_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm3b_fermat_step 0 (vec6 false true true true true true) rm3b_m0_m1_d1_box rm3b_m0_m1_d1_tree ?_ ?_ rm3b_m0_m1_d1_ok ?_
  · intro i; fin_cases i <;> (simp [rm3b_delta_pos_box, rm3b_m0_m1_d1_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m0_m1_d1_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx hx8; apply rm3b_m1_m1_d4_proved
    · intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m1_m1_d4_box, rm3b_m0_m1_d1_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))
    · intro i; by_cases hi : i = 0
      · subst hi; simp only [Function.update_self]; exact le_trans (hx 0).1 (hx8 0)
      · simp [Function.update, hi]; exact hx8 i

private theorem rm3b_m0_m0L_d1_proved :
    ∀ x, (tBox rm3b_m0_m0L_d1_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm3b_fermat_step 0 (vec6 false true false true true true) rm3b_m0_m0L_d1_box rm3b_m0_m0L_d1_tree ?_ ?_ rm3b_m0_m0L_d1_ok ?_
  · intro i; fin_cases i <;> (simp [rm3b_delta_pos_box, rm3b_m0_m0L_d1_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m0_m0L_d1_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx hx8; apply rm3b_m1_m0L_d3_proved
    · intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm3b_m1_m0L_d3_box, rm3b_m0_m0L_d1_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))
    · intro i; by_cases hi : i = 0
      · subst hi; simp only [Function.update_self]; exact le_trans (hx 0).1 (hx8 0)
      · simp [Function.update, hi]; exact hx8 i

/-- Master RM3b theorem (`M_Q1_SUB`): continuous `y3 ∈ [2h⁻, √8]`, `w = 2`, 0-`atan` Fermat! -/
theorem m_q1_sub_master :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
      2 ≤ y2 → y2 ≤ 2 * hminus →
      2 * hminus ≤ y3 → y3 ≤ Real.sqrt 8 →
      2 ≤ y4 → y4 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 > 0.0057 ∨
        yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hmn : (24635 / 10000 : ℝ) ≤ 2 * hminus ∧ 2 * hminus ≤ 246352 / 100000 := by
    have h := Kepler.NliBanks17.nb17_two_hminus_bounds; norm_num at h; exact ⟨by linarith, by linarith⟩
  have hp : hplus = (13254 / 10000 : ℝ) := by unfold hplus; norm_num
  have h8 := sqrt8_le_bound
  have hsq8_ge : (6627 / 2500 : ℝ) ≤ Real.sqrt 8 := by
    have h : (6627 / 2500 : ℝ) ^ 2 ≤ 8 := by norm_num
    have h1 := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by norm_num)] at h1
  let x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hx8 : ∀ i : Fin 6, x i ≤ Real.sqrt 8 := by
    intro i; fin_cases i <;> (dsimp [x, vec6]; linarith [hmn.2, hsq8_ge, hp])
  have hD : 0 < deltaXY x := by
    have := (rm3b_delta_and_dih x
      ⟨by dsimp [x, vec6]; linarith [hmn.1], by dsimp [x, vec6]; linarith [hp]⟩
      ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩
      ⟨by dsimp [x, vec6]; linarith [hmn.1], by dsimp [x, vec6]; linarith [h3h, h8]⟩
      ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩
      ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩
      ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩).1
    linarith
  have hdisj : 0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
    by_cases hy1 : y1 ≤ 63 / 25
    · by_cases hy3 : y3 ≤ 63 / 25
      · apply rm3b_m1_m1_d4_proved x _ hx8
        intro i; fin_cases i <;>
          (simp only [x, tBox, rm3b_m1_m1_d4_box, vec6, qrToQ_def]; norm_num; constructor <;> linarith [hmn.1, hmn.2, hp, h8])
      · apply rm3b_m1_m0L_d3_proved x _ hx8
        intro i; fin_cases i <;>
          (simp only [x, tBox, rm3b_m1_m0L_d3_box, vec6, qrToQ_def]; norm_num; constructor <;> linarith [hmn.1, hmn.2, hp, h8])
    · by_cases hy3 : y3 ≤ 63 / 25
      · apply rm3b_m0_m1_d1_proved x _ hx8
        intro i; fin_cases i <;>
          (simp only [x, tBox, rm3b_m0_m1_d1_box, vec6, qrToQ_def]; norm_num; constructor <;> linarith [hmn.1, hmn.2, hp, h8])
      · apply rm3b_m0_m0L_d1_proved x _ hx8
        intro i; fin_cases i <;>
          (simp only [x, tBox, rm3b_m0_m0L_d1_box, vec6, qrToQ_def]; norm_num; constructor <;> linarith [hmn.1, hmn.2, hp, h8])
  rcases hdisj with hrad | hgam
  · right
    unfold yOfX rad2X
    unfold rhoSub8DeltaY rhoSub8Delta at hrad
    unfold deltaXY at hD
    dsimp [x, vec6] at hrad hD
    rw [gt_iff_lt, lt_div_iff₀ (by linarith)]
    linarith
  · left
    unfold gamma4DivTarget at hgam
    dsimp [x, vec6] at hgam
    norm_num at hgam ⊢
    linarith

/-- Reflection symmetry `(y2, y6) <-> (y3, y5)` of `gamma4fgcy` and `rad2X`. -/
private theorem gamma4fgcy_swap23_56 (y1 y2 y3 y4 y5 y6 : ℝ) :
    gamma4fgcy y1 y3 y2 y4 y6 y5 lmfun = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  have hdih_sw : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a c b d f e := by
    intro a b c d e f; unfold dihY dihXf
    have ha : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX; ring
    have hb : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX4; ring
    rw [ha, hb]
  have h1 := oxGenFCfg_eq_sum (pureHalfCfg (vec6 false false false false false false)) (vec6 y1 y3 y2 y4 y6 y5)
  have h2 := oxGenFCfg_eq_sum (pureHalfCfg (vec6 false false false false false false)) (vec6 y1 y2 y3 y4 y5 y6)
  rw [oxGenFCfg_pureHalf] at h1 h2
  dsimp only [vec6] at h1 h2
  have hvol : volY y1 y3 y2 y4 y6 y5 = volY y1 y2 y3 y4 y5 y6 := by
    unfold volY volXf; congr 2; unfold deltaX; ring
  have heq : gamma4fgcy y1 y3 y2 y4 y6 y5 lmfun / 2 = gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 := by
    rw [h1, h2]
    simp only [pureHalfCfg, Bool.false_eq_true, ↓reduceIte, qrZero, qrToQ_def,
      Int.cast_zero, Nat.cast_zero, zero_add, zero_div, zero_mul, add_zero, vec6, dihYPerm]
    have hdih4 : dihY y4 y2 y6 y1 y5 y3 = dihY y4 y3 y5 y1 y6 y2 := by
      unfold dihY dihXf
      have ha : deltaX (y4*y4) (y2*y2) (y6*y6) (y1*y1) (y5*y5) (y3*y3) =
          deltaX (y4*y4) (y3*y3) (y5*y5) (y1*y1) (y6*y6) (y2*y2) := by unfold deltaX; ring
      have hb : deltaX4 (y4*y4) (y2*y2) (y6*y6) (y1*y1) (y5*y5) (y3*y3) =
          deltaX4 (y4*y4) (y3*y3) (y5*y5) (y1*y1) (y6*y6) (y2*y2) := by unfold deltaX4; ring
      rw [ha, hb]
    rw [hvol,
        hdih_sw y1 y3 y2 y4 y6 y5, hdih_sw y3 y2 y1 y6 y5 y4, hdih_sw y2 y1 y3 y5 y4 y6,
        hdih4]
    ring
  linarith

private theorem rad2X_swap23_56 (y1 y2 y3 y4 y5 y6 : ℝ) :
    yOfX rad2X y1 y3 y2 y4 y6 y5 = yOfX rad2X y1 y2 y3 y4 y5 y6 := by
  unfold yOfX rad2X
  have h1 : rhoX (y1*y1) (y3*y3) (y2*y2) (y4*y4) (y6*y6) (y5*y5) =
      rhoX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold rhoX; ring
  have h2 : deltaX (y1*y1) (y3*y3) (y2*y2) (y4*y4) (y6*y6) (y5*y5) =
      deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold deltaX; ring
  rw [h1, h2]

/-- RM3b #1: Verbatim `Nli.lean` theorem `nliRestQITNPEA1_1_0 : bank_QITNPEA1_1_0`! -/
theorem nliRestQITNPEA1_1_0_proved : bank_QITNPEA1_1_0 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_QITNPEA1lo, bank_QITNPEA1hi, bankGenMid] at h3l h3h h4l h4h ⊢
  norm_num at h3l h3h h4l h4h ⊢
  have hsq8_ge : 2 * hplus ≤ Real.sqrt 8 := by
    have h : (2 * hplus) ^ 2 ≤ 8 := by norm_num [hplus]
    have h1 := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by norm_num [hplus])] at h1
  rcases m_q1_sub_master y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l (le_trans h3h hsq8_ge) h4l h4h h5l h5h h6l h6h with h1 | h2
  · left; norm_num at h1; linarith
  · right; exact h2

/-- RM3b #2: Verbatim `Nli.lean` theorem `nliRestQITNPEA1_2_0 : bank_QITNPEA1_2_0`! -/
theorem nliRestQITNPEA1_2_0_proved : bank_QITNPEA1_2_0 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_QITNPEA1lo, bank_QITNPEA1hi, bankGenMid] at h3l h3h h4l h4h ⊢
  norm_num at h3l h3h h4l h4h ⊢
  have hmn : (24635 / 10000 : ℝ) ≤ 2 * hminus ∧ 2 * hminus ≤ 246352 / 100000 := by
    have h := Kepler.NliBanks17.nb17_two_hminus_bounds; norm_num at h; exact ⟨by linarith, by linarith⟩
  have hp : hplus = (13254 / 10000 : ℝ) := by unfold hplus; norm_num
  rcases m_q1_sub_master y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h (by linarith [hmn.2, hp]) h3h h4l h4h h5l h5h h6l h6h with h1 | h2
  · left; linarith
  · right; exact h2

/-- RM3b #3: Verbatim `Nli.lean` theorem `nliRestGLFVCVK4y4subcrit : bank_GLFVCVK4y4subcrit`! -/
theorem nliRestGLFVCVK4y4subcrit_proved : bank_GLFVCVK4y4subcrit := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rcases m_q1_sub_master y1 y3 y2 y4 y6 y5 h1l h1h h3l h3h h2l h2h h4l h4h h6l h6h h5l h5h with h1 | h2
  · left; rw [← gamma4fgcy_swap23_56]; exact h1
  · right; right; rw [← rad2X_swap23_56]; exact h2

end Kepler.Nli.Masters.RM3b_MQ1Sub
