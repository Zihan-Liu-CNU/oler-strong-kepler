/-
Kepler.Nli.Masters.RM5_GlfSupercrit — Master RM5 (`GLFVCVK4y4supercrit`, 0-`atan` `m0 -> m1` + 6D -> 1D cascade).

Proves `rm5_master` (`y1 ∈ [2h⁻, 2h⁺], y2 ∈ [2, 2h0], y3,y5,y6 ∈ [2, 2h⁻], y4 ∈ [2h⁺, √8] →
gamma4fgcy / 2 > 0.0057 ∨ yOfX rad2X > 2`), which immediately yields:
  1. Verbatim `bank_GLFVCVK4y4supercrit` (`nliRestGLFVCVK4y4supercrit_proved`)
  2. The `y4 ∈ [2h⁺, √8]` branch of `bank_QITNPEA5400790175b` in 1 line!

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Masters.BoxConcaveBounds
public import Kepler.Nli.Masters.Shards.RM5_M0
public import Kepler.Nli.Masters.Shards.RM5_M1_D3_Tree
public import Kepler.Nli.Masters.Shards.RM5_M1_Rest
public import Kepler.Nli.Banks.Rest.NliBanks17
public import Kepler.Text.Packing.PA21.Tsk034Capstone


@[expose] public section

namespace Kepler.Nli.Masters.RM5_GlfSupercrit

open OxI Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def deltaXY vec6)
open Kepler.Nli.Engines.LpCompact (checkLpTreeFlat56 checkLpTreeFlat56_sound LpTreeL2Plus)
open Kepler.Nli.Masters
open Kepler.Nli.Masters.Shards

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2400000

private theorem sqrt8_le_bound : Real.sqrt 8 ≤ (2828427125 / 1000000000 : ℝ) := by
  have h : (8 : ℝ) ≤ (2828427125 / 1000000000 : ℝ) ^ 2 := by norm_num
  have h1 := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (by norm_num)] at h1

private theorem rm5_sub_bounds {b : CBox6} {x : Fin 6 → ℝ}
    (hb : ∀ i : Fin 6,
      (qrToQ (rm5_delta_pos_box.lo i) : ℝ) ≤ (qrToQ (b.lo i) : ℝ) ∧
      (qrToQ (b.hi i) : ℝ) ≤ (qrToQ (rm5_delta_pos_box.hi i) : ℝ))
    (hx : (tBox b).mem x) :
    ((24635 / 10000 : ℝ) ≤ x 0 ∧ x 0 ≤ 6627 / 2500) ∧
    ((2 : ℝ) ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧
    ((2 : ℝ) ≤ x 2 ∧ x 2 ≤ 246352 / 100000) ∧
    ((6627 / 2500 : ℝ) ≤ x 3 ∧ x 3 ≤ 2828427125 / 1000000000) ∧
    ((2 : ℝ) ≤ x 4 ∧ x 4 ≤ 246352 / 100000) ∧
    ((2 : ℝ) ≤ x 5 ∧ x 5 ≤ 246352 / 100000) := by
  have hsub : ∀ i : Fin 6, (qrToQ (rm5_delta_pos_box.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (rm5_delta_pos_box.hi i) : ℝ) := fun i =>
    ⟨le_trans (hb i).1 (hx i).1, le_trans (hx i).2 (hb i).2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hsub 0; simp only [rm5_delta_pos_box, vec6, qrToQ_def] at h; norm_num at h; exact ⟨by linarith, by linarith⟩
  · have h := hsub 1; simp only [rm5_delta_pos_box, vec6, qrToQ_def] at h; norm_num at h; exact ⟨by linarith, by linarith⟩
  · have h := hsub 2; simp only [rm5_delta_pos_box, vec6, qrToQ_def] at h; norm_num at h; exact ⟨by linarith, by linarith⟩
  · have h := hsub 3; simp only [rm5_delta_pos_box, vec6, qrToQ_def] at h; norm_num at h; exact ⟨by linarith, by linarith⟩
  · have h := hsub 4; simp only [rm5_delta_pos_box, vec6, qrToQ_def] at h; norm_num at h; exact ⟨by linarith, by linarith⟩
  · have h := hsub 5; simp only [rm5_delta_pos_box, vec6, qrToQ_def] at h; norm_num at h; exact ⟨by linarith, by linarith⟩

/-- General 1D downward-Fermat step on any sub-box of RM5! -/
private theorem rm5_fermat_step
    (axis : Fin 6) (lmMask : Fin 6 → Bool) (root : CBox6) (tree : LpTreeL2Plus)
    (hsub : ∀ i : Fin 6,
      (qrToQ (rm5_delta_pos_box.lo i) : ℝ) ≤ (qrToQ (root.lo i) : ℝ) ∧
      (qrToQ (root.hi i) : ℝ) ≤ (qrToQ (rm5_delta_pos_box.hi i) : ℝ))
    (hallow : lmMask axis = true → vec6 true false false true false false axis = false)
    (hlm : ∀ x, (tBox root).mem x → ∀ i : Fin 6, if lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (hchk : checkLpTreeFlat56
      [mkRad2Gt2Adapter, mkSchlafliAdapter axis 2 lmMask,
       mkGamma4Adapter (vec6 true false false true false false) 2 lmMask (mkQR (-57) 10000)]
      none [] root tree = true)
    (hbase : ∀ x, (tBox root).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY (Function.update x axis (qrToQ (root.lo axis) : ℝ)) ∨
      0 < gamma4DivTarget 2 (-57 / 10000) (Function.update x axis (qrToQ (root.lo axis) : ℝ))) :
    ∀ x, (tBox root).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  have hcond : ∀ x, (tBox root).mem x →
      (∀ i : Fin 6, 0 < x i) ∧ 0 < deltaXY x ∧
      (∀ k : Fin 6, if vec6 true false false true false false k then -1 < dihRatio k x else dihRatio k x < 1) := by
    intro x hx
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := rm5_sub_bounds hsub hx
    obtain ⟨hD, hdih⟩ := rm5_delta_and_dih x h0 h1 h2 h3 h4 h5
    exact ⟨fun i => by match i with | 0 | 1 | 2 | 3 | 4 | 5 => linarith, by linarith, hdih⟩
  have hsch_t : lmMask axis = true → ∀ x, (tBox root).mem x → dihRatio axis x < 1 := fun hlma x hx => by
    have hdih := (hcond x hx).2.2 axis
    simpa [hallow hlma] using hdih
  have hdisj : ∀ x, (tBox root).mem x →
      0 < rhoSub8DeltaY x ∨ 0 < schlafliTarget axis lmMask x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
    have hsound := checkLpTreeFlat56_sound
      [mkRad2Gt2Adapter, mkSchlafliAdapter axis 2 lmMask,
       mkGamma4Adapter (vec6 true false false true false false) 2 lmMask (mkQR (-57) 10000)]
      [rhoSub8DeltaY, schlafliTarget axis lmMask, gamma4DivTarget 2 (qrToQ (mkQR (-57) 10000) : ℝ)]
      none root rfl
      (by
        intro idx mk F hmk hF
        match idx with
        | 0 => simp at hmk hF; subst hmk; subst hF; exact mkRad2Gt2Adapter_sound root
        | 1 =>
          simp at hmk hF; subst hmk; subst hF
          exact mkSchlafliAdapter_sound axis lmMask root
            (fun x hx => (hcond x hx).1) (fun x hx => (hcond x hx).2.1) hsch_t
        | 2 =>
          cases hmk; cases hF
          exact mkGamma4Adapter_sound (vec6 true false false true false false) 2 (by omega) lmMask (mkQR (-57) 10000) root
            (fun x hx => (hcond x hx).1) (fun x hx => (hcond x hx).2.1) hlm (fun x hx => (hcond x hx).2.2)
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
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := rm5_sub_bounds hsub hx
    intro i; match i with | 0 | 1 | 2 | 3 | 4 | 5 => linarith
  have hlo2 : 2 ≤ lo := by
    have := rm5_sub_bounds hsub (hupd_mem lo ⟨le_refl lo, hle⟩)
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

/-- Base 1D face (`rm5_m1_1D`): `y1 ∈ [2h⁻, 2.52], y2=y3=y5=y6=2, y4=2h⁺`. -/
private theorem rm5_1D_proved :
    ∀ x, (tBox rm5_m1_1D_box).mem x →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  have hsub : ∀ i : Fin 6,
      (qrToQ (rm5_delta_pos_box.lo i) : ℝ) ≤ (qrToQ (rm5_m1_1D_box.lo i) : ℝ) ∧
      (qrToQ (rm5_m1_1D_box.hi i) : ℝ) ≤ (qrToQ (rm5_delta_pos_box.hi i) : ℝ) := by
    intro i; fin_cases i <;>
      (simp [rm5_delta_pos_box, rm5_m1_1D_box, vec6, qrToQ_def]; norm_num)
  have hlm : ∀ x, (tBox rm5_m1_1D_box).mem x → ∀ i : Fin 6,
      if vec6 true true true false true true i then x i ≤ 2 * h0 else 2 * h0 ≤ x i := by
    intro x hx i; have hi := hx i; fin_cases i <;>
      (simp [tBox, rm5_m1_1D_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  have hcond : ∀ x, (tBox rm5_m1_1D_box).mem x →
      (∀ i : Fin 6, 0 < x i) ∧ 0 < deltaXY x ∧
      (∀ k : Fin 6, if vec6 true false false true false false k then -1 < dihRatio k x else dihRatio k x < 1) := by
    intro x hx
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := rm5_sub_bounds hsub hx
    obtain ⟨hD, hdih⟩ := rm5_delta_and_dih x h0 h1 h2 h3 h4 h5
    exact ⟨fun i => by match i with | 0 | 1 | 2 | 3 | 4 | 5 => linarith, by linarith, hdih⟩
  have hsound := checkLpTreeFlat56_sound
    [mkRad2Gt2Adapter, mkGamma4Adapter (vec6 true false false true false false) 2 (vec6 true true true false true true) (mkQR (-57) 10000)]
    [rhoSub8DeltaY, gamma4DivTarget 2 (qrToQ (mkQR (-57) 10000) : ℝ)]
    none rm5_m1_1D_box rfl
    (by
      intro idx mk F hmk hF
      match idx with
      | 0 => simp at hmk hF; subst hmk; subst hF; exact mkRad2Gt2Adapter_sound rm5_m1_1D_box
      | 1 =>
        cases hmk; cases hF
        exact mkGamma4Adapter_sound (vec6 true false false true false false) 2 (by omega)
          (vec6 true true true false true true) (mkQR (-57) 10000) rm5_m1_1D_box
          (fun x hx => (hcond x hx).1) (fun x hx => (hcond x hx).2.1) hlm (fun x hx => (hcond x hx).2.2)
      | n + 2 => simp at hmk)
    rm5_m1_1D_tree [] rm5_m1_1D_box (fun _ h => h) rm5_m1_1D_ok
  intro x hx
  obtain ⟨F, hFmem, hFpos⟩ := hsound x hx (by simp) trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
  rcases hFmem with rfl | rfl
  · exact Or.inl hFpos
  · right; rw [qrToQ_mkQR (-57) 10000 (by omega)] at hFpos; simpa [gamma4DivTarget] using hFpos

private theorem rm5_m1_d4_proved :
    ∀ x, (tBox rm5_m1_d4_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm5_fermat_step 3 (vec6 true true true false true true) rm5_m1_d4_box rm5_m1_d4_tree ?_ (by decide) ?_ rm5_m1_d4_ok ?_
  · intro i; fin_cases i <;> (simp [rm5_delta_pos_box, rm5_m1_d4_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm5_m1_d4_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx _; apply rm5_1D_proved
    intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm5_m1_1D_box, rm5_m1_d4_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))

private theorem rm5_m1_d2_proved :
    ∀ x, (tBox rm5_m1_d2_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm5_fermat_step 1 (vec6 true true true false true true) rm5_m1_d2_box rm5_m1_d2_tree ?_ (by decide) ?_ rm5_m1_d2_ok ?_
  · intro i; fin_cases i <;> (simp [rm5_delta_pos_box, rm5_m1_d2_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm5_m1_d2_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx hx8; apply rm5_m1_d4_proved
    · intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm5_m1_d4_box, rm5_m1_d2_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))
    · intro i; by_cases hi : i = 1
      · subst hi; simp only [Function.update_self]; exact le_trans (hx 1).1 (hx8 1)
      · simp [Function.update, hi]; exact hx8 i

private theorem rm5_m1_d6_proved :
    ∀ x, (tBox rm5_m1_d6_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm5_fermat_step 5 (vec6 true true true false true true) rm5_m1_d6_box rm5_m1_d6_tree ?_ (by decide) ?_ rm5_m1_d6_ok ?_
  · intro i; fin_cases i <;> (simp [rm5_delta_pos_box, rm5_m1_d6_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm5_m1_d6_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx hx8; apply rm5_m1_d2_proved
    · intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm5_m1_d2_box, rm5_m1_d6_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))
    · intro i; by_cases hi : i = 5
      · subst hi; simp only [Function.update_self]; exact le_trans (hx 5).1 (hx8 5)
      · simp [Function.update, hi]; exact hx8 i

private theorem rm5_m1_d5_proved :
    ∀ x, (tBox rm5_m1_d5_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm5_fermat_step 4 (vec6 true true true false true true) rm5_m1_d5_box rm5_m1_d5_tree ?_ (by decide) ?_ rm5_m1_d5_ok ?_
  · intro i; fin_cases i <;> (simp [rm5_delta_pos_box, rm5_m1_d5_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm5_m1_d5_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx hx8; apply rm5_m1_d6_proved
    · intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm5_m1_d6_box, rm5_m1_d5_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))
    · intro i; by_cases hi : i = 4
      · subst hi; simp only [Function.update_self]; exact le_trans (hx 4).1 (hx8 4)
      · simp [Function.update, hi]; exact hx8 i

private theorem rm5_m1_d3_proved :
    ∀ x, (tBox rm5_m1_d3_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm5_fermat_step 2 (vec6 true true true false true true) rm5_m1_d3_box rm5_m1_d3_tree ?_ (by decide) ?_ rm5_m1_d3_ok ?_
  · intro i; fin_cases i <;> (simp [rm5_delta_pos_box, rm5_m1_d3_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm5_m1_d3_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx hx8; apply rm5_m1_d5_proved
    · intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm5_m1_d5_box, rm5_m1_d3_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))
    · intro i; by_cases hi : i = 2
      · subst hi; simp only [Function.update_self]; exact le_trans (hx 2).1 (hx8 2)
      · simp [Function.update, hi]; exact hx8 i

private theorem rm5_m0_d1_proved :
    ∀ x, (tBox rm5_m0_d1_box).mem x → (∀ i : Fin 6, x i ≤ Real.sqrt 8) →
      0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
  refine rm5_fermat_step 0 (vec6 false true true false true true) rm5_m0_d1_box rm5_m0_d1_tree ?_ (by decide) ?_ rm5_m0_d1_ok ?_
  · intro i; fin_cases i <;> (simp [rm5_delta_pos_box, rm5_m0_d1_box, vec6, qrToQ_def]; try norm_num)
  · intro x hx i; have hi := hx i; fin_cases i <;> (simp [tBox, rm5_m0_d1_box, vec6, qrToQ_def, h0] at hi ⊢; norm_num at hi ⊢; linarith)
  · intro x hx hx8; apply rm5_m1_d3_proved
    · intro i; have hi := hx i; fin_cases i <;> (simp [tBox, rm5_m1_d3_box, rm5_m0_d1_box, Function.update, vec6, qrToQ_def] at hi ⊢; try (norm_num at hi ⊢); try (constructor <;> linarith))
    · intro i; by_cases hi : i = 0
      · subst hi; simp only [Function.update_self]; exact le_trans (hx 0).1 (hx8 0)
      · simp [Function.update, hi]; exact hx8 i

/-- Master RM5 theorem (reused by both `GLFVCVK4y4supercrit` and the `y4 ≥ 2h⁺` branch of `5400b`). -/
theorem rm5_master :
    ∀ y1 y2 y3 y4 y5 y6 : ℝ,
      2 * hminus ≤ y1 → y1 ≤ 2 * hplus →
      2 ≤ y2 → y2 ≤ 2 * h0 →
      2 ≤ y3 → y3 ≤ 2 * hminus →
      2 * hplus ≤ y4 → y4 ≤ Real.sqrt 8 →
      2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 > 0.0057 ∨
        yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hmn : (24635 / 10000 : ℝ) ≤ 2 * hminus ∧ 2 * hminus ≤ 246352 / 100000 := by
    have h := Kepler.NliBanks17.nb17_two_hminus_bounds; norm_num at h; exact ⟨by linarith, by linarith⟩
  have hp : hplus = (13254 / 10000 : ℝ) := by unfold hplus; norm_num
  have hh0 : h0 = (126 / 100 : ℝ) := by unfold h0; norm_num
  have h8 := sqrt8_le_bound
  have hsq8_ge : (6627 / 2500 : ℝ) ≤ Real.sqrt 8 := by
    have h : (6627 / 2500 : ℝ) ^ 2 ≤ 8 := by norm_num
    have h1 := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq (by norm_num)] at h1
  let x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hx8 : ∀ i : Fin 6, x i ≤ Real.sqrt 8 := by
    intro i; fin_cases i <;> (dsimp [x, vec6]; linarith [hmn.2, hsq8_ge, hp, hh0])
  have hD : 0 < deltaXY x := by
    have := (rm5_delta_and_dih x
      ⟨by dsimp [x, vec6]; linarith [hmn.1], by dsimp [x, vec6]; linarith [hp]⟩
      ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hh0]⟩
      ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩
      ⟨by dsimp [x, vec6]; linarith [hp], by dsimp [x, vec6]; exact le_trans h4h h8⟩
      ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩
      ⟨by dsimp [x, vec6]; linarith, by dsimp [x, vec6]; linarith [hmn.2]⟩).1
    linarith
  have hdisj : 0 < rhoSub8DeltaY x ∨ 0 < gamma4DivTarget 2 (-57 / 10000) x := by
    by_cases hy1 : y1 ≤ 63 / 25
    · apply rm5_m1_d3_proved x _ hx8
      intro i; fin_cases i <;>
        (simp only [x, tBox, rm5_m1_d3_box, vec6, qrToQ_def]; norm_num; constructor <;> linarith [hmn.1, hmn.2, hp, hh0, h8])
    · apply rm5_m0_d1_proved x _ hx8
      intro i; fin_cases i <;>
        (simp only [x, tBox, rm5_m0_d1_box, vec6, qrToQ_def]; norm_num; constructor <;> linarith [hmn.1, hmn.2, hp, hh0, h8])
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

/-- Verbatim `Nli.lean` theorem `nliRestGLFVCVK4y4supercrit : bank_GLFVCVK4y4supercrit`! -/
theorem nliRestGLFVCVK4y4supercrit_proved : bank_GLFVCVK4y4supercrit := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rcases rm5_master y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inr h2)

end Kepler.Nli.Masters.RM5_GlfSupercrit
