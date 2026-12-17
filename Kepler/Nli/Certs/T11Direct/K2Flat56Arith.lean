/-
Kepler.Nli.T11Direct.K2Flat56Arith — Zero-`Taylor*` `2^-56` Arithmetic, `atan`, `sol0`, and `C²` Taylor Foundations.

Proves `k2EvalRootFlat56_sound` and `k2SlackOk56_pos` directly for the unified `2^-56`
`Kepler.Nli.Engines.LpCompact.FlatCore` evaluator (`pEvalRootFlat56`, `pSlackOk56`) using ONLY
`LpCompact.FlatCore` + `Kepler.Text.LocalAuto1` + `Kepler.Text.PackingAuto2` + pure Mathlib —
ZERO direct or transitive imports of `Kepler.Text.TaylorSecond.*` or `Kepler.Text.TaylorCert.*`!

Also provides zero-`Taylor*` proofs of `atn2_eq_arctan`, `solY_two_eq_sol0`,
`const1_eq_sol0_div_pi`, `one_add_const1_mul_pi`, `const1_pos`, `taumX4Atn`, and
`taumX4Atn_eq_taum`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCore
public import Kepler.Text.Local.Scs.MainEstimate

public import Kepler.Text.Local.Scs.AppendixConcl

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Kepler.Nli.T11Direct.K2Flat56Sound

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB)
open Kepler.Nli.Engines.LpCompact
open Filter
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 800000

/-! ## 0. Standalone `OxI.QR` / `CBox6` / `FoldF` / `partial1-2` / `atan` / `sol0` Foundations -/

def qrToQ (q : OxI.QR) : ℚ := (q.n : ℚ) / ((q.d : ℚ) + 1)

def boxMem6 (b : CBox6) (x : Fin 6 → ℝ) : Prop :=
  ∀ i : Fin 6, (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ)

theorem qrToQ_le_R {a b : OxI.QR} (h : a.le b = true) :
    (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  unfold OxI.QR.le at h
  simp only [decide_eq_true_eq] at h
  unfold qrToQ
  push_cast
  have hda : (0 : ℝ) < (a.d : ℝ) + 1 := by positivity
  have hdb : (0 : ℝ) < (b.d : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hda hdb]
  exact_mod_cast h

theorem qrMid_toQ (a b : OxI.QR) :
    qrToQ (qrMid a b) = (qrToQ a + qrToQ b) / 2 := by
  rcases a with ⟨an, ad⟩
  rcases b with ⟨bn, bd⟩
  unfold qrMid qrToQ
  dsimp only
  by_cases hd : (ad == bd) = true
  · rw [if_pos hd]
    have hdeq : ad = bd := by simpa using hd
    subst hdeq
    have hne : (ad : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring
  · rw [if_neg hd]
    unfold OxI.QR.add OxI.QR.mul OxI.dHalf
    dsimp only
    have hda : (ad : ℚ) + 1 ≠ 0 := by positivity
    have hdb : (bd : ℚ) + 1 ≠ 0 := by positivity
    have hp1 : 1 ≤ (ad + 1) * (bd + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hp2 : 1 ≤ ((ad + 1) * (bd + 1) - 1 + 1) * (1 + 1) := Nat.mul_pos (by omega) (by decide)
    have hden : ((((ad + 1) * (bd + 1) - 1 + 1) * (1 + 1) - 1 : Nat) : ℚ) + 1 =
        2 * (((ad : ℚ) + 1) * ((bd : ℚ) + 1)) := by
      have hnat : ((ad + 1) * (bd + 1) - 1 + 1) * (1 + 1) - 1 + 1 = 2 * ((ad + 1) * (bd + 1)) := by
        rw [Nat.sub_add_cancel hp2, Nat.sub_add_cancel hp1]; ring
      exact_mod_cast hnat
    rw [hden]; push_cast; field_simp [hda, hdb]

theorem qrRad_toQ (a b : OxI.QR) :
    qrToQ (qrRad a b) = (qrToQ b - qrToQ a) / 2 := by
  rcases a with ⟨an, ad⟩
  rcases b with ⟨bn, bd⟩
  unfold qrRad qrToQ
  dsimp only
  by_cases hd : (ad == bd) = true
  · rw [if_pos hd]
    have hdeq : ad = bd := by simpa using hd
    subst hdeq
    have hne : (ad : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring
  · rw [if_neg hd]
    unfold OxI.QR.sub OxI.QR.mul OxI.dHalf
    dsimp only
    have hda : (ad : ℚ) + 1 ≠ 0 := by positivity
    have hdb : (bd : ℚ) + 1 ≠ 0 := by positivity
    have hp1 : 1 ≤ (bd + 1) * (ad + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hp2 : 1 ≤ ((bd + 1) * (ad + 1) - 1 + 1) * (1 + 1) := Nat.mul_pos (by omega) (by decide)
    have hden : ((((bd + 1) * (ad + 1) - 1 + 1) * (1 + 1) - 1 : Nat) : ℚ) + 1 =
        2 * (((bd : ℚ) + 1) * ((ad : ℚ) + 1)) := by
      have hnat : ((bd + 1) * (ad + 1) - 1 + 1) * (1 + 1) - 1 + 1 = 2 * ((bd + 1) * (ad + 1)) := by
        rw [Nat.sub_add_cancel hp2, Nat.sub_add_cancel hp1]; ring
      exact_mod_cast hnat
    rw [hden]; push_cast; field_simp [hda, hdb]

def nthOptF {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => nthOptF xs k

def idxGetF {α : Type} (prev : List α) (i : Nat) : Option α :=
  nthOptF prev (prev.length - 1 - i)

def FoldF {α β : Type} (step : List β → α → Option β) : List α → List β → Option (List β)
  | [], acc => some acc
  | nd :: rest, acc =>
      match step acc nd with
      | none => none
      | some v => FoldF step rest (v :: acc)

noncomputable def evalFlatFunI (prev : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.op with
  | 0 => some (fun _ => (qrToQ nd.p0 : ℝ))
  | 1 => if h : nd.a < 6 then some (fun x => x ⟨nd.a, h⟩) else none
  | 2 => match idxGetF prev nd.a, idxGetF prev nd.b with
         | some A, some B => some (fun x => A x + B x) | _, _ => none
  | 3 => match idxGetF prev nd.a, idxGetF prev nd.b with
         | some A, some B => some (fun x => A x - B x) | _, _ => none
  | 4 => match idxGetF prev nd.a, idxGetF prev nd.b with
         | some A, some B => some (fun x => A x * B x) | _, _ => none
  | 5 => match idxGetF prev nd.a with | some A => some (fun x => (A x)⁻¹) | none => none
  | 6 => match idxGetF prev nd.a with | some A => some (fun x => Real.sqrt (A x)) | none => none
  | 7 => match nd.a with
         | 0 => some (fun _ => Real.pi / 2)
         | 1 => some (fun _ => Real.pi / 4)
         | 2 => some (fun _ => Real.pi)
         | 3 => some (fun _ => sol0)
         | 4 => some (fun _ => const1)
         | 5 => some (fun _ => (25 / 13 : ℝ) * const1)
         | 6 => some (fun _ => Real.sqrt 8)
         | _ => none
  | 11 => match idxGetF prev nd.a with | some A => some (fun x => Real.arctan (A x)) | none => none
  | _ => none

/-! ### Pure-Mathlib `partial1`, `partial2`, and 2nd-order Taylor identity -/

noncomputable def coord {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

noncomputable def partial1 {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (coord i)

noncomputable def partial2 {n : ℕ} (j i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ (fun y => partial1 i f y) x (coord j)

theorem contDiffAt_partial1 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    ContDiffAt ℝ 1 (fun y => partial1 i f y) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem differentiableAt_partial1 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    DifferentiableAt ℝ (fun y => partial1 i f y) x :=
  (contDiffAt_partial1 hf i).differentiableAt one_ne_zero

theorem partial2_eq_fderiv_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (j i : Fin n) :
    partial2 j i f x = fderiv ℝ (fderiv ℝ f) x (coord j) (coord i) := by
  have hc : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := fderiv_clm_apply hc (differentiableAt_const (c := coord i))
  have happ := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (coord j)) h
  simpa only [partial2, partial1, fderiv_const_apply, Pi.zero_apply, zero_apply, map_zero,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_apply,
    add_apply, ContinuousLinearMap.flip_apply, zero_add] using happ

theorem partial2_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (j i : Fin n) :
    partial2 j i f x = partial2 i j f x := by
  rw [partial2_eq_fderiv_fderiv hf, partial2_eq_fderiv_fderiv hf]
  exact hf.isSymmSndFDerivAt (by simp) (coord j) (coord i)

theorem partial1_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (i : Fin n) :
    partial1 i (fun y => f y + g y) x = partial1 i f x + partial1 i g x := by
  unfold partial1
  rw [fderiv_fun_add (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)]
  rfl

theorem partial1_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (i : Fin n) :
    partial1 i (fun y => f y - g y) x = partial1 i f x - partial1 i g x := by
  unfold partial1
  rw [fderiv_fun_sub (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)]
  rfl

theorem partial1_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (i : Fin n) :
    partial1 i (fun y => f y * g y) x = f x * partial1 i g x + g x * partial1 i f x := by
  unfold partial1
  rw [fderiv_fun_mul (hf.differentiableAt one_ne_zero) (hg.differentiableAt one_ne_zero)]
  simp only [add_apply, smul_apply, smul_eq_mul]

theorem partial1_comp {n : ℕ} {u : ℝ → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hu : ContDiffAt ℝ 1 u (f x)) (hf : ContDiffAt ℝ 1 f x) (i : Fin n) :
    partial1 i (u ∘ f) x = deriv u (f x) * partial1 i f x := by
  unfold partial1
  rw [fderiv_comp x (hu.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)]
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]

theorem partial2_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (j i : Fin n) :
    partial2 j i (fun y => f y + g y) x = partial2 j i f x + partial2 j i g x := by
  have he : (fun y => partial1 i (fun z => f z + g z) y) =ᶠ[𝓝 x]
      (fun y => partial1 i f y + partial1 i g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact partial1_add (hyf.of_le (by norm_num)) (hyg.of_le (by norm_num)) i
  unfold partial2
  rw [he.fderiv_eq, fderiv_fun_add (differentiableAt_partial1 hf i) (differentiableAt_partial1 hg i)]
  rfl

theorem partial2_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (j i : Fin n) :
    partial2 j i (fun y => f y - g y) x = partial2 j i f x - partial2 j i g x := by
  have he : (fun y => partial1 i (fun z => f z - g z) y) =ᶠ[𝓝 x]
      (fun y => partial1 i f y - partial1 i g y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact partial1_sub (hyf.of_le (by norm_num)) (hyg.of_le (by norm_num)) i
  unfold partial2
  rw [he.fderiv_eq, fderiv_fun_sub (differentiableAt_partial1 hf i) (differentiableAt_partial1 hg i)]
  rfl

theorem partial2_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (j i : Fin n) :
    partial2 j i (fun y => f y * g y) x =
      (f x * partial2 j i g x + partial1 i g x * partial1 j f x) +
        (g x * partial2 j i f x + partial1 i f x * partial1 j g x) := by
  have he : (fun y => partial1 i (fun z => f z * g z) y) =ᶠ[𝓝 x]
      (fun y => f y * partial1 i g y + g y * partial1 i f y) := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hyf hyg
    exact partial1_mul (hyf.of_le (by norm_num)) (hyg.of_le (by norm_num)) i
  have hdf : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hdfi : DifferentiableAt ℝ (fun y => partial1 i f y) x := differentiableAt_partial1 hf i
  have hdgi : DifferentiableAt ℝ (fun y => partial1 i g y) x := differentiableAt_partial1 hg i
  have hder := (hdf.hasFDerivAt.mul hdgi.hasFDerivAt).add (hdg.hasFDerivAt.mul hdfi.hasFDerivAt)
  change HasFDerivAt (fun y => f y * partial1 i g y + g y * partial1 i f y)
    (f x • fderiv ℝ (fun y => partial1 i g y) x + partial1 i g x • fderiv ℝ f x +
      (g x • fderiv ℝ (fun y => partial1 i f y) x + partial1 i f x • fderiv ℝ g x)) x at hder
  unfold partial2
  rw [he.fderiv_eq, hder.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rfl

theorem partial2_comp {n : ℕ} {u : ℝ → ℝ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hu : ContDiffAt ℝ 2 u (f x)) (hf : ContDiffAt ℝ 2 f x) (j i : Fin n) :
    partial2 j i (u ∘ f) x =
      (deriv (deriv u) (f x) * partial1 j f x) * partial1 i f x +
        deriv u (f x) * partial2 j i f x := by
  have he : (fun y => partial1 i (u ∘ f) y) =ᶠ[𝓝 x]
      (fun y => deriv u (f y) * partial1 i f y) := by
    filter_upwards [hf.continuousAt (hu.eventually (by norm_num)),
      hf.eventually (by norm_num)] with y hyu hyf
    change ContDiffAt ℝ 2 u (f y) at hyu
    exact partial1_comp (hyu.of_le (by norm_num)) (hyf.of_le (by norm_num)) i
  have hdu : DifferentiableAt ℝ (fun y => deriv u (f y)) x := by
    have h1 : DifferentiableAt ℝ (deriv u) (f x) :=
      (hu.derivWithin (by norm_num)).differentiableAt one_ne_zero
    exact h1.comp x (hf.differentiableAt (by norm_num))
  have hdfi : DifferentiableAt ℝ (fun y => partial1 i f y) x := differentiableAt_partial1 hf i
  have he' : (fun y => deriv u (f y)) =ᶠ[𝓝 x] (deriv u ∘ f) :=
    Filter.Eventually.of_forall (fun _ => rfl)
  have hsecond : partial1 j (deriv u ∘ f) x = deriv (deriv u) (f x) * partial1 j f x :=
    partial1_comp (hu.derivWithin (by norm_num)) (hf.of_le (by norm_num)) j
  unfold partial2
  rw [he.fderiv_eq, fderiv_fun_mul hdu hdfi]
  change deriv u (f x) * fderiv ℝ (fun y => partial1 i f y) x (coord j) +
    partial1 i f x * fderiv ℝ (fun y => deriv u (f y)) x (coord j) = _
  rw [show fderiv ℝ (fun y => deriv u (f y)) x (coord j) =
    deriv (deriv u) (f x) * partial1 j f x by
      rw [← hsecond]
      apply congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (coord j))
      exact he'.fderiv_eq]
  ring

theorem clm_apply_eq_sum_coordN {n : Nat} (L : (Fin n → ℝ) →L[ℝ] ℝ) (h : Fin n → ℝ) :
    L h = ∑ i, h i * L (coord i) := by
  have hdecomp : h = ∑ i, h i • coord i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, coord, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have hjb : ¬ (j = b) := fun hj => hb hj.symm
      simp only [hjb, if_false, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul]

theorem taylorN_exact_point {n : Nat} {f : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)}
    {c : Fin n → ℝ}
    (hc : c ∈ D)
    (hconv : ∀ x ∈ D, ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i => c i + t * (x i - c i)) ∈ D)
    (hC2 : ∀ x ∈ D, ContDiffAt ℝ 2 f x)
    {x : Fin n → ℝ} (hx : x ∈ D) :
    ∃ ξ ∈ D,
      f x = f c + (∑ i, (x i - c i) * partial1 i f c) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, (x i - c i) * (x j - c j) * partial2 j i f ξ := by
  set h : Fin n → ℝ := fun i => x i - c i with hh
  set γ : ℝ → (Fin n → ℝ) := fun t i => c i + t * h i with hγ
  set G : ℝ → ℝ := fun t => f (γ t) with hG
  have hγ0 : γ 0 = c := by funext i; simp [hγ]
  have hγ1 : γ 1 = x := by funext i; simp only [hγ, one_mul, hh]; ring
  have hγγ : γ = fun t => c + t • h := by funext t i; simp [hγ, Pi.add_apply, Pi.smul_apply]
  have hγderiv : ∀ t, HasDerivAt γ h t := by
    intro t; rw [hγγ]
    have h1 : HasDerivAt (fun t : ℝ => t • h) ((1 : ℝ) • h) t := (hasDerivAt_id t).smul_const h
    exact (h1.const_add c).congr_deriv (by simp)
  have hγmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := fun t ht => hconv x hx t ht
  have hG2 : ContDiffOn ℝ 2 G (Set.Icc (0 : ℝ) 1) := by
    have hf2 : ContDiffOn ℝ 2 f D := fun y hy => (hC2 y hy).contDiffWithinAt
    have hγ2 : ContDiffOn ℝ 2 γ (Set.Icc (0 : ℝ) 1) := by
      rw [hγγ]; exact contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const)
    exact hf2.comp hγ2 hγmem
  have hG1 : ∀ t, γ t ∈ D → HasDerivAt G (∑ i, h i * partial1 i f (γ t)) t := by
    intro t hmem
    have hfD : DifferentiableAt ℝ f (γ t) := (hC2 (γ t) hmem).differentiableAt (by norm_num)
    have hG' : HasDerivAt G (fderiv ℝ f (γ t) h) t := hfD.hasFDerivAt.comp_hasDerivAt t (hγderiv t)
    have hexp : fderiv ℝ f (γ t) h = ∑ i, h i * partial1 i f (γ t) :=
      clm_apply_eq_sum_coordN (fderiv ℝ f (γ t)) h
    simpa [hexp] using hG'
  have hG1c : ContDiffOn ℝ 1 G (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]; exact hG2.of_le (by norm_num)
  have hGd : DifferentiableOn ℝ (iteratedDerivWithin 1 G (Set.uIcc (0 : ℝ) 1))
      (Set.uIoo (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (hG2.differentiableOn_iteratedDerivWithin (m := 1)
      (by norm_num) (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))).mono Set.Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, hLag⟩ :=
    taylor_mean_remainder_lagrange (f := G) (x := 1) (x₀ := 0) (n := 1) (by norm_num) hG1c hGd
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hLag
  have hξmem : ξ ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hξ; exact hξ
  have hset : Set.Icc (0 : ℝ) 1 =ᶠ[𝓝[{(0 : ℝ)}ᶜ] 0] Set.Ici 0 := by
    have hmem' : Set.Iio (1 : ℝ) ∈ 𝓝[{(0 : ℝ)}ᶜ] (0 : ℝ) :=
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num))
    filter_upwards [hmem'] with y hy
    exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt (Set.mem_Iio.mp hy)⟩⟩
  have hd0 : deriv G 0 = ∑ i, h i * partial1 i f c := by
    have h := (hG1 0 (by rw [hγ0]; exact hc)).deriv; rw [hγ0] at h; exact h
  have hdw : derivWithin G (Set.Icc (0 : ℝ) 1) 0 = deriv G 0 := by
    rw [derivWithin_congr_set' 0 hset]
    have h := ((hG1 0 (by rw [hγ0]; exact hc)).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ici 0)
    rw [hγ0] at h; exact h.trans hd0.symm
  have htw : taylorWithinEval G 1 (Set.Icc (0 : ℝ) 1) 0 1 = G 0 + deriv G 0 := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    have h1 : iteratedDerivWithin (0 + 1) G (Set.Icc (0 : ℝ) 1) 0 = deriv G 0 := by
      rw [iteratedDerivWithin_one, hdw]
    rw [h1]; norm_num
  have hξcont : ∀ᶠ t in 𝓝 ξ, ContDiffAt ℝ 2 G t := by
    filter_upwards [isOpen_Ioo.mem_nhds hξmem] with t ht
    exact (hC2 (γ t) (hγmem t (Set.Ioo_subset_Icc_self ht))).comp t (by rw [hγγ]; fun_prop)
  have hsec : iteratedDerivWithin 2 G (Set.Icc (0 : ℝ) 1) ξ = deriv (deriv G) ξ := by
    have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedDeriv hs hξcont.self_of_nhds (Set.Ioo_subset_Icc_self hξmem),
        iteratedDeriv_eq_iterate]; rfl
  have hTaylor : G 1 = G 0 + deriv G 0 + deriv (deriv G) ξ / 2 := by
    rw [htw, hsec] at hLag; norm_num at hLag; linarith
  have hd2 : deriv (deriv G) ξ = ∑ i, ∑ j, h i * h j * partial2 j i f (γ ξ) := by
    have hev : deriv G =ᶠ[𝓝 ξ] fun t => ∑ i, h i * partial1 i f (γ t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hξmem] with t ht
      exact (hG1 t (hγmem t (Set.Ioo_subset_Icc_self ht))).deriv
    rw [hev.deriv_eq]
    have hmem : γ ξ ∈ D := hγmem ξ (Set.Ioo_subset_Icc_self hξmem)
    have hstep : ∀ i, HasDerivAt (fun t => h i * partial1 i f (γ t))
        (h i * ∑ j, h j * partial2 j i f (γ ξ)) ξ := by
      intro i
      have hfD : DifferentiableAt ℝ (fun y => partial1 i f y) (γ ξ) :=
        differentiableAt_partial1 (hC2 (γ ξ) hmem) i
      have hd : HasDerivAt (fun t => partial1 i f (γ t))
          (fderiv ℝ (fun y => partial1 i f y) (γ ξ) h) ξ :=
        hfD.hasFDerivAt.comp_hasDerivAt ξ (hγderiv ξ)
      have hexp : fderiv ℝ (fun y => partial1 i f y) (γ ξ) h = ∑ j, h j * partial2 j i f (γ ξ) :=
        clm_apply_eq_sum_coordN (fderiv ℝ (fun y => partial1 i f y) (γ ξ)) h
      rw [hexp] at hd; exact hd.const_mul (h i)
    have hfun : (fun t => ∑ i, h i * partial1 i f (γ t)) = ∑ i, (fun t => h i * partial1 i f (γ t)) := by
      funext t; simp [Finset.sum_apply]
    have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ => hstep i)
    rw [hfun, hsum.deriv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  refine ⟨γ ξ, hγmem ξ (Set.Ioo_subset_Icc_self hξmem), ?_⟩
  have hG0 : G 0 = f c := by simp only [hG, hγ0]
  have hG1' : G 1 = f x := by simp only [hG, hγ1]
  rw [← hG1', hTaylor, hG0, hd0, hd2]; ring

/-! ### Pure-Mathlib `atan` Taylor windows & `sol0`/`const1`/`taumX4Atn` identities -/

noncomputable def atanNLo (s : ℝ) : ℝ :=
  s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13
    - s ^ 15 / 15 + s ^ 17 / 17 - s ^ 19 / 19

noncomputable def atanNHi (s : ℝ) : ℝ :=
  s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13
    - s ^ 15 / 15 + s ^ 17 / 17

def atanCoefQ (k : Nat) : ℚ := 1 / ((2 * k + 1 : Nat) : ℚ)

def atanPolyQ (k : Nat) : Nat → ℚ → ℚ
  | 0, _ => 0
  | m + 1, u => atanCoefQ k + (-u) * atanPolyQ (k + 1) m u

def atanNLoQ' (s : ℚ) : ℚ :=
  s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13
    - s ^ 15 / 15 + s ^ 17 / 17 - s ^ 19 / 19

def atanNHiQ' (s : ℚ) : ℚ :=
  s - s ^ 3 / 3 + s ^ 5 / 5 - s ^ 7 / 7 + s ^ 9 / 9 - s ^ 11 / 11 + s ^ 13 / 13
    - s ^ 15 / 15 + s ^ 17 / 17

theorem atanNLoQ'_eq_poly (s : ℚ) : atanNLoQ' s = s * atanPolyQ 0 10 (s * s) := by
  simp only [atanNLoQ', atanPolyQ, atanCoefQ]; norm_num; ring

theorem atanNHiQ'_eq_poly (s : ℚ) : atanNHiQ' s = s * atanPolyQ 0 9 (s * s) := by
  simp only [atanNHiQ', atanPolyQ, atanCoefQ]; norm_num; ring

theorem atanNLoQ'_cast (s : ℚ) : ((atanNLoQ' s : ℚ) : ℝ) = atanNLo (s : ℝ) := by
  unfold atanNLoQ' atanNLo; push_cast; ring

theorem atanNHiQ'_cast (s : ℚ) : ((atanNHiQ' s : ℚ) : ℝ) = atanNHi (s : ℝ) := by
  unfold atanNHiQ' atanNHi; push_cast; ring

theorem hasDerivAt_pow_div2 (n : ℕ) (hn : 0 < n) (x : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ n / (n : ℝ)) (x ^ (n - 1)) x := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
  have h := (hasDerivAt_pow n x).div_const (n : ℝ)
  have heq : (n : ℝ) * x ^ (n - 1) / (n : ℝ) = x ^ (n - 1) := by field_simp
  rwa [heq] at h

theorem nonneg_of_deriv_nonneg_Ici' {f : ℝ → ℝ} (hC : Continuous f)
    (hD : Differentiable ℝ f) (h0 : f 0 = 0) (hd : ∀ x : ℝ, 0 ≤ deriv f x)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ f s := by
  have hm : MonotoneOn f (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) hC.continuousOn hD.differentiableOn (fun x _ => hd x)
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  rw [h0] at h; exact h

theorem atanNLo_le_arctan {s : ℝ} (hs : 0 ≤ s) : atanNLo s ≤ Real.arctan s := by
  have hdiff : Differentiable ℝ atanNLo := by unfold atanNLo; fun_prop
  have hder : ∀ x : ℝ, deriv (fun y : ℝ => Real.arctan y - atanNLo y) x = x ^ 20 / (1 + x ^ 2) := by
    intro x
    have e1 : (fun y : ℝ => Real.arctan y - atanNLo y) =
        fun y => (((((((((Real.arctan y - y + y ^ 3 / 3) - y ^ 5 / 5) + y ^ 7 / 7) - y ^ 9 / 9) +
          y ^ 11 / 11) - y ^ 13 / 13) + y ^ 15 / 15) - y ^ 17 / 17) + y ^ 19 / 19) := by
      funext y; simp only [atanNLo]; ring
    have h := ((((((((((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).add
      (hasDerivAt_pow_div2 3 (by norm_num) x)).sub (hasDerivAt_pow_div2 5 (by norm_num) x)).add
      (hasDerivAt_pow_div2 7 (by norm_num) x)).sub (hasDerivAt_pow_div2 9 (by norm_num) x)).add
      (hasDerivAt_pow_div2 11 (by norm_num) x)).sub (hasDerivAt_pow_div2 13 (by norm_num) x)).add
      (hasDerivAt_pow_div2 15 (by norm_num) x)).sub (hasDerivAt_pow_div2 17 (by norm_num) x)).add
      (hasDerivAt_pow_div2 19 (by norm_num) x)
    calc deriv (fun y : ℝ => Real.arctan y - atanNLo y) x
        = deriv (fun y => (((((((((Real.arctan y - y + y ^ 3 / 3) - y ^ 5 / 5) + y ^ 7 / 7) - y ^ 9 / 9) +
            y ^ 11 / 11) - y ^ 13 / 13) + y ^ 15 / 15) - y ^ 17 / 17) + y ^ 19 / 19)) x :=
            congrArg (fun F : ℝ → ℝ => deriv F x) e1
      _ = (((((((((1 / (1 + x ^ 2) - 1 + x ^ 2) - x ^ 4) + x ^ 6) - x ^ 8) + x ^ 10) - x ^ 12) + x ^ 14) - x ^ 16) + x ^ 18) := h.deriv
      _ = x ^ 20 / (1 + x ^ 2) := by
          have hne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
          field_simp [hne]; ring
  have key := nonneg_of_deriv_nonneg_Ici' (f := fun x => Real.arctan x - atanNLo x)
    (Real.continuous_arctan.sub hdiff.continuous) (Real.differentiable_arctan.sub hdiff)
    (by norm_num [atanNLo]) (fun x => by rw [hder]; positivity) hs
  exact sub_nonneg.mp key

theorem arctan_le_atanNHi {s : ℝ} (hs : 0 ≤ s) : Real.arctan s ≤ atanNHi s := by
  have hdiff : Differentiable ℝ atanNHi := by unfold atanNHi; fun_prop
  have hder : ∀ x : ℝ, deriv (fun y : ℝ => atanNHi y - Real.arctan y) x = x ^ 18 / (1 + x ^ 2) := by
    intro x
    have e1 : (fun y : ℝ => atanNHi y - Real.arctan y) =
        fun y => ((((((((y - y ^ 3 / 3 + y ^ 5 / 5) - y ^ 7 / 7) + y ^ 9 / 9) -
          y ^ 11 / 11) + y ^ 13 / 13) - y ^ 15 / 15) + y ^ 17 / 17) - Real.arctan y) := by
      funext y; simp only [atanNHi]
    have h := (((((((((hasDerivAt_id x).sub (hasDerivAt_pow_div2 3 (by norm_num) x)).add
      (hasDerivAt_pow_div2 5 (by norm_num) x)).sub (hasDerivAt_pow_div2 7 (by norm_num) x)).add
      (hasDerivAt_pow_div2 9 (by norm_num) x)).sub (hasDerivAt_pow_div2 11 (by norm_num) x)).add
      (hasDerivAt_pow_div2 13 (by norm_num) x)).sub (hasDerivAt_pow_div2 15 (by norm_num) x)).add
      (hasDerivAt_pow_div2 17 (by norm_num) x)).sub (Real.hasDerivAt_arctan x)
    calc deriv (fun y : ℝ => atanNHi y - Real.arctan y) x
        = deriv (fun y => ((((((((y - y ^ 3 / 3 + y ^ 5 / 5) - y ^ 7 / 7) + y ^ 9 / 9) -
            y ^ 11 / 11) + y ^ 13 / 13) - y ^ 15 / 15) + y ^ 17 / 17) - Real.arctan y)) x :=
            congrArg (fun F : ℝ → ℝ => deriv F x) e1
      _ = ((((((((1 - x ^ 2 + x ^ 4) - x ^ 6) + x ^ 8) - x ^ 10) + x ^ 12) - x ^ 14) + x ^ 16) - 1 / (1 + x ^ 2)) := h.deriv
      _ = x ^ 18 / (1 + x ^ 2) := by
          have hne : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
          field_simp [hne]; ring
  have key := nonneg_of_deriv_nonneg_Ici' (f := fun x => atanNHi x - Real.arctan x)
    (hdiff.continuous.sub Real.continuous_arctan) (hdiff.sub Real.differentiable_arctan)
    (by norm_num [atanNHi]) (fun x => by rw [hder]; positivity) hs
  exact sub_nonneg.mp key

theorem atn2_eq_arctan {x y : ℝ} (hx : 0 < x) :
    atn2 x y = Real.arctan (y / x) := by
  unfold atn2
  by_cases h1 : |y| < x
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : 0 < y
    · rw [if_pos h2]
      have hpos : 0 < y / x := div_pos h2 hx
      have hinv := Real.arctan_inv_of_pos hpos
      rw [inv_div] at hinv; linarith
    · rw [if_neg h2]
      by_cases h3 : y < 0
      · rw [if_pos h3]
        have hneg : y / x < 0 := div_neg_of_neg_of_pos h3 hx
        have hinv := Real.arctan_inv_of_neg hneg
        rw [inv_div] at hinv; linarith
      · have hy0 : y = 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h3)
        subst hy0; simp [abs_zero] at h1; linarith

theorem sol0_eq_arctan : sol0 = Real.pi / 2 - 3 * Real.arctan (1 / Real.sqrt 8) := by
  have harc : Real.arccos (1 / 3 : ℝ) = Real.pi / 2 - Real.arctan (1 / Real.sqrt 8) := by
    have hs8 : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : (Real.sqrt 8) ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have hpos : (0 : ℝ) < 1 / Real.sqrt 8 := div_pos one_pos hs8
    have hlt1 : 1 / Real.sqrt 8 < 1 := by
      rw [div_lt_one hs8]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)]
    have ha0 : 0 ≤ Real.arctan (1 / Real.sqrt 8) :=
      le_of_lt (Real.arctan_pos.mpr hpos)
    have ha1 : Real.arctan (1 / Real.sqrt 8) ≤ Real.pi / 2 :=
      le_of_lt (Real.arctan_lt_pi_div_two _)
    have hcos : Real.cos (Real.pi / 2 - Real.arctan (1 / Real.sqrt 8)) = 1 / 3 := by
      rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
      have hden : Real.sqrt (1 + (1 / Real.sqrt 8) ^ 2) = 3 / Real.sqrt 8 := by
        rw [show (1 : ℝ) + (1 / Real.sqrt 8) ^ 2 = (3 / Real.sqrt 8) ^ 2 by
          rw [div_pow, div_pow, hsq]; norm_num]
        exact Real.sqrt_sq (by positivity)
      rw [hden]; field_simp [ne_of_gt hs8]
    rw [← hcos, Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])]
  unfold sol0; rw [harc]; ring

theorem solY_two_eq_sol0 : solY 2 2 2 2 2 2 = sol0 := by
  have hs8 : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (4 * (2 * 2) * deltaX (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2)) =
      16 * Real.sqrt 8 := by
    have hval : 4 * (2 * 2 : ℝ) * deltaX (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) =
        (16 * Real.sqrt 8) ^ 2 := by
      unfold deltaX; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hval, Real.sqrt_sq (by positivity)]
  have hd4 : deltaX4 (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) (2 * 2) = 16 := by
    unfold deltaX4; norm_num
  have hdih : dihY 2 2 2 2 2 2 = Real.pi / 2 - Real.arctan (1 / Real.sqrt 8) := by
    unfold dihY dihXf
    rw [atn2_eq_arctan (by rw [hsq]; positivity), hsq, hd4]
    have hq : (-16 : ℝ) / (16 * Real.sqrt 8) = -(1 / Real.sqrt 8) := by
      field_simp [ne_of_gt hs8]
    rw [hq, Real.arctan_neg]; ring
  unfold solY
  rw [hdih, sol0_eq_arctan]; ring

theorem const1_eq_sol0_div_pi : const1 = sol0 / Real.pi := by
  unfold const1; rw [solY_two_eq_sol0]

theorem one_add_const1_mul_pi : (1 + const1) * Real.pi = Real.pi + sol0 := by
  rw [const1_eq_sol0_div_pi]; field_simp [Real.pi_ne_zero]

theorem sol0_bounds :
    (39724313675525148 : ℝ) / (pS56 : ℝ) ≤ sol0 ∧
    sol0 ≤ (39724313963755525 : ℝ) / (pS56 : ℝ) := by
  have hs8_lo : (28284271247 / 10000000000 : ℝ) ≤ Real.sqrt 8 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs8_hi : Real.sqrt 8 ≤ (28284271248 / 10000000000 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs8_pos : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_lo : (10000000000 / 28284271248 : ℝ) ≤ 1 / Real.sqrt 8 := by
    rw [div_le_div_iff₀ (by norm_num) hs8_pos]; linarith
  have hinv_hi : 1 / Real.sqrt 8 ≤ (10000000000 / 28284271247 : ℝ) := by
    rw [div_le_div_iff₀ hs8_pos (by norm_num)]; linarith
  have ha_lo : atanNLo (10000000000 / 28284271248 : ℝ) ≤ Real.arctan (1 / Real.sqrt 8) :=
    le_trans (atanNLo_le_arctan (by norm_num)) (Real.arctan_mono hinv_lo)
  have ha_hi : Real.arctan (1 / Real.sqrt 8) ≤ atanNHi (10000000000 / 28284271247 : ℝ) :=
    le_trans (Real.arctan_mono hinv_hi) (arctan_le_atanNHi (by norm_num))
  have hnum_lo : (39724313675525148 : ℝ) / (pS56 : ℝ) ≤
      (3.14159265358979323846 : ℝ) / 2 - 3 * atanNHi (10000000000 / 28284271247 : ℝ) := by
    norm_num [pS56, atanNHi]
  have hnum_hi : (3.14159265358979323847 : ℝ) / 2 - 3 * atanNLo (10000000000 / 28284271248 : ℝ) ≤
      (39724313963755525 : ℝ) / (pS56 : ℝ) := by
    norm_num [pS56, atanNLo]
  rw [sol0_eq_arctan]
  have hpiL := Real.pi_gt_d20
  have hpiH := Real.pi_lt_d20
  exact ⟨by linarith, by linarith⟩

theorem sol0_pos : (0 : ℝ) < sol0 := by
  have h := sol0_bounds.1
  have hp : (0 : ℝ) < (39724313675525148 : ℝ) / (pS56 : ℝ) := by norm_num [pS56]
  linarith

theorem const1_pos : (0 : ℝ) < const1 := by
  rw [const1_eq_sol0_div_pi]; exact div_pos sol0_pos Real.pi_pos

noncomputable def taumX4Atn (y1 y2 y3 y5 y6 t : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x5 := y5 * y5; let x6 := y6 * y6
  let cLy := const1 * (25 / 13 : ℝ)
  let rho1 := 1 + cLy * (y1 - 2)
  let rho2 := 1 + cLy * (y2 - 2)
  let rho3 := 1 + cLy * (y3 - 2)
  let d1 := Real.pi / 2 + Real.arctan (-(deltaX4 x1 x2 x3 t x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 t x5 x6))
  let d2 := Real.pi / 2 + Real.arctan (-(deltaX4 x2 x3 x1 x5 x6 t) / Real.sqrt (4 * x2 * deltaX x1 x2 x3 t x5 x6))
  let d3 := Real.pi / 2 + Real.arctan (-(deltaX4 x3 x1 x2 x6 t x5) / Real.sqrt (4 * x3 * deltaX x1 x2 x3 t x5 x6))
  rho1 * d1 + rho2 * d2 + rho3 * d3 - (1 + const1) * Real.pi

theorem taumX4Atn_eq_taum {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    taumX4Atn y1 y2 y3 y5 y6 (y4 * y4) = taum y1 y2 y3 y4 y5 y6 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hD2 : deltaX x2 x3 x1 x5 x6 x4 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have hD3 : deltaX x3 x1 x2 x6 x4 x5 = deltaX x1 x2 x3 x4 x5 x6 := by unfold deltaX; ring
  have h1 : dihY y1 y2 y3 y4 y5 y6 =
      Real.pi / 2 + Real.arctan (-(deltaX4 x1 x2 x3 x4 x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) := by
    unfold dihY dihXf
    rw [atn2_eq_arctan (Real.sqrt_pos.mpr (by positivity))]
  have h2 : dihY y2 y3 y1 y5 y6 y4 =
      Real.pi / 2 + Real.arctan (-(deltaX4 x2 x3 x1 x5 x6 x4) / Real.sqrt (4 * x2 * deltaX x1 x2 x3 x4 x5 x6)) := by
    unfold dihY dihXf
    rw [hD2, atn2_eq_arctan (Real.sqrt_pos.mpr (by positivity))]
  have h3 : dihY y3 y1 y2 y6 y4 y5 =
      Real.pi / 2 + Real.arctan (-(deltaX4 x3 x1 x2 x6 x4 x5) / Real.sqrt (4 * x3 * deltaX x1 x2 x3 x4 x5 x6)) := by
    unfold dihY dihXf
    rw [hD3, atn2_eq_arctan (Real.sqrt_pos.mpr (by positivity))]
  unfold taum solY lnazim ly taumX4Atn
  rw [h1, h2, h3]
  norm_num
  ring

/-! ## 1. Elementary `2^56` Arithmetic & `fqiMem` Lemmas -/

theorem f56_pS_pos_I : (0 : Int) < pS56 := by decide
theorem f56_pS_pos_R : (0 : ℝ) < (pS56 : ℝ) := by norm_num [pS56]
theorem f56_cholSL_pos_I : (0 : Int) < cholSL56 := by decide
theorem f56_cholSL_pos_R : (0 : ℝ) < (cholSL56 : ℝ) := by norm_num [cholSL56]
theorem f56_cholSL_sq : (cholSL56 : ℝ) * (cholSL56 : ℝ) = (pS56 : ℝ) := by
  norm_num [cholSL56, pS56]
theorem f56_pS56Sq_R : (pS56Sq : ℝ) = (pS56 : ℝ) * (pS56 : ℝ) := by
  norm_num [pS56Sq, pS56]
theorem f56_pS56Cube_R : (pS56Cube : ℝ) = (pS56 : ℝ) * (pS56 : ℝ) * (pS56 : ℝ) := by
  norm_num [pS56Cube, pS56]
theorem f56_cholTwoPS2_pos_I : (0 : Int) < cholTwoPS2_56 := by decide
theorem f56_cholTwoPS2_R : (cholTwoPS2_56 : ℝ) = 2 * (pS56 : ℝ) * (pS56 : ℝ) := by
  norm_num [cholTwoPS2_56, pS56]

theorem f56_ediv_le (a b : Int) (hb : 0 < b) :
    ((Int.ediv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hmul : b * (a.ediv b) ≤ a := by
    have hrem : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
    have hnn : 0 ≤ a.emod b := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hmulR : (b : ℝ) * (a.ediv b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  linarith

theorem f56_div_le_neg_ediv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((-Int.ediv (-a) b : Int) : ℝ) := by
  have h := f56_ediv_le (-a) b hb
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

theorem f56_div_le_fCeilDiv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((fCeilDiv a b : Int) : ℝ) := by
  unfold fCeilDiv
  have hmul : a ≤ b * ((a + b - 1).ediv b) := by
    have hrem : b * ((a + b - 1).ediv b) + (a + b - 1).emod b = a + b - 1 :=
      Int.mul_ediv_add_emod (a + b - 1) b
    have hlt : (a + b - 1).emod b < b := Int.emod_lt_of_pos (a + b - 1) hb
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hmulR : (a : ℝ) ≤ (b : ℝ) * (((a + b - 1).ediv b : Int) : ℝ) := by exact_mod_cast hmul
  linarith

theorem f56_pFloor56_le (n : Int) :
    ((pFloor56 n : Int) : ℝ) ≤ (n : ℝ) / (pS56 : ℝ) :=
  f56_ediv_le n pS56 f56_pS_pos_I

theorem f56_div_le_pCeil56 (n : Int) :
    (n : ℝ) / (pS56 : ℝ) ≤ ((pCeil56 n : Int) : ℝ) :=
  f56_div_le_neg_ediv n pS56 f56_pS_pos_I

/-- Real membership in a `2^-56`-scaled `FQI` interval. -/
def fqiMem (I : FQI) (v : ℝ) : Prop :=
  (I.lo : ℝ) / (pS56 : ℝ) ≤ v ∧ v ≤ (I.hi : ℝ) / (pS56 : ℝ)

theorem fqiMem_lo_le_hi {I : FQI} {v : ℝ} (h : fqiMem I v) : I.lo ≤ I.hi := by
  have hpS := f56_pS_pos_R
  have hR : (I.lo : ℝ) ≤ (I.hi : ℝ) := by
    have h1 : (I.lo : ℝ) / (pS56 : ℝ) ≤ (I.hi : ℝ) / (pS56 : ℝ) := le_trans h.1 h.2
    exact (div_le_div_iff_of_pos_right hpS).mp h1
  exact_mod_cast hR

theorem fqiMem_zero : fqiMem fqiZero 0 := by
  unfold fqiMem fqiZero; simp

theorem fqiMem_one : fqiMem fqiOne 1 := by
  unfold fqiMem fqiOne
  have hne : (pS56 : ℝ) ≠ 0 := ne_of_gt f56_pS_pos_R
  simp [div_self hne]

theorem fqiMem_eq_zero_of_isZero {I : FQI} {v : ℝ}
    (hz : (I.lo == 0 && I.hi == 0) = true) (hv : fqiMem I v) : v = 0 := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨h1, h2⟩ := hz
  unfold fqiMem at hv
  rw [h1, h2] at hv; simp at hv; linarith

theorem fqiMem_packQR56 (q : OxI.QR) : fqiMem (fPackQR56 q) (qrToQ q : ℝ) := by
  have hdenI : (0 : Int) < (q.d : Int) + 1 := by omega
  have hdenR : (0 : ℝ) < ((q.d : ℝ) + 1) := by exact_mod_cast hdenI
  have hpS := f56_pS_pos_R
  have hqR : (qrToQ q : ℝ) = (q.n : ℝ) / ((q.d : ℝ) + 1) := by
    unfold qrToQ; push_cast; rfl
  have hlo := f56_ediv_le (q.n * pS56) ((q.d : Int) + 1) hdenI
  have hhi := f56_div_le_neg_ediv (q.n * pS56) ((q.d : Int) + 1) hdenI
  push_cast at hlo hhi
  unfold fqiMem fPackQR56
  dsimp only
  rw [hqR]
  constructor
  · have := div_le_div_of_nonneg_right hlo (le_of_lt hpS)
    have hrw : ((q.n : ℝ) * (pS56 : ℝ) / ((q.d : ℝ) + 1)) / (pS56 : ℝ) =
        (q.n : ℝ) / ((q.d : ℝ) + 1) := by field_simp [ne_of_gt hpS, ne_of_gt hdenR]
    linarith
  · have := div_le_div_of_nonneg_right hhi (le_of_lt hpS)
    have hrw : ((q.n : ℝ) * (pS56 : ℝ) / ((q.d : ℝ) + 1)) / (pS56 : ℝ) =
        (q.n : ℝ) / ((q.d : ℝ) + 1) := by field_simp [ne_of_gt hpS, ne_of_gt hdenR]
    push_cast; linarith

theorem fqiMem_packQI56 {lo hi : OxI.QR} {v : ℝ}
    (hlo : (qrToQ lo : ℝ) ≤ v) (hhi : v ≤ (qrToQ hi : ℝ)) :
    fqiMem (fPackQI56 lo hi) v := by
  have h1 := (fqiMem_packQR56 lo).1
  have h2 := (fqiMem_packQR56 hi).2
  exact ⟨le_trans h1 hlo, le_trans hhi h2⟩

theorem fPackQRUp56_ge (q : OxI.QR) :
    (qrToQ q : ℝ) ≤ (fPackQRUp56 q : ℝ) / (pS56 : ℝ) :=
  (fqiMem_packQR56 q).2

theorem fqiMem_add {I J : FQI} {a b : ℝ} (ha : fqiMem I a) (hb : fqiMem J b) :
    fqiMem (fAdd I J) (a + b) := by
  unfold fAdd
  by_cases hI : (I.lo == 0 && I.hi == 0) = true
  · rw [if_pos hI, fqiMem_eq_zero_of_isZero hI ha, zero_add]; exact hb
  · rw [if_neg hI]
    by_cases hJ : (J.lo == 0 && J.hi == 0) = true
    · rw [if_pos hJ, fqiMem_eq_zero_of_isZero hJ hb, add_zero]; exact ha
    · rw [if_neg hJ]
      unfold fqiMem at ha hb ⊢
      push_cast; rw [add_div, add_div]; exact ⟨by linarith, by linarith⟩

theorem fqiMem_neg {I : FQI} {a : ℝ} (ha : fqiMem I a) :
    fqiMem (fNeg I) (-a) := by
  unfold fqiMem at ha ⊢; unfold fNeg
  push_cast; rw [neg_div, neg_div]; exact ⟨by linarith, by linarith⟩

theorem fqiMem_sub {I J : FQI} {a b : ℝ} (ha : fqiMem I a) (hb : fqiMem J b) :
    fqiMem (fSub I J) (a - b) := by
  unfold fSub
  by_cases hJ : (J.lo == 0 && J.hi == 0) = true
  · rw [if_pos hJ, fqiMem_eq_zero_of_isZero hJ hb, sub_zero]; exact ha
  · rw [if_neg hJ]
    by_cases hI : (I.lo == 0 && I.hi == 0) = true
    · rw [if_pos hI, fqiMem_eq_zero_of_isZero hI ha, zero_sub]
      exact fqiMem_neg hb
    · rw [if_neg hI]
      unfold fqiMem at ha hb ⊢
      push_cast; rw [sub_div, sub_div]; exact ⟨by linarith, by linarith⟩

theorem fqiMem_dbl {I : FQI} {a : ℝ} (ha : fqiMem I a) :
    fqiMem (fDbl I) (a + a) := by
  unfold fqiMem at ha ⊢; unfold fDbl
  push_cast; rw [add_div, add_div]; exact ⟨by linarith, by linarith⟩

theorem fqiMem_iabs {I : FQI} {v : ℝ} (hv : fqiMem I v) :
    |v| ≤ (fIabs I : ℝ) / (pS56 : ℝ) := by
  have hpS := f56_pS_pos_R
  unfold fIabs
  split
  · rename_i hle
    have hR : (I.hi : ℝ) ≤ -(I.lo : ℝ) := by exact_mod_cast hle
    have h1 : (I.hi : ℝ) / (pS56 : ℝ) ≤ (-(I.lo : ℝ)) / (pS56 : ℝ) :=
      div_le_div_of_nonneg_right hR (le_of_lt hpS)
    rw [Int.cast_neg, neg_div]
    rw [abs_le]
    exact ⟨by linarith [hv.1], by rw [neg_div] at h1; linarith [hv.2]⟩
  · rename_i hgt
    have hR : -(I.lo : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast le_of_not_ge hgt
    have h1 : (-(I.lo : ℝ)) / (pS56 : ℝ) ≤ (I.hi : ℝ) / (pS56 : ℝ) :=
      div_le_div_of_nonneg_right hR (le_of_lt hpS)
    rw [abs_le]
    exact ⟨by rw [neg_div] at h1; linarith [hv.1], hv.2⟩

theorem fMulUp_ge {w x : Int} (hw : 0 ≤ w) (hx : 0 ≤ x) :
    ((w : ℝ) / (pS56 : ℝ)) * ((x : ℝ) / (pS56 : ℝ)) ≤ (fMulUp w x : ℝ) / (pS56 : ℝ) := by
  have hpS := f56_pS_pos_R
  unfold fMulUp
  by_cases hz : (w == 0 || x == 0) = true
  · rw [if_pos hz]
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with rfl | rfl <;> simp
  · rw [if_neg hz]
    have hc := f56_div_le_pCeil56 (w * x)
    push_cast at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hrw : ((w : ℝ) * (x : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) =
        ((w : ℝ) / (pS56 : ℝ)) * ((x : ℝ) / (pS56 : ℝ)) := by ring
    linarith

theorem fqiMem_mul_aux {lo hi : Int} {a b : ℝ}
    (hlo : (lo : ℝ) ≤ a * b * ((pS56 : ℝ) * (pS56 : ℝ)))
    (hhi : a * b * ((pS56 : ℝ) * (pS56 : ℝ)) ≤ (hi : ℝ)) :
    fqiMem ⟨pFloor56 lo, pCeil56 hi⟩ (a * b) := by
  have hpS := f56_pS_pos_R
  have hpS2 : (0 : ℝ) < (pS56 : ℝ) * (pS56 : ℝ) := mul_pos hpS hpS
  have hf := f56_pFloor56_le lo
  have hc := f56_div_le_pCeil56 hi
  unfold fqiMem
  constructor
  · have h1 := div_le_div_of_nonneg_right hf (le_of_lt hpS)
    have h2 : (lo : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)) ≤ a * b := (div_le_iff₀ hpS2).mpr hlo
    have hrw : ((lo : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) = (lo : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)) := by ring
    linarith
  · have h1 := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have h2 : a * b ≤ (hi : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)) := (le_div_iff₀ hpS2).mpr hhi
    have hrw : ((hi : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) = (hi : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)) := by ring
    linarith

theorem fqiMem_mul {I J : FQI} {a b : ℝ} (ha : fqiMem I a) (hb : fqiMem J b) :
    fqiMem (fMul I J) (a * b) := by
  have hpS := f56_pS_pos_R
  have haS : (I.lo : ℝ) ≤ a * (pS56 : ℝ) ∧ a * (pS56 : ℝ) ≤ (I.hi : ℝ) :=
    ⟨(div_le_iff₀ hpS).mp ha.1, (le_div_iff₀ hpS).mp ha.2⟩
  have hbS : (J.lo : ℝ) ≤ b * (pS56 : ℝ) ∧ b * (pS56 : ℝ) ≤ (J.hi : ℝ) :=
    ⟨(div_le_iff₀ hpS).mp hb.1, (le_div_iff₀ hpS).mp hb.2⟩
  have hprod : a * b * ((pS56 : ℝ) * (pS56 : ℝ)) = (a * (pS56 : ℝ)) * (b * (pS56 : ℝ)) := by ring
  unfold fMul
  by_cases hz : ((I.lo == 0 && I.hi == 0) || (J.lo == 0 && J.hi == 0)) = true
  · rw [if_pos hz]
    simp only [Bool.or_eq_true] at hz
    rcases hz with hI | hJ
    · rw [fqiMem_eq_zero_of_isZero hI ha, zero_mul]; exact fqiMem_zero
    · rw [fqiMem_eq_zero_of_isZero hJ hb, mul_zero]; exact fqiMem_zero
  · rw [if_neg hz]
    by_cases hj0 : 0 ≤ J.lo
    · rw [if_pos hj0]
      have hj0R : (0 : ℝ) ≤ (J.lo : ℝ) := by exact_mod_cast hj0
      by_cases hi0 : 0 ≤ I.lo
      · rw [if_pos hi0]; have hi0R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hi0
        exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
      · rw [if_neg hi0]
        by_cases hi1 : I.hi ≤ 0
        · rw [if_pos hi1]; have hi1R : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hi1
          exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
        · rw [if_neg hi1]
          have hi0R : (I.lo : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hi0
          have hi1R : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast lt_of_not_ge hi1
          exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
    · rw [if_neg hj0]
      by_cases hj1 : J.hi ≤ 0
      · rw [if_pos hj1]; have hj1R : (J.hi : ℝ) ≤ 0 := by exact_mod_cast hj1
        by_cases hi0 : 0 ≤ I.lo
        · rw [if_pos hi0]; have hi0R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hi0
          exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
        · rw [if_neg hi0]
          by_cases hi1 : I.hi ≤ 0
          · rw [if_pos hi1]; have hi1R : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hi1
            exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
          · rw [if_neg hi1]
            have hi0R : (I.lo : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hi0
            have hi1R : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast lt_of_not_ge hi1
            exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
      · rw [if_neg hj1]
        have hj0R : (J.lo : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hj0
        have hj1R : (0 : ℝ) < (J.hi : ℝ) := by exact_mod_cast lt_of_not_ge hj1
        by_cases hi0 : 0 ≤ I.lo
        · rw [if_pos hi0]; have hi0R : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast hi0
          exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
        · rw [if_neg hi0]
          by_cases hi1 : I.hi ≤ 0
          · rw [if_pos hi1]; have hi1R : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hi1
            exact fqiMem_mul_aux (by push_cast; nlinarith) (by push_cast; nlinarith)
          · rw [if_neg hi1]
            have hi0R : (I.lo : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hi0
            have hi1R : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast lt_of_not_ge hi1
            apply fqiMem_mul_aux
            · rw [Int.cast_min, Int.cast_mul, Int.cast_mul, hprod]
              by_cases hsign : 0 ≤ a * (pS56 : ℝ)
              · exact le_trans (min_le_right _ _) (by nlinarith)
              · exact le_trans (min_le_left _ _) (by nlinarith)
            · rw [Int.cast_max, Int.cast_mul, Int.cast_mul, hprod]
              by_cases hsign : 0 ≤ a * (pS56 : ℝ)
              · exact le_trans (by nlinarith) (le_max_right _ _)
              · exact le_trans (by nlinarith) (le_max_left _ _)

theorem fqiMem_inv {I : FQI} {v : ℝ} (hok : fInvOK I = true) (hv : fqiMem I v) :
    v ≠ 0 ∧ fqiMem (fInv I) v⁻¹ := by
  have hpS := f56_pS_pos_R
  have hle : I.lo ≤ I.hi := fqiMem_lo_le_hi hv
  unfold fInvOK at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
  unfold fInv
  by_cases hpos : 0 < I.lo
  · rw [if_pos hpos]
    have hhiI : 0 < I.hi := lt_of_lt_of_le hpos hle
    have hloR : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hpos
    have hhiR : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast hhiI
    have hv_pos : 0 < v := lt_of_lt_of_le (div_pos hloR hpS) hv.1
    refine ⟨ne_of_gt hv_pos, ?_⟩
    have hf := f56_ediv_le pS56Sq I.hi hhiI
    have hc := f56_div_le_fCeilDiv pS56Sq I.lo hpos
    rw [f56_pS56Sq_R] at hf hc
    unfold fqiMem
    constructor
    · have h1 := div_le_div_of_nonneg_right hf (le_of_lt hpS)
      have h2 : (pS56 : ℝ) / (I.hi : ℝ) ≤ v⁻¹ := by
        rw [inv_eq_one_div, div_le_div_iff₀ hhiR hv_pos]
        have := (le_div_iff₀ hpS).mp hv.2; linarith
      have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / (I.hi : ℝ)) / (pS56 : ℝ) = (pS56 : ℝ) / (I.hi : ℝ) := by
        field_simp [ne_of_gt hpS, ne_of_gt hhiR]
      linarith
    · have h1 := div_le_div_of_nonneg_right hc (le_of_lt hpS)
      have h2 : v⁻¹ ≤ (pS56 : ℝ) / (I.lo : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hv_pos hloR]
        have := (div_le_iff₀ hpS).mp hv.1; linarith
      have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / (I.lo : ℝ)) / (pS56 : ℝ) = (pS56 : ℝ) / (I.lo : ℝ) := by
        field_simp [ne_of_gt hpS, ne_of_gt hloR]
      linarith
  · rw [if_neg hpos]
    have hneg : I.hi < 0 := hok.resolve_left hpos
    have hloI : I.lo < 0 := lt_of_le_of_lt hle hneg
    have hnhiI : 0 < -I.hi := by omega
    have hnloI : 0 < -I.lo := by omega
    have hloR : (I.lo : ℝ) < 0 := by exact_mod_cast hloI
    have hhiR : (I.hi : ℝ) < 0 := by exact_mod_cast hneg
    have hv_neg : v < 0 := lt_of_le_of_lt hv.2 (div_neg_of_neg_of_pos hhiR hpS)
    refine ⟨ne_of_lt hv_neg, ?_⟩
    have hf := f56_ediv_le (-pS56Sq) (-I.hi) hnhiI
    have hc := f56_div_le_fCeilDiv (-pS56Sq) (-I.lo) hnloI
    push_cast at hf hc
    rw [f56_pS56Sq_R] at hf hc
    unfold fqiMem
    constructor
    · have h1 := div_le_div_of_nonneg_right hf (le_of_lt hpS)
      have h2 : (pS56 : ℝ) / (I.hi : ℝ) ≤ v⁻¹ := by
        have hmul : v * (pS56 : ℝ) ≤ (I.hi : ℝ) := (le_div_iff₀ hpS).mp hv.2
        have hpos_prod : 0 < (-v) * (-I.hi : ℝ) := by nlinarith
        rw [inv_eq_one_div]
        have : (1 / v - (pS56 : ℝ) / (I.hi : ℝ)) * (v * (I.hi : ℝ)) = (I.hi : ℝ) - v * (pS56 : ℝ) := by
          field_simp [ne_of_lt hv_neg, ne_of_lt hhiR]
        nlinarith
      have hrw : (-((pS56 : ℝ) * (pS56 : ℝ)) / -(I.hi : ℝ)) / (pS56 : ℝ) = (pS56 : ℝ) / (I.hi : ℝ) := by
        field_simp [ne_of_gt hpS, ne_of_lt hhiR]
      linarith
    · have h1 := div_le_div_of_nonneg_right hc (le_of_lt hpS)
      have h2 : v⁻¹ ≤ (pS56 : ℝ) / (I.lo : ℝ) := by
        have hmul : (I.lo : ℝ) ≤ v * (pS56 : ℝ) := (div_le_iff₀ hpS).mp hv.1
        have hpos_prod : 0 < v * (I.lo : ℝ) := mul_pos_of_neg_of_neg hv_neg hloR
        rw [inv_eq_one_div]
        have : ((pS56 : ℝ) / (I.lo : ℝ) - 1 / v) * (v * (I.lo : ℝ)) = v * (pS56 : ℝ) - (I.lo : ℝ) := by
          field_simp [ne_of_lt hv_neg, ne_of_lt hloR]
        nlinarith
      have hrw : (-((pS56 : ℝ) * (pS56 : ℝ)) / -(I.lo : ℝ)) / (pS56 : ℝ) = (pS56 : ℝ) / (I.lo : ℝ) := by
        field_simp [ne_of_gt hpS, ne_of_lt hloR]
      linarith

theorem fSqrtBracket56_sound {I U : FQI} {lo hi : OxI.QR} {v : ℝ}
    (hok : fSqrtBracket56 I lo hi = some U) (hv : fqiMem I v) :
    0 < v ∧ fqiMem U (Real.sqrt v) := by
  have hpS := f56_pS_pos_R
  unfold fSqrtBracket56 at hok
  split at hok
  · rename_i hpre
    dsimp only at hok
    set sLo := if (fPackQI56 lo hi).lo * (fPackQI56 lo hi).lo ≤ I.lo * pS56
               then (fPackQI56 lo hi).lo else (fPackQI56 lo hi).lo - 65536
    set sHi := if I.hi * pS56 ≤ (fPackQI56 lo hi).hi * (fPackQI56 lo hi).hi
               then (fPackQI56 lo hi).hi else (fPackQI56 lo hi).hi + 65536
    split at hok
    · rename_i hpost
      injection hok with hU; subst hU
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre hpost
      obtain ⟨⟨⟨hIpos, _⟩, _⟩, _⟩ := hpre
      obtain ⟨⟨⟨hsLoPos, hsLe⟩, hsLoSq⟩, hsHiSq⟩ := hpost
      have hv_pos : 0 < v := lt_of_lt_of_le (div_pos (by exact_mod_cast hIpos) hpS) hv.1
      have hsHi_nn : (0 : ℝ) ≤ (sHi : ℝ) / (pS56 : ℝ) :=
        div_nonneg (by exact_mod_cast le_of_lt (lt_of_lt_of_le hsLoPos hsLe)) (le_of_lt hpS)
      have hsLoSqR : (sLo : ℝ) * (sLo : ℝ) ≤ (I.lo : ℝ) * (pS56 : ℝ) := by exact_mod_cast hsLoSq
      have hsHiSqR : (I.hi : ℝ) * (pS56 : ℝ) ≤ (sHi : ℝ) * (sHi : ℝ) := by exact_mod_cast hsHiSq
      have h1 : ((sLo : ℝ) / (pS56 : ℝ)) ^ 2 ≤ v := by
        have hsq : ((sLo : ℝ) / (pS56 : ℝ)) ^ 2 ≤ (I.lo : ℝ) / (pS56 : ℝ) := by
          rw [sq, div_mul_div_comm, div_le_div_iff₀ (mul_pos hpS hpS) hpS]; nlinarith
        exact le_trans hsq hv.1
      have h2 : v ≤ ((sHi : ℝ) / (pS56 : ℝ)) ^ 2 := by
        have hsq : (I.hi : ℝ) / (pS56 : ℝ) ≤ ((sHi : ℝ) / (pS56 : ℝ)) ^ 2 := by
          rw [sq, div_mul_div_comm, div_le_div_iff₀ hpS (mul_pos hpS hpS)]; nlinarith
        exact le_trans hv.2 hsq
      exact ⟨hv_pos, Real.le_sqrt_of_sq_le h1, (Real.sqrt_le_left hsHi_nn).mpr h2⟩
    · cases hok
  · cases hok


/-! ### `2^56` `atan` Value & Derivative Soundness -/

theorem fAtanCoef_mem (k : Nat) (hk : k < 10) :
    fqiMem (fAtanCoef k) ((atanCoefQ k : ℚ) : ℝ) := by
  have hpS := f56_pS_pos_R
  unfold fqiMem fAtanCoef atanCoefQ
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      norm_num [pS56]
  | _ + 10 => omega

theorem fAtanPoly_mem : ∀ (m k : Nat) (U : FQI) (u : ℚ),
    k + m ≤ 10 → fqiMem U (u : ℝ) → fqiMem (fAtanPoly k m U) ((atanPolyQ k m u : ℚ) : ℝ)
  | 0, _, _, _, _, _ => by simp [fAtanPoly, atanPolyQ, fqiMem_zero]
  | m + 1, k, U, u, hkm, hU => by
      simp only [fAtanPoly, atanPolyQ, Rat.cast_add, Rat.cast_mul, Rat.cast_neg]
      have hc := fAtanCoef_mem k (by omega)
      have ih := fAtanPoly_mem m (k + 1) U u (by omega) hU
      exact fqiMem_add hc (fqiMem_mul (fqiMem_neg hU) ih)

theorem fAtanLoPoly_le {s : Int} (hs : 0 ≤ s) :
    ((fAtanLoPoly s : Int) : ℝ) / (pS56 : ℝ) ≤ Real.arctan ((s : ℝ) / (pS56 : ℝ)) := by
  set q : ℚ := (s : ℚ) / (pS56 : ℚ)
  have hqR : (q : ℝ) = (s : ℝ) / (pS56 : ℝ) := by simp [q]
  have hS : fqiMem ⟨s, s⟩ (q : ℝ) := by unfold fqiMem; rw [hqR]; exact ⟨le_rfl, le_rfl⟩
  have hU : fqiMem (fMul ⟨s, s⟩ ⟨s, s⟩) ((q * q : ℚ) : ℝ) := by
    rw [Rat.cast_mul]; exact fqiMem_mul hS hS
  have hP := fAtanPoly_mem 10 0 (fMul ⟨s, s⟩ ⟨s, s⟩) (q * q) (by omega) hU
  have hM := fqiMem_mul hS hP
  rw [← Rat.cast_mul, ← atanNLoQ'_eq_poly, atanNLoQ'_cast, hqR] at hM
  have hsR : 0 ≤ (s : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hs) (le_of_lt f56_pS_pos_R)
  exact le_trans hM.1 (atanNLo_le_arctan hsR)

theorem fAtanHiPoly_ge {s : Int} (hs : 0 ≤ s) :
    Real.arctan ((s : ℝ) / (pS56 : ℝ)) ≤ ((fAtanHiPoly s : Int) : ℝ) / (pS56 : ℝ) := by
  set q : ℚ := (s : ℚ) / (pS56 : ℚ)
  have hqR : (q : ℝ) = (s : ℝ) / (pS56 : ℝ) := by simp [q]
  have hS : fqiMem ⟨s, s⟩ (q : ℝ) := by unfold fqiMem; rw [hqR]; exact ⟨le_rfl, le_rfl⟩
  have hU : fqiMem (fMul ⟨s, s⟩ ⟨s, s⟩) ((q * q : ℚ) : ℝ) := by
    rw [Rat.cast_mul]; exact fqiMem_mul hS hS
  have hP := fAtanPoly_mem 9 0 (fMul ⟨s, s⟩ ⟨s, s⟩) (q * q) (by omega) hU
  have hM := fqiMem_mul hS hP
  rw [← Rat.cast_mul, ← atanNHiQ'_eq_poly, atanNHiQ'_cast, hqR] at hM
  have hsR : 0 ≤ (s : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hs) (le_of_lt f56_pS_pos_R)
  exact le_trans (arctan_le_atanNHi hsR) hM.2

theorem fHalfPi_bounds :
    (fHalfPiLo : ℝ) / (pS56 : ℝ) ≤ Real.pi / 2 ∧ Real.pi / 2 ≤ (fHalfPiHi : ℝ) / (pS56 : ℝ) := by
  have h1 : (fHalfPiLo : ℝ) / (pS56 : ℝ) ≤ (3.14159265358979323846 : ℝ) / 2 := by
    norm_num [fHalfPiLo, pS56]
  have h2 : (3.14159265358979323847 : ℝ) / 2 ≤ (fHalfPiHi : ℝ) / (pS56 : ℝ) := by
    norm_num [fHalfPiHi, pS56]
  exact ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩

theorem fAtanLoPt_le (q : Int) :
    ((fAtanLoPt q : Int) : ℝ) / (pS56 : ℝ) ≤ Real.arctan ((q : ℝ) / (pS56 : ℝ)) := by
  have hpS := f56_pS_pos_R
  obtain ⟨hpiL, hpiH⟩ := fHalfPi_bounds
  unfold fAtanLoPt
  by_cases h1 : pS56 ≤ q
  · rw [if_pos h1]
    have hqI : 0 < q := lt_of_lt_of_le f56_pS_pos_I h1
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqI
    have hc := f56_div_le_fCeilDiv pS56Sq q hqI
    rw [f56_pS56Sq_R] at hc
    have hceil_nn : 0 ≤ fCeilDiv pS56Sq q := by
      have : (0 : ℝ) ≤ (fCeilDiv pS56Sq q : ℝ) := le_trans (by positivity) hc
      exact_mod_cast this
    have hinv_le : ((q : ℝ) / (pS56 : ℝ))⁻¹ ≤ ((fCeilDiv pS56Sq q : Int) : ℝ) / (pS56 : ℝ) := by
      have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
      have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / (q : ℝ)) / (pS56 : ℝ) = ((q : ℝ) / (pS56 : ℝ))⁻¹ := by
        field_simp [ne_of_gt hpS, ne_of_gt hqR]
      linarith
    have hatan_hi := le_trans (Real.arctan_mono hinv_le) (fAtanHiPoly_ge hceil_nn)
    have hinv_eq := Real.arctan_inv_of_pos (div_pos hqR hpS)
    push_cast; rw [sub_div]; linarith
  · rw [if_neg h1]
    by_cases h2 : 0 ≤ q
    · rw [if_pos h2]; exact fAtanLoPoly_le h2
    · rw [if_neg h2]
      by_cases h3 : -pS56 ≤ q
      · rw [if_pos h3]
        have hnq : 0 ≤ -q := by omega
        have hhi := fAtanHiPoly_ge hnq
        push_cast at hhi ⊢
        rw [neg_div] at hhi
        rw [neg_div]
        rw [Real.arctan_neg] at hhi
        linarith
      · rw [if_neg h3]
        have hnqI : 0 < -q := by omega
        have hnqR : (0 : ℝ) < -(q : ℝ) := by exact_mod_cast hnqI
        have hf := f56_ediv_le pS56Sq (-q) hnqI
        push_cast at hf; rw [f56_pS56Sq_R] at hf
        have hfl_nn : 0 ≤ Int.ediv pS56Sq (-q) := Int.ediv_nonneg (by decide) (le_of_lt hnqI)
        have hinv_ge : ((Int.ediv pS56Sq (-q) : Int) : ℝ) / (pS56 : ℝ) ≤ (-(q : ℝ) / (pS56 : ℝ))⁻¹ := by
          have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
          have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / -(q : ℝ)) / (pS56 : ℝ) = (-(q : ℝ) / (pS56 : ℝ))⁻¹ := by
            field_simp [ne_of_gt hpS, ne_of_gt hnqR]
          linarith
        have hatan_lo := le_trans (fAtanLoPoly_le hfl_nn) (Real.arctan_mono hinv_ge)
        have hinv_eq := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos (by linarith : (q : ℝ) < 0) hpS)
        have hneg_inv : (-(q : ℝ) / (pS56 : ℝ))⁻¹ = -((q : ℝ) / (pS56 : ℝ))⁻¹ := by
          rw [neg_div, inv_neg]
        rw [hneg_inv, Real.arctan_neg] at hatan_lo
        push_cast; rw [sub_div]; linarith

theorem fAtanHiPt_ge (q : Int) :
    Real.arctan ((q : ℝ) / (pS56 : ℝ)) ≤ ((fAtanHiPt q : Int) : ℝ) / (pS56 : ℝ) := by
  have hpS := f56_pS_pos_R
  obtain ⟨hpiL, hpiH⟩ := fHalfPi_bounds
  unfold fAtanHiPt
  by_cases h1 : pS56 ≤ q
  · rw [if_pos h1]
    have hqI : 0 < q := lt_of_lt_of_le f56_pS_pos_I h1
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqI
    have hf := f56_ediv_le pS56Sq q hqI
    rw [f56_pS56Sq_R] at hf
    have hfl_nn : 0 ≤ Int.ediv pS56Sq q := Int.ediv_nonneg (by decide) (le_of_lt hqI)
    have hinv_ge : ((Int.ediv pS56Sq q : Int) : ℝ) / (pS56 : ℝ) ≤ ((q : ℝ) / (pS56 : ℝ))⁻¹ := by
      have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
      have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / (q : ℝ)) / (pS56 : ℝ) = ((q : ℝ) / (pS56 : ℝ))⁻¹ := by
        field_simp [ne_of_gt hpS, ne_of_gt hqR]
      linarith
    have hatan_lo := le_trans (fAtanLoPoly_le hfl_nn) (Real.arctan_mono hinv_ge)
    have hinv_eq := Real.arctan_inv_of_pos (div_pos hqR hpS)
    push_cast; rw [sub_div]; linarith
  · rw [if_neg h1]
    by_cases h2 : 0 ≤ q
    · rw [if_pos h2]; exact fAtanHiPoly_ge h2
    · rw [if_neg h2]
      by_cases h3 : -pS56 ≤ q
      · rw [if_pos h3]
        have hnq : 0 ≤ -q := by omega
        have hlo := fAtanLoPoly_le hnq
        push_cast at hlo ⊢
        rw [neg_div] at hlo
        rw [neg_div]
        rw [Real.arctan_neg] at hlo
        linarith
      · rw [if_neg h3]
        have hnqI : 0 < -q := by omega
        have hnqR : (0 : ℝ) < -(q : ℝ) := by exact_mod_cast hnqI
        have hc := f56_div_le_fCeilDiv pS56Sq (-q) hnqI
        push_cast at hc; rw [f56_pS56Sq_R] at hc
        have hceil_nn : 0 ≤ fCeilDiv pS56Sq (-q) := by
          have : (0 : ℝ) ≤ (fCeilDiv pS56Sq (-q) : ℝ) := le_trans (by positivity) hc
          exact_mod_cast this
        have hinv_le : (-(q : ℝ) / (pS56 : ℝ))⁻¹ ≤ ((fCeilDiv pS56Sq (-q) : Int) : ℝ) / (pS56 : ℝ) := by
          have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
          have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / -(q : ℝ)) / (pS56 : ℝ) = (-(q : ℝ) / (pS56 : ℝ))⁻¹ := by
            field_simp [ne_of_gt hpS, ne_of_gt hnqR]
          linarith
        have hatan_hi := le_trans (Real.arctan_mono hinv_le) (fAtanHiPoly_ge hceil_nn)
        have hinv_eq := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos (by linarith : (q : ℝ) < 0) hpS)
        have hneg_inv : (-(q : ℝ) / (pS56 : ℝ))⁻¹ = -((q : ℝ) / (pS56 : ℝ))⁻¹ := by
          rw [neg_div, inv_neg]
        rw [hneg_inv, Real.arctan_neg] at hatan_hi
        push_cast; rw [sub_div]; linarith

theorem fAtanValuePX_sound {V : FQI} {v : ℝ} (hv : fqiMem V v) :
    fqiMem (fAtanValuePX V) (Real.arctan v) :=
  ⟨le_trans (fAtanLoPt_le V.lo) (Real.arctan_mono hv.1),
   le_trans (Real.arctan_mono hv.2) (fAtanHiPt_ge V.hi)⟩

theorem fAtanFirst_sound {V : FQI} {v : ℝ} (hv : fqiMem V v) :
    fqiMem (fAtanFirst V) ((1 + v ^ 2)⁻¹) := by
  have hpS := f56_pS_pos_R
  have hpS2 : (0 : ℝ) < (pS56 : ℝ) * (pS56 : ℝ) := mul_pos hpS hpS
  set R := fIabs V
  have hR_bd : |v| ≤ (R : ℝ) / (pS56 : ℝ) := fqiMem_iabs hv
  have hR_nn : 0 ≤ (R : ℝ) := by
    have h0 : 0 ≤ (R : ℝ) / (pS56 : ℝ) := le_trans (abs_nonneg _) hR_bd
    have h1 := mul_nonneg h0 (le_of_lt hpS)
    rwa [div_mul_cancel₀ _ (ne_of_gt hpS)] at h1
  have hv2_le : v ^ 2 ≤ ((R : ℝ) / (pS56 : ℝ)) ^ 2 := by
    have : |v| ^ 2 ≤ ((R : ℝ) / (pS56 : ℝ)) ^ 2 := by nlinarith [abs_nonneg v]
    rwa [sq_abs] at this
  set sqMin := if V.lo ≤ 0 && 0 ≤ V.hi then 0 else min (V.lo * V.lo) (V.hi * V.hi)
  have hsqMin_nn : (0 : Int) ≤ sqMin := by
    dsimp only [sqMin]
    split
    · exact le_refl 0
    · exact le_min (mul_self_nonneg _) (mul_self_nonneg _)
  have hsqMin_le : (sqMin : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)) ≤ v ^ 2 := by
    dsimp only [sqMin]
    split
    · simp; positivity
    · rename_i hnot
      have hlo_le : V.lo ≤ V.hi := fqiMem_lo_le_hi hv
      have hcase : 0 < V.lo ∨ V.hi < 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnot; omega
      rw [Int.cast_min, Int.cast_mul, Int.cast_mul]
      rcases hcase with hpos | hneg
      · have h1 : (V.lo : ℝ) / (pS56 : ℝ) ≤ v := hv.1
        have h0 : 0 < (V.lo : ℝ) / (pS56 : ℝ) := div_pos (by exact_mod_cast hpos) hpS
        have hsq : ((V.lo : ℝ) * (V.lo : ℝ)) / ((pS56 : ℝ) * (pS56 : ℝ)) ≤ v ^ 2 := by
          have : ((V.lo : ℝ) / (pS56 : ℝ)) ^ 2 ≤ v ^ 2 := by nlinarith
          have hrw : ((V.lo : ℝ) / (pS56 : ℝ)) ^ 2 = ((V.lo : ℝ) * (V.lo : ℝ)) / ((pS56 : ℝ) * (pS56 : ℝ)) := by ring
          linarith
        exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) (le_of_lt hpS2)) hsq
      · have h2 : v ≤ (V.hi : ℝ) / (pS56 : ℝ) := hv.2
        have h0 : (V.hi : ℝ) / (pS56 : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hneg) hpS
        have hsq : ((V.hi : ℝ) * (V.hi : ℝ)) / ((pS56 : ℝ) * (pS56 : ℝ)) ≤ v ^ 2 := by
          have : ((V.hi : ℝ) / (pS56 : ℝ)) ^ 2 ≤ v ^ 2 := by nlinarith
          have hrw : ((V.hi : ℝ) / (pS56 : ℝ)) ^ 2 = ((V.hi : ℝ) * (V.hi : ℝ)) / ((pS56 : ℝ) * (pS56 : ℝ)) := by ring
          linarith
        exact le_trans (div_le_div_of_nonneg_right (min_le_right _ _) (le_of_lt hpS2)) hsq
  have hden1I : (0 : Int) < pS56Sq + R * R := by
    have : (0 : Int) < pS56Sq := by decide
    have : 0 ≤ R * R := mul_self_nonneg R
    omega
  have hden2I : (0 : Int) < pS56Sq + sqMin := by
    have : (0 : Int) < pS56Sq := by decide
    omega
  unfold fqiMem fAtanFirst
  dsimp only
  constructor
  · have hf := f56_ediv_le pS56Cube (pS56Sq + R * R) hden1I
    push_cast at hf; rw [f56_pS56Cube_R, f56_pS56Sq_R] at hf
    have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
    have hden_pos : 0 < (pS56 : ℝ) * (pS56 : ℝ) + (R : ℝ) * (R : ℝ) := by positivity
    have hrw : ((pS56 : ℝ) * (pS56 : ℝ) * (pS56 : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ) + (R : ℝ) * (R : ℝ))) / (pS56 : ℝ) =
        (1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2)⁻¹ := by
      field_simp [ne_of_gt hpS, ne_of_gt hden_pos]
    have hinv : (1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2)⁻¹ ≤ (1 + v ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    linarith
  · have hc := f56_div_le_fCeilDiv pS56Cube (pS56Sq + sqMin) hden2I
    push_cast at hc; rw [f56_pS56Cube_R, f56_pS56Sq_R] at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hden_pos : 0 < (pS56 : ℝ) * (pS56 : ℝ) + (sqMin : ℝ) := by
      have : (0 : ℝ) ≤ (sqMin : ℝ) := by exact_mod_cast hsqMin_nn
      positivity
    have hrw : ((pS56 : ℝ) * (pS56 : ℝ) * (pS56 : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ) + (sqMin : ℝ))) / (pS56 : ℝ) =
        (1 + (sqMin : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)))⁻¹ := by
      field_simp [ne_of_gt hpS, ne_of_gt hden_pos]
    have hinv : (1 + v ^ 2)⁻¹ ≤ (1 + (sqMin : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)))⁻¹ :=
      inv_anti₀ (by
        have : (0 : ℝ) ≤ (sqMin : ℝ) / ((pS56 : ℝ) * (pS56 : ℝ)) :=
          div_nonneg (by exact_mod_cast hsqMin_nn) (le_of_lt hpS2)
        linarith) (by linarith)
    linarith

theorem fCapTight_sound {VB : FQI} {v : ℝ} (hv : fqiMem VB v) :
    fqiMem (fCapTight VB) ((-2 * v) / (1 + v ^ 2) ^ 2) := by
  have hpS := f56_pS_pos_R
  have hpS2 : (0 : ℝ) < (pS56 : ℝ) * (pS56 : ℝ) := mul_pos hpS hpS
  set u : ℝ := |v|
  have hu_nn : 0 ≤ u := abs_nonneg v
  have habs_eq : |(-2 * v) / (1 + v ^ 2) ^ 2| = (2 * u) / (1 + u ^ 2) ^ 2 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : 0 < (1 + v ^ 2) ^ 2), sq_abs]
  have hcap_bound : (2 * u) / (1 + u ^ 2) ^ 2 ≤ (fCap2 : ℝ) / (pS56 : ℝ) := by
    have h13 : (2 * u) / (1 + u ^ 2) ^ 2 ≤ 13 / 20 := by
      rw [div_le_iff₀ (by positivity)]
      have hs1 : 0 ≤ 13 * (u ^ 2 - 1 / 3) ^ 2 := by positivity
      have hs2 : 0 ≤ (104 / 3 : ℝ) * (u - 15 / 26) ^ 2 := by positivity
      linarith
    have hc2 : (13 / 20 : ℝ) ≤ (fCap2 : ℝ) / (pS56 : ℝ) := by norm_num [fCap2, pS56]
    linarith
  set R := fIabs VB
  have hR_bd : u ≤ (R : ℝ) / (pS56 : ℝ) := fqiMem_iabs hv
  have hR_nn_I : (0 : Int) ≤ R := by
    have : (0 : ℝ) ≤ (R : ℝ) := by
      have := mul_nonneg (le_trans hu_nn hR_bd) (le_of_lt hpS)
      rwa [div_mul_cancel₀ _ (ne_of_gt hpS)] at this
    exact_mod_cast this
  set r2 := if VB.lo ≤ 0 && 0 ≤ VB.hi then 0
            else if 0 ≤ VB.lo then pFloor56 (VB.lo * VB.lo)
            else pFloor56 (VB.hi * VB.hi)
  have hr2_nn : (0 : Int) ≤ r2 := by
    dsimp only [r2]
    split
    · exact le_refl 0
    · split
      · exact Int.ediv_nonneg (mul_self_nonneg _) (le_of_lt f56_pS_pos_I)
      · exact Int.ediv_nonneg (mul_self_nonneg _) (le_of_lt f56_pS_pos_I)
  have hr2_le : (r2 : ℝ) / (pS56 : ℝ) ≤ u ^ 2 := by
    rw [show u ^ 2 = v ^ 2 from sq_abs v]
    dsimp only [r2]
    split
    · simp; positivity
    · rename_i hnot
      have hlo_le : VB.lo ≤ VB.hi := fqiMem_lo_le_hi hv
      split
      · rename_i hpos
        have hf := f56_pFloor56_le (VB.lo * VB.lo)
        push_cast at hf
        have h1 := div_le_div_of_nonneg_right hf (le_of_lt hpS)
        have hlo_nn : 0 ≤ (VB.lo : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hpos) (le_of_lt hpS)
        have hsq : ((VB.lo : ℝ) / (pS56 : ℝ)) ^ 2 ≤ v ^ 2 := by nlinarith [hv.1]
        have hrw : ((VB.lo : ℝ) * (VB.lo : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) = ((VB.lo : ℝ) / (pS56 : ℝ)) ^ 2 := by ring
        linarith
      · rename_i hneg_lo
        have hneg_hi : VB.hi < 0 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hnot; omega
        have hf := f56_pFloor56_le (VB.hi * VB.hi)
        push_cast at hf
        have h1 := div_le_div_of_nonneg_right hf (le_of_lt hpS)
        have hhi_np : (VB.hi : ℝ) / (pS56 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_lt hneg_hi) (le_of_lt hpS)
        have hsq : ((VB.hi : ℝ) / (pS56 : ℝ)) ^ 2 ≤ v ^ 2 := by nlinarith [hv.2]
        have hrw : ((VB.hi : ℝ) * (VB.hi : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) = ((VB.hi : ℝ) / (pS56 : ℝ)) ^ 2 := by ring
        linarith
  have hmain : ∀ b : Int, (2 * u) / (1 + u ^ 2) ^ 2 ≤ (b : ℝ) / (pS56 : ℝ) →
      fqiMem ⟨-b, b⟩ ((-2 * v) / (1 + v ^ 2) ^ 2) := by
    intro b hb
    have hab : |(-2 * v) / (1 + v ^ 2) ^ 2| ≤ (b : ℝ) / (pS56 : ℝ) := by rw [habs_eq]; exact hb
    obtain ⟨h1, h2⟩ := abs_le.mp hab
    unfold fqiMem; push_cast; rw [neg_div]; exact ⟨h1, h2⟩
  unfold fCapTight
  dsimp only
  apply hmain
  split
  · rename_i hRle1
    rw [Int.cast_min, le_div_iff₀ hpS]
    have hmin_div : ∀ (x y : ℝ), (2 * u) / (1 + u ^ 2) ^ 2 ≤ x / (pS56 : ℝ) →
        (2 * u) / (1 + u ^ 2) ^ 2 ≤ y / (pS56 : ℝ) →
        (2 * u) / (1 + u ^ 2) ^ 2 * (pS56 : ℝ) ≤ min x y := by
      intro x y hx hy
      exact le_min ((le_div_iff₀ hpS).mp hx) ((le_div_iff₀ hpS).mp hy)
    refine hmin_div _ _ ?_ hcap_bound
    set rr := pFloor56 (R * R)
    have hrr_nn : (0 : Int) ≤ rr := Int.ediv_nonneg (mul_self_nonneg _) (le_of_lt f56_pS_pos_I)
    have hrr_le : (rr : ℝ) / (pS56 : ℝ) ≤ ((R : ℝ) / (pS56 : ℝ)) ^ 2 := by
      have hf := f56_pFloor56_le (R * R); push_cast at hf
      have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
      have hrw : ((R : ℝ) * (R : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) = ((R : ℝ) / (pS56 : ℝ)) ^ 2 := by ring
      linarith
    set den := pFloor56 ((pS56 + rr) * (pS56 + r2))
    have hden_pos_I : (0 : Int) < den := by
      have h1 : pS56 ≤ pS56 + rr := by omega
      have h2 : pS56 ≤ pS56 + r2 := by omega
      have hmul : pS56 * pS56 ≤ (pS56 + rr) * (pS56 + r2) := mul_le_mul h1 h2 (by decide) (by omega)
      have hdiv : pS56 ≤ Int.ediv ((pS56 + rr) * (pS56 + r2)) pS56 := by
        change pS56 ≤ ((pS56 + rr) * (pS56 + r2)) / pS56
        have hrem := Int.mul_ediv_add_emod ((pS56 + rr) * (pS56 + r2)) pS56
        have hlt := Int.emod_lt_of_pos ((pS56 + rr) * (pS56 + r2)) f56_pS_pos_I
        have hpos : (0 : Int) < pS56 := f56_pS_pos_I
        nlinarith
      have : (0 : Int) < pS56 := f56_pS_pos_I
      exact lt_of_lt_of_le this hdiv
    have hden_pos_R : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos_I
    have hden_le : (den : ℝ) / (pS56 : ℝ) ≤ (1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2) * (1 + (r2 : ℝ) / (pS56 : ℝ)) := by
      have hf := f56_pFloor56_le ((pS56 + rr) * (pS56 + r2)); push_cast at hf
      have hd := div_le_div_of_nonneg_right hf (le_of_lt hpS)
      have hrw : (((pS56 : ℝ) + (rr : ℝ)) * ((pS56 : ℝ) + (r2 : ℝ)) / (pS56 : ℝ)) / (pS56 : ℝ) =
          (1 + (rr : ℝ) / (pS56 : ℝ)) * (1 + (r2 : ℝ) / (pS56 : ℝ)) := by
        field_simp [ne_of_gt hpS]
      have hrr_nnR : (0 : ℝ) ≤ (rr : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hrr_nn) (le_of_lt hpS)
      have hr2_nnR : (0 : ℝ) ≤ (r2 : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hr2_nn) (le_of_lt hpS)
      nlinarith
    have hRle1R : (R : ℝ) / (pS56 : ℝ) ≤ 1 := by
      rw [div_le_one hpS]; exact_mod_cast hRle1
    have hmono : (2 * u) / (1 + u ^ 2) ≤ (2 * ((R : ℝ) / (pS56 : ℝ))) / (1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 0 ≤ (R : ℝ) / (pS56 : ℝ) - u := by linarith
      have h2 : 0 ≤ 1 - u * ((R : ℝ) / (pS56 : ℝ)) := by nlinarith
      nlinarith
    have hstep1 : (2 * u) / (1 + u ^ 2) ^ 2 ≤
        (2 * ((R : ℝ) / (pS56 : ℝ))) / ((1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2) * (1 + (r2 : ℝ) / (pS56 : ℝ))) := by
      have hr2_nnR : (0 : ℝ) ≤ (r2 : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hr2_nn) (le_of_lt hpS)
      have h1 : (2 * u) / (1 + u ^ 2) ^ 2 = ((2 * u) / (1 + u ^ 2)) / (1 + u ^ 2) := by
        rw [div_div, sq]
      have h2 : ((2 * u) / (1 + u ^ 2)) / (1 + u ^ 2) ≤
          ((2 * ((R : ℝ) / (pS56 : ℝ))) / (1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2)) / (1 + (r2 : ℝ) / (pS56 : ℝ)) :=
        div_le_div₀ (by positivity) hmono (by linarith) (by linarith)
      rw [h1]; exact le_trans h2 (by rw [div_div])
    have hstep2 : (2 * ((R : ℝ) / (pS56 : ℝ))) / ((1 + ((R : ℝ) / (pS56 : ℝ)) ^ 2) * (1 + (r2 : ℝ) / (pS56 : ℝ))) ≤
        (2 * ((R : ℝ) / (pS56 : ℝ))) / ((den : ℝ) / (pS56 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos hden_pos_R hpS) hden_le
    have hc := f56_div_le_fCeilDiv (2 * R * pS56) den hden_pos_I
    push_cast at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hrw : (2 * (R : ℝ) * (pS56 : ℝ) / (den : ℝ)) / (pS56 : ℝ) =
        (2 * ((R : ℝ) / (pS56 : ℝ))) / ((den : ℝ) / (pS56 : ℝ)) := by
      field_simp [ne_of_gt hpS, ne_of_gt hden_pos_R]
    linarith
  · rw [Int.cast_min, le_div_iff₀ hpS]
    have hmin_div : ∀ (x y : ℝ), (2 * u) / (1 + u ^ 2) ^ 2 ≤ x / (pS56 : ℝ) →
        (2 * u) / (1 + u ^ 2) ^ 2 ≤ y / (pS56 : ℝ) →
        (2 * u) / (1 + u ^ 2) ^ 2 * (pS56 : ℝ) ≤ min x y := by
      intro x y hx hy
      exact le_min ((le_div_iff₀ hpS).mp hx) ((le_div_iff₀ hpS).mp hy)
    refine hmin_div _ _ ?_ hcap_bound
    have hdenI : (0 : Int) < pS56 + r2 := by have := f56_pS_pos_I; omega
    have hdenR : (0 : ℝ) < (pS56 : ℝ) + (r2 : ℝ) := by exact_mod_cast hdenI
    have hr2_nnR : (0 : ℝ) ≤ (r2 : ℝ) / (pS56 : ℝ) := div_nonneg (by exact_mod_cast hr2_nn) (le_of_lt hpS)
    have hstep1 : (2 * u) / (1 + u ^ 2) ^ 2 ≤ 1 / (1 + (r2 : ℝ) / (pS56 : ℝ)) := by
      have h2u : 2 * u ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
      have h1 : (2 * u) / (1 + u ^ 2) ^ 2 ≤ 1 / (1 + u ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 : 1 / (1 + u ^ 2) ≤ 1 / (1 + (r2 : ℝ) / (pS56 : ℝ)) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    have hc := f56_div_le_fCeilDiv pS56Sq (pS56 + r2) hdenI
    push_cast at hc; rw [f56_pS56Sq_R] at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hrw : ((pS56 : ℝ) * (pS56 : ℝ) / ((pS56 : ℝ) + (r2 : ℝ))) / (pS56 : ℝ) =
        1 / (1 + (r2 : ℝ) / (pS56 : ℝ)) := by
      field_simp [ne_of_gt hpS, ne_of_gt hdenR]
    linarith

/-! ### Tag-7 Constant Membership (`fPi2..fSqrt8`) — 100% Pure Mathlib -/

theorem fPi2_mem : fqiMem fPi2 (Real.pi / 2) := by
  have h1 : (fPi2.lo : ℝ) / (pS56 : ℝ) ≤ (3.14159265358979323846 : ℝ) / 2 := by norm_num [fPi2, pS56]
  have h2 : (3.14159265358979323847 : ℝ) / 2 ≤ (fPi2.hi : ℝ) / (pS56 : ℝ) := by norm_num [fPi2, pS56]
  exact ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩

theorem fPi4_mem : fqiMem fPi4 (Real.pi / 4) := by
  have h1 : (fPi4.lo : ℝ) / (pS56 : ℝ) ≤ (3.14159265358979323846 : ℝ) / 4 := by norm_num [fPi4, pS56]
  have h2 : (3.14159265358979323847 : ℝ) / 4 ≤ (fPi4.hi : ℝ) / (pS56 : ℝ) := by norm_num [fPi4, pS56]
  exact ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩

theorem fPi_mem : fqiMem fPi Real.pi := by
  have h1 : (fPi.lo : ℝ) / (pS56 : ℝ) ≤ (3.14159265358979323846 : ℝ) := by norm_num [fPi, pS56]
  have h2 : (3.14159265358979323847 : ℝ) ≤ (fPi.hi : ℝ) / (pS56 : ℝ) := by norm_num [fPi, pS56]
  exact ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩

theorem fSol0_mem : fqiMem fSol0 sol0 := sol0_bounds

theorem fConst1_mem : fqiMem fConst1 const1 := by
  rw [const1_eq_sol0_div_pi]
  obtain ⟨hsL, hsH⟩ := sol0_bounds
  have hpiL : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpiH : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  unfold fqiMem
  constructor
  · rw [div_le_div_iff₀ f56_pS_pos_R Real.pi_pos]
    have h1 : (fConst1.lo : ℝ) * (3.14159265358979323847 : ℝ) ≤ (39724313675525148 : ℝ) := by
      norm_num [fConst1]
    have h2 : (39724313675525148 : ℝ) ≤ sol0 * (pS56 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsL (le_of_lt f56_pS_pos_R)
      rwa [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this
    have hcf : (0 : ℝ) ≤ (fConst1.lo : ℝ) := by norm_num [fConst1]
    nlinarith
  · rw [div_le_div_iff₀ Real.pi_pos f56_pS_pos_R]
    have h1 : (39724313963755525 : ℝ) ≤ (fConst1.hi : ℝ) * (3.14159265358979323846 : ℝ) := by
      norm_num [fConst1]
    have h2 : sol0 * (pS56 : ℝ) ≤ (39724313963755525 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsH (le_of_lt f56_pS_pos_R)
      rwa [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this
    have hcf : (0 : ℝ) ≤ (fConst1.hi : ℝ) := by norm_num [fConst1]
    nlinarith

theorem fRhoSlope_mem : fqiMem fRhoSlope ((25 / 13 : ℝ) * const1) := by
  rw [const1_eq_sol0_div_pi]
  obtain ⟨hsL, hsH⟩ := sol0_bounds
  have hpiL : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpiH : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  unfold fqiMem
  have hmul : (25 / 13 : ℝ) * (sol0 / Real.pi) = (25 * sol0) / (13 * Real.pi) := by ring
  rw [hmul]
  have h13pi : (0 : ℝ) < 13 * Real.pi := by positivity
  constructor
  · rw [div_le_div_iff₀ f56_pS_pos_R h13pi]
    have h1 : (fRhoSlope.lo : ℝ) * (13 * (3.14159265358979323847 : ℝ)) ≤ 25 * (39724313675525148 : ℝ) := by
      norm_num [fRhoSlope]
    have h2 : (39724313675525148 : ℝ) ≤ sol0 * (pS56 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsL (le_of_lt f56_pS_pos_R)
      rwa [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this
    have hrf : (0 : ℝ) ≤ (fRhoSlope.lo : ℝ) := by norm_num [fRhoSlope]
    nlinarith
  · rw [div_le_div_iff₀ h13pi f56_pS_pos_R]
    have h1 : 25 * (39724313963755525 : ℝ) ≤ (fRhoSlope.hi : ℝ) * (13 * (3.14159265358979323846 : ℝ)) := by
      norm_num [fRhoSlope]
    have h2 : sol0 * (pS56 : ℝ) ≤ (39724313963755525 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hsH (le_of_lt f56_pS_pos_R)
      rwa [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this
    have hrf : (0 : ℝ) ≤ (fRhoSlope.hi : ℝ) := by norm_num [fRhoSlope]
    nlinarith

theorem fSqrt8_mem : fqiMem fSqrt8 (Real.sqrt 8) := by
  unfold fqiMem
  constructor
  · rw [Real.le_sqrt (by norm_num [fSqrt8, pS56]) (by norm_num)]; norm_num [fSqrt8, pS56]
  · rw [Real.sqrt_le_left (by norm_num [fSqrt8, pS56])]; norm_num [fSqrt8, pS56]

end Kepler.Nli.T11Direct.K2Flat56Sound
