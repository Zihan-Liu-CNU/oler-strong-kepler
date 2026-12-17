/-
Kepler.Nli.Backport3.DagFoldBridge — Generic O(N) `dagWf` + `evalNodeR` Soundness Bridge
for `FlatCore (flat56)` DAG certificates.

Proves ONCE for any `OxI.NNode 6` DAG:
1. `vocab_of_dagWf`: structural `Bool` well-formedness implies `{0..7, 11}` op vocabulary.
2. `foldI_of_dagWf`: structural `dagWf` implies `FoldI evalLpFunI nodes [] = some (ff :: fs)`
   and pointwise equivalence with `FoldI (evalNodeR x) nodes []`.
3. `pos_of_flat56_dagWf` and `disj_of_flat56_dagWf`: direct positivity / disjunction
   bridges from `checkLpTreeFlat56` without per-DAG function-stack boilerplate.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCoreSound

@[expose] public section

namespace Kepler.Nli.Backport3.DagFoldBridge

open OxI (idxGetG nthOptG)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ FoldI)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Pure computable structural well-formedness for a `FlatCore` DAG on tags `{0..7, 11}`. -/
def dagWf : List (OxI.NNode 6) → Nat → Bool
  | [], _ => true
  | nd :: rest, len =>
    let ok :=
      match nd.op with
      | 0 => true
      | 1 => nd.a < 6
      | 2 | 3 | 4 => nd.a < len && nd.b < len
      | 5 | 6 | 11 => nd.a < len
      | 7 => nd.a < 7
      | _ => false
    ok && dagWf rest (len + 1)

theorem vocab_of_dagWf :
    ∀ (nodes : List (OxI.NNode 6)) (len : Nat), dagWf nodes len = true →
      ∀ nd ∈ nodes, nd.op ≤ 7 ∨ nd.op = 11
  | [], _, _, _, h => by cases h
  | nd :: rest, len, hwf, x, hx => by
    unfold dagWf at hwf
    rw [Bool.and_eq_true] at hwf
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hok := hwf.1
      match h : x.op with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => left; omega
      | 11 => right; rfl
      | 8 | 9 | 10 | n + 12 => simp [h] at hok
    · exact vocab_of_dagWf rest (len + 1) hwf.2 x hmem

/-- Pointwise real-valued evaluator matching `evalLpFunI`. -/
noncomputable def evalNodeR (x : Fin 6 → ℝ) (prev : List ℝ) (nd : OxI.NNode 6) : Option ℝ :=
  match nd.op with
  | 0 => some (qrToQ nd.p0 : ℝ)
  | 1 => if h : nd.a < 6 then some (x ⟨nd.a, h⟩) else none
  | 2 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some a, some b => some (a + b)
         | _, _ => none
  | 3 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some a, some b => some (a - b)
         | _, _ => none
  | 4 => match idxGetG prev nd.a, idxGetG prev nd.b with
         | some a, some b => some (a * b)
         | _, _ => none
  | 5 => match idxGetG prev nd.a with
         | some a => some a⁻¹
         | none => none
  | 6 => match idxGetG prev nd.a with
         | some a => some (Real.sqrt a)
         | none => none
  | 7 => match nd.a with
         | 0 => some (Real.pi / 2)
         | 1 => some (Real.pi / 4)
         | 2 => some Real.pi
         | 3 => some sol0
         | 4 => some const1
         | 5 => some ((25 / 13 : ℝ) * const1)
         | 6 => some (Real.sqrt 8)
         | _ => none
  | 11 => match idxGetG prev nd.a with
          | some a => some (Real.arctan a)
          | none => none
  | _ => none

noncomputable def evalDagTop (x : Fin 6 → ℝ) (nodes : List (OxI.NNode 6)) : Option ℝ :=
  (FoldI (evalNodeR x) nodes []).bind List.head?

theorem foldR_step {x : Fin 6 → ℝ} {nd : OxI.NNode 6} {rest : List (OxI.NNode 6)}
    {acc : List ℝ} {v : ℝ} {out : List ℝ}
    (h1 : evalNodeR x acc nd = some v)
    (h2 : FoldI (evalNodeR x) rest (v :: acc) = some out) :
    FoldI (evalNodeR x) (nd :: rest) acc = some out := by
  simp only [FoldI, h1, h2]

private theorem nthOptG_some_of_lt {α : Type} :
    ∀ (l : List α) (k : Nat), k < l.length → ∃ v, nthOptG l k = some v
  | [], _, hk => by simp at hk
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, k + 1, hk => by
    simp only [List.length_cons] at hk
    exact nthOptG_some_of_lt xs k (by omega)

private theorem idxGetG_some_of_lt {α : Type} (l : List α) (i : Nat) (hi : i < l.length) :
    ∃ v, idxGetG l i = some v :=
  nthOptG_some_of_lt l (l.length - 1 - i) (by omega)

private theorem nthOptG_map {α β : Type} (f : α → β) :
    ∀ (l : List α) (k : Nat), nthOptG (l.map f) k = (nthOptG l k).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => nthOptG_map f xs k

private theorem idxGetG_map {α β : Type} (f : α → β) (l : List α) (i : Nat) :
    idxGetG (l.map f) i = (idxGetG l i).map f := by
  unfold idxGetG; rw [List.length_map]; exact nthOptG_map f l _

private theorem evalLpFunI_step_of_ok
    (acc : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6)
    (hok : (match nd.op with
      | 0 => true
      | 1 => nd.a < 6
      | 2 | 3 | 4 => nd.a < acc.length && nd.b < acc.length
      | 5 | 6 | 11 => nd.a < acc.length
      | 7 => nd.a < 7
      | _ => false) = true) :
    ∃ f, evalLpFunI acc nd = some f ∧
      ∀ x, evalNodeR x (acc.map (fun g => g x)) nd = some (f x) := by
  unfold evalLpFunI evalLpFun evalNodeR
  match h : nd.op with
  | 0 => exact ⟨fun _ => (qrToQ nd.p0 : ℝ), rfl, fun _ => rfl⟩
  | 1 =>
    simp only [h, decide_eq_true_eq] at hok
    exact ⟨fun x => x ⟨nd.a, hok⟩, by simp [hok], fun x => by simp [hok]⟩
  | 2 =>
    simp only [h, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨A, hA⟩ := idxGetG_some_of_lt acc nd.a hok.1
    obtain ⟨B, hB⟩ := idxGetG_some_of_lt acc nd.b hok.2
    refine ⟨fun x => A x + B x, by simp [hA, hB], fun x => ?_⟩
    simp [idxGetG_map, hA, hB]
  | 3 =>
    simp only [h, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨A, hA⟩ := idxGetG_some_of_lt acc nd.a hok.1
    obtain ⟨B, hB⟩ := idxGetG_some_of_lt acc nd.b hok.2
    refine ⟨fun x => A x - B x, by simp [hA, hB], fun x => ?_⟩
    simp [idxGetG_map, hA, hB]
  | 4 =>
    simp only [h, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨A, hA⟩ := idxGetG_some_of_lt acc nd.a hok.1
    obtain ⟨B, hB⟩ := idxGetG_some_of_lt acc nd.b hok.2
    refine ⟨fun x => A x * B x, by simp [hA, hB], fun x => ?_⟩
    simp [idxGetG_map, hA, hB]
  | 5 =>
    simp only [h, decide_eq_true_eq] at hok
    obtain ⟨A, hA⟩ := idxGetG_some_of_lt acc nd.a hok
    refine ⟨fun x => (A x)⁻¹, by simp [hA], fun x => ?_⟩
    simp [idxGetG_map, hA]
  | 6 =>
    simp only [h, decide_eq_true_eq] at hok
    obtain ⟨A, hA⟩ := idxGetG_some_of_lt acc nd.a hok
    refine ⟨fun x => Real.sqrt (A x), by simp [hA], fun x => ?_⟩
    simp [idxGetG_map, hA]
  | 7 =>
    simp only [h, decide_eq_true_eq] at hok
    match ha7 : nd.a with
    | 0 => exact ⟨fun _ => Real.pi / 2, rfl, fun _ => rfl⟩
    | 1 => exact ⟨fun _ => Real.pi / 4, rfl, fun _ => rfl⟩
    | 2 => exact ⟨fun _ => Real.pi, rfl, fun _ => rfl⟩
    | 3 => exact ⟨fun _ => sol0, rfl, fun _ => rfl⟩
    | 4 => exact ⟨fun _ => const1, rfl, fun _ => rfl⟩
    | 5 => exact ⟨fun _ => (25 / 13 : ℝ) * const1, rfl, fun _ => rfl⟩
    | 6 => exact ⟨fun _ => Real.sqrt 8, rfl, fun _ => rfl⟩
    | n + 7 => omega
  | 11 =>
    simp only [h, decide_eq_true_eq] at hok
    obtain ⟨A, hA⟩ := idxGetG_some_of_lt acc nd.a hok
    refine ⟨fun x => Real.arctan (A x), by simp [hA], fun x => ?_⟩
    simp [idxGetG_map, hA]
  | 8 | 9 | 10 | n + 12 => simp [h] at hok

theorem foldI_of_dagWf :
    ∀ (nodes : List (OxI.NNode 6)) (acc : List ((Fin 6 → ℝ) → ℝ)),
      dagWf nodes acc.length = true →
      ∃ out, FoldI evalLpFunI nodes acc = some out ∧
        out.length = acc.length + nodes.length ∧
        ∀ x, FoldI (evalNodeR x) nodes (acc.map (fun g => g x)) = some (out.map (fun g => g x))
  | [], acc, _ => ⟨acc, rfl, by simp, fun _ => rfl⟩
  | nd :: rest, acc, hwf => by
    unfold dagWf at hwf
    rw [Bool.and_eq_true] at hwf
    obtain ⟨f, hf, hfx⟩ := evalLpFunI_step_of_ok acc nd hwf.1
    have hwf' : dagWf rest (f :: acc).length = true := by simpa [List.length_cons] using hwf.2
    obtain ⟨out, hout, hlen, hmap⟩ := foldI_of_dagWf rest (f :: acc) hwf'
    refine ⟨out, by simp only [FoldI, hf, hout], ?_, fun x => ?_⟩
    · simp only [List.length_cons] at hlen ⊢; omega
    · simp only [FoldI, hfx x]
      simpa [List.map_cons] using hmap x

theorem fold_of_dagWf_eval (nodes : List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ) (root : CBox6)
    (hne : nodes ≠ []) (hwf : dagWf nodes 0 = true)
    (heq : ∀ x, (tBox root).mem x → evalDagTop x nodes = some (F x)) :
    ∃ ff fs, FoldI evalLpFunI nodes [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = F x) := by
  obtain ⟨out, hout, hlen, hmap⟩ := foldI_of_dagWf nodes [] hwf
  cases out with
  | nil =>
    cases nodes with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons ff fs =>
    refine ⟨ff, fs, hout, fun x hx => ?_⟩
    have h1 := hmap x
    have h2 := heq x hx
    unfold evalDagTop at h2
    simp only [List.map_nil] at h1
    rw [h1] at h2
    simp only [List.map_cons, Option.bind_some, List.head?_cons, Option.some.injEq] at h2
    exact h2

/-- Single-DAG positivity bridge via `dagWf` + `evalDagTop`. -/
theorem pos_of_flat56_dagWf
    (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (target : (Fin 6 → ℝ) → ℝ)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hwf : ∀ tags sqrts, mk tags sqrts ≠ [] → dagWf (mk tags sqrts) 0 = true)
    (heq : ∀ tags sqrts, mk tags sqrts ≠ [] → ∀ x, (tBox root).mem x →
      evalDagTop x (mk tags sqrts) = some (target x))
    (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < target x := by
  intro x hx hsym
  refine checkLpTreeFlat56_single_sound mk target none root
    (fun tags sqrts nd hnd => by
      have hne : mk tags sqrts ≠ [] := fun h0 => by rw [h0] at hnd; cases hnd
      exact vocab_of_dagWf _ 0 (hwf tags sqrts hne) nd hnd)
    (fun tags sqrts hne =>
      fold_of_dagWf_eval (mk tags sqrts) target root hne (hwf tags sqrts hne) (heq tags sqrts hne))
    symPairs tree hchk x hx hsym trivial

/-- Two-DAG disjunction bridge (`disj` of `target0` and `target1`) via `dagWf` + `evalDagTop`. -/
theorem disj2_of_flat56_dagWf
    (mk0 mk1 : Nat → List OxI.QR → List (OxI.NNode 6))
    (target0 target1 : (Fin 6 → ℝ) → ℝ)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hwf0 : ∀ tags sqrts, mk0 tags sqrts ≠ [] → dagWf (mk0 tags sqrts) 0 = true)
    (heq0 : ∀ tags sqrts, mk0 tags sqrts ≠ [] → ∀ x, (tBox root).mem x →
      evalDagTop x (mk0 tags sqrts) = some (target0 x))
    (hwf1 : ∀ tags sqrts, mk1 tags sqrts ≠ [] → dagWf (mk1 tags sqrts) 0 = true)
    (heq1 : ∀ tags sqrts, mk1 tags sqrts ≠ [] → ∀ x, (tBox root).mem x →
      evalDagTop x (mk1 tags sqrts) = some (target1 x))
    (hchk : checkLpTreeFlat56 [mk0, mk1] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < target0 x ∨ 0 < target1 x := by
  intro x hx hsym
  have hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (G : (Fin 6 → ℝ) → ℝ),
      [mk0, mk1][idx]? = some mk → [target0, target1][idx]? = some G →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ y, (tBox root).mem y → ff y = G y)) := by
    intro idx mk G h1 h2
    match idx with
    | 0 =>
      simp at h1 h2; subst h1; subst h2
      exact ⟨fun tags sqrts nd hnd =>
        vocab_of_dagWf _ 0 (hwf0 tags sqrts (fun h0 => by rw [h0] at hnd; cases hnd)) nd hnd,
        fun tags sqrts hne =>
          fold_of_dagWf_eval _ target0 root hne (hwf0 tags sqrts hne) (heq0 tags sqrts hne)⟩
    | 1 =>
      simp at h1 h2; subst h1; subst h2
      exact ⟨fun tags sqrts nd hnd =>
        vocab_of_dagWf _ 0 (hwf1 tags sqrts (fun h0 => by rw [h0] at hnd; cases hnd)) nd hnd,
        fun tags sqrts hne =>
          fold_of_dagWf_eval _ target1 root hne (hwf1 tags sqrts hne) (heq1 tags sqrts hne)⟩
    | _ + 2 => simp at h1
  obtain ⟨G, hGmem, hGpos⟩ :=
    checkLpTreeFlat56_sound [mk0, mk1] [target0, target1] none root rfl hspec
      tree symPairs root (fun _ h => h) hchk x hx hsym trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hGmem
  rcases hGmem with rfl | rfl
  · exact Or.inl hGpos
  · exact Or.inr hGpos

end Kepler.Nli.Backport3.DagFoldBridge
