/-
Kepler.Nli.Masters.DagBuilderSound — Universal `FoldI evalLpFunI` Soundness for `DagBuilderCore`.
Bridges ANY well-formed `DagB` straight-line DAG (`op ∈ {0..7, 11}`) to `evalRevR` in 1 theorem,
eliminating all manual `FoldI` / `Option` / `sqrts` plumbing across `RestDagSound` & `TM1DagSound`.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.FlatCoreSound
public import Kepler.Nli.Engines.LpCompact.BridgesEulerCos
public import Kepler.Nli.Masters.DagBuilderCore

@[expose] public section

namespace Kepler.Nli.Masters

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def FoldI fold_append idxGetG_cons_old idxGetG_cons_top)
open Kepler.Nli.Engines.LpCompact (evalLpFun evalLpFunI lpPreludeNodes)

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-! ## 1. Total Real Evaluator on Reverse-Ordered Node Lists (`evalRevR`) -/

/-- Index lookup in a reverse-ordered `List ℝ` (`idx = 0` is the oldest element, at the tail). -/
noncomputable def idxGetR (prev : List ℝ) (idx : Nat) : ℝ :=
  if h : idx < prev.length then prev.get ⟨prev.length - 1 - idx, by omega⟩ else 0

theorem idxGetR_cons_top (v : ℝ) (p : List ℝ) :
    idxGetR (v :: p) p.length = v := by
  simp [idxGetR]

theorem idxGetR_cons_old (v : ℝ) (p : List ℝ) (i : Nat) (hi : i < p.length) :
    idxGetR (v :: p) i = idxGetR p i := by
  unfold idxGetR
  have h1 : i < (v :: p).length := by simp; omega
  rw [dif_pos h1, dif_pos hi]
  have hsub : (v :: p).length - 1 - i = (p.length - 1 - i) + 1 := by simp; omega
  change (v :: p)[(v :: p).length - 1 - i]'(by omega) = p[p.length - 1 - i]'(by omega)
  simp only [hsub, List.getElem_cons_succ]

/-- Evaluate one `OxI.NNode 6` against reverse-ordered `prev : List ℝ` at point `x`. -/
noncomputable def evalNodeR (prev : List ℝ) (nd : OxI.NNode 6) (x : Fin 6 → ℝ) : ℝ :=
  match nd.op with
  | 0 => (qrToQ nd.p0 : ℝ)
  | 1 => if h : nd.a < 6 then x ⟨nd.a, h⟩ else 0
  | 2 => idxGetR prev nd.a + idxGetR prev nd.b
  | 3 => idxGetR prev nd.a - idxGetR prev nd.b
  | 4 => idxGetR prev nd.a * idxGetR prev nd.b
  | 5 => (idxGetR prev nd.a)⁻¹
  | 6 => Real.sqrt (idxGetR prev nd.a)
  | 7 => match nd.a with
         | 0 => Real.pi / 2
         | 1 => Real.pi / 4
         | 2 => Real.pi
         | 3 => sol0
         | 4 => const1
         | 5 => (25 / 13 : ℝ) * const1
         | 6 => Real.sqrt 8
         | _ => 0
  | 11 => Real.arctan (idxGetR prev nd.a)
  | _ => 0

/-- Total reverse-order DAG evaluation matching `DagB.rev`. -/
noncomputable def evalRevR : List (OxI.NNode 6) → (Fin 6 → ℝ) → List ℝ
  | [], _ => []
  | nd :: rest, x => let p := evalRevR rest x; evalNodeR p nd x :: p

theorem evalRevR_length (rev : List (OxI.NNode 6)) (x : Fin 6 → ℝ) :
    (evalRevR rev x).length = rev.length := by
  induction rev with
  | nil => rfl
  | cons nd rest ih => simp [evalRevR, ih]

/-- Reverse-order well-formedness predicate matching `dagWellFormed rev.reverse`. -/
def revWF : List (OxI.NNode 6) → Bool
  | [] => true
  | nd :: rest => dagNodeWF rest.length nd && revWF rest

theorem dagWFGo_append (n : Nat) (l1 l2 : List (OxI.NNode 6)) :
    dagWFGo n (l1 ++ l2) = (dagWFGo n l1 && dagWFGo (n + l1.length) l2) := by
  induction l1 generalizing n with
  | nil => simp [dagWFGo]
  | cons a t ih =>
    simp only [List.cons_append, dagWFGo, ih (n + 1), List.length_cons, Bool.and_assoc]
    congr 2; simp [Nat.add_assoc, Nat.add_comm]

theorem dagWellFormed_reverse (rev : List (OxI.NNode 6)) :
    dagWellFormed rev.reverse = revWF rev := by
  unfold dagWellFormed
  induction rev with
  | nil => rfl
  | cons nd rest ih =>
    rw [List.reverse_cons, dagWFGo_append, ih]
    simp only [revWF, dagWFGo, List.length_reverse, Nat.zero_add, Bool.and_true, Bool.true_and, Bool.and_comm]

theorem vocab_of_dagNodeWF {n : Nat} {nd : OxI.NNode 6} (h : dagNodeWF n nd = true) :
    nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold dagNodeWF at h
  rcases nd with ⟨op, a, b, p0, p1, p2, p3, e0, e1, j⟩
  dsimp at h ⊢
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => left; omega
  | 11 => right; rfl
  | 8 | 9 | 10 | n + 12 => simp at h

theorem vocab_of_revWF {rev : List (OxI.NNode 6)} (hwf : revWF rev = true) :
    ∀ nd ∈ rev.reverse, nd.op ≤ 7 ∨ nd.op = 11 := by
  induction rev with
  | nil => intro nd h; simp at h
  | cons nd rest ih =>
    simp only [revWF, Bool.and_eq_true] at hwf
    intro m hm
    rw [List.reverse_cons, List.mem_append, List.mem_singleton] at hm
    rcases hm with h1 | rfl
    · exact ih hwf.2 m h1
    · exact vocab_of_dagNodeWF hwf.1

/-! ## 2. Universal Bridge: `revWF rev = true → FoldI evalLpFunI rev.reverse [] = some acc` -/

theorem idxGetG_of_eq {acc : List ((Fin 6 → ℝ) → ℝ)} {rev : List (OxI.NNode 6)}
    (hlen : acc.length = rev.length)
    (heq : ∀ (i : Nat) (_ : i < rev.length), ∃ f, idxGetG acc i = some f ∧ ∀ x, f x = idxGetR (evalRevR rev x) i)
    {k : Nat} (hk : k < rev.length) :
    ∃ f, idxGetG acc k = some f ∧ ∀ x, f x = idxGetR (evalRevR rev x) k :=
  heq k hk

private theorem tQR_toQ_eq (q : OxI.QR) : (qrToQ q : ℝ) = (qrToQ q : ℝ) := by
  rfl

/-- Core induction: every well-formed reverse node list folds cleanly under `FoldI evalLpFunI`,
and every node index `i < rev.length` evaluates identically to `idxGetR (evalRevR rev x) i`. -/
theorem foldI_of_revWF (rev : List (OxI.NNode 6)) (hwf : revWF rev = true) :
    ∃ acc, FoldI evalLpFunI rev.reverse [] = some acc ∧
      acc.length = rev.length ∧
      ∀ (i : Nat) (_ : i < rev.length),
        ∃ f, idxGetG acc i = some f ∧ ∀ x, f x = idxGetR (evalRevR rev x) i := by
  induction rev with
  | nil =>
    refine ⟨[], rfl, rfl, ?_⟩
    intro i hi; simp at hi
  | cons nd rest ih =>
    simp only [revWF, Bool.and_eq_true] at hwf
    obtain ⟨hnd, hrest⟩ := hwf
    obtain ⟨acc, hfold, hlen, heval⟩ := ih hrest
    -- Show `evalLpFunI acc nd = some fNew` with `fNew x = evalNodeR (evalRevR rest x) nd x`
    have hstep : ∃ fNew, evalLpFunI acc nd = some fNew ∧
        ∀ x, fNew x = evalNodeR (evalRevR rest x) nd x := by
      unfold evalLpFunI evalLpFun evalNodeR
      unfold dagNodeWF at hnd
      rcases nd with ⟨op, a, b, p0, p1, p2, p3, e0, e1, j⟩
      dsimp [] at hnd ⊢
      match op with
      | 0 =>
        refine ⟨fun _ => (qrToQ p0 : ℝ), rfl, fun x => tQR_toQ_eq p0⟩
      | 1 =>
        have ha : a < 6 := of_decide_eq_true hnd
        refine ⟨fun x => x ⟨a, ha⟩, by simp [ha], fun x => by simp [ha]⟩
      | 2 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnd
        obtain ⟨fa, hfa, hfa_eq⟩ := heval a hnd.1
        obtain ⟨fb, hfb, hfb_eq⟩ := heval b hnd.2
        refine ⟨fun x => fa x + fb x, by simp [hfa, hfb], fun x => by dsimp; rw [hfa_eq, hfb_eq]; rfl⟩
      | 3 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnd
        obtain ⟨fa, hfa, hfa_eq⟩ := heval a hnd.1
        obtain ⟨fb, hfb, hfb_eq⟩ := heval b hnd.2
        refine ⟨fun x => fa x - fb x, by simp [hfa, hfb], fun x => by dsimp; rw [hfa_eq, hfb_eq]; rfl⟩
      | 4 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnd
        obtain ⟨fa, hfa, hfa_eq⟩ := heval a hnd.1
        obtain ⟨fb, hfb, hfb_eq⟩ := heval b hnd.2
        refine ⟨fun x => fa x * fb x, by simp [hfa, hfb], fun x => by dsimp; rw [hfa_eq, hfb_eq]; rfl⟩
      | 5 =>
        have ha : a < rest.length := of_decide_eq_true hnd
        obtain ⟨fa, hfa, hfa_eq⟩ := heval a ha
        refine ⟨fun x => (fa x)⁻¹, by simp [hfa], fun x => by dsimp; rw [hfa_eq]; rfl⟩
      | 6 =>
        have ha : a < rest.length := of_decide_eq_true hnd
        obtain ⟨fa, hfa, hfa_eq⟩ := heval a ha
        refine ⟨fun x => Real.sqrt (fa x), by simp [hfa], fun x => by dsimp; rw [hfa_eq]; rfl⟩
      | 7 =>
        have ha : a < 7 := of_decide_eq_true hnd
        match a with
        | 0 => exact ⟨_, rfl, fun _ => rfl⟩
        | 1 => exact ⟨_, rfl, fun _ => rfl⟩
        | 2 => exact ⟨_, rfl, fun _ => rfl⟩
        | 3 => exact ⟨_, rfl, fun _ => rfl⟩
        | 4 => exact ⟨_, rfl, fun _ => rfl⟩
        | 5 => exact ⟨_, rfl, fun _ => rfl⟩
        | 6 => exact ⟨_, rfl, fun _ => rfl⟩
        | n + 7 => omega
      | 11 =>
        have ha : a < rest.length := of_decide_eq_true hnd
        obtain ⟨fa, hfa, hfa_eq⟩ := heval a ha
        refine ⟨fun x => Real.arctan (fa x), by simp [hfa], fun x => by dsimp; rw [hfa_eq]; rfl⟩
      | 8 | 9 | 10 | n + 12 => simp at hnd
    obtain ⟨fNew, hfNew, hfNew_eq⟩ := hstep
    refine ⟨fNew :: acc, ?_, by simp [hlen], ?_⟩
    · rw [List.reverse_cons, fold_append, hfold]
      simp [FoldI, hfNew]
    · intro i hi
      simp only [List.length_cons] at hi
      by_cases htop : i = rest.length
      · subst htop
        refine ⟨fNew, ?_, fun x => ?_⟩
        · rw [← hlen]; exact idxGetG_cons_top fNew acc
        · rw [hfNew_eq]
          simp only [evalRevR]
          rw [← evalRevR_length rest x, idxGetR_cons_top]
      · have hlt : i < rest.length := by omega
        obtain ⟨fi, hfi, hfi_eq⟩ := heval i hlt
        refine ⟨fi, ?_, fun x => ?_⟩
        · rw [idxGetG_cons_old fNew acc i (by omega)]; exact hfi
        · rw [hfi_eq]
          simp only [evalRevR]
          rw [idxGetR_cons_old _ _ i (by rw [evalRevR_length]; exact hlt)]

/-- **Main Bridge Theorem**: any non-empty well-formed `DagB` (`d.rev = nd :: rest`) immediately
satisfies BOTH hypotheses of `checkLpTreeFlat56_sound` (`vocab` and `FoldI evalLpFunI`), with
root real value `evalNodeR (evalRevR rest x) nd x = idxGetR (evalRevR d.rev x) (d.rev.length - 1)`. -/
theorem foldI_evalLpFunI_of_revWF {rev : List (OxI.NNode 6)} (hwf : revWF rev = true)
    (hne : rev ≠ []) :
    (∀ nd ∈ rev.reverse, nd.op ≤ 7 ∨ nd.op = 11) ∧
    ∃ ff fs, FoldI evalLpFunI rev.reverse [] = some (ff :: fs) ∧
      ∀ x, ff x = idxGetR (evalRevR rev x) (rev.length - 1) := by
  refine ⟨vocab_of_revWF hwf, ?_⟩
  obtain ⟨acc, hfold, hlen, heval⟩ := foldI_of_revWF rev hwf
  cases acc with
  | nil =>
    cases rev with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons ff fs =>
    refine ⟨ff, fs, hfold, fun x => ?_⟩
    have hlt : rev.length - 1 < rev.length := by
      cases rev with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    obtain ⟨f0, hf0, hf0_eq⟩ := heval (rev.length - 1) hlt
    have htop : idxGetG (ff :: fs) (rev.length - 1) = some ff := by
      have : rev.length - 1 = fs.length := by simp at hlen; omega
      rw [this]; exact idxGetG_cons_top ff fs
    rw [htop] at hf0
    cases hf0
    exact hf0_eq x

/-! ## 3. Compositional `DagB` Invariant & Combinator Lemmas -/

/-- Well-formedness + length invariant for `DagB`. -/
structure DagOK (d : DagB) : Prop where
  len_eq : d.len = d.rev.length
  wf : revWF d.rev = true

/-- Shorthand: real value of node `i` in `d : DagB` at point `x`. -/
noncomputable def DagB.val (d : DagB) (i : Nat) (x : Fin 6 → ℝ) : ℝ :=
  idxGetR (evalRevR d.rev x) i

/-- Monotonicity predicate: `d'` extends `d` by pushing nodes (preserves all existing values). -/
def DagExt (d d' : DagB) : Prop :=
  d.len ≤ d'.len ∧ ∀ i, i < d.len → ∀ x, d'.val i x = d.val i x

theorem DagExt.refl (d : DagB) : DagExt d d := ⟨le_refl _, fun _ _ _ => rfl⟩

theorem DagExt.trans {d1 d2 d3 : DagB} (h12 : DagExt d1 d2) (h23 : DagExt d2 d3) : DagExt d1 d3 :=
  ⟨le_trans h12.1 h23.1, fun i hi x => by rw [h23.2 i (lt_of_lt_of_le hi h12.1) x, h12.2 i hi x]⟩

theorem dagPush_spec (d : DagB) (hd : DagOK d) (nd : OxI.NNode 6)
    (hnd : dagNodeWF d.rev.length nd = true) :
    let r := d.push nd
    DagOK r.1 ∧ DagExt d r.1 ∧ r.2 = d.len ∧ r.2 < r.1.len ∧
    ∀ x, r.1.val r.2 x = evalNodeR (evalRevR d.rev x) nd x := by
  refine ⟨⟨by simp [DagB.push, hd.len_eq], by simp [DagB.push, revWF, hnd, hd.wf]⟩,
    ⟨by simp [DagB.push], fun i hi x => ?_⟩, rfl, by simp [DagB.push], fun x => ?_⟩
  · simp only [DagB.val, DagB.push, evalRevR]
    exact idxGetR_cons_old _ _ i (by rw [evalRevR_length, ← hd.len_eq]; exact hi)
  · simp only [DagB.val, DagB.push, evalRevR, hd.len_eq]
    rw [← evalRevR_length d.rev x, idxGetR_cons_top]

theorem dagRat_spec (d : DagB) (hd : DagOK d) (q : OxI.QR) :
    let r := d.rat q
    DagOK r.1 ∧ DagExt d r.1 ∧ r.2 = d.len ∧ r.2 < r.1.len ∧
    ∀ x, r.1.val r.2 x = (qrToQ q : ℝ) := by
  have h := dagPush_spec d hd (Kepler.Nli.Engines.OxCompact.mkc q) (by simp [dagNodeWF, Kepler.Nli.Engines.OxCompact.mkc])
  simpa [DagB.rat, evalNodeR, Kepler.Nli.Engines.OxCompact.mkc] using h

theorem dagAdd_spec (d : DagB) (hd : DagOK d) {a b : Nat} (ha : a < d.len) (hb : b < d.len) :
    let r := d.add a b
    DagOK r.1 ∧ DagExt d r.1 ∧ r.2 = d.len ∧ r.2 < r.1.len ∧
    ∀ x, r.1.val r.2 x = d.val a x + d.val b x := by
  have h := dagPush_spec d hd (Kepler.Nli.Engines.OxCompact.mk2 2 a b)
    (by simp [dagNodeWF, Kepler.Nli.Engines.OxCompact.mk2, ← hd.len_eq, ha, hb])
  simpa [DagB.add, DagB.val, evalNodeR, Kepler.Nli.Engines.OxCompact.mk2] using h

theorem dagSub_spec (d : DagB) (hd : DagOK d) {a b : Nat} (ha : a < d.len) (hb : b < d.len) :
    let r := d.sub a b
    DagOK r.1 ∧ DagExt d r.1 ∧ r.2 = d.len ∧ r.2 < r.1.len ∧
    ∀ x, r.1.val r.2 x = d.val a x - d.val b x := by
  have h := dagPush_spec d hd (Kepler.Nli.Engines.OxCompact.mk2 3 a b)
    (by simp [dagNodeWF, Kepler.Nli.Engines.OxCompact.mk2, ← hd.len_eq, ha, hb])
  simpa [DagB.sub, DagB.val, evalNodeR, Kepler.Nli.Engines.OxCompact.mk2] using h

theorem dagMul_spec (d : DagB) (hd : DagOK d) {a b : Nat} (ha : a < d.len) (hb : b < d.len) :
    let r := d.mul a b
    DagOK r.1 ∧ DagExt d r.1 ∧ r.2 = d.len ∧ r.2 < r.1.len ∧
    ∀ x, r.1.val r.2 x = d.val a x * d.val b x := by
  have h := dagPush_spec d hd (Kepler.Nli.Engines.OxCompact.mk2 4 a b)
    (by simp [dagNodeWF, Kepler.Nli.Engines.OxCompact.mk2, ← hd.len_eq, ha, hb])
  simpa [DagB.mul, DagB.val, evalNodeR, Kepler.Nli.Engines.OxCompact.mk2] using h

theorem dagInv_spec (d : DagB) (hd : DagOK d) {a : Nat} (ha : a < d.len) :
    let r := d.inv a
    DagOK r.1 ∧ DagExt d r.1 ∧ r.2 = d.len ∧ r.2 < r.1.len ∧
    ∀ x, r.1.val r.2 x = (d.val a x)⁻¹ := by
  have h := dagPush_spec d hd (Kepler.Nli.Engines.OxCompact.mk2 5 a 0)
    (by simp [dagNodeWF, Kepler.Nli.Engines.OxCompact.mk2, ← hd.len_eq, ha])
  simpa [DagB.inv, DagB.val, evalNodeR, Kepler.Nli.Engines.OxCompact.mk2] using h

theorem dagAtan_spec (d : DagB) (hd : DagOK d) {a : Nat} (ha : a < d.len) :
    let r := d.atan a
    DagOK r.1 ∧ DagExt d r.1 ∧ r.2 = d.len ∧ r.2 < r.1.len ∧
    ∀ x, r.1.val r.2 x = Real.arctan (d.val a x) := by
  have h := dagPush_spec d hd (Kepler.Nli.Engines.OxCompact.mk2 11 a 0)
    (by simp [dagNodeWF, Kepler.Nli.Engines.OxCompact.mk2, ← hd.len_eq, ha])
  simpa [DagB.atan, DagB.val, evalNodeR, Kepler.Nli.Engines.OxCompact.mk2] using h

theorem dagSqrt_spec (d : DagB) (hd : DagOK d) {a : Nat} (ha : a < d.len) :
    let r := d.sqrt a
    DagOK r.1 ∧ DagExt d r.1 ∧ r.2 = d.len ∧ r.2 < r.1.len ∧
    ∀ x, r.1.val r.2 x = Real.sqrt (d.val a x) := by
  have hmk : ∀ p0 p1 p2 p3 rest,
      let d' : DagB := ⟨Kepler.Nli.Engines.OxCompact.mks a p0 p1 p2 p3 :: d.rev, d.len + 1, rest⟩
      DagOK d' ∧ DagExt d d' ∧ d.len = d.len ∧ d.len < d'.len ∧
      ∀ x, d'.val d.len x = Real.sqrt (d.val a x) := by
    intro p0 p1 p2 p3 rest
    refine ⟨⟨by simp [hd.len_eq], by simp [revWF, dagNodeWF, Kepler.Nli.Engines.OxCompact.mks, ← hd.len_eq, ha, hd.wf]⟩,
      ⟨by simp, fun i hi x => ?_⟩, rfl, by simp, fun x => ?_⟩
    · simp only [DagB.val, evalRevR]
      exact idxGetR_cons_old _ _ i (by rw [evalRevR_length, ← hd.len_eq]; exact hi)
    · simp only [DagB.val, evalRevR, evalNodeR, Kepler.Nli.Engines.OxCompact.mks, hd.len_eq]
      rw [← evalRevR_length d.rev x, idxGetR_cons_top]
  unfold DagB.sqrt
  cases d.sqrts with
  | nil => exact hmk qrZero qrZero qrZero qrZero []
  | cons p0 r1 => cases r1 with
    | nil => exact hmk qrZero qrZero qrZero qrZero []
    | cons p1 r2 => cases r2 with
      | nil => exact hmk qrZero qrZero qrZero qrZero []
      | cons p2 r3 => cases r3 with
        | nil => exact hmk qrZero qrZero qrZero qrZero []
        | cons p3 rest => exact hmk p0 p1 p2 p3 rest

/-- The 24-node `lpPreludeNodes` is well-formed and evaluates all 24 prelude slots cleanly. -/
theorem dagInit_ok (sqrts : List OxI.QR) : DagOK (DagB.init sqrts) :=
  ⟨rfl, by simp [DagB.init]; decide⟩

theorem dagInit_len (sqrts : List OxI.QR) : (DagB.init sqrts).len = 24 := rfl

theorem dagInit_val_y (sqrts : List OxI.QR) (i : Fin 6) (x : Fin 6 → ℝ) :
    (DagB.init sqrts).val i.val x = x i := by
  fin_cases i <;>
    simp [DagB.val, DagB.init, lpPreludeNodes, evalRevR, evalNodeR, idxGetR,
          Kepler.Nli.Engines.OxCompact.mk2, Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk7]

theorem dagInit_val_x (sqrts : List OxI.QR) (i : Fin 6) (x : Fin 6 → ℝ) :
    (DagB.init sqrts).val (6 + i.val) x = x i * x i := by
  fin_cases i <;>
    simp [DagB.val, DagB.init, lpPreludeNodes, evalRevR, evalNodeR, idxGetR,
          Kepler.Nli.Engines.OxCompact.mk2, Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk7]

theorem dagInit_val_consts (sqrts : List OxI.QR) (x : Fin 6 → ℝ) :
    (DagB.init sqrts).val idxC0 x = 0 ∧
    (DagB.init sqrts).val idxC1 x = 1 ∧
    (DagB.init sqrts).val idxC2 x = 2 ∧
    (DagB.init sqrts).val idxC3 x = 3 ∧
    (DagB.init sqrts).val idxC4 x = 4 ∧
    (DagB.init sqrts).val idxPi2 x = Real.pi / 2 ∧
    (DagB.init sqrts).val idxPi4 x = Real.pi / 4 ∧
    (DagB.init sqrts).val idxPi x = Real.pi ∧
    (DagB.init sqrts).val idxSol0 x = sol0 ∧
    (DagB.init sqrts).val idxConst1 x = const1 ∧
    (DagB.init sqrts).val idxRhoSlope x = (25 / 13 : ℝ) * const1 ∧
    (DagB.init sqrts).val idxSqrt8 x = Real.sqrt 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [DagB.val, DagB.init, lpPreludeNodes, evalRevR, evalNodeR, idxGetR,
          idxC0, idxC1, idxC2, idxC3, idxC4, idxPi2, idxPi4, idxPi, idxSol0, idxConst1, idxRhoSlope, idxSqrt8,
          Kepler.Nli.Engines.OxCompact.mk2, Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk7,
          qrToQ_def] <;>
    norm_num

/-- Extending any `DagB` whose `nodes = base` ALREADY folds under `FoldI evalLpFunI` (like
`mkEulerTaumNodes` or `lpPreludeNodes ++ lpDeltaBlock`) via `runDagFrom`! -/
theorem foldI_runDagFrom_of_base
    (base : List (OxI.NNode 6)) (m : Nat → DagM Nat) (remSqrts : List OxI.QR)
    (hne : base ≠ [])
    (hvocBase : ∀ nd ∈ base, nd.op ≤ 7 ∨ nd.op = 11)
    (hwfBase : revWF base.reverse = true)
    (hstep : ∀ d : DagB, DagOK d → d.len = base.length →
      let r := m (base.length - 1) d
      DagOK r.1 ∧ DagExt d r.1 ∧ r.2 = r.1.len - 1) :
    let out := runDagFrom base m remSqrts
    (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
    ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧
      ∀ x, ff x = (m (base.length - 1) (DagB.initFrom base remSqrts)).1.val
                    (m (base.length - 1) (DagB.initFrom base remSqrts)).2 x := by
  have hok0 : DagOK (DagB.initFrom base remSqrts) :=
    ⟨by simp [DagB.initFrom], hwfBase⟩
  have hlen0 : (DagB.initFrom base remSqrts).len = base.length := rfl
  obtain ⟨hok1, hext1, htop1⟩ := hstep (DagB.initFrom base remSqrts) hok0 hlen0
  have hne1 : (m (base.length - 1) (DagB.initFrom base remSqrts)).1.rev ≠ [] := by
    intro hempty
    have h0 : (m (base.length - 1) (DagB.initFrom base remSqrts)).1.len = 0 := by
      rw [hok1.len_eq, hempty]; rfl
    have hpos : 0 < base.length := List.length_pos_iff_ne_nil.mpr hne
    have := hext1.1
    omega
  have hrun : runDagFrom base m remSqrts =
      (m (base.length - 1) (DagB.initFrom base remSqrts)).1.rev.reverse := by
    cases base with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  dsimp only
  rw [hrun]
  obtain ⟨hvoc, ff, fs, hfold, hval⟩ := foldI_evalLpFunI_of_revWF hok1.wf hne1
  refine ⟨hvoc, ff, fs, hfold, fun x => ?_⟩
  rw [hval x, htop1, hok1.len_eq]
  rfl

/-- Convenient wrapper for `runDag m sqrts` starting from `lpPreludeNodes`. -/
theorem foldI_runDag
    (m : DagM Nat) (sqrts : List OxI.QR)
    (hstep : ∀ d : DagB, DagOK d → d.len = 24 →
      let r := m d
      DagOK r.1 ∧ DagExt d r.1 ∧ r.2 = r.1.len - 1) :
    let out := runDag m sqrts
    (∀ nd ∈ out, nd.op ≤ 7 ∨ nd.op = 11) ∧
    ∃ ff fs, FoldI evalLpFunI out [] = some (ff :: fs) ∧
      ∀ x, ff x = (m (DagB.init sqrts)).1.val (m (DagB.init sqrts)).2 x := by
  have hok0 := dagInit_ok sqrts
  obtain ⟨hok1, hext1, htop1⟩ := hstep (DagB.init sqrts) hok0 rfl
  have hne1 : (m (DagB.init sqrts)).1.rev ≠ [] := by
    intro hempty
    have h0 : (m (DagB.init sqrts)).1.len = 0 := by rw [hok1.len_eq, hempty]; rfl
    have hge : 24 ≤ (m (DagB.init sqrts)).1.len := hext1.1
    omega
  dsimp only [runDag, DagB.build]
  obtain ⟨hvoc, ff, fs, hfold, hval⟩ := foldI_evalLpFunI_of_revWF hok1.wf hne1
  refine ⟨hvoc, ff, fs, hfold, fun x => ?_⟩
  rw [hval x, htop1, hok1.len_eq]
  rfl

end Kepler.Nli.Masters
